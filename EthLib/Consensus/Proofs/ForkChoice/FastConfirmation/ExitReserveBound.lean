module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.Keys
import Mathlib.Algebra.Order.BigOperators.Group.List
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.Totality.Rewards

/-!
# A numeric bound on the near exit reserve

The near exit reserve of a source state is the active stake whose exit falls within a few epochs.

Before PQ the exit queue and the consolidation queue place each exit, at most a churn per epoch.

So that stake fits the churn of the window, one overshooting departure per queue, the exits that
the queue placed before Electra, and the rise of each exiting effective balance since its charge.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config}

/-! ## One queue over a window of epochs -/

/-- A queue trace whose start lies after epoch `c` spends at most a churn per epoch through `H`. -/
private theorem trace_window_late {earliest last : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls last left) (c H cap : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) (late : c < earliest.toNat)
    (carry : available.toNat ≤ cap) :
    ((calls.filter fun call => call.epoch.toNat ≤ H).map (·.amount.toNat)).sum ≤ (H - c) * cap := by
  have bound := trace_window_envelope_from trace (fun _ => cap) 0 H (fun _ _ => Nat.zero_le _)
    (fun call member _ _ _ _ => rates call member)
  split at bound
  · rename_i inside
    simp only [Finset.sum_const, Nat.card_Ico, Nat.zero_max, nsmul_eq_mul, Nat.cast_id] at bound
    have widths : (H + 1 - (earliest.toNat + 1)) * cap + cap ≤ (H - c) * cap := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · omega

/-- The calls of a queue trace that land after epoch `c` and by epoch `H` fit `H - c` churns.

One call, the first to land after `c`, may also overshoot by its amount.

Only the selected calls count, and each of them is at most `M`. -/
theorem trace_window_selected_le {α : Type} {earliest last : Epoch} {available left : Gwei}
    (f : α → DepartureQueueCall) (xs : List α)
    (trace : DepartureQueueTrace earliest available (xs.map f) last left)
    (selected : α → Bool) (c H cap M : Nat)
    (rates : ∀ x ∈ xs, (f x).rate.toNat ≤ cap)
    (amounts : ∀ x ∈ xs, selected x = true → (f x).amount.toNat ≤ M)
    -- A queue that opens after `c` carries at most a churn.
    (carry : c < earliest.toNat → available.toNat ≤ cap) :
    ((xs.filter fun x => selected x && c < (f x).epoch.toNat && (f x).epoch.toNat ≤ H).map
      fun x => (f x).amount.toNat).sum ≤ M + (H - c) * cap := by
  induction xs generalizing earliest available with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons] at trace
    cases trace with
    | cons _ tail =>
    by_cases landed : c < (f x).epoch.toNat
    · -- The first call to land after `c` overshoots by at most `M`.
      have first : (if selected x && c < (f x).epoch.toNat && (f x).epoch.toNat ≤ H then
          (f x).amount.toNat else 0) ≤ M := by
        split
        · rename_i chosen
          simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
          exact amounts x (by simp) chosen.1.1
        · exact Nat.zero_le _
      -- It leaves at most a churn in its epoch.
      have leftLe : (f x).left.toNat ≤ cap := by
        obtain ⟨placed, spent, exact⟩ := churnQueue_spend (f x).computed
        have rate := rates x (by simp)
        rcases exact with same | below
        · rw [← same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
          split at spent
          · omega
          · rename_i kept
            -- Without a reset the call stays in the open epoch, which then lies after `c`.
            have opened := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp kept)
            have carried := carry (by omega)
            omega
        · omega
      -- Every later call lands after `c` too, and fits a churn per epoch.
      have later := trace_window_late tail c H cap
        (fun call member => by
          obtain ⟨y, present, rfl⟩ := List.mem_map.mp member
          exact rates y (by simp [present]))
        landed leftLe
      have sub : ((rest.filter fun y => selected y && c < (f y).epoch.toNat &&
          (f y).epoch.toNat ≤ H).map fun y => (f y).amount.toNat).sum ≤
          (((rest.map f).filter fun call => call.epoch.toNat ≤ H).map (·.amount.toNat)).sum := by
        rw [List.filter_map, List.map_map]
        apply List.Sublist.sum_le_sum
        · apply List.Sublist.map
          apply List.monotone_filter_right
          intro y chosen
          simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
          simpa [Function.comp] using chosen.2
        · intro _ _; exact Nat.zero_le _
      rw [List.filter_cons]
      split
      · rename_i chosen
        simp only [chosen, ↓reduceIte] at first
        simp only [List.map_cons, List.sum_cons]
        omega
      · omega
    · -- A call that lands by `c` counts nothing, and the queue after it opens by `c`.
      have skipped : (selected x && c < (f x).epoch.toNat && (f x).epoch.toNat ≤ H) = false := by
        simp [landed]
      have rest := ih tail (fun y present => rates y (by simp [present]))
        (fun y present => amounts y (by simp [present]))
        (fun after => absurd after landed)
      rw [List.filter_cons, skipped]
      simpa using rest

/-! ## The churn of a state within the churn of a larger total -/

/-- The churn constants of a configuration are ordered as the bound on the exit reserve reads.

The exit quotient of Gloas and the consolidation quotient are positive and at most the quotient
before Gloas, and the least churn of an epoch is at most the cap on activations and exits. -/
structure ExitChurnOrder (config : Config) : Prop where
  exitQuotient : config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat ≤ config.CHURN_LIMIT_QUOTIENT.toNat
  consolidationQuotient :
    config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ config.CHURN_LIMIT_QUOTIENT.toNat
  exitPositive : 0 < config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat
  consolidationPositive : 0 < config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat
  least : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- The mainnet configuration orders its churn constants. -/
theorem ExitChurnOrder.mainnet : ExitChurnOrder Config.mainnet :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The minimal configuration orders its churn constants. -/
theorem ExitChurnOrder.minimal : ExitChurnOrder Config.minimal :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Rounding down to an increment keeps the order of two amounts. -/
theorem roundToIncrement_mono {a b : Gwei} (le : a.toNat ≤ b.toNat) :
    (roundToIncrement preset a).toNat ≤ (roundToIncrement preset b).toNat := by
  rw [toNat_roundToIncrement, toNat_roundToIncrement]
  -- Each side is its quotient by the increment times the increment.
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = n
  have left := Nat.div_add_mod a.toNat n
  have right := Nat.div_add_mod b.toNat n
  have quotient := Nat.mul_le_mul_left n (Nat.div_le_div_right (c := n) le)
  omega

/-- The exit churn per epoch that the bound charges at a total `T`. -/
abbrev exitCapAt (config : Config) (preset : Preset) (T : Gwei) : ℕ :=
  (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (T / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat

/-- The consolidation churn per epoch that the bound charges at a total `T`. -/
abbrev consolidationCapAt (config : Config) (preset : Preset) (T : Gwei) : ℕ :=
  (roundToIncrement preset (T / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat

/-- A share of a smaller total by a larger quotient, floored at the least churn, is smaller. -/
private theorem share_le {total T q q' : Gwei} (totalLe : total.toNat ≤ T.toNat)
    (quotients : q'.toNat ≤ q.toNat) (positive : 0 < q'.toNat) (least : Gwei) :
    (roundToIncrement preset (max least (total / q))).toNat ≤
      (roundToIncrement preset (max least (T / q'))).toNat := by
  apply roundToIncrement_mono
  rw [UInt64.toNat_max, UInt64.toNat_max, UInt64.toNat_div, UInt64.toNat_div]
  exact max_le_max_left _ (Nat.div_le_div totalLe quotients (by omega))

/-- The balance churn of a state with a total at most `T` is at most the exit churn at `T`. -/
private theorem balanceChurn_le (order : ExitChurnOrder config) {fork : Fork}
    {s : BeaconState preset fork} {T balance : Gwei}
    (totals : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ T.toNat)
    (computed : getBalanceChurnLimit config s = .ok balance) :
    balance.toNat ≤ exitCapAt config preset T := by
  obtain ⟨total, totalOk, -, rfl⟩ := getBalanceChurnLimit_ok_iff.mp computed
  exact share_le (totals total totalOk) order.exitQuotient order.exitPositive _

/-- Before Gloas the consolidation churn is the balance churn less the activation and exit churn.

It is at most the consolidation churn at `T` when the total of the state is at most `T`. -/
private theorem consolidationShare_le (order : ExitChurnOrder config) {fork : Fork}
    {s : BeaconState preset fork} {T balance exit : Gwei}
    (totals : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ T.toNat)
    (balanceOk : getBalanceChurnLimit config s = .ok balance)
    (exitOk : getActivationExitChurnLimit config s = .ok exit) :
    balance.toNat - exit.toNat ≤ consolidationCapAt config preset T := by
  simp only [getActivationExitChurnLimit, balanceOk, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at exitOk
  obtain ⟨_, same, rfl⟩ := exitOk
  cases same
  obtain ⟨total, totalOk, -, rfl⟩ := getBalanceChurnLimit_ok_iff.mp balanceOk
  rw [UInt64.toNat_min]
  generalize hb : (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (total / config.CHURN_LIMIT_QUOTIENT))).toNat = b
  by_cases small : b ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
  · rw [Nat.min_eq_right small, Nat.sub_self]
    exact Nat.zero_le _
  -- A balance churn above the cap is the share itself, since the least churn is below the cap.
  have rounded := hb ▸ toNat_roundToIncrement preset
    (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA (total / config.CHURN_LIMIT_QUOTIENT))
  rw [UInt64.toNat_max] at rounded
  have share : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤
      (total / config.CHURN_LIMIT_QUOTIENT).toNat := by
    have := order.least
    omega
  have wider : b ≤ (roundToIncrement preset (total / config.CHURN_LIMIT_QUOTIENT)).toNat := by
    rw [toNat_roundToIncrement, rounded, Nat.max_eq_right share]
  refine Nat.le_trans (Nat.sub_le _ _) (wider.trans (roundToIncrement_mono ?_))
  rw [UInt64.toNat_div, UInt64.toNat_div]
  exact Nat.div_le_div (totals total totalOk) order.consolidationQuotient
    (by have := order.consolidationPositive; omega)

/-- The exit churn of a state with a total at most `T` is at most the exit churn at `T`. -/
theorem exitChurnLimit_le_exitCapAt (order : ExitChurnOrder config) {fork : Fork}
    {s : BeaconState preset fork} {T rate : Gwei}
    (totals : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ T.toNat)
    (computed : exitChurnLimit config s = .ok rate) : rate.toNat ≤ exitCapAt config preset T := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [exitChurnLimit, gloas, ↓reduceIte] at computed
    obtain ⟨total, totalOk, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
    exact share_le (totals total totalOk) (Nat.le_refl _) order.exitPositive _
  · simp only [exitChurnLimit, gloas, ↓reduceIte, getActivationExitChurnLimit, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨balance, balanceOk, rfl⟩ := computed
    rw [UInt64.toNat_min]
    exact (Nat.min_le_right _ _).trans (balanceChurn_le order totals balanceOk)

/-- The consolidation churn of a state with a total at most `T` is at most the churn at `T`. -/
theorem consolidationChurnLimit_le_capAt (order : ExitChurnOrder config) {fork : Fork}
    {s : BeaconState preset fork} {T rate : Gwei}
    (totals : ∀ total, getTotalActiveBalance s = .ok total → total.toNat ≤ T.toNat)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    rate.toNat ≤ consolidationCapAt config preset T := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, liftArith, bind_ok_iff,
      mapError_ok_iff, divChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨total, totalOk, share, ⟨-, value⟩, rfl⟩ := computed
    apply roundToIncrement_mono
    rw [value, UInt64.toNat_div]
    exact Nat.div_le_div_right (totals total totalOk)
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨balance, balanceOk, exit, exitOk, rfl⟩ := computed
    have le := consolidationShare_le order totals balanceOk exitOk
    simp only [getActivationExitChurnLimit, balanceOk, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at exitOk
    obtain ⟨_, same, rfl⟩ := exitOk
    cases same
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_min]; exact Nat.min_le_right _ _))]
    exact le


/-! ## Counting and summing -/

/-- A set of validators that each read a validator with a property is at most its count. -/
theorem card_le_countP {fork : Fork} (s : BeaconState preset fork) (S : Finset ValidatorIndex)
    (p : Validator → Bool)
    (members : ∀ v ∈ S, ∃ w, s.validators.data[v.toNat]? = some w ∧ p w = true) :
    S.card ≤ s.validators.data.toList.countP p := by
  classical
  let positions := (s.validators.data.toList.zipIdx.filter fun entry => p entry.1).map Prod.snd
  have length : positions.length = s.validators.data.toList.countP p := by
    simp only [positions, List.length_map, ← List.countP_eq_length_filter]
    have mapped := List.countP_map (l := s.validators.data.toList.zipIdx) (f := Prod.fst) (p := p)
    simpa only [List.zipIdx_map_fst, Function.comp_def] using mapped.symm
  have injective : Set.InjOn (fun v : ValidatorIndex => v.toNat) S :=
    fun a _ b _ same => UInt64.toNat_inj.mp same
  rw [← Finset.card_image_of_injOn injective, ← length]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le positions)
  intro j member
  obtain ⟨v, present, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨w, found, holds⟩ := members v present
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨(w, v.toNat), List.mem_filter.mpr ⟨?_, holds⟩, rfl⟩
  simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found

/-- A sum over a set of entries of a list is at most the sum over the list. -/
theorem sum_le_list_sum {α : Type} [DecidableEq α] (S : Finset α) (l : List α) (f : α → ℕ)
    (sub : ∀ x ∈ S, x ∈ l) : ∑ x ∈ S, f x ≤ (l.map f).sum := by
  refine (Finset.sum_le_sum_of_subset (fun x member => List.mem_toFinset.mpr (sub x member))).trans
    ?_
  clear sub
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases inside : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem inside]
      omega
    · rw [Finset.sum_insert inside]
      omega

/-- Every departure charge of a run from genesis is at most the largest effective balance. -/
theorem charge_amount_le {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (run : Run config checks g y) :
    ∀ charge ∈ run.departureCharges,
      charge.amount ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  induction run with
  | nil => simp [Run.departureCharges]
  | @snoc middle last pre step ih =>
    intro charge member
    rcases List.mem_append.mp member with earlier | latest
    · exact ih charge earlier
    · obtain ⟨⟨v, i⟩, entry, added⟩ := List.mem_filterMap.mp latest
      have present : v ∈ middle.state.validators.data := by
        have := (List.mem_zipIdx_iff_getElem?.mp entry)
        exact Array.mem_of_getElem? (by simpa only [Array.getElem?_toList] using this)
      have capped := (EthLib.Consensus.Internal.CapStep.run pre caps).1.capped
        genesis.effectiveBalance_capped v present
      have largest := withdrawalMaxEffectiveBalance_le_largestEffectiveBalance preset middle.fork v
      have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
      have activation := UInt64.le_iff_toNat_le.mp caps.activation
      dsimp only at added
      split at added
      · cases added
      · split at added
        · cases Option.some.inj added
          simp only [Preset.largestEffectiveBalance] at largest
          have := UInt64.le_iff_toNat_le.mp capped
          dsimp only
          omega
        · cases added

/-! ## The validators of the reserve -/

/-- The active validators of the source whose exit, or from PQ whose first record, ends within
`epochs` epochs: the set whose stake is `exitReserveWithin`. -/
def exitWindow {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) :
    Finset ValidatorIndex :=
  {v ∈ activeVoters source | ((source.validators.data[v.toNat]?).any fun validator =>
    validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs) ||
    if pq : .pq ≤ fork then (getAttesterRecord? source pq v).any fun record =>
      record.attesterExitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs
    else false}

/-- The number of validators in the near exit reserve of the source. -/
def exitCountWithin {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  (exitWindow source epochs).card

theorem exitReserveWithin_eq {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) :
    exitReserveWithin source epochs =
      stake (fun v => balanceAt source v.toNat) (exitWindow source epochs) := rfl

/-- Before PQ, a validator of the window is active at the source and exits within it. -/
theorem mem_exitWindow {fork : Fork} {source : BeaconState preset fork} {epochs : ℕ}
    (early : fork < .pq) (indexable : source.RegistryIndexable) {v : ValidatorIndex}
    (member : v ∈ exitWindow source epochs) :
    ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      (getCurrentEpoch source).toNat < validator.exitEpoch.toNat ∧
      validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs ∧
      balanceAt source v.toNat = validator.effectiveBalance.toNat := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt early
  simp only [exitWindow, Finset.mem_filter, notPq, ↓reduceDIte, Bool.or_false] at member
  obtain ⟨active, due⟩ := member
  unfold activeVoters at active
  rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable indexable] at active
  obtain ⟨validator, found, current⟩ := active
  rw [isAttestingAtFork_of_lt early] at current
  simp only [found, Option.any_some, decide_eq_true_eq] at due
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt] at current
  exact ⟨validator, found, current.2, due, by simp [balanceAt, found]⟩

/-! ## The bound -/

section Bound
variable {checks : SignatureChecks}

/-- The input of a step of a run splits it, and it reaches the run's last state. -/
private theorem input_split {g y u w : ForkedBeaconState preset} {run : Run config checks g y}
    {step : Step config checks u w} (member : run.Contains step) :
    ∃ (pre : Run config checks g u) (post : Run config checks u y), pre.append post = run := by
  obtain ⟨pre, post, same⟩ := run.contains_split step member
  refine ⟨pre, (Run.nil.snoc step).append post, ?_⟩
  rw [Run.append_assoc, same]
  rfl

/-- The exit epoch of position `i` of a state, or 0 when it holds no validator. -/
private def exitAt {fork : Fork} (s : BeaconState preset fork) (i : ℕ) : ℕ :=
  ((s.validators.data[i]?).map (·.exitEpoch.toNat)).getD 0

/-- A validator assigned an exit at the first state of a run keeps it at the last state. -/
private theorem exit_kept {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (early : y.fork < .pq) (i : ℕ) (old current : Validator)
    (before : x.state.validators.data[i]? = some old) (assigned : old.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (after : y.state.validators.data[i]? = some current)
    (currentAssigned : current.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    current.exitEpoch = old.exitEpoch := by
  have baseline := tail.departure_baseline i (Array.getElem?_eq_some_iff.mp before).1 current after
    currentAssigned
  split at baseline
  · rename_i charge selected
    exact absurd baseline.1 (tail.departure_charge_ne_of_assigned i old before assigned charge
      (List.mem_of_find?_eq_some selected))
  · obtain ⟨other, found, same⟩ := baseline
    obtain rfl : other = old := Option.some.inj (found.symm.trans before)
    rcases same with same | ⟨pq, -⟩
    · exact same.symm
    · exact absurd pq (Nat.not_le_of_lt early)

/-! ## Exits assigned before Electra -/

/-- No validator of a state has an exit epoch assigned, read by position. -/
private def NoExits {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH

/-- A genesis state built from deposits has no exit epoch assigned.

Each deposit appends a validator with no exit, and the activation at genesis keeps the exits. -/
private theorem genesis_noExits {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) : NoExits g.state := by
  obtain ⟨hash, time, deposits, phase0, ok⟩ := genesis
  obtain ⟨_, _, deposited, activated, root, depositedOk, activatedOk, equal⟩ :=
    initializeBeaconStateFromEth1_ok ok
  have early : g.fork < .pectra := by rw [phase0]; decide
  have one : NoExits deposited := by
    refine foldlM_ok_invariant (fun s => NoExits s) (fun a _ b before computed => ?_)
      (by intro i v found; simp [emptyGenesisState] at found) depositedOk
    simp only [genesisDeposit, bind_ok_iff] at computed
    obtain ⟨_, _, processed⟩ := computed
    obtain ⟨-, -, _, -, applied⟩ := processDeposit_ok processed
    rcases applyDeposit_cases applied with same | ⟨electra, -⟩ | ⟨-, pending⟩
    · intro i v found
      rw [same] at found
      exact before i v found
    · exact absurd electra (Nat.not_le_of_lt early)
    · rcases applyPendingDeposit_cases pending with same | ⟨_, raised⟩ | ⟨_, added⟩
      · intro i v found
        rw [same] at found
        exact before i v found
      · intro i v found
        rw [increaseBalance_validators raised] at found
        exact before i v found
      · intro i v found
        rw [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push] at found
        split at found
        · cases found
          rfl
        · exact before i v found
  have two : NoExits activated := by
    refine foldlM_ok_invariant (fun s => NoExits s) (fun a _ b before computed => ?_) one
      activatedOk
    simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, found, _, _, set⟩ := computed
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    intro i w read
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at read
    split at read
    · rename_i place
      subst place
      have old := before _ validator (getValidatorAt_eq_ok_iff.mp found)
      cases read
      split <;> exact old
    · exact before i w read
  intro i v found
  rw [equal] at found
  exact two i v found

/-- Before Electra the epoch step keeps the size of the registry.

Only the pending deposits append validators, and they start at Electra. -/
private theorem processEpoch_size_beforeElectra {f : Fork} {s t : BeaconState preset f}
    (early : f < .pectra) (ok : processEpoch config checks s = .ok t) :
    t.validators.data.size = s.validators.data.size := by
  refine EpochTrace.transport
    (R := fun a b : BeaconState preset f => b.validators.data.size = a.validators.data.size)
    (fun _ => rfl) (fun one two => two.trans one) ?_ (processEpoch_trace ok)
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  have notPq : ¬ Fork.pq ≤ f := Nat.not_le_of_lt (Nat.lt_trans early (by decide))
  cases k
  case registry => exact (sameSizes_processRegistryUpdates edge).1
  case effectiveBalances => exact (sameSizes_processEffectiveBalanceUpdates edge).1
  case pendingDeposits =>
    have noElectra : ¬ Fork.pectra ≤ f := Nat.not_le_of_lt early
    simp only [EpochStage.Edge, noElectra, ↓reduceDIte] at edge
    rw [edge]
  all_goals
    exact congrArg (·.data.size) (edge.validators_eq ⟨nofun, nofun, nofun,
      fun pq => absurd pq notPq⟩)

/-- A step from before Electra to before PQ appends no validator with an exit epoch.

A slot keeps the size of the registry. A block appends validators only in its operations, with
no epoch assigned. -/
private theorem Step.new_exits_unassigned_beforeElectra {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (early : m.fork < .pectra) :
    ∀ (i : ℕ) (w : Validator), m.state.validators.data.size ≤ i →
      n.state.validators.data[i]? = some w → w.exitEpoch = FAR_FUTURE_EPOCH := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    have epoched : run.epoched.validators.data.size = m.state.validators.data.size := by
      obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
      · rw [processEpoch_size_beforeElectra early epochedOk, cachedEq]
      · rw [same, cachedEq]
    have upgraded : n.state.validators.data.size = m.state.validators.data.size :=
      (processUpgrades_induction (config := config) (checks := checks)
        (forked := ⟨m.fork, run.result⟩) (after := n)
        (property := fun post => post.state.validators.data.size = m.state.validators.data.size)
        (fun {_ _} held next => (upgradeNext_validators_size_eq next).trans held)
        epoched upgrades)
    intro i w large found
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega
  | @block _ before after engine signed validate ok =>
    obtain ⟨blockRun, done⟩ := applySignedBlock_steps ok
    have blockOk : processBlock config checks engine before signed.message = .ok after :=
      done ▸ blockRun.processedOk
    obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput blockOk
    have same := congrArg (·.data.size)
      (started.validators_eq (Nat.lt_trans early (by decide)))
    have fresh := processOperations_new_validator_epochs_unassigned operated
    intro i v large found
    have lastFound : last.validators.data[i]? = some v := by
      split at synced
      · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact found
      · cases synced
        exact found
    exact (fresh i v (by simp only at same; rw [same]; exact large) lastFound).2

/-- Along a run from genesis whose steps all start before Electra, each assigned exit has a
charge of its validator, at most `MAX_EFFECTIVE_BALANCE`.

The validator exists with no exit at the input of the step that assigns it, so the step charges
the effective balance there, which the pre-Electra cap bounds. -/
private theorem Run.exit_charge_beforeElectra {g y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (run : Run config checks g y)
    (before : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → u.fork < .pectra)
    (i : ℕ) (v : Validator) (found : y.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ c ∈ run.departureCharges, c.index = i ∧
      c.amount ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
  induction run generalizing v with
  | nil => exact absurd (genesis_noExits genesis i v found) assigned
  | @snoc middle last pre step ih =>
    have middleEarly := before step (.last _ _)
    cases old : middle.state.validators.data[i]? with
    | none =>
      have large : middle.state.validators.data.size ≤ i :=
        Nat.not_lt.mp fun inside => by simp [Array.getElem?_eq_getElem inside] at old
      exact absurd (Step.new_exits_unassigned_beforeElectra step middleEarly i v large found)
        assigned
    | some w =>
      by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
      · -- The step assigns the exit, so it charges the effective balance at its input.
        refine ⟨⟨i, v.exitEpoch.toNat, w.effectiveBalance.toNat⟩, ?_, rfl, ?_⟩
        · refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(w, i), ?_, ?_⟩)
          · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using old
          · simp [found, far, assigned]
        · have capped := pre.effectiveBalance_capped genesis caps w (Array.mem_of_getElem? old)
          have notElectra : ¬ .pectra ≤ middle.fork := Nat.not_le_of_lt middleEarly
          simp only [withdrawalMaxEffectiveBalance, notElectra, ↓reduceIte] at capped
          exact UInt64.le_iff_toNat_le.mp capped
      · obtain ⟨c, member, index, amount⟩ :=
          ih (fun later contained => before later (.earlier contained _)) w old far
        exact ⟨c, List.mem_append_left _ member, index, amount⟩

/-- Before PQ and from Electra, the near exit reserve of a state reached from genesis fits
`exitReserveBoundWithin` and two further terms.

`exitReserveBoundWithin` already holds the churn of the window and one overshoot per queue, of at
most `MAX_EFFECTIVE_BALANCE_ELECTRA` each. Its churn is that of a total `T` that bounds the total
of every state of the run from Electra on. The bound is not the source's own total: an exit epoch
takes its churn from the state that opened it, at least `MAX_SEED_LOOKAHEAD + 1` epochs earlier.
If mass exits lower the total after that state, the stake that lands in the epoch can exceed the
source's own churn. That case is reasoned from the specification, not checked.

The further terms:
- Exits assigned before Electra land at most `max 1 (cohortCap size)` per epoch, where `size` is
  the length of the source's registry. Each is charged at most `MAX_EFFECTIVE_BALANCE` when its
  exit is assigned. This term is loose only while a pre-Electra queue drains. On mainnet
  `cohortCap size` is 15 for a registry of 983040 to 1048575 validators, so three epochs add
  about 3 × 15 × 32 ETH = 1440 ETH. Separately, `exitReserveBoundWithin` over three epochs is
  8929 ETH at a total `T` of 35.2M ETH.
- Each exiting validator may have risen by `R` since its charge. `R` is an open input, not a
  proved law: an exiting validator still earns rewards, and a slashed member of the sync
  committee still earns sync rewards at Gloas, so the premise covers slashed exits too. The term
  charges every exiting validator of the window, so it is loose. On mainnet with a short queue
  about 3 × 67 × 1 ETH, far below 4096 ETH; a long queue or a large `T` makes it dominate. -/
theorem Run.exitReserveWithin_le {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩)
    -- The source is from Electra and before PQ.
    (electra : .pectra ≤ fork) (early : fork < .pq)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- `T` bounds the total of every state of the run from Electra on.
    {T : Gwei}
    (totals : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → .pectra ≤ x.fork →
        ∀ total, getTotalActiveBalance x.state = .ok total → total.toNat ≤ T.toNat)
    -- An exiting validator's effective balance at the source is at most its charge plus `R`.
    (R : ℕ)
    (rises : ∀ charge ∈ run.departureCharges, balanceAt source charge.index ≤ charge.amount + R)
    -- The window ends before the far future epoch.
    (epochs : ℕ) (finite : (getCurrentEpoch source).toNat + epochs < FAR_FUTURE_EPOCH.toNat) :
    exitReserveWithin source epochs ≤ exitReserveBoundWithin config preset T epochs +
      epochs * max 1 (cohortCap config source.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat + R * exitCountWithin source epochs := by
  classical
  have gBefore : g.fork < .pectra := Nat.lt_of_lt_of_le genesis.before (by decide)
  obtain ⟨u, xE, head, crossing, rest, uBefore, xElectra, split⟩ :=
    split_electra_crossing run gBefore electra
  have indexable : source.RegistryIndexable :=
    (Run.invariant genesis.invariant run).registryIndexable
  have xEarly : xE.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) early
  have crossingIn : run.Contains crossing := by
    rw [← split]; exact (Run.contains_append _ _ _).mpr (.inl (.last head crossing))
  have restIn {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : rest.Contains step) : run.Contains step := by
    rw [← split]; exact (Run.contains_append _ _ _).mpr (.inr member)
  have restCharges : ∀ charge ∈ rest.departureCharges, charge ∈ run.departureCharges := by
    intro charge member
    rw [← split, Run.departureCharges_append]
    exact List.mem_append_right _ member
  set c := (getCurrentEpoch source).toNat
  set W := exitWindow source epochs
  let assignedAt (v : ValidatorIndex) : Prop :=
    ∃ w, xE.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH
  rw [exitReserveWithin_eq, stake, ← Finset.sum_filter_add_sum_filter_not W assignedAt]
  unfold exitCountWithin
  rw [← Finset.card_filter_add_card_filter_not (s := W) (p := assignedAt)]
  -- The facts of a validator of the window.
  have window : ∀ v ∈ W, ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      c < validator.exitEpoch.toNat ∧ validator.exitEpoch.toNat ≤ c + epochs ∧
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      balanceAt source v.toNat = validator.effectiveBalance.toNat ∧
      exitAt source v.toNat = validator.exitEpoch.toNat := by
    intro v member
    obtain ⟨validator, found, after, within, balance⟩ := mem_exitWindow early indexable member
    refine ⟨validator, found, after, within, fun far => ?_, balance, by simp [exitAt, found]⟩
    rw [far] at within
    omega
  -- Every step up to the first Electra state starts before Electra.
  have headBefore : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      (head.snoc crossing).Contains step → a.fork < .pectra := by
    intro a b step member
    cases member with
    | last => exact uBefore
    | earlier member =>
      obtain ⟨-, post, -⟩ := input_split member
      exact Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) uBefore
  -- The validators assigned an exit by the first Electra state: the cohorts before Electra.
  have partA : ∑ v ∈ W with assignedAt v, balanceAt source v.toNat ≤
      epochs * max 1 (cohortCap config source.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat + R * (W.filter assignedAt).card := by
    have each : ∀ v ∈ W.filter assignedAt,
        balanceAt source v.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat + R := by
      intro v member
      obtain ⟨-, w, found, assigned⟩ := Finset.mem_filter.mp member
      -- The exit was assigned before Electra, by a charge of at most `MAX_EFFECTIVE_BALANCE`.
      obtain ⟨charge, charged, index, amount⟩ :=
        Run.exit_charge_beforeElectra genesis caps (head.snoc crossing) headBefore v.toNat w
          found assigned
      have inRun : charge ∈ run.departureCharges := by
        rw [← split, Run.departureCharges_append]
        exact List.mem_append_left _ charged
      have rose := rises charge inRun
      rw [index] at rose
      omega
    -- Each epoch of the window holds at most a cohort of them.
    have cohorts : ∀ e ∈ Finset.Ioc c (c + epochs),
        ((W.filter assignedAt).filter fun v => exitAt source v.toNat = e).card ≤
          max 1 (cohortCap config source.validators.data.size) := by
      intro e inside
      by_cases empty : ((W.filter assignedAt).filter fun v => exitAt source v.toNat = e) = ∅
      · rw [empty, Finset.card_empty]; exact Nat.zero_le _
      have fiber : ∀ v ∈ (W.filter assignedAt).filter (fun v => exitAt source v.toNat = e),
          ∃ w, xE.state.validators.data[v.toNat]? = some w ∧
            (w.exitEpoch == UInt64.ofNat e) = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
        intro v member
        obtain ⟨member, at_e⟩ := Finset.mem_filter.mp member
        obtain ⟨inW, w, found, assigned⟩ := Finset.mem_filter.mp member
        obtain ⟨validator, sourceFound, -, -, finiteExit, -, exitEq⟩ := window v inW
        have kept := exit_kept rest early v.toNat w validator found assigned sourceFound finiteExit
        refine ⟨w, found, ?_, assigned⟩
        rw [beq_iff_eq, ← kept, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' (by
          have := (Finset.mem_Ioc.mp inside).2
          have := UInt64.toNat_lt FAR_FUTURE_EPOCH
          have size : UInt64.size = 2 ^ 64 := rfl
          omega)]
        omega
      obtain ⟨v, member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨w, -, same, assigned⟩ := fiber v member
      have finiteE : UInt64.ofNat e ≠ FAR_FUTURE_EPOCH := by
        rw [beq_iff_eq] at same; rw [← same]; exact assigned
      refine (card_le_countP xE.state _ (·.exitEpoch == UInt64.ofNat e) fun v member => ?_).trans
        (DirectSafety.Run.exitCohorts_le_beforeElectra (head.snoc crossing) genesis _ xEarly ?_ ?_ _
          finiteE)
      · obtain ⟨w, found, same, -⟩ := fiber v member
        exact ⟨w, found, same⟩
      · exact headBefore
      · intro a b step member
        have inRun : run.Contains step := by
          rw [← split]; exact (Run.contains_append _ _ _).mpr (.inl member)
        obtain ⟨-, post, -⟩ := input_split inRun
        have aEarly : a.fork < .pq :=
          Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early
        exact (activeCount_le_size a.state fun pq => absurd pq (Nat.not_le_of_lt aEarly)).trans
          (registryGrows_of_chainSteps post.chainSteps)
    have count : (W.filter assignedAt).card ≤
        epochs * max 1 (cohortCap config source.validators.data.size) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v => exitAt source v.toNat)
        (t := Finset.Ioc c (c + epochs)) (fun v member => by
          obtain ⟨validator, -, after, within, -, -, exitEq⟩ :=
            window v (Finset.mem_filter.mp member).1
          simp only [Finset.coe_Ioc, Set.mem_Ioc, exitEq]
          exact ⟨after, within⟩)]
      refine (Finset.sum_le_sum cohorts).trans ?_
      rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Ioc, Nat.add_sub_cancel_left]
    calc ∑ v ∈ W with assignedAt v, balanceAt source v.toNat
        ≤ ∑ v ∈ W with assignedAt v, (preset.MAX_EFFECTIVE_BALANCE.toNat + R) :=
          Finset.sum_le_sum each
      _ = (W.filter assignedAt).card * (preset.MAX_EFFECTIVE_BALANCE.toNat + R) := by
          exact Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := by
          rw [Nat.mul_add, Nat.mul_comm R]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _
  -- The other validators are charged in the run from the first Electra state, by a queue call.
  have xETotals : ∀ total, getTotalActiveBalance xE.state = .ok total → total.toNat ≤ T.toNat :=
    totals (head.snoc crossing) rest split xElectra
  have stepTotals {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : rest.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total → total.toNat ≤ T.toNat := by
    obtain ⟨pre, post, same⟩ := input_split (restIn member)
    obtain ⟨preRest, -, -⟩ := input_split member
    exact totals pre post same (Nat.le_trans xElectra (fork_le_of_chainSteps preRest.chainSteps))
  obtain ⟨exits, consolidations, matched, ⟨_, _, exitTrace⟩, ⟨_, _, consolidationTrace⟩,
      exitRates, consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_ofStepRates rest xElectra early
      (consolidationCapAt config preset T)
      (exitCapAt config preset T)
      (fun _ member => by
        obtain ⟨pre, -, -⟩ := input_split (restIn member)
        exact (Run.invariant genesis.invariant pre).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
  -- The Electra upgrade opens each queue with at most its churn.
  obtain ⟨balance, exit, balanceOk, exitOk, exitCarry, consolidationCarry⟩ :=
    crossing_queueCarry crossing uBefore xElectra xEarly
  have exitLe : exit.toNat ≤ balance.toNat := by
    have read := exitOk
    simp only [getActivationExitChurnLimit, balanceOk, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at read
    obtain ⟨_, same, rfl⟩ := read
    cases same
    rw [UInt64.toNat_min]
    exact Nat.min_le_right _ _
  have exitCarryLe : (xE.state.exitBalanceToConsume xElectra).toNat ≤ exitCapAt config preset T :=
    exitCarry.trans (exitLe.trans (balanceChurn_le order xETotals balanceOk))
  have consolidationCarryLe : (xE.state.consolidationBalanceToConsume xElectra).toNat ≤
      consolidationCapAt config preset T :=
    consolidationCarry.trans (consolidationShare_le order xETotals balanceOk exitOk)
  -- Each validator not assigned by the first Electra state has a call of its own.
  set B := W.filter (fun v => ¬ assignedAt v)
  have pick : ∀ v ∈ B, ∃ x ∈ exits ++ consolidations,
      x.index = some v.toNat ∧ c < x.call.epoch.toNat ∧ x.call.epoch.toNat ≤ c + epochs ∧
      balanceAt source v.toNat ≤ x.call.amount.toNat + R ∧
      x.call.amount.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
    intro v member
    obtain ⟨inW, unassigned⟩ := Finset.mem_filter.mp member
    obtain ⟨validator, found, after, within, finiteExit, -, -⟩ := window v inW
    have unset : ∀ w, xE.state.validators.data[v.toNat]? = some w →
        w.exitEpoch = FAR_FUTURE_EPOCH := by
      intro w found'
      by_contra assigned
      exact unassigned ⟨w, found', assigned⟩
    obtain ⟨charge, charged, index, epoch⟩ :=
      PinDrift.Internal.Run.charge_of_exit rest xElectra early v.toNat unset validator found
        finiteExit
    obtain ⟨x, xIn, xIndex, xEpoch, xAmount⟩ := matched charge charged
    refine ⟨x, xIn, by rw [xIndex, index], by omega, by omega, ?_, ?_⟩
    · rw [xAmount, ← index]
      exact rises charge (restCharges charge charged)
    · rw [xAmount]
      exact charge_amount_le genesis caps run charge (restCharges charge charged)
  have partB : ∑ v ∈ B, balanceAt source v.toNat ≤
      exitReserveBoundWithin config preset T epochs + R * B.card := by
    by_cases emptyB : B = ∅
    · rw [emptyB]
      simp
    obtain ⟨v0, inB0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyB
    obtain ⟨x0, -⟩ := pick v0 inB0
    have : Nonempty (IndexedDepartureCall preset config) := ⟨x0⟩
    choose! call callIn callIndex callAfter callWithin callRise callAmount using pick
    have injective : ∀ a ∈ B, ∀ b ∈ B, call a = call b → a = b := by
      intro a inA b inB same
      have indices :=
        (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
      exact UInt64.toNat_inj.mp (Option.some.inj indices)
    -- The calls of one queue fit its churn over the window and one overshoot.
    have queueSum (xs : List (IndexedDepartureCall preset config)) {e0 e1 : Epoch} {a0 l1 : Gwei}
        (trace : DepartureQueueTrace e0 a0 (xs.map (·.call)) e1 l1) (cap : ℕ)
        (rates : ∀ x ∈ xs, x.call.rate.toNat ≤ cap) (carry : a0.toNat ≤ cap)
        (S : Finset ValidatorIndex) (sub : S ⊆ B) (inXs : ∀ v ∈ S, call v ∈ xs) :
        ∑ v ∈ S, (call v).call.amount.toNat ≤
          preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + epochs * cap := by
      rw [← Finset.sum_image (f := fun x : IndexedDepartureCall preset config =>
        x.call.amount.toNat) (fun a inA b inB same => injective a (sub inA) b (sub inB) same)]
      have bound := trace_window_selected_le (·.call) xs trace (fun x => decide (x ∈ S.image call))
        c (c + epochs) cap preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat rates
        (fun x _ chosen => by
          obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
          exact callAmount v (sub inS))
        (fun _ => carry)
      rw [Nat.add_sub_cancel_left] at bound
      refine Nat.le_trans (sum_le_list_sum _ (xs.filter fun x => decide (x ∈ S.image call) &&
        decide (c < x.call.epoch.toNat) && decide (x.call.epoch.toNat ≤ c + epochs))
          (fun x => x.call.amount.toNat) fun x member => ?_) bound
      obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
      refine List.mem_filter.mpr ⟨inXs v inS, ?_⟩
      simp only [member, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨callAfter v (sub inS), callWithin v (sub inS)⟩
    have split := Finset.sum_filter_add_sum_filter_not B (fun v => call v ∈ exits)
      (fun v => (call v).call.amount.toNat)
    have exitPart := queueSum exits exitTrace _ exitRates exitCarryLe
      (B.filter fun v => call v ∈ exits) (Finset.filter_subset _ _)
      (fun v member => (Finset.mem_filter.mp member).2)
    have consolidationPart := queueSum consolidations consolidationTrace _ consolidationRates
      consolidationCarryLe (B.filter fun v => ¬ call v ∈ exits) (Finset.filter_subset _ _)
      (fun v member => by
        obtain ⟨inB, notExit⟩ := Finset.mem_filter.mp member
        rcases List.mem_append.mp (callIn v inB) with inExits | inConsolidations
        · exact absurd inExits notExit
        · exact inConsolidations)
    have rises := Finset.sum_le_sum (s := B) callRise
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm B.card R]
      at rises
    unfold exitReserveBoundWithin
    simp only [exitCapAt, consolidationCapAt] at exitPart consolidationPart
    rw [Nat.mul_add]
    omega
  rw [Nat.mul_add]
  omega

/-- The validators of the window are at most the registry. -/
theorem exitCountWithin_le_size {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) :
    exitCountWithin source epochs ≤ source.validators.data.size := by
  classical
  unfold exitCountWithin
  have injective : Set.InjOn (fun v : ValidatorIndex => v.toNat) (exitWindow source epochs) :=
    fun a _ b _ same => UInt64.toNat_inj.mp same
  rw [← Finset.card_image_of_injOn injective]
  refine (Finset.card_le_card fun j member => ?_).trans (Finset.card_range _).le
  obtain ⟨v, present, rfl⟩ := Finset.mem_image.mp member
  have active := (Finset.mem_filter.mp present).1
  unfold activeVoters at active
  exact Finset.mem_range.mpr
    (lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp active))

/-- The pre-Electra churn grows with the registry. -/
theorem cohortCap_mono {small large : ℕ} (le : small ≤ large) :
    cohortCap config small ≤ cohortCap config large :=
  max_le_max_left _ (Nat.div_le_div_right le)

/-- A bound on every total of a run that keeps its bounds up to `epochsMax` epochs.

A total is at least one increment, and otherwise at most the sum of the effective balances. That
sum keeps its start, or the hysteresis ratio of the bound on the supply at `epochsMax`. -/
def runTotalBound (p : Preset) (start : RunStart) (budget epochsMax : ℕ) : ℕ :=
  max p.EFFECTIVE_BALANCE_INCREMENT.toNat (max start.effective
    ((start.supply + epochsMax * p.epochIssuanceBeforeAltair budget) * p.HYSTERESIS_QUOTIENT.toNat /
      (p.HYSTERESIS_QUOTIENT.toNat - p.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat)))

/-- The total bound of a run fits its budget, or one increment. -/
theorem runTotalBound_le {start : RunStart} {budget epochsMax lastEpoch : ℕ}
    (conditions : RunConditions preset config start budget epochsMax lastEpoch) :
    runTotalBound preset start budget epochsMax ≤
      max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
  have gap :
      0 < preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat := by
    have := conditions.hysteresis
    omega
  have ratio := Nat.div_le_of_le_mul (Nat.mul_comm budget _ ▸ conditions.supplyRatio)
  have startLe := (le_max_right _ _).trans conditions.effectiveStart
  unfold runTotalBound
  exact max_le_max_left _ (max_le startLe ratio)

/-- A state that keeps the bounds of a run up to `epochsMax` has its total within the bound. -/
theorem runBounded_total_le {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {budget elapsed epochsMax lastEpoch : ℕ}
    (conditions : RunConditions preset config start budget epochsMax lastEpoch)
    (holds : RunBounded config start budget elapsed state) (le : elapsed ≤ epochsMax)
    {total : Gwei} (computed : getTotalActiveBalance state = .ok total) :
    total.toNat ≤ runTotalBound preset start budget epochsMax := by
  have gap :
      0 < preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat := by
    have := conditions.hysteresis
    omega
  have read := (getTotalActiveBalance_bounds computed).2
  have sum : effectiveBalanceSum state ≤ max start.effective
      ((start.supply + epochsMax * preset.epochIssuanceBeforeAltair budget) *
        preset.HYSTERESIS_QUOTIENT.toNat /
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat)) := by
    rcases holds.effective with low | ratio
    · exact low.trans (le_max_left _ _)
    · refine (Nat.le_div_iff_mul_le gap).mpr (ratio.trans ?_) |>.trans (le_max_right _ _)
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  unfold runTotalBound
  exact read.trans (max_le_max_left _ sum)

/-- The bound on the near exit reserve, read from the bounds of a run from its start.

`T` is `runTotalBound` at `epochsMax`: the largest of one increment, the start of the effective
balances, and the hysteresis ratio of the bound on the supply at `epochsMax`. It bounds every
total of the run from Electra on. The registry is at most the bound on its load, which also
bounds the validators of the window. So only the rise `R` stays an input. -/
theorem Run.exitReserveWithin_le_of_runBounded {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩) (electra : .pectra ≤ fork) (early : fork < .pq)
    (order : ExitChurnOrder config)
    {start : RunStart} {budget epochsMax lastEpoch : ℕ}
    (conditions : RunConditions preset config start budget epochsMax lastEpoch)
    -- Every state of the run from Electra on keeps the bounds of the run.
    (bounded : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → .pectra ≤ x.fork →
        ∃ elapsed ≤ epochsMax, RunBounded config start budget elapsed x.state)
    (R : ℕ)
    (rises : ∀ charge ∈ run.departureCharges, balanceAt source charge.index ≤ charge.amount + R)
    (epochs : ℕ) (finite : (getCurrentEpoch source).toNat + epochs < FAR_FUTURE_EPOCH.toNat) :
    exitReserveWithin source epochs ≤
      exitReserveBoundWithin config preset
          (UInt64.ofNat (runTotalBound preset start budget epochsMax)) epochs +
        epochs * max 1 (cohortCap config start.load) * preset.MAX_EFFECTIVE_BALANCE.toNat +
          R * start.load := by
  have fits : runTotalBound preset start budget epochsMax < 2 ^ 64 := by
    have := runTotalBound_le conditions
    have := conditions.tripled
    have := le_max_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget
    have := le_max_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget
    omega
  have boundNat : (UInt64.ofNat (runTotalBound preset start budget epochsMax)).toNat =
      runTotalBound preset start budget epochsMax := UInt64.toNat_ofNat_of_lt' fits
  have main := Run.exitReserveWithin_le genesis run electra early conditions.caps order
    (T := UInt64.ofNat (runTotalBound preset start budget epochsMax))
    (fun pre post same forkLe total computed => by
      obtain ⟨elapsed, le, holds⟩ := bounded pre post same forkLe
      rw [boundNat]
      exact runBounded_total_le conditions holds le computed)
    R rises epochs finite
  obtain ⟨elapsed, le, holds⟩ := bounded run .nil rfl electra
  have size : source.validators.data.size ≤ start.load := holds.size_le
  have cohort := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE.toNat
    (Nat.mul_le_mul_left epochs (max_le_max_left 1 (cohortCap_mono (config := config) size)))
  have count := Nat.mul_le_mul_left R ((exitCountWithin_le_size source epochs).trans size)
  omega

end Bound
