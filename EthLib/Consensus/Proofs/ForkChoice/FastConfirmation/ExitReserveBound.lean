module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.Keys
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
public import EthLib.Consensus.Proofs.ForkSchedule
import Mathlib.Algebra.Order.BigOperators.Group.List
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.PqSeatWrites
import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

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

/-- The largest cap of a later fork is at least that of an earlier one. -/
theorem capMaxAt_mono (caps : CapOrder preset) {f h : Fork} (le : f ≤ h) :
    (capMaxAt preset f).toNat ≤ (capMaxAt preset h).toNat := by
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  have pq := UInt64.le_iff_toNat_le.mp caps.pq
  unfold capMaxAt
  by_cases hp : Fork.pq ≤ h <;> by_cases he : Fork.pectra ≤ h <;>
    by_cases fp : Fork.pq ≤ f <;> by_cases fe : Fork.pectra ≤ f <;>
    simp only [hp, he, fp, fe, ↓reduceIte] <;>
    first
      | omega
      | exact absurd (Nat.le_trans fp le) hp
      | exact absurd (Nat.le_trans fe le) he

/-- From Electra, the largest cap of a fork is at least `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem electra_le_capMaxAt (caps : CapOrder preset) {f : Fork} (electra : .pectra ≤ f) :
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ (capMaxAt preset f).toNat := by
  have pq := UInt64.le_iff_toNat_le.mp caps.pq
  unfold capMaxAt
  by_cases hp : Fork.pq ≤ f <;> simp only [hp, electra, ↓reduceIte] <;> omega

/-- A validator of a state reached from genesis has at most the largest cap of the state's fork. -/
theorem effectiveBalance_le_capMaxAt {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (run : Run config checks g y) {v : Validator} (member : v ∈ y.state.validators.data) :
    v.effectiveBalance.toNat ≤ (capMaxAt preset y.fork).toNat :=
  UInt64.le_iff_toNat_le.mp
    (UInt64.le_trans (run.effectiveBalance_le_capBoundAt genesis caps v member)
      (capBoundAt_le_capMaxAt caps y.fork v))

/-- Every departure charge of a run from genesis is at most the largest cap of its last fork. -/
theorem charge_amount_le {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (run : Run config checks g y) :
    ∀ charge ∈ run.departureCharges, charge.amount ≤ (capMaxAt preset y.fork).toNat := by
  induction run with
  | nil => simp [Run.departureCharges]
  | @snoc middle last pre step ih =>
    intro charge member
    have mono := capMaxAt_mono caps step.chainStep.fork_le
    rcases List.mem_append.mp member with earlier | latest
    · exact (ih charge earlier).trans mono
    · obtain ⟨⟨v, i⟩, entry, added⟩ := List.mem_filterMap.mp latest
      have present : v ∈ middle.state.validators.data := by
        have := (List.mem_zipIdx_iff_getElem?.mp entry)
        exact Array.mem_of_getElem? (by simpa only [Array.getElem?_toList] using this)
      have capped := effectiveBalance_le_capMaxAt genesis caps pre present
      dsimp only at added
      split at added
      · cases added
      · split at added
        · cases Option.some.inj added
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

/-- A validator that attests at an epoch is active in it, at every fork. -/
theorem active_of_attestingAtFork {fork : Fork} {state : BeaconState preset fork}
    {v : ValidatorIndex} {validator : Validator} {epoch : Epoch}
    (found : state.validators.data[v.toNat]? = some validator)
    (attesting : isAttestingAtFork state v validator epoch = true) :
    isActiveValidator validator epoch = true := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [isAttestingAtFork, pq, ↓reduceDIte] at attesting
    obtain ⟨_, w, -, foundW, active, -⟩ := (isAttestingValidator_eq_true_iff pq).mp attesting
    rw [found, Option.some.injEq] at foundW
    exact foundW ▸ active
  · rwa [isAttestingAtFork_of_lt (Nat.lt_of_not_le pq)] at attesting

/-- A validator of the window is active at the source, and leaves within the window in one of two
ways.

Either its exit epoch is at most the window's end, or, from PQ, its first attester record ends
after the source's epoch and at most at the window's end. The first is read as a departure
charge, and the second as a handover charge. -/
theorem mem_exitWindow {fork : Fork} {source : BeaconState preset fork} {epochs : ℕ}
    (indexable : source.RegistryIndexable) {v : ValidatorIndex}
    (member : v ∈ exitWindow source epochs) :
    ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      validator.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat ∧
      (getCurrentEpoch source).toNat < validator.exitEpoch.toNat ∧
      balanceAt source v.toNat = validator.effectiveBalance.toNat ∧
      (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs ∨
        ∃ (pq : .pq ≤ fork) (record : AttesterRecord),
          getAttesterRecord? source pq v = some record ∧
          (getCurrentEpoch source).toNat < record.attesterExitEpoch.toNat ∧
          record.attesterExitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs) := by
  simp only [exitWindow, Finset.mem_filter] at member
  obtain ⟨active, due⟩ := member
  unfold activeVoters at active
  rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable indexable] at active
  obtain ⟨validator, found, attesting⟩ := active
  have current := active_of_attestingAtFork found attesting
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at current
  refine ⟨validator, found, current.1, current.2, by simp [balanceAt, found], ?_⟩
  simp only [found, Option.any_some, Bool.or_eq_true, decide_eq_true_eq] at due
  rcases due with due | due
  · exact .inl due
  · split at due
    · rename_i pq
      cases record : getAttesterRecord? source pq v with
      | none => simp [record] at due
      | some r =>
        simp only [record, Option.any_some, decide_eq_true_eq] at due
        simp only [isAttestingAtFork, pq, ↓reduceDIte] at attesting
        obtain ⟨r', _, read, -, -, -, later⟩ := (isAttestingValidator_eq_true_iff pq).mp attesting
        rw [record, Option.some.injEq] at read
        subst read
        exact .inr ⟨pq, r, record, UInt64.lt_iff_toNat_lt.mp later, due⟩
    · cases due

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

/-- A validator assigned an exit at a state of a run from genesis keeps it at the run's last
state, when it is still active there.

Before PQ the registry keeps every assigned exit. Across PQ the upgrade may lower an exit to the
PQ fork epoch, which is at most the last state's epoch, so the validator is no longer active. -/
private theorem exit_kept {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (pre : Run config checks g x)
    (tail : Run config checks x y) (i : ℕ) (old current : Validator)
    (before : x.state.validators.data[i]? = some old) (assigned : old.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (after : y.state.validators.data[i]? = some current)
    (active : (getCurrentEpoch y.state).toNat < current.exitEpoch.toNat) :
    current.exitEpoch = old.exitEpoch := by
  by_cases pq : Fork.pq ≤ y.fork
  · have reached := UInt64.le_iff_toNat_le.mp ((pre.append tail).pqForkEpoch_le genesis pq)
    obtain ⟨later, read, life⟩ :=
      (tail.registryLifecycleTo_of_genesis pre genesis).validators i old before
    obtain rfl := Option.some.inj (read.symm.trans after)
    rcases life.exitEpoch assigned with same | ⟨-, lowered⟩
    · exact same
    · rw [lowered] at active
      omega
  · obtain ⟨later, read, life⟩ :=
      (tail.registryLifecycle (Nat.lt_of_not_le pq)).validators i old before
    obtain rfl := Option.some.inj (read.symm.trans after)
    exact life.exitEpoch assigned

/-! ## The Electra crossing ends before PQ -/

/-- The scheduled next fork is Electra only at its fork epoch, and PQ only at its own. -/
private theorem nextFork_epochs {f g : Fork} {e : Epoch}
    (scheduled : config.nextFork f = some (g, e)) :
    (g = .pectra → e = config.ELECTRA_FORK_EPOCH) ∧ (g = .pq → e = config.PQ_FORK_EPOCH) := by
  cases f <;> simp only [Config.nextFork, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at scheduled <;> obtain ⟨rfl, rfl⟩ := scheduled <;> simp

/-- When Electra starts before PQ, the step that reaches Electra ends before PQ.

The upgrade to Electra is due only at its fork epoch, and the upgrade to PQ only at its own, so
no slot runs both. -/
private theorem crossing_before_pq {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (before : u.fork < .pectra)
    (separate : config.ELECTRA_FORK_EPOCH < config.PQ_FORK_EPOCH) : w.fork < .pq := by
  cases step with
  | block engine signed due ok => exact Nat.lt_trans before (by decide)
  | slot ok =>
    obtain ⟨advanced, _, upgrades⟩ := bind_ok_iff.mp ok
    have held := processUpgrades_induction_due (config := config) (checks := checks)
      (forked := ⟨u.fork, advanced⟩)
      (property := fun z : ForkedBeaconState preset => z.fork < .pectra ∨
        (computeEpochAtSlot preset z.state.slot = config.ELECTRA_FORK_EPOCH ∧ z.fork < .pq))
      (fun {pre post} due held next => by
        have slot := (upgradeFrame_upgradeNext next).slot
        have reached := upgradeNext_fork next
        cases scheduled : config.nextFork pre.fork with
        | none => simp [scheduled] at reached
        | some entry =>
          obtain ⟨g, e⟩ := entry
          simp only [scheduled, Option.map_some, Option.some.injEq] at reached
          simp only [upgradeDue, scheduled, Option.any_some, Bool.and_eq_true, beq_iff_eq] at due
          have epochs := nextFork_epochs scheduled
          rw [slot]
          rcases held with early | ⟨atElectra, early⟩
          · by_cases still : post.val.fork < .pectra
            · exact .inl still
            · -- Leaving the forks before Electra reaches Electra itself.
              have electra : g = .pectra := by
                rw [← reached] at still
                obtain ⟨fork, state⟩ := pre
                simp only at early scheduled
                cases fork <;> simp only [Config.nextFork, Option.some.injEq, Prod.mk.injEq,
                  reduceCtorEq] at scheduled <;>
                  obtain ⟨rfl, rfl⟩ := scheduled <;>
                  first | rfl | (exfalso; revert early; decide) | (exfalso; revert still; decide)
              refine .inr ⟨due.2.trans (epochs.1 electra), ?_⟩
              rw [← reached, electra]
              decide
          · refine .inr ⟨atElectra, ?_⟩
            by_contra late
            have pq : g = .pq := by
              rw [← reached] at late
              cases g <;> first | rfl | (exfalso; revert late; decide)
            have := due.2.trans (epochs.2 pq)
            rw [atElectra] at this
            exact absurd (this ▸ separate) (UInt64.lt_irrefl _))
      (.inl before) upgrades
    rcases held with early | ⟨-, early⟩
    · exact Nat.lt_trans early (by decide)
    · exact early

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
    · rcases applyPendingDeposit_cases pending with same | ⟨_, raised⟩ | ⟨-, added, add, rest⟩
      · intro i v found
        rw [same] at found
        exact before i v found
      · intro i v found
        rw [increaseBalance_validators raised] at found
        exact before i v found
      · intro i v found
        -- A registration of PQ data writes no validator.
        rcases rest with same | ⟨_, _, -, same⟩ <;> rw [same] at found
        all_goals
          change added.validators.data[i]? = some v at found
          rw [addValidatorToRegistry_validators_eq_push add, Array.getElem?_push] at found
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
  -- Before PQ the seat pass keeps the state.
  case seats =>
    simp only [EpochStage.Edge, notPq, ↓reduceDIte] at edge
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
        · have capped := effectiveBalance_le_capMaxAt genesis caps pre (Array.mem_of_getElem? old)
          have notElectra : ¬ .pectra ≤ middle.fork := Nat.not_le_of_lt middleEarly
          have notPq : ¬ .pq ≤ middle.fork :=
            Nat.not_le_of_lt (Nat.lt_trans middleEarly (by decide))
          simpa only [capMaxAt, notPq, notElectra, ↓reduceIte] using capped
      · obtain ⟨c, member, index, amount⟩ :=
          ih (fun later contained => before later (.earlier contained _)) w old far
        exact ⟨c, List.mem_append_left _ member, index, amount⟩

/-! ## Validators appended mid-run -/

/-- Every validator from position `n` on has no exit, or an exit at most `e`. -/
private def AppendedExits (n : ℕ) (e : Epoch) {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : ℕ) (v : Validator), n ≤ i → s.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch.toNat ≤ e.toNat

/-- A state whose validators keep the exits of the validators at their positions keeps the bound. -/
private theorem AppendedExits.of_exits {n : ℕ} {e : Epoch} {f g : Fork}
    {s : BeaconState preset f} {t : BeaconState preset g}
    (exits : ∀ (i : ℕ) (w : Validator), t.validators.data[i]? = some w →
      ∃ v, s.validators.data[i]? = some v ∧ w.exitEpoch = v.exitEpoch)
    (holds : AppendedExits n e s) : AppendedExits n e t := by
  intro i w le found
  obtain ⟨v, read, same⟩ := exits i w found
  rw [same]
  exact holds i v le read

/-- A state with the same validators keeps the exits. -/
private theorem exits_of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data) :
    ∀ (i : ℕ) (w : Validator), t.validators.data[i]? = some w →
      ∃ v, s.validators.data[i]? = some v ∧ w.exitEpoch = v.exitEpoch :=
  fun _ w found => ⟨w, same ▸ found, rfl⟩

/-- A pending deposit keeps the slot and every exit. A validator it appends has no exit. -/
private theorem applyPendingDeposit_exits {f : Fork} {s t : BeaconState preset f}
    {d : PendingDeposit} (ok : applyPendingDeposit config checks s d = .ok t) :
    t.slot = s.slot ∧ ∀ (i : ℕ) (w : Validator), t.validators.data[i]? = some w →
      (∃ v, s.validators.data[i]? = some v ∧ w.exitEpoch = v.exitEpoch) ∨
        (s.validators.data.size ≤ i ∧ w.exitEpoch = FAR_FUTURE_EPOCH) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨-, added, add, rest⟩
  · exact ⟨rfl, fun i w read => .inl ⟨w, read, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, fun i w read => .inl ⟨w, read, rfl⟩⟩
  have pushed := addValidatorToRegistry_validators_eq_push add
  have addSlot := addValidatorToRegistry_slot add
  -- A registration of PQ data writes neither the registry nor the slot.
  rcases rest with same | ⟨_, _, -, same⟩ <;> rw [same]
  all_goals
    refine ⟨addSlot, fun i w read => ?_⟩
    change added.validators.data[i]? = some w at read
    rw [pushed, Array.getElem?_push] at read
    split at read
    · rename_i at_
      cases read
      exact .inr ⟨by omega, by simp [getValidatorFromDeposit]⟩
    · exact .inl ⟨w, read, rfl⟩

/-- From PQ, the pending deposits of an epoch keep every exit.

They append validators with no exit. -/
private theorem pendingDepositsPq_exits {f : Fork} {s t : BeaconState preset f}
    (pq : .pq ≤ f)
    (ok : processPendingDeposits config checks s (Nat.le_trans (by decide) pq) = .ok t)
    (holds : AppendedExits s.validators.data.size (getCurrentEpoch s) s) :
    AppendedExits s.validators.data.size (getCurrentEpoch s) t := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  have kept : run.next.slot = s.slot ∧
      AppendedExits s.validators.data.size (getCurrentEpoch s) run.next := by
    refine foldlM_ok_invariant (fun u : BeaconState preset f => u.slot = s.slot ∧
        AppendedExits s.validators.data.size (getCurrentEpoch s) u)
      (fun u _ u' ⟨slot, bound⟩ step => ?_) ⟨rfl, holds⟩ run.applies
    obtain ⟨slot', exits⟩ := applyPendingDeposit_exits step
    refine ⟨slot'.trans slot, fun i w le read => ?_⟩
    rcases exits i w read with ⟨v, found, same⟩ | ⟨-, far⟩
    · rw [same]; exact bound i v le found
    · exact .inl far
  exact kept.2

/-- A seat booking keeps every exit. -/
private theorem seatBooked_exits {f : Fork} {bound : ℕ} {s t : BeaconState preset f}
    (seats : SeatBooked bound s t) :
    ∀ (i : ℕ) (w : Validator), t.validators.data[i]? = some w →
      ∃ v, s.validators.data[i]? = some v ∧ w.exitEpoch = v.exitEpoch := by
  intro i w read
  have inside : i < s.validators.data.size := by
    rw [← seats.2.1]
    exact (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨w', read', same, -⟩ := seats.2.2 i _ (Array.getElem?_eq_getElem inside)
  rw [read] at read'
  cases read'
  refine ⟨_, Array.getElem?_eq_getElem inside, ?_⟩
  rw [← same]

/-- The exits of unseated entrants keep the bound: each new exit is the current epoch. -/
private theorem exitUnseatedEntrants_appendedExits {f : Fork} {pq : .pq ≤ f} {n : ℕ} {e : Epoch}
    {s t : BeaconState preset f} (computed : exitUnseatedEntrants config s pq = .ok t)
    (epoch : getCurrentEpoch s = e) (holds : AppendedExits n e s) : AppendedExits n e t := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_invariant (fun u => AppendedExits n e u)
    (fun acc position next held step => ?_) holds computed
  obtain ⟨v, -, step⟩ := bind_ok_iff.mp step
  -- The exit of one position, at the current epoch.
  have exit : ∀ (w : Epoch) (u : BeaconState preset f),
      acc.setValidatorAt position
          { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w } = .ok u →
        AppendedExits n e u := by
    intro w u set
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    intro i x le read
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at read
    split at read
    · cases read
      exact .inr (by rw [← epoch])
    · exact held i x le read
  simp only [bind, Except.bind, pure, Except.pure] at step
  repeat' split at step
  all_goals first
    | (cases step; exact held)
    | exact exit _ _ step
    | cases step

/-- From PQ, an epoch appends validators only in its pending deposits, with no exit or with the
exit at the current epoch, and keeps their exits after. -/
private theorem processEpoch_exits_pq {f : Fork} {s t : BeaconState preset f}
    (pq : .pq ≤ f) (ok : processEpoch config checks s = .ok t) :
    AppendedExits s.validators.data.size (getCurrentEpoch s) t := by
  obtain ⟨run⟩ := EpochTrace.through_payments (processEpoch_trace ok)
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, reserved, reservedOk,
      registered, registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk,
      consolidated,
      consolidatedOk, seated, seatedOk, paid, paidOk, settled, settledOk := between, updated,
      updatedOk,
      laterOk := rest, .. } => ?_
  have electra : .pectra ≤ f := Nat.le_trans (by decide) pq
  have keeps {k : EpochStage} {a b : BeaconState preset f}
      (other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
        (.pq ≤ f → k ≠ .pendingConsolidations))
      (computed : EpochStage.action config checks k a = .ok b) (seats : k ≠ .seats := by decide) :
      b.validators = a.validators :=
    (EpochStage.action_cases.mp computed).validators_eq other fun _ => seats
  have none4 : ∀ k : EpochStage, k ≠ .registry → k ≠ .pendingDeposits →
      k ≠ .effectiveBalances → k ≠ .pendingConsolidations →
      (k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
        (.pq ≤ f → k ≠ .pendingConsolidations)) := fun _ a b c d => ⟨a, b, c, fun _ => d⟩
  -- The stages before the deposits keep the size of the registry and the slot.
  have one := keeps (none4 .justification nofun nofun nofun nofun) justifiedOk
  have two := keeps (none4 .inactivity nofun nofun nofun nofun) scoredOk
  have three := keeps (none4 .rewards nofun nofun nofun nofun) rewardedOk
  have four := keeps (none4 .reserveRewards nofun nofun nofun nofun) reservedOk
  have five := (sameSizes_processRegistryUpdates (EpochStage.action_cases.mp registeredOk)).1
  have six := keeps (none4 .slashings nofun nofun nofun nofun) slashedOk
  have seven := keeps (none4 .eth1Reset nofun nofun nofun nofun) resetOk
  have size : reset.validators.data.size = s.validators.data.size := by
    rw [seven, six, five, four, three, two, one]
  have slotEq : reset.slot = s.slot := by
    rw [(EpochStage.action_cases.mp resetOk).slot_eq,
      (EpochStage.action_cases.mp slashedOk).slot_eq,
      (EpochStage.action_cases.mp registeredOk).slot_eq,
      (EpochStage.action_cases.mp reservedOk).slot_eq,
      (EpochStage.action_cases.mp rewardedOk).slot_eq,
      (EpochStage.action_cases.mp scoredOk).slot_eq,
      (EpochStage.action_cases.mp justifiedOk).slot_eq]
  have atReset : AppendedExits s.validators.data.size (getCurrentEpoch s) reset := by
    intro i v le found
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega
  have atDeposited : AppendedExits s.validators.data.size (getCurrentEpoch s) deposited := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork] at edge
    have epochEq : getCurrentEpoch reset = getCurrentEpoch s := by
      simp only [getCurrentEpoch, slotEq]
    rw [← size, ← epochEq] at atReset ⊢
    exact pendingDepositsPq_exits pq edge atReset
  have atConsolidated : AppendedExits s.validators.data.size (getCurrentEpoch s) consolidated := by
    have edge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    have pass := (processPendingConsolidations_fields edge).1.2.2
    refine atDeposited.of_exits fun i w read => ?_
    have same := pass i
    rw [read] at same
    cases found : deposited.validators.data[i]? with
    | none => simp [found] at same
    | some v =>
      rw [found] at same
      simp only [Option.map_some, Option.some.injEq] at same
      exact ⟨v, rfl, by simpa using congrArg Validator.exitEpoch same⟩
  -- The seat pass: the prune and the seat updates keep every exit.
  --
  -- An unseated entrant exits at the current epoch.
  have atSeated : AppendedExits s.validators.data.size (getCurrentEpoch s) seated := by
    have edge := EpochStage.action_cases.mp seatedOk
    simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
    obtain ⟨pruned, booked, prunedOk, bookedOk, exitedOk⟩ := edge
    obtain ⟨records, rfl⟩ := pruneAttesterRecords_eq prunedOk
    have seats := processSeatUpdates_seatBooked bookedOk
    have atBooked : AppendedExits s.validators.data.size (getCurrentEpoch s) booked :=
      atConsolidated.of_exits (seatBooked_exits seats)
    have epochEq : getCurrentEpoch booked = getCurrentEpoch s := by
      simp only [getCurrentEpoch, seats.1, (EpochStage.action_cases.mp consolidatedOk).slot_eq,
        (EpochStage.action_cases.mp depositedOk).slot_eq, slotEq]
    exact exitUnseatedEntrants_appendedExits exitedOk epochEq atBooked
  have atSettled : AppendedExits s.validators.data.size (getCurrentEpoch s) settled :=
    atSeated.of_exits (exits_of_data (congrArg (·.data)
      ((EpochTrace.records (by decide) between).1.trans
        (keeps (none4 .payments nofun nofun nofun nofun) paidOk))))
  have atUpdated : AppendedExits s.validators.data.size (getCurrentEpoch s) updated := by
    refine processEffectiveBalanceUpdates_induction
      (fun u : BeaconState preset f => AppendedExits s.validators.data.size (getCurrentEpoch s) u)
      (fun current _ next before step => ?_) atSettled (EpochStage.action_cases.mp updatedOk)
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨validator, found, _, _, _, _, set⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine before.of_exits fun i w read => ?_
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at read
    split at read
    · rename_i at_
      subst at_
      cases read
      exact ⟨validator, getValidatorAt_eq_ok_iff.mp found, rfl⟩
    · exact ⟨w, read, rfl⟩
  exact atUpdated.of_exits (exits_of_data (congrArg (·.data)
    (EpochTrace.records (by decide) rest).1))

/-- A bound at an epoch holds at every later epoch. -/
private theorem AppendedExits.mono {n : ℕ} {e e' : Epoch} {f : Fork} {s : BeaconState preset f}
    (holds : AppendedExits n e s) (le : e.toNat ≤ e'.toNat) : AppendedExits n e' s :=
  fun i v large found => (holds i v large found).imp id fun low => low.trans le

/-- Before PQ, a slot appends validators with no exit. -/
private theorem advanceSlot_exitFar {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) (before : f < .pq) (ok : advanceSlot config checks s = .ok t) :
    PinDrift.Internal.ExitFarFrom s.validators.data.size t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have sizeEq : run.cached.validators.data.size = s.validators.data.size := by
    rw [cachedEq]
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have atEpoched := PinDrift.Internal.ExitFarFrom.of_epoch electra before epochedOk
      (Nat.le_of_eq sizeEq)
    exact fun i v large found => atEpoched i v large found
  · intro i v large found
    change run.epoched.validators.data[i]? = some v at found
    rw [same] at found
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega

/-- From PQ, a slot appends validators with no exit or with the exit at its input's epoch. -/
private theorem advanceSlot_exits_pq {f : Fork} {s t : BeaconState preset f}
    (pq : .pq ≤ f) (ok : advanceSlot config checks s = .ok t) :
    AppendedExits s.validators.data.size (getCurrentEpoch s) t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch s := by
    rw [cachedEq]; rfl
  have sizeEq : run.cached.validators.data.size = s.validators.data.size := by
    rw [cachedEq]
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have bound := processEpoch_exits_pq pq epochedOk
    rw [cachedEpoch, sizeEq] at bound
    exact fun i v large found => bound i v large found
  · intro i v large found
    change run.epoched.validators.data[i]? = some v at found
    rw [same] at found
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega

/-- From Electra, a step appends validators with no exit, or with an exit at most the current
epoch of its output. -/
private theorem Step.appended_exits {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (electra : .pectra ≤ m.fork) :
    AppendedExits m.state.validators.data.size (getCurrentEpoch n.state) n.state := by
  by_cases nEarly : n.fork < .pq
  · exact fun i v large found =>
      .inl (PinDrift.Internal.ExitFarFrom.of_chainStep step.chainStep electra nEarly i v large
        found)
  have nPq := Nat.le_of_not_lt nEarly
  have later := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
  cases step with
  | @block _ before after engine signed due ok =>
    obtain ⟨blockRun, done⟩ := applySignedBlock_steps ok
    have blockOk : processBlock config checks engine before signed.message = .ok after :=
      done ▸ blockRun.processedOk
    have size := processBlock_validators_size nPq blockOk
    intro i v large found
    have bound := (Array.getElem?_eq_some_iff.mp found).1
    change i < after.validators.data.size at bound
    change before.validators.data.size ≤ i at large
    omega
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have advancedSlot := advanceSlot_slot slotOk
    by_cases mPq : .pq ≤ m.fork
    · have bound := advanceSlot_exits_pq mPq slotOk
      cases processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) mPq upgrades
      exact bound.mono later
    · -- The slot ends before PQ, then upgrades to PQ.
      have mEarly := Nat.lt_of_not_le mPq
      have far := advanceSlot_exitFar electra mEarly slotOk
      have held := processUpgrades_induction (config := config) (checks := checks)
        (forked := ⟨m.fork, advanced⟩)
        (property := fun z : ForkedBeaconState preset =>
          z.state.slot = advanced.slot ∧ .pectra ≤ z.fork ∧
          (z.fork < .pq → PinDrift.Internal.ExitFarFrom m.state.validators.data.size z.state) ∧
          (.pq ≤ z.fork →
            AppendedExits m.state.validators.data.size (getCurrentEpoch z.state) z.state))
        (fun {pre post} ⟨slot, preElectra, preFar, prePq⟩ next => by
          have slot' := (upgradeFrame_upgradeNext next).slot
          refine ⟨slot'.trans slot, Nat.le_trans preElectra (Nat.le_of_lt post.property),
            fun late => ?_, fun reached => ?_⟩
          · exact fun i v large found => preFar (Nat.lt_trans post.property late) i v large
              (by rw [← upgradeNext_validators_of_electra preElectra next late]; exact found)
          · obtain ⟨state, merged, rfl, merge, computed⟩ :=
              upgradeNext_validators_of_pq next reached
            have stateFar := preFar (show Fork.hegota < .pq by decide)
            obtain ⟨sizeEq, each⟩ := computeValidators_spec computed
            have positions := mergeConsolidationRegistrations_positions merge
            have mergedSize := positions.1
            have epochEq : getCurrentEpoch post.val.state = getCurrentEpoch state := by
              simp only [getCurrentEpoch, slot']
            rw [epochEq]
            intro i w large found
            have inside := (Array.getElem?_eq_some_iff.mp found).1
            have insideMerged : i < merged.validators.data.size := by omega
            have insidePre : i < state.validators.data.size := by omega
            have old := stateFar i _ large (Array.getElem?_eq_getElem insidePre)
            -- The merge keeps the exit, or sets it to the upgrade epoch.
            obtain ⟨x, xFound, keep⟩ := positions.2.2 i _ (Array.getElem?_eq_getElem insidePre)
            obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp xFound
            have role := each i insideMerged inside
            rw [mergeConsolidationRegistrations_epoch merge] at role
            obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp found
            -- The upgrade of the validator keeps that exit, or lowers it to the upgrade epoch.
            rcases keep.2.2.2.2.2.1 with ⟨kept, -⟩ | ⟨source, -⟩ <;>
              rcases upgradePqValidator_exit role with same | lowered
            · exact .inl (same.trans (kept.trans old))
            · right
              rw [lowered, UInt64.toNat_min]
              exact Nat.min_le_right _ _
            · exact .inr (by rw [same, source])
            · right
              rw [lowered, UInt64.toNat_min]
              exact Nat.min_le_right _ _)
        ⟨rfl, electra, fun _ => far, fun reached => absurd reached mPq⟩ upgrades
      exact held.2.2.2 nPq

/-- Along a run from Electra, a validator appended mid-run that is active after its exit is
assigned has a departure charge at its exit epoch.

Its exit is not set when it is appended: the step that appends it writes no exit, or one at most
its own epoch, which an active validator has passed. -/
private theorem Run.charge_of_appended {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (pre : Run config checks g x)
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (i : ℕ)
    (absent : x.state.validators.data.size ≤ i) (v : Validator)
    (found : y.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (active : (getCurrentEpoch y.state).toNat < v.exitEpoch.toNat)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ c ∈ tail.departureCharges, c.index = i ∧ c.epoch = v.exitEpoch.toNat := by
  obtain ⟨m, n, front, step, post, rfl, missing, arrived⟩ := Run.split_at_flip tail
    (fun z => i < z.state.validators.data.size) (Nat.not_lt.mpr absent)
    (Array.getElem?_eq_some_iff.mp found).1
  have electraM : .pectra ≤ m.fork := Nat.le_trans electra (fork_le_of_chainSteps front.chainSteps)
  have read := Array.getElem?_eq_getElem arrived
  have yEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  rcases Step.appended_exits step electraM i _ (Nat.le_of_not_lt missing) read with far | low
  · obtain ⟨c, member, index, epoch⟩ :=
      post.departure_charge_of_assigned i _ v read found far assigned
    refine ⟨c, by rw [Run.departureCharges_append]; exact List.mem_append_right _ member, index,
      epoch.resolve_right fun ⟨pq, unqueued⟩ => ?_⟩
    rcases unqueued with pending | atFork
    · exact activated pending
    · have reached := UInt64.le_iff_toNat_le.mp
        (((pre.append (front.snoc step)).append post).pqForkEpoch_le genesis pq)
      rw [atFork] at active
      omega
  · have kept := exit_kept genesis (pre.append (front.snoc step)) post i _ v read
      (fun far => by
        have := (FAR_FUTURE_EPOCH).toNat_lt
        rw [far] at low
        have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        have := (getCurrentEpoch n.state).toNat_lt
        have size : UInt64.size = 2 ^ 64 := rfl
        have := v.exitEpoch.toNat_lt
        omega)
      found active
    rw [kept] at active
    omega


/-- The handover charges of two runs in turn are those of the first, then the second. -/
private theorem handoverCharges_append {a b d : ForkedBeaconState preset}
    (one : Run config checks a b) (two : Run config checks b d) :
    (one.append two).handoverCharges = one.handoverCharges ++ two.handoverCharges := by
  induction two with
  | nil => simp [Run.append, Run.handoverCharges]
  | snoc two step ih => simp only [Run.append, Run.handoverCharges, ih, List.append_assoc]

/-- From Electra, the near exit reserve of a state reached from genesis fits
`exitReserveBoundWithin` and two further terms.

`exitReserveBoundWithin` already holds the churn of the window and one overshoot per queue.

Each overshoot is at most `capMaxAt` of the source's fork.

That cap is `MAX_EFFECTIVE_BALANCE_ELECTRA` before PQ and `MAX_EFFECTIVE_BALANCE_PQ` from PQ.

Its churn is that of a total `T` that bounds the total of every state of the run from Electra on.

The bound is not the source's own total.

An exit epoch takes its churn from the state that opened it.

That state is at least `MAX_SEED_LOOKAHEAD + 1` epochs earlier.

Mass exits can lower the total after that state.

Then the stake that lands in the epoch can exceed the source's own churn.

That case is reasoned from the specification, not checked.

From PQ the window also holds the seat holders whose first attester record ends in it.

Each leaves at the epoch its replacer books in the consolidation queue.

Each weighs at most that booking, so the consolidation churn of `exitReserveBoundWithin` covers it.

PQ writes some exits without the queue: by the upgrade and to unseated entrants.

Those exits are at most the current epoch, so they are never in the window.

`ForkEpochsSeparated` keeps the crossing into Electra before PQ. A slot that upgrades to both
Electra and PQ is cut: the order of the fork epochs allows it, but no planned network does it.

The further terms:
- Exits assigned before Electra land at most `max 1 (cohortCap size)` per epoch, where `size` is
  the length of the source's registry. Each is charged at most `MAX_EFFECTIVE_BALANCE` when its
  exit is assigned. This term is loose only while a pre-Electra queue drains. On mainnet
  `cohortCap size` is 15 for a registry of 983040 to 1048575 validators, so three epochs add
  about 3 × 15 × 32 ETH = 1440 ETH. Separately, `exitReserveBoundWithin` over three epochs is
  8929 ETH at a total `T` of 35.2M ETH.
- Each validator of the window may have risen by `R` since its charge or its handover. `R` is an
  open input, not a proved law: an exiting validator still earns rewards, and a slashed member of
  the sync committee still earns sync rewards at Gloas, so the premise covers slashed exits too.
  The term charges every validator of the window, so it is loose. On mainnet with a short queue
  about 3 × 67 × 1 ETH, far below 4096 ETH; a long queue or a large `T` makes it dominate. -/
theorem Run.exitReserveWithin_le {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩)
    -- The source is from Electra.
    (electra : .pectra ≤ fork) (separated : config.ForkEpochsSeparated)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- `T` bounds the total of every state of the run from Electra on.
    {T : Gwei}
    (totals : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → .pectra ≤ x.fork →
        ∀ total, getTotalActiveBalance x.state = .ok total → total.toNat ≤ T.toNat)
    -- From PQ, the end of the consolidation queue of every state of the run is below far.
    (booked : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → ∀ pq : .pq ≤ x.fork,
        x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH)
    -- A validator's effective balance at the source is at most its charge or handover plus `R`.
    --
    -- `risesHandover` is the handover form, for a replaced seat holder active at the source.
    --
    -- The premise applies when the holder's first record ends after the source's current epoch.
    --
    -- Its effective balance at the source is then at most the one at the handover plus `R`.
    (R : ℕ)
    (rises : ∀ charge ∈ run.departureCharges, balanceAt source charge.index ≤ charge.amount + R)
    (risesHandover : ∀ handover ∈ run.handoverCharges,
      (getCurrentEpoch source).toNat < handover.epoch →
      (∃ validator, source.validators.data[handover.index]? = some validator ∧
        isActiveValidator validator (getCurrentEpoch source) = true) →
        balanceAt source handover.index ≤ handover.amount + R)
    -- The window ends before the far future epoch.
    (epochs : ℕ) (finite : (getCurrentEpoch source).toNat + epochs < FAR_FUTURE_EPOCH.toNat) :
    exitReserveWithin source epochs ≤ exitReserveBoundWithin config preset fork T epochs +
      epochs * max 1 (cohortCap config source.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat + R * exitCountWithin source epochs := by
  classical
  have gBefore : g.fork < .pectra := Nat.lt_of_lt_of_le genesis.before (by decide)
  obtain ⟨u, xE, head, crossing, rest, uBefore, xElectra, split⟩ :=
    split_electra_crossing run gBefore electra
  have indexable : source.RegistryIndexable :=
    (Run.invariant genesis.invariant run).registryIndexable
  -- Electra started, so its fork epoch is finite, and it starts before PQ.
  have separate : config.ELECTRA_FORK_EPOCH < config.PQ_FORK_EPOCH := by
    rcases separated.2.1 with lt | far
    · exact lt
    · have reached := reachable_electra_epoch run genesis electra
      rw [far] at reached
      simp only at reached
      omega
  have xEarly : xE.fork < .pq := crossing_before_pq crossing uBefore separate
  have crossingIn : run.Contains crossing := by
    rw [← split]; exact (Run.contains_append _ _ _).mpr (.inl (.last head crossing))
  have restIn {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : rest.Contains step) : run.Contains step := by
    rw [← split]; exact (Run.contains_append _ _ _).mpr (.inr member)
  have restCharges : ∀ charge ∈ rest.departureCharges, charge ∈ run.departureCharges := by
    intro charge member
    rw [← split, Run.departureCharges_append]
    exact List.mem_append_right _ member
  have restHandovers : ∀ h ∈ rest.handoverCharges, h ∈ run.handoverCharges := by
    intro h member
    rw [← split, handoverCharges_append]
    exact List.mem_append_right _ member
  set c := (getCurrentEpoch source).toNat
  have pqLe : ∀ pq : .pq ≤ fork, config.PQ_FORK_EPOCH.toNat ≤ c := fun pq =>
    UInt64.le_iff_toNat_le.mp (run.pqForkEpoch_le genesis pq)
  set W := exitWindow source epochs
  let assignedAt (v : ValidatorIndex) : Prop :=
    (∃ w, xE.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH) ∧
      exitAt source v.toNat ≤ c + epochs
  rw [exitReserveWithin_eq, stake, ← Finset.sum_filter_add_sum_filter_not W assignedAt]
  unfold exitCountWithin
  rw [← Finset.card_filter_add_card_filter_not (s := W) (p := assignedAt)]
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The facts of a validator of the window.
  have window : ∀ v ∈ W, ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      validator.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ c < validator.exitEpoch.toNat ∧
      balanceAt source v.toNat = validator.effectiveBalance.toNat ∧
      exitAt source v.toNat = validator.exitEpoch.toNat ∧
      (validator.exitEpoch.toNat ≤ c + epochs ∨
        ∃ (pq : .pq ≤ fork) (record : AttesterRecord),
          getAttesterRecord? source pq v = some record ∧
          c < record.attesterExitEpoch.toNat ∧ record.attesterExitEpoch.toNat ≤ c + epochs) := by
    intro v member
    obtain ⟨validator, found, activated, after, balance, due⟩ := mem_exitWindow indexable member
    have := validator.exitEpoch.toNat_lt
    refine ⟨validator, found, fun far => ?_, after, balance, by simp [exitAt, found], due⟩
    rw [far] at activated
    have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have size : UInt64.size = 2 ^ 64 := rfl
    omega
  -- Every step of the run from PQ starts with well-formed records.
  have records : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      rest.Contains step → ∀ pq : .pq ≤ a.fork, RecordsWellFormed config a.state pq := by
    intro a b step member pq
    obtain ⟨pre, post, same⟩ := input_split (restIn member)
    exact Run.recordsWellFormed genesis.invariant (.inl (Nat.lt_trans genesis.before (by decide)))
      pre pq
      (booked pre post same pq)
  -- Every step of the run starts within the cap of its effective balances.
  have stepCapped {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : rest.Contains step) (j : ValidatorIndex) :
      (effectiveAtIndex a.state j).toNat ≤ (capMaxAt preset fork).toNat := by
    obtain ⟨pre, post, -⟩ := input_split (restIn member)
    have mono := capMaxAt_mono caps (fork_le_of_chainSteps post.chainSteps)
    unfold effectiveAtIndex
    cases read : a.state.validators.data[j.toNat]? with
    | none => simp
    | some w =>
      simpa using (effectiveBalance_le_capMaxAt genesis caps pre
        (Array.mem_of_getElem? read)).trans mono
  have electraLe := electra_le_capMaxAt caps electra
  have minLe := UInt64.le_iff_toNat_le.mp caps.compounding
  -- The validators assigned an exit by the first Electra state: the cohorts before Electra.
  have headBefore : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      (head.snoc crossing).Contains step → a.fork < .pectra := by
    intro a b step member
    cases member with
    | last => exact uBefore
    | earlier member =>
      obtain ⟨-, post, -⟩ := input_split member
      exact Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) uBefore
  have partA : ∑ v ∈ W with assignedAt v, balanceAt source v.toNat ≤
      epochs * max 1 (cohortCap config source.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat + R * (W.filter assignedAt).card := by
    have each : ∀ v ∈ W.filter assignedAt,
        balanceAt source v.toNat ≤ preset.MAX_EFFECTIVE_BALANCE.toNat + R := by
      intro v member
      obtain ⟨-, ⟨w, found, assigned⟩, -⟩ := Finset.mem_filter.mp member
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
        obtain ⟨inW, ⟨w, found, assigned⟩, -⟩ := Finset.mem_filter.mp member
        obtain ⟨validator, sourceFound, -, after, -, exitEq, -⟩ := window v inW
        have kept := exit_kept genesis (head.snoc crossing) rest v.toNat w validator found
          assigned sourceFound after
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
        have aEarly : a.fork < .pq := Nat.lt_trans (headBefore step member) (by decide)
        exact (activeCount_le_size a.state fun pq => absurd pq (Nat.not_le_of_lt aEarly)).trans
          (registryGrows_of_chainSteps post.chainSteps)
    have count : (W.filter assignedAt).card ≤
        epochs * max 1 (cohortCap config source.validators.data.size) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun v => exitAt source v.toNat)
        (t := Finset.Ioc c (c + epochs)) (fun v member => by
          obtain ⟨inW, -, due⟩ := Finset.mem_filter.mp member
          obtain ⟨validator, -, -, after, -, exitEq, -⟩ := window v inW
          simp only [Finset.coe_Ioc, Set.mem_Ioc]
          exact ⟨by omega, due⟩)]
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
  obtain ⟨exits, after, consolidations, matched, handed, exitPart, consolidationTrace,
      exitRates, consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seats rest xElectra caps
      (consolidationCapAt config preset T) (exitCapAt config preset T)
      (fun _ member => by
        obtain ⟨pre, -, -⟩ := input_split (restIn member)
        exact (Run.invariant genesis.invariant pre).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
      records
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
  -- Each other validator of the window has a call of its own: its exit or its handover.
  set B := W.filter (fun v => ¬ assignedAt v)
  have pick : ∀ v ∈ B, ∃ x ∈ exits ++ after ++ consolidations,
      x.index = some v.toNat ∧ c < x.call.epoch.toNat ∧ x.call.epoch.toNat ≤ c + epochs ∧
      balanceAt source v.toNat ≤ x.call.amount.toNat + R ∧
      x.call.amount.toNat ≤ (capMaxAt preset fork).toNat := by
    intro v member
    obtain ⟨inW, unassigned⟩ := Finset.mem_filter.mp member
    obtain ⟨validator, found, activated, after, balanceEq, exitEq, due⟩ := window v inW
    by_cases exitDue : validator.exitEpoch.toNat ≤ c + epochs
    · -- The validator exits in the window, through the exit or the consolidation queue.
      have finiteExit : validator.exitEpoch ≠ FAR_FUTURE_EPOCH := by
        intro far; rw [far] at exitDue; omega
      have unset : ∀ w, xE.state.validators.data[v.toNat]? = some w →
          w.exitEpoch = FAR_FUTURE_EPOCH := by
        intro w found'
        by_contra assigned
        exact unassigned ⟨⟨w, found', assigned⟩, by omega⟩
      obtain ⟨charge, charged, index, epoch⟩ : ∃ charge ∈ rest.departureCharges,
          charge.index = v.toNat ∧ charge.epoch = validator.exitEpoch.toNat := by
        cases initial : xE.state.validators.data[v.toNat]? with
        | some w =>
          obtain ⟨charge, charged, index, epoch⟩ := rest.departure_charge_of_assigned v.toNat w
            validator initial found (unset w initial) finiteExit
          refine ⟨charge, charged, index, epoch.resolve_right fun ⟨pq, unqueued⟩ => ?_⟩
          rcases unqueued with far | atFork
          · exact activated far
          · have := pqLe pq
            rw [atFork] at after
            omega
        | none =>
          exact Run.charge_of_appended genesis (head.snoc crossing) rest xElectra v.toNat
            (Nat.not_lt.mp fun inside => by simp [Array.getElem?_eq_getElem inside] at initial)
            validator found activated after finiteExit
      rcases matched charge charged with ⟨x, xIn, xIndex, xEpoch, xAmount⟩ | early
      · refine ⟨x, xIn, by rw [xIndex, index], by omega, by omega, ?_, ?_⟩
        · rw [xAmount, ← index]
          exact rises charge (restCharges charge charged)
        · rw [xAmount]
          exact charge_amount_le genesis caps run charge (restCharges charge charged)
      · simp only at early
        omega
    · -- The validator's first record ends in the window, at a handover.
      obtain ⟨pq, record, read, recordAfter, recordWithin⟩ := due.resolve_left exitDue
      have finiteRecord : record.attesterExitEpoch ≠ FAR_FUTURE_EPOCH := by
        intro far; rw [far] at recordWithin; omega
      obtain ⟨handover, handedIn, index, epoch⟩ :=
        DirectSafety.Run.handover_charge_of_finite rest xEarly pq records v record read
          finiteRecord
      obtain ⟨x, xIn, xIndex, xEpoch, xAmount, a, b, step, contained, j, cap⟩ :=
        handed handover handedIn
      have capped := stepCapped contained j
      -- The step's fork comes before the last, whose top cap is at least as large.
      have topCapped : (capMaxAt preset a.fork).toNat ≤ (capMaxAt preset fork).toNat := by
        obtain ⟨-, post, -⟩ := input_split (restIn contained)
        exact UInt64.le_iff_toNat_le.mp (capMaxAt_mono caps (fork_le_of_chainSteps post.chainSteps))
      refine ⟨x, List.mem_append_right _ xIn, by rw [xIndex, index], by omega, by omega, ?_,
        by omega⟩
      -- The holder is in the window, so it is active at the source.
      have active : ∃ validator, source.validators.data[handover.index]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch source) = true := by
        obtain ⟨w, wFound, wActivated, wAfter, -⟩ := mem_exitWindow indexable inW
        refine ⟨w, by rw [index]; exact wFound, ?_⟩
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
          UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
        exact ⟨wActivated, wAfter⟩
      have rose := risesHandover handover (restHandovers handover handedIn) (by omega) active
      rw [index] at rose
      omega
  have partB : ∑ v ∈ B, balanceAt source v.toNat ≤
      exitReserveBoundWithin config preset fork T epochs + R * B.card := by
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
          (capMaxAt preset fork).toNat + epochs * cap := by
      rw [← Finset.sum_image (f := fun x : IndexedDepartureCall preset config =>
        x.call.amount.toNat) (fun a inA b inB same => injective a (sub inA) b (sub inB) same)]
      have bound := trace_window_selected_le (·.call) xs trace (fun x => decide (x ∈ S.image call))
        c (c + epochs) cap (capMaxAt preset fork).toNat rates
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
    -- Each call is an exit call before the PQ upgrade, one after it, or a consolidation call.
    have split := Finset.sum_filter_add_sum_filter_not B (fun v => call v ∈ exits)
      (fun v => (call v).call.amount.toNat)
    have split' := Finset.sum_filter_add_sum_filter_not (B.filter fun v => ¬ call v ∈ exits)
      (fun v => call v ∈ after) (fun v => (call v).call.amount.toNat)
    have exitIn : ∀ v ∈ B, call v ∈ exits ∨ call v ∈ after ∨ call v ∈ consolidations := by
      intro v inB
      simpa only [List.mem_append, or_assoc] using callIn v inB
    have consolidationPart := queueSum consolidations consolidationTrace _ consolidationRates
      consolidationCarryLe ((B.filter fun v => ¬ call v ∈ exits).filter fun v => ¬ call v ∈ after)
      (fun v member => (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1)
      (fun v member => by
        obtain ⟨member, notAfter⟩ := Finset.mem_filter.mp member
        obtain ⟨inB, notExit⟩ := Finset.mem_filter.mp member
        rcases exitIn v inB with inExits | inAfter | inConsolidations
        · exact absurd inExits notExit
        · exact absurd inAfter notAfter
        · exact inConsolidations)
    -- Each exit trace fits the exit churn over the window and one overshoot.
    have exitRatesBefore : ∀ x ∈ exits, x.call.rate.toNat ≤ exitCapAt config preset T :=
      fun x member => exitRates x (List.mem_append_left _ member)
    have exitRatesAfter : ∀ x ∈ after, x.call.rate.toNat ≤ exitCapAt config preset T :=
      fun x member => exitRates x (List.mem_append_right _ member)
    obtain ⟨beforePart, afterPart⟩ :
        ∑ v ∈ B with call v ∈ exits, (call v).call.amount.toNat ≤
            (capMaxAt preset fork).toNat + epochs * exitCapAt config preset T ∧
          ∑ v ∈ (B.filter fun v => ¬ call v ∈ exits) with call v ∈ after,
              (call v).call.amount.toNat ≤
            if .pq ≤ fork then epochs * exitCapAt config preset T + (capMaxAt preset fork).toNat
            else 0 := by
      rcases exitPart with ⟨-, rfl, beforeTrace⟩ |
        ⟨-, crossed, pre, post, upgrade, beforeTrace, -, churn, afterTrace⟩
      · refine ⟨queueSum exits beforeTrace _ exitRatesBefore exitCarryLe _
          (Finset.filter_subset _ _) (fun v member => (Finset.mem_filter.mp member).2), ?_⟩
        rw [Finset.sum_eq_zero fun v member => by
          simp at member]
        exact Nat.zero_le _
      · -- The restarted queue starts with one exit churn of the PQ state.
        obtain ⟨u, w, step, contained, -, -, -, -, -, rfl⟩ := upgrade
        obtain ⟨preRun, postRun, same⟩ := run.contains_split step (restIn contained)
        have postCarry : (post.exitBalanceToConsume (by decide)).toNat ≤
            exitCapAt config preset T :=
          exitChurnLimit_le_exitCapAt order
            (totals (preRun.snoc step) postRun same.symm (show Fork.pectra ≤ .pq by decide)) churn
        refine ⟨queueSum exits beforeTrace _ exitRatesBefore exitCarryLe _
          (Finset.filter_subset _ _) (fun v member => (Finset.mem_filter.mp member).2), ?_⟩
        simp only [crossed, ↓reduceIte]
        have part := queueSum after afterTrace _ exitRatesAfter postCarry
          ((B.filter fun v => ¬ call v ∈ exits).filter fun v => call v ∈ after)
          (fun v member => (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1)
          (fun v member => (Finset.mem_filter.mp member).2)
        omega
    have rises := Finset.sum_le_sum (s := B) callRise
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm B.card R]
      at rises
    unfold exitReserveBoundWithin
    simp only [exitCapAt, consolidationCapAt] at beforePart afterPart consolidationPart
    rw [Nat.mul_add]
    by_cases pq : Fork.pq ≤ fork <;> simp only [pq, ↓reduceIte] at afterPart ⊢ <;> omega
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
    (run : Run config checks g ⟨fork, source⟩) (electra : .pectra ≤ fork)
    (separated : config.ForkEpochsSeparated) (order : ExitChurnOrder config)
    {start : RunStart} {budget epochsMax lastEpoch : ℕ}
    (conditions : RunConditions preset config start budget epochsMax lastEpoch)
    -- Every state of the run from Electra on keeps the bounds of the run.
    (bounded : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → .pectra ≤ x.fork →
        ∃ elapsed ≤ epochsMax, RunBounded config start budget elapsed x.state)
    (R : ℕ)
    (rises : ∀ charge ∈ run.departureCharges, balanceAt source charge.index ≤ charge.amount + R)
    (risesHandover : ∀ handover ∈ run.handoverCharges,
      (getCurrentEpoch source).toNat < handover.epoch →
      (∃ validator, source.validators.data[handover.index]? = some validator ∧
        isActiveValidator validator (getCurrentEpoch source) = true) →
        balanceAt source handover.index ≤ handover.amount + R)
    (epochs : ℕ) (finite : (getCurrentEpoch source).toNat + epochs < FAR_FUTURE_EPOCH.toNat) :
    exitReserveWithin source epochs ≤
      exitReserveBoundWithin config preset fork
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
  have main := Run.exitReserveWithin_le genesis run electra separated conditions.caps order
    (T := UInt64.ofNat (runTotalBound preset start budget epochsMax))
    (fun pre post same forkLe total computed => by
      obtain ⟨elapsed, le, holds⟩ := bounded pre post same forkLe
      rw [boundNat]
      exact runBounded_total_le conditions holds le computed)
    (fun pre post same pq => by
      -- The end of the consolidation queue is at most the exit ceiling, which has room below far.
      obtain ⟨elapsed, le, holds⟩ := bounded pre post same (Nat.le_trans (by decide) pq)
      have queue := holds.consolidations (Nat.le_trans (by decide) pq)
      have room := conditions.exitRoom
      have grows := Nat.mul_le_mul_right (start.exitStep preset budget) le
      unfold RunStart.ceilingAt at queue room
      intro far
      rw [far] at queue
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega)
    R rises risesHandover epochs finite
  obtain ⟨elapsed, le, holds⟩ := bounded run .nil rfl electra
  have size : source.validators.data.size ≤ start.load := holds.size_le
  have cohort := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE.toNat
    (Nat.mul_le_mul_left epochs (max_le_max_left 1 (cohortCap_mono (config := config) size)))
  have count := Nat.mul_le_mul_left R ((exitCountWithin_le_size source epochs).trans size)
  omega

end Bound
