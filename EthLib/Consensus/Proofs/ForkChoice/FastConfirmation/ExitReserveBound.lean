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
import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.EffectiveFall

/-!
# A numeric bound on the near exit reserve

The near exit reserve of a source state is the active stake whose exit falls within a few epochs.

Before PQ the exit queue and the consolidation queue place each exit, at most a churn per epoch.

So that stake fits a sum.

The sum includes the churn of the window and one overshooting departure per queue.

It also includes the exits that the queue placed before Electra.

It also includes the rise of each exiting effective balance since its charge.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config}

/-! ## One queue over a window of epochs -/

/-- A queue trace whose start lies after epoch `c` spends at most a churn per epoch through `H`.

A carry of `cap + X` at its start adds `X` once. -/
private theorem trace_window_late {earliest last : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls last left) (c H cap X : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) (late : c < earliest.toNat)
    (carry : available.toNat ≤ cap + X) :
    ((calls.filter fun call => call.epoch.toNat ≤ H).map (·.amount.toNat)).sum ≤
      (H - c) * cap + X := by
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

Only the selected calls count, and each of them is at most `M`.

A queue that opens after `c` with a carry of `cap + X` adds `X` once, not once per epoch.

Its carry is spent by the next calls, and each epoch they move to holds at most `cap`. -/
theorem trace_window_selected_carry_le {α : Type} {earliest last : Epoch}
    {available left : Gwei} (f : α → DepartureQueueCall) (xs : List α)
    (trace : DepartureQueueTrace earliest available (xs.map f) last left)
    (selected : α → Bool) (c H cap M X : Nat)
    (rates : ∀ x ∈ xs, (f x).rate.toNat ≤ cap)
    (amounts : ∀ x ∈ xs, selected x = true → (f x).amount.toNat ≤ M)
    -- A queue that opens after `c` carries at most a churn and `X`.
    (carry : c < earliest.toNat → available.toNat ≤ cap + X) :
    ((xs.filter fun x => selected x && c < (f x).epoch.toNat && (f x).epoch.toNat ≤ H).map
      fun x => (f x).amount.toNat).sum ≤ M + (H - c) * cap + X := by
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
      -- It leaves at most a churn and the carry above it in its epoch.
      have leftLe : (f x).left.toNat ≤ cap + X := by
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
      have later := trace_window_late tail c H cap X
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

/-- **The calls of a queue trace that land after `c` and by `H` fit the churns from the opening.**

The queue opens at its starting epoch or after `c`, whichever is later.

It is `trace_window_selected_carry_le` with the epochs counted from that opening. -/
theorem trace_window_selected_open_le {α : Type} {earliest last : Epoch}
    {available left : Gwei} (f : α → DepartureQueueCall) (xs : List α)
    (trace : DepartureQueueTrace earliest available (xs.map f) last left)
    (selected : α → Bool) (c H cap M X : Nat)
    (rates : ∀ x ∈ xs, (f x).rate.toNat ≤ cap)
    (amounts : ∀ x ∈ xs, selected x = true → (f x).amount.toNat ≤ M)
    -- A queue that opens after `c` carries at most a churn and `X`.
    (carry : c < earliest.toNat → available.toNat ≤ cap + X) :
    ((xs.filter fun x => selected x && c < (f x).epoch.toNat && (f x).epoch.toNat ≤ H).map
      fun x => (f x).amount.toNat).sum ≤ M + (H + 1 - max earliest.toNat (c + 1)) * cap + X := by
  -- The window starts the epoch before the opening, since no call lands earlier.
  set start := max earliest.toNat (c + 1) - 1 with startEq
  have late : ∀ x ∈ xs, earliest.toNat ≤ (f x).epoch.toNat := fun x member =>
    trace.earliest_le (f x) (List.mem_map.mpr ⟨x, member, rfl⟩)
  have same : (xs.filter fun x => selected x && c < (f x).epoch.toNat &&
      (f x).epoch.toNat ≤ H) = xs.filter fun x => selected x && start < (f x).epoch.toNat &&
        (f x).epoch.toNat ≤ H := by
    apply List.filter_congr
    intro x member
    have after := late x member
    have iff : c < (f x).epoch.toNat ↔ start < (f x).epoch.toNat := by omega
    simp only [iff]
  rw [same]
  have bound := trace_window_selected_carry_le f xs trace selected start H cap M X rates amounts
    fun opens => carry (by omega)
  have count : H - start = H + 1 - max earliest.toNat (c + 1) := by omega
  rw [count] at bound
  exact bound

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
      fun x => (f x).amount.toNat).sum ≤ M + (H - c) * cap :=
  trace_window_selected_carry_le f xs trace selected c H cap M 0 rates amounts carry

/-! ## The churn of a state within the churn of a larger total -/

/-- The churn constants of a configuration are ordered as the bound on the exit reserve reads.

The exit quotient of Gloas and the consolidation quotient are positive.

They are at most the quotient before Gloas.

The least churn of an epoch is at most the cap on activations and exits. -/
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

/-- The largest cap of a later fork is at least that of an earlier one.

A later fork from Izar needs `MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem capMaxAt_mono (caps : CapOrder preset) {f h : Fork} (le : f ≤ h)
    (izar : .izar ≤ h → preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    (capMaxAt preset f).toNat ≤ (capMaxAt preset h).toNat := by
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  unfold capMaxAt
  by_cases hi : Fork.izar ≤ h
  · have order := UInt64.le_iff_toNat_le.mp (izar hi)
    by_cases fi : Fork.izar ≤ f
    · simp only [hi, fi, ↓reduceIte, Nat.le_refl]
    · by_cases fe : Fork.pectra ≤ f <;> simp only [hi, fi, fe, ↓reduceIte] <;> omega
  · have fi : ¬ Fork.izar ≤ f := fun late => hi (Nat.le_trans late le)
    by_cases he : Fork.pectra ≤ h <;> by_cases fe : Fork.pectra ≤ f <;>
      simp only [hi, fi, he, fe, ↓reduceIte] <;>
      first
        | omega
        | exact absurd (Nat.le_trans fe le) he

/-- From Electra, the largest cap of a fork is at least `MAX_EFFECTIVE_BALANCE_ELECTRA`.

From Izar it needs `MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem electra_le_capMaxAt {f : Fork} (electra : .pectra ≤ f)
    (izar : .izar ≤ f → preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ (capMaxAt preset f).toNat := by
  unfold capMaxAt
  by_cases late : Fork.izar ≤ f
  · simp only [late, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mp (izar late)
  · simp only [late, electra, ↓reduceIte, Nat.le_refl]

/-- A validator of a state reached from genesis has at most the largest cap of the state's fork. -/
theorem effectiveBalance_le_capMaxAt {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (run : Run config checks g y) {v : Validator} (member : v ∈ y.state.validators.data) :
    v.effectiveBalance.toNat ≤ (capMaxAt preset y.fork).toNat :=
  UInt64.le_iff_toNat_le.mp (run.effectiveBalance_capped genesis caps v member)

/-- Every departure charge of a run from genesis is at most the largest cap of its last fork.

A run that ends at Izar or later needs
`MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem charge_amount_le {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (run : Run config checks g y)
    (izar : .izar ≤ y.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ charge ∈ run.departureCharges, charge.amount ≤ (capMaxAt preset y.fork).toNat := by
  induction run with
  | nil => simp [Run.departureCharges]
  | @snoc middle last pre step ih =>
    intro charge member
    have mono := capMaxAt_mono caps step.chainStep.fork_le izar
    rcases List.mem_append.mp member with earlier | latest
    · exact (ih (fun late => izar (Nat.le_trans late step.chainStep.fork_le)) charge earlier).trans
        mono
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

/-- The source's voters with an assigned exit after the current epoch and within `epochs` epochs:

the set whose stake is `exitReserveWithin`. -/
def exitWindow {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) :
    Finset ValidatorIndex :=
  {v ∈ activeVoters source | (source.validators.data[v.toNat]?).any fun validator =>
    validator.exitEpoch != FAR_FUTURE_EPOCH &&
      decide ((getCurrentEpoch source).toNat < validator.exitEpoch.toNat) &&
      decide (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs)}

/-- The number of validators in the near exit reserve of the source. -/
def exitCountWithin {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  (exitWindow source epochs).card

theorem exitReserveWithin_eq {fork : Fork} (source : BeaconState preset fork) (epochs : ℕ) :
    exitReserveWithin source epochs =
      stake (fun v => balanceAt source v.toNat) (exitWindow source epochs) := rfl

/-- A validator of the window is in the registry with an assigned exit inside the window.

Its exit is after the source's epoch and at most the window's end.

The reserve weighs it at its effective balance, and the window's filter gives all of it. -/
theorem mem_exitWindow {fork : Fork} {source : BeaconState preset fork} {epochs : ℕ}
    {v : ValidatorIndex} (member : v ∈ exitWindow source epochs) :
    ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch source).toNat < validator.exitEpoch.toNat ∧
      balanceAt source v.toNat = validator.effectiveBalance.toNat ∧
      validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs := by
  obtain ⟨-, due⟩ := Finset.mem_filter.mp member
  cases found : source.validators.data[v.toNat]? with
  | none => simp [found] at due
  | some validator =>
    simp only [found, Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at due
    exact ⟨validator, rfl, due.1.1, due.1.2, by simp [balanceAt, found], due.2⟩

/-- A validator of the window was activated by the source's epoch, given active attesting sets.

From PQ a voter is a member of an attesting set.

Such a member is active only by `AttestingSetsActive`, which holds for every state before PQ.

The control `review/pq-ring/PqRing/AttesterActivityControl` breaks it from PQ. -/
theorem mem_exitWindow_activated {fork : Fork} {source : BeaconState preset fork} {epochs : ℕ}
    (indexable : source.RegistryIndexable) (inRange : AttestingSetsInRange source)
    (active : AttestingSetsActive source) {v : ValidatorIndex}
    (member : v ∈ exitWindow source epochs) :
    ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      validator.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat := by
  obtain ⟨voter, -⟩ := Finset.mem_filter.mp member
  unfold activeVoters at voter
  rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable indexable inRange] at voter
  obtain ⟨validator, found, attesting⟩ := voter
  have current := isActiveValidator_of_isAttestingAtFork active found attesting
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le] at current
  exact ⟨validator, found, current.1⟩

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

/-- Take a validator assigned an exit at a state of a run from genesis.

When it is still active at the run's last state, it keeps the exit there.

Before PQ the registry keeps every assigned exit.

Across PQ the upgrade may lower an exit to the PQ fork epoch.

That epoch is at most the last state's epoch, so the validator is no longer active. -/
private theorem exit_kept {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (pre : Run config checks g x)
    (tail : Run config checks x y) (i : ℕ) (old current : Validator)
    (before : x.state.validators.data[i]? = some old) (assigned : old.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (after : y.state.validators.data[i]? = some current)
    (active : (getCurrentEpoch y.state).toNat < current.exitEpoch.toNat) :
    current.exitEpoch = old.exitEpoch := by
  by_cases pq : Fork.izar ≤ y.fork
  · have reached := UInt64.le_iff_toNat_le.mp ((pre.append tail).izarForkEpoch_le genesis pq)
    obtain ⟨later, read, life⟩ :=
      tail.registryLifecycleTo.validators i old before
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

/-- The scheduled next fork is Electra only at its fork epoch, and PQ only at the Izar fork epoch.

Izar is one upgrade, from Heze to the tag `.pq`. -/
private theorem nextFork_epochs {f g : Fork} {e : Epoch}
    (scheduled : config.nextFork f = some (g, e)) :
    (g = .pectra → e = config.ELECTRA_FORK_EPOCH) ∧ (g = .pq → e = config.IZAR_FORK_EPOCH) := by
  cases f <;> simp only [Config.nextFork, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at scheduled <;> obtain ⟨rfl, rfl⟩ := scheduled <;> simp

/-- When Electra starts before Izar, the step that reaches Electra ends before Izar.

The upgrade to Electra is due only at its fork epoch, and the upgrade to Izar only at the Izar fork
epoch.

So no slot runs both. -/
private theorem crossing_before_izar {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (before : u.fork < .pectra)
    (separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH) : w.fork < .izar := by
  cases step with
  | block engine signed due ok => exact Nat.lt_trans before (by decide)
  | slot ok =>
    obtain ⟨advanced, _, upgrades⟩ := bind_ok_iff.mp ok
    have held := processUpgrades_induction_due (config := config) (checks := checks)
      (forked := ⟨u.fork, advanced⟩)
      (property := fun z : ForkedBeaconState preset => z.fork < .pectra ∨
        (computeEpochAtSlot preset z.state.slot = config.ELECTRA_FORK_EPOCH ∧ z.fork < .izar))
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
            have izar : g = .pq := by
              rw [← reached] at late
              obtain ⟨fork, state⟩ := pre
              simp only at early scheduled
              cases fork <;> simp only [Config.nextFork, Option.some.injEq, Prod.mk.injEq,
                reduceCtorEq] at scheduled <;>
                obtain ⟨rfl, rfl⟩ := scheduled <;>
                first | rfl | (exfalso; revert early; decide) | (exfalso; revert late; decide)
            have := due.2.trans (epochs.2 izar)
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
    · rcases applyPendingDeposit_cases_of_lt_pq (Nat.lt_trans early (by decide)) pending with
        same | ⟨_, raised⟩ | ⟨-, add⟩
      · intro i v found
        rw [same] at found
        exact before i v found
      · intro i v found
        rw [increaseBalance_validators raised] at found
        exact before i v found
      · intro i v found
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
  all_goals
    exact congrArg (·.data.size) (edge.validators_eq ⟨nofun, nofun, nofun,
      fun pq => absurd pq notPq⟩)

/-- A step from before Electra to before PQ appends no validator with an exit epoch.

A slot keeps the size of the registry.

A block appends validators only in its operations, with no epoch assigned. -/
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

/-- Take a run from genesis whose steps all start before Electra.

Along it, each assigned exit has a charge of its validator, at most `MAX_EFFECTIVE_BALANCE`.

The validator exists with no exit at the input of the step that assigns it.

So the step charges the effective balance there, which the pre-Electra cap bounds. -/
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
          have notIzar : ¬ .izar ≤ middle.fork :=
            Nat.not_le_of_lt (Nat.lt_trans middleEarly (by decide))
          simpa only [capMaxAt, notIzar, notElectra, ↓reduceIte] using capped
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

/-- A pending deposit keeps the slot and every exit.

A validator it appends has no exit, or, from PQ for a legacy deposit, the current epoch. -/
private theorem applyPendingDeposit_exits {f : Fork} {s t : BeaconState preset f}
    {d : PendingDeposit} (ok : applyPendingDeposit config checks s d = .ok t) :
    t.slot = s.slot ∧ ∀ (i : ℕ) (w : Validator), t.validators.data[i]? = some w →
      (∃ v, s.validators.data[i]? = some v ∧ w.exitEpoch = v.exitEpoch) ∨
        (s.validators.data.size ≤ i ∧
          (w.exitEpoch = FAR_FUTURE_EPOCH ∨ w.exitEpoch = getCurrentEpoch s)) := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, added, add, same | ⟨index, validator, _, -, position, read, -, written⟩⟩
  · exact ⟨rfl, fun i w read => .inl ⟨w, read, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, fun i w read => .inl ⟨w, read, rfl⟩⟩
  all_goals have pushed := addValidatorToRegistry_validators_eq_push add
  all_goals have addSlot := addValidatorToRegistry_slot add
  rotate_left 1
  · -- From PQ the new validator of a legacy deposit exits at the current epoch of `added`.
    have after := (exitAtOnce_spec add position read written).1
    obtain ⟨_, rfl⟩ := setValidator_ok written
    refine ⟨addSlot, fun i w found => ?_⟩
    change (added.putValidator _ _ _).validators.data[i]? = some w at found
    rw [after, Array.getElem?_push] at found
    split at found
    · cases found
      refine .inr ⟨by omega, .inr ?_⟩
      simp only [getCurrentEpoch, addSlot]
    · exact .inl ⟨w, found, rfl⟩
  · rw [same]
    refine ⟨addSlot, fun i w read => ?_⟩
    change added.validators.data[i]? = some w at read
    rw [pushed, Array.getElem?_push] at read
    split at read
    · rename_i at_
      cases read
      exact .inr ⟨by omega, .inl (by simp [getValidatorFromDeposit])⟩
    · exact .inl ⟨w, read, rfl⟩

/-- From Izar the pending deposits of an epoch keep every exit.

Each validator that they append has no exit, or has the exit at the current epoch. -/
private theorem pendingDepositsPq_exits {f : Fork} {s t : BeaconState preset f}
    (pq : .izar ≤ f)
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
    rcases exits i w read with ⟨v, found, same⟩ | ⟨-, far | current⟩
    · rw [same]; exact bound i v le found
    · exact .inl far
    · -- The exit at once is at the current epoch of `u`, which keeps the slot of `s`.
      refine .inr (Nat.le_of_eq ?_)
      rw [current]
      simp only [getCurrentEpoch, slot]
  exact kept.2

/-- From Izar, an epoch appends validators only in its pending deposits.

It appends them with no exit or with the exit at the current epoch, and keeps their exits after.

The attesting set update writes no validator. -/
private theorem processEpoch_exits_izar {f : Fork} {s t : BeaconState preset f}
    (pq : .izar ≤ f) (ok : processEpoch config checks s = .ok t) :
    AppendedExits s.validators.data.size (getCurrentEpoch s) t := by
  obtain ⟨run⟩ := EpochTrace.through_payments (processEpoch_trace ok)
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk,
      registered, registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk,
      consolidated, consolidatedOk, paid, paidOk, settled, settledOk := between, updated,
      updatedOk, laterOk := rest, .. } => ?_
  have electra : .pectra ≤ f := Nat.le_trans (by decide) pq
  have keeps {k : EpochStage} {a b : BeaconState preset f}
      (other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
        (.pq ≤ f → k ≠ .pendingConsolidations))
      (computed : EpochStage.action config checks k a = .ok b) :
      b.validators = a.validators :=
    (EpochStage.action_cases.mp computed).validators_eq other
  have none4 : ∀ k : EpochStage, k ≠ .registry → k ≠ .pendingDeposits →
      k ≠ .effectiveBalances → k ≠ .pendingConsolidations →
      (k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
        (.pq ≤ f → k ≠ .pendingConsolidations)) := fun _ a b c d => ⟨a, b, c, fun _ => d⟩
  -- The stages before the deposits keep the size of the registry and the slot.
  have one := keeps (none4 .justification nofun nofun nofun nofun) justifiedOk
  have two := keeps (none4 .inactivity nofun nofun nofun nofun) scoredOk
  have three := keeps (none4 .rewards nofun nofun nofun nofun) rewardedOk
  have five := (sameSizes_processRegistryUpdates (EpochStage.action_cases.mp registeredOk)).1
  have six := keeps (none4 .slashings nofun nofun nofun nofun) slashedOk
  have seven := keeps (none4 .eth1Reset nofun nofun nofun nofun) resetOk
  have size : reset.validators.data.size = s.validators.data.size := by
    rw [seven, six, five, three, two, one]
  have slotEq : reset.slot = s.slot := by
    rw [(EpochStage.action_cases.mp resetOk).slot_eq,
      (EpochStage.action_cases.mp slashedOk).slot_eq,
      (EpochStage.action_cases.mp registeredOk).slot_eq,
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
  have atSettled : AppendedExits s.validators.data.size (getCurrentEpoch s) settled :=
    atConsolidated.of_exits (exits_of_data (congrArg (·.data)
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

/-- Before Izar, a slot appends validators with no exit. -/
private theorem advanceSlot_exitFar {f : Fork} {s t : BeaconState preset f}
    (electra : .pectra ≤ f) (before : f < .izar) (ok : advanceSlot config checks s = .ok t) :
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

/-- From Izar, a slot appends validators with no exit or with the exit at its input's epoch. -/
private theorem advanceSlot_exits_izar {f : Fork} {s t : BeaconState preset f}
    (pq : .izar ≤ f) (ok : advanceSlot config checks s = .ok t) :
    AppendedExits s.validators.data.size (getCurrentEpoch s) t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch s := by
    rw [cachedEq]; rfl
  have sizeEq : run.cached.validators.data.size = s.validators.data.size := by
    rw [cachedEq]
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have bound := processEpoch_exits_izar pq epochedOk
    rw [cachedEpoch, sizeEq] at bound
    exact fun i v large found => bound i v large found
  · intro i v large found
    change run.epoched.validators.data[i]? = some v at found
    rw [same] at found
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega

/-- An upgrade that reaches the tag `.izar` or a later one reaches `.pq`.

No upgrade ends at `.izar`: the direct upgrade from Heze ends at `.pq`. -/
private theorem upgradeNext_pq_of_izar_le {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (late : .izar ≤ post.val.fork) :
    .pq ≤ post.val.fork := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 | dencun | pectra | fusaka | glamsterdam | hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    first
      | exact Nat.le_refl _
      | exact absurd late (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd late (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- From Electra, a step appends validators with no exit, or with an exit.

Such an exit is at most the current epoch of the step's output. -/
private theorem Step.appended_exits {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (electra : .pectra ≤ m.fork) :
    AppendedExits m.state.validators.data.size (getCurrentEpoch n.state) n.state := by
  by_cases nEarly : n.fork < .izar
  · exact fun i v large found =>
      .inl (PinDrift.Internal.ExitFarFrom.of_chainStep step.chainStep electra nEarly i v large
        found)
  have nIzar := Nat.le_of_not_lt nEarly
  have later := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
  cases step with
  | @block _ before after engine signed due ok =>
    obtain ⟨blockRun, done⟩ := applySignedBlock_steps ok
    have blockOk : processBlock config checks engine before signed.message = .ok after :=
      done ▸ blockRun.processedOk
    have size := processBlock_validators_size_of_izar nIzar blockOk
    intro i v large found
    have bound := (Array.getElem?_eq_some_iff.mp found).1
    change i < after.validators.data.size at bound
    change before.validators.data.size ≤ i at large
    omega
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have nSlot : n.state.slot = advanced.slot := processUpgrades_slot upgrades
    have nEpoch : getCurrentEpoch n.state = getCurrentEpoch advanced := by
      simp only [getCurrentEpoch, nSlot]
    have held := processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨m.fork, advanced⟩)
      (property := fun z : ForkedBeaconState preset =>
        z.state.slot = advanced.slot ∧ .pectra ≤ z.fork ∧
        (z.fork < .izar → PinDrift.Internal.ExitFarFrom m.state.validators.data.size z.state) ∧
        (.izar ≤ z.fork →
          AppendedExits m.state.validators.data.size (getCurrentEpoch advanced) z.state))
      (fun {pre post} ⟨slot, preElectra, preFar, _⟩ next => by
        have slot' := (upgradeFrame_upgradeNext next).slot
        refine ⟨slot'.trans slot, Nat.le_trans preElectra (Nat.le_of_lt post.property),
          fun late => ?_, fun reached => ?_⟩
        · exact fun i v large found => preFar (Nat.lt_trans post.property late) i v large
            (by rw [← upgradeNext_validators_of_electra preElectra next late]; exact found)
        -- Only the upgrade from Heze reaches Izar, and it ends at the tag `.pq`.
        have pq := upgradeNext_pq_of_izar_le next reached
        obtain ⟨state, rfl, -, sizeEq, each⟩ := upgradeNext_validators_of_pq next pq
        have stateFar := preFar (by decide : Fork.hegota < .izar)
        have epochEq : getCurrentEpoch state = getCurrentEpoch advanced := by
          simp only [getCurrentEpoch, ← slot]
        rw [← epochEq]
        intro i w large found
        have inside := (Array.getElem?_eq_some_iff.mp found).1
        have insidePre : i < state.validators.data.size := by omega
        -- The registry before the upgrade has no exit at the appended positions.
        have old := stateFar i _ large (Array.getElem?_eq_getElem insidePre)
        -- The upgrade keeps that exit, or sets it to the current epoch at most.
        obtain ⟨-, -, -, exit, -⟩ := each i _ w (Array.getElem?_eq_getElem insidePre) found
        rw [exit]
        split
        · unfold legacyValidatorExit
          split
          · exact .inl old
          · split
            · exact .inl old
            · split
              · exact .inr (Nat.le_refl _)
              · right
                simp only [UInt64.toNat_min]
                exact Nat.min_le_right _ _
        · exact .inl old)
      ⟨rfl, electra, fun early => advanceSlot_exitFar electra early slotOk,
        fun mIzar => (advanceSlot_exits_izar mIzar slotOk).mono (by rw [← nEpoch]; exact later)⟩
      upgrades
    rw [nEpoch]
    exact held.2.2.2 nIzar

/-- Take a validator appended mid-run along a run from Electra, active after its exit is assigned.

It has a departure charge at its exit epoch.

Its exit is not set when it is appended:

the step that appends it writes no exit, or one at most its own epoch.

An active validator has passed that epoch. -/
private theorem Run.charge_of_appended {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (pre : Run config checks g x)
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (i : ℕ)
    (absent : x.state.validators.data.size ≤ i) (v : Validator)
    (found : y.state.validators.data[i]? = some v)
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
      departure_charge_of_assigned_lowered post i _ v read found far assigned
    refine ⟨c, by rw [Run.departureCharges_append]; exact List.mem_append_right _ member, index,
      epoch.resolve_right fun ⟨pq, atFork⟩ => ?_⟩
    -- An exit outside the queue is at the Izar fork epoch, which the active validator has passed.
    have reached := UInt64.le_iff_toNat_le.mp
      (((pre.append (front.snoc step)).append post).izarForkEpoch_le genesis pq)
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


/-- From Electra, take a state reached from genesis.

Its near exit reserve fits `exitReserveBoundWithin` and two further terms.

`exitReserveBoundWithin` already holds the churn of the window and one overshoot per queue.

Each overshoot is at most `capMaxAt` of the source's fork:

`MAX_EFFECTIVE_BALANCE_ELECTRA` before Izar and `MAX_EFFECTIVE_BALANCE_IZAR` from Izar.

The second needs `MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_IZAR`, asked only from Izar.

Its churn is that of a total `T` that bounds the total of every state of the run from Electra on.

The bound is not the source's own total:

an exit epoch takes its churn from the state that opened it.

That state is at least `MAX_SEED_LOOKAHEAD + 1` epochs earlier.


Mass exits may lower the total after that state.

Then the stake that lands in the epoch can exceed the source's own churn.

That case is reasoned from the specification, not checked.

From PQ every exit of the window also goes through a queue.

The upgrade to PQ carries the exit queue (`earliest_exit_epoch` and `exit_balance_to_consume`).

So the exit calls before and after it form one `DepartureQueueTrace` from the first Electra state.

That trace costs one overshoot and one churn per epoch of the window.

`exitReserveBoundWithin` already holds that cost, so PQ adds no term.

The attesting set update pays core entry from `coreEntryBalance` and writes no validator.

So a validator that leaves the core takes no exit.

PQ writes exits without the queue by the upgrade and to a new validator that may not enter.

Every such exit is at most the current epoch, so it is never in the window.

`ForkEpochsSeparated` keeps the crossing into Electra before PQ.

A slot that upgrades to both Electra and PQ fails at the upgrade to PQ (`Step.hegota_le_of_pq`).

The further terms:
- Exits assigned before Electra land at most `max 1 (cohortCap size)` per epoch.
  Here `size` is the length of the source's registry.
  Each is charged at most `MAX_EFFECTIVE_BALANCE` when its exit is assigned.
  This term is loose only while a pre-Electra queue drains.
  On mainnet `cohortCap size` is 15 for a registry of 983040 to 1048575 validators.
  So three epochs add about 3 × 15 × 32 ETH = 1440 ETH.
  Separately, `exitReserveBoundWithin` over three epochs is 8929 ETH at a total `T` of 35.2M ETH.
- Each validator of the window may have risen by `R` since its charge.
  `R` is an open input, not a proved law:
  an exiting validator still earns rewards.
  A slashed member of the sync committee still earns sync rewards at Gloas.
  So the premise covers slashed exits too.
  The term charges every validator of the window, so it is loose.
  On mainnet with a short queue it is about 3 × 67 × 1 ETH, far below 4096 ETH.
  A long queue or a large `T` makes it dominate. -/
theorem Run.exitReserveWithin_le_tight {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩)
    -- The source is from Electra.
    (electra : .pectra ≤ fork) (separated : config.ForkEpochsSeparated)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- `T` bounds the total of every state of the run from Electra on.
    {T : Gwei}
    (totals : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → .pectra ≤ x.fork →
        ∀ total, getTotalActiveBalance x.state = .ok total → total.toNat ≤ T.toNat)
    -- A validator's effective balance at the source is at most its charge plus `R`.
    (R : ℕ)
    (rises : ∀ charge ∈ run.departureCharges, balanceAt source charge.index ≤ charge.amount + R)
    -- The window ends before the far future epoch.
    (epochs : ℕ) (finite : (getCurrentEpoch source).toNat + epochs < FAR_FUTURE_EPOCH.toNat) :
    exitReserveWithin source epochs ≤ exitReserveBoundWithin config preset fork T epochs +
      epochs * max 1 (cohortCap config source.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat + R * exitCountWithin source epochs := by
  classical
  have gBefore : g.fork < .pectra := Nat.lt_of_lt_of_le genesis.before (by decide)
  obtain ⟨u, xE, head, crossing, rest, uBefore, xElectra, split⟩ :=
    split_electra_crossing run gBefore electra
  -- Electra started, so its fork epoch is finite, and it starts before Izar.
  have separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH := by
    rcases separated.2.1 with lt | far
    · exact lt
    · have reached := reachable_electra_epoch run genesis electra
      rw [far] at reached
      simp only at reached
      omega
  have xIzar : xE.fork < .izar := crossing_before_izar crossing uBefore separate
  have xEarly : xE.fork < .pq := Nat.lt_trans xIzar (by decide)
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
  have izarLe : ∀ izar : .izar ≤ fork, config.IZAR_FORK_EPOCH.toNat ≤ c := fun izar =>
    UInt64.le_iff_toNat_le.mp (run.izarForkEpoch_le genesis izar)
  set W := exitWindow source epochs
  let assignedAt (v : ValidatorIndex) : Prop :=
    (∃ w, xE.state.validators.data[v.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH) ∧
      exitAt source v.toNat ≤ c + epochs
  rw [exitReserveWithin_eq, stake, ← Finset.sum_filter_add_sum_filter_not W assignedAt]
  unfold exitCountWithin
  rw [← Finset.card_filter_add_card_filter_not (s := W) (p := assignedAt)]
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The facts of a validator of the window, read from its exit alone.
  --
  -- From PQ its activity is not read: a member of an attesting set need not be active.
  have window : ∀ v ∈ W, ∃ validator, source.validators.data[v.toNat]? = some validator ∧
      c < validator.exitEpoch.toNat ∧
      balanceAt source v.toNat = validator.effectiveBalance.toNat ∧
      exitAt source v.toNat = validator.exitEpoch.toNat ∧
      validator.exitEpoch.toNat ≤ c + epochs := by
    intro v member
    obtain ⟨-, due⟩ := Finset.mem_filter.mp member
    cases found : source.validators.data[v.toNat]? with
    | none => simp [found] at due
    | some validator =>
      simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at due
      exact ⟨validator, rfl, due.1.2, by simp [balanceAt, found], by simp [exitAt, found],
        due.2⟩
  have electraLe := electra_le_capMaxAt (preset := preset) electra izarCap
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
        obtain ⟨validator, sourceFound, after, -, exitEq, -⟩ := window v inW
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
        (DirectSafety.Run.exitCohorts_le_beforeElectra (head.snoc crossing) genesis _ xIzar ?_ ?_ _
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
          obtain ⟨validator, -, after, -, exitEq, -⟩ := window v inW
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
  obtain ⟨exitsBefore, exitsAfter, consolidations, matched, exitCases, consolidationTrace, exitRates,
      consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seats rest xElectra
      (consolidationCapAt config preset T) (exitCapAt config preset T)
      (fun _ member => by
        obtain ⟨pre, -, -⟩ := input_split (restIn member)
        exact (Run.invariant genesis.invariant pre).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
  -- The Electra upgrade opens each queue with at most its churn.
  obtain ⟨balance, exit, balanceOk, exitOk, exitCarry, consolidationCarry⟩ :=
    crossing_queueCarry crossing uBefore xElectra xIzar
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
  -- Each other validator of the window has a call of its own, for its exit.
  set B := W.filter (fun v => ¬ assignedAt v)
  have pick : ∀ v ∈ B, ∃ x ∈ exitsBefore ++ exitsAfter ++ consolidations,
      x.index = some v.toNat ∧ c < x.call.epoch.toNat ∧ x.call.epoch.toNat ≤ c + epochs ∧
      balanceAt source v.toNat ≤ x.call.amount.toNat + R ∧
      x.call.amount.toNat ≤ (capMaxAt preset fork).toNat := by
    intro v member
    obtain ⟨inW, unassigned⟩ := Finset.mem_filter.mp member
    obtain ⟨validator, found, after, balanceEq, exitEq, due⟩ := window v inW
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
          obtain ⟨charge, charged, index, epoch⟩ := departure_charge_of_assigned_lowered rest
            v.toNat w validator initial found (unset w initial) finiteExit
          refine ⟨charge, charged, index, epoch.resolve_right fun ⟨pq, atFork⟩ => ?_⟩
          -- An exit outside the queue is at the Izar fork epoch, at or before the source's.
          have := izarLe pq
          rw [atFork] at after
          omega
        | none =>
          exact Run.charge_of_appended genesis (head.snoc crossing) rest xElectra v.toNat
            (Nat.not_lt.mp fun inside => by simp [Array.getElem?_eq_getElem inside] at initial)
            validator found after finiteExit
      rcases matched charge charged with ⟨x, xIn, xIndex, xEpoch, xAmount⟩ | early
      · refine ⟨x, xIn, by rw [xIndex, index], by omega, by omega, ?_, ?_⟩
        · rw [xAmount, ← index]
          exact rises charge (restCharges charge charged)
        · rw [xAmount]
          exact charge_amount_le genesis caps run izarCap charge
            (restCharges charge charged)
      · simp only at early
        omega
    · -- From PQ a validator is in the window only by its exit, as before PQ.
      exact absurd due exitDue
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
    -- The exit calls and the consolidation calls.
    let inExit := fun v => call v ∈ exitsBefore ++ exitsAfter
    have two : ∑ v ∈ B, (call v).call.amount.toNat =
        ∑ v ∈ B.filter inExit, (call v).call.amount.toNat +
          ∑ v ∈ B.filter (fun v => ¬ inExit v), (call v).call.amount.toNat :=
      (Finset.sum_filter_add_sum_filter_not B inExit _).symm
    -- The exit calls before and after the cut form one trace, from the first Electra state.
    --
    -- The upgrade to PQ carries the exit queue that the calls before the cut leave.
    --
    -- So the calls after the cut start from it.
    --
    -- They add neither a churn per epoch nor an overshoot.
    obtain ⟨exitEpoch, exitLeft, exitTrace⟩ : ∃ (e : Epoch) (l : Gwei),
        DepartureQueueTrace (xE.state.earliestExitEpoch xElectra)
          (xE.state.exitBalanceToConsume xElectra) ((exitsBefore ++ exitsAfter).map (·.call))
          e l := by
      rcases exitCases with ⟨-, empty, trace⟩ | ⟨-, -, pre, post, -, beforeTrace, earliest, carried,
        afterTrace⟩
      · rw [empty]
        exact ⟨_, _, by simpa only [List.append_nil] using trace⟩
      · rw [← earliest, ← carried] at beforeTrace
        exact ⟨_, _, by simpa only [List.map_append] using beforeTrace.append afterTrace⟩
    have exitPart : ∑ v ∈ B.filter inExit, (call v).call.amount.toNat ≤
        (capMaxAt preset fork).toNat + epochs * exitCapAt config preset T :=
      queueSum (exitsBefore ++ exitsAfter) exitTrace _
        exitRates exitCarryLe _
        (Finset.filter_subset _ _) (fun v member => (Finset.mem_filter.mp member).2)
    have consolidationPart := queueSum consolidations consolidationTrace _ consolidationRates
      consolidationCarryLe (B.filter fun v => ¬ inExit v) (Finset.filter_subset _ _)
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

/-- `Run.exitReserveWithin_le_tight` plus a PQ term, `capMaxAt` plus `epochs * exitCapAt T`.

The term is slack, because the exit calls before and after the upgrade to PQ form one queue trace.

The statement stays for its callers. -/
theorem Run.exitReserveWithin_le {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩)
    (electra : .pectra ≤ fork) (separated : config.ForkEpochsSeparated)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {T : Gwei}
    (totals : ∀ {x : ForkedBeaconState preset} (pre : Run config checks g x)
      (post : Run config checks x ⟨fork, source⟩), pre.append post = run → .pectra ≤ x.fork →
        ∀ total, getTotalActiveBalance x.state = .ok total → total.toNat ≤ T.toNat)
    (R : ℕ)
    (rises : ∀ charge ∈ run.departureCharges, balanceAt source charge.index ≤ charge.amount + R)
    (epochs : ℕ) (finite : (getCurrentEpoch source).toNat + epochs < FAR_FUTURE_EPOCH.toNat) :
    exitReserveWithin source epochs ≤ exitReserveBoundWithin config preset fork T epochs +
      epochs * max 1 (cohortCap config source.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat + R * exitCountWithin source epochs +
      (if .pq ≤ fork then (capMaxAt preset fork).toNat + epochs * exitCapAt config preset T
        else 0) :=
  (Run.exitReserveWithin_le_tight genesis run electra separated caps order izarCap totals R rises
    epochs finite).trans (Nat.le_add_right _ _)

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
  -- A validator of the window has an exit, so it is in the registry.
  have due := (Finset.mem_filter.mp present).2
  cases found : source.validators.data[v.toNat]? with
  | none => simp [found] at due
  | some validator => exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1

/-- The pre-Electra churn grows with the registry. -/
theorem cohortCap_mono {small large : ℕ} (le : small ≤ large) :
    cohortCap config small ≤ cohortCap config large :=
  max_le_max_left _ (Nat.div_le_div_right le)

/-- A bound on every total of a run that keeps its bounds up to `epochsMax` epochs.

A total is at least one increment, and otherwise at most the sum of the effective balances.

That sum keeps its start, or the hysteresis ratio of the bound on the supply at `epochsMax`. -/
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

/-- The tight bound on the near exit reserve, read from the bounds of a run from its start.

It is `Run.exitReserveWithin_le_of_runBounded` without its PQ term.

`T` is `runTotalBound` at `epochsMax`:

the largest of one increment, the start of the effective balances, and one more term.

That term is the hysteresis ratio of the bound on the supply at `epochsMax`.

It bounds every total of the run from Electra on.

The registry is at most the bound on its load, which also bounds the validators of the window.

So only the rise `R` stays an input. -/
theorem Run.exitReserveWithin_le_of_runBounded_tight {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩) (electra : .pectra ≤ fork)
    (separated : config.ForkEpochsSeparated) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
  have main := Run.exitReserveWithin_le_tight genesis run electra separated conditions.caps order
    izarCap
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

/-- The bound on the near exit reserve, read from the bounds of a run from its start.

`T` is `runTotalBound` at `epochsMax`.

It is the largest of one increment, the start of the effective balances, and a hysteresis ratio.

The ratio is that of the bound on the supply at `epochsMax`.

`T` bounds every total of the run from Electra on.

The registry is at most the bound on its load, which also bounds the validators of the window.

So only the rise `R` stays an input. -/
theorem Run.exitReserveWithin_le_of_runBounded {g : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨fork, source⟩) (electra : .pectra ≤ fork)
    (separated : config.ForkEpochsSeparated) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
      exitReserveBoundWithin config preset fork
          (UInt64.ofNat (runTotalBound preset start budget epochsMax)) epochs +
        epochs * max 1 (cohortCap config start.load) * preset.MAX_EFFECTIVE_BALANCE.toNat +
          R * start.load +
      (if .pq ≤ fork then (capMaxAt preset fork).toNat +
          epochs * exitCapAt config preset
            (UInt64.ofNat (runTotalBound preset start budget epochsMax))
        else 0) := by
  exact (Run.exitReserveWithin_le_of_runBounded_tight genesis run electra separated order izarCap
    conditions bounded R rises epochs finite).trans (Nat.le_add_right _ _)

/-- A queue trace that starts within `cap` and reads rates within `cap` leaves at most `cap`. -/
theorem _root_.EthLib.Consensus.DirectSafety.DepartureQueueTrace.left_le_cap
    {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (cap : ℕ)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) (start : available.toNat ≤ cap) :
    left.toNat ≤ cap := by
  by_cases moved : earliest.toNat < epoch.toNat
  · exact trace.left_le_of_moved cap rates moved
  · exact (trace.left_le_of_kept (Nat.le_of_not_lt moved)).trans start

/-- **The queues that the first PQ state inherits carry at most one epoch of a pre-PQ churn.**

Take a run from genesis to a state `x` from Electra and before PQ, and a step to a PQ state `p`.

`T` bounds the total of every state of the run from Electra on.

Then each queue at `p` carries at most its churn at `T`: the largest churn read before PQ.

The Electra upgrade opens each queue at its churn (`crossing_queueCarry`).

A booking that moves a queue's epoch leaves less than its rate, and one that keeps it spends.

The upgrade to PQ copies both queues. -/
theorem Run.upgradeCarries_le {g x p : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (order : ExitChurnOrder config)
    -- The upgrade to Electra and the upgrade to Izar are due at different slots.
    (separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH)
    (toX : Run config checks g x) (electra : .pectra ≤ x.fork) (_early : x.fork < .pq)
    (step : Step config checks x p) (pq : .pq ≤ p.fork) {T : Gwei}
    (totals : ∀ {u : ForkedBeaconState preset} (pre : Run config checks g u)
      (post : Run config checks u x), pre.append post = toX → .pectra ≤ u.fork →
        ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat) :
    let ep : .pectra ≤ p.fork := Nat.le_trans (by decide) pq
    (p.state.exitBalanceToConsume ep).toNat ≤ exitCapAt config preset T ∧
      (p.state.consolidationBalanceToConsume ep).toNat ≤ consolidationCapAt config preset T := by
  intro ep
  have gBefore : g.fork < .pectra := Nat.lt_of_lt_of_le genesis.before (by decide)
  obtain ⟨u, xE, head, crossing, rest, uBefore, xElectra, split⟩ :=
    split_electra_crossing toX gBefore electra
  have xIzar : xE.fork < .izar := crossing_before_izar crossing uBefore separate
  -- The Electra upgrade opens each queue with at most its churn.
  have xETotals : ∀ total, getTotalActiveBalance xE.state = .ok total → total.toNat ≤ T.toNat :=
    totals (head.snoc crossing) rest split xElectra
  obtain ⟨balance, exit, balanceOk, exitOk, exitCarry, consolidationCarry⟩ :=
    crossing_queueCarry crossing uBefore xElectra xIzar
  have exitLe : exit.toNat ≤ balance.toNat := by
    have read := exitOk
    simp only [getActivationExitChurnLimit, balanceOk, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at read
    obtain ⟨_, same, rfl⟩ := read
    cases same
    rw [UInt64.toNat_min]
    exact Nat.min_le_right _ _
  have exitStart : (xE.state.exitBalanceToConsume xElectra).toNat ≤ exitCapAt config preset T :=
    exitCarry.trans (exitLe.trans (balanceChurn_le order xETotals balanceOk))
  have consolidationStart : (xE.state.consolidationBalanceToConsume xElectra).toNat ≤
      consolidationCapAt config preset T :=
    consolidationCarry.trans (consolidationShare_le order xETotals balanceOk exitOk)
  -- Every step of the run from `xE` to `p` reads a state of the run to `x`.
  have restIn {a b : ForkedBeaconState preset} {s : Step config checks a b}
      (member : rest.Contains s) : toX.Contains s := by
    rw [← split]; exact (Run.contains_append _ _ _).mpr (.inr member)
  have inputs {a b : ForkedBeaconState preset} {s : Step config checks a b}
      (member : (rest.snoc step).Contains s) :
      ∃ (pre : Run config checks g a) (post : Run config checks a x), pre.append post = toX ∧
        .pectra ≤ a.fork := by
    cases member with
    | last => exact ⟨toX, .nil, rfl, electra⟩
    | earlier member =>
      obtain ⟨pre, post, same⟩ := input_split (restIn member)
      obtain ⟨preRest, -, -⟩ := rest.contains_split _ member
      exact ⟨pre, post, same, Nat.le_trans xElectra (fork_le_of_chainSteps preRest.chainSteps)⟩
  obtain ⟨exitsBefore, exitsAfter, consolidations, -, exitCases, consolidationTrace, exitRates,
      consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seatsLowered (rest.snoc step) xElectra
      (consolidationCapAt config preset T) (exitCapAt config preset T)
      (fun _ member => by
        obtain ⟨pre, -, -, -⟩ := inputs member
        exact (Run.invariant genesis.invariant pre).registryIndexable)
      (fun _ member _ computed => by
        obtain ⟨pre, post, same, late⟩ := inputs member
        exact exitChurnLimit_le_exitCapAt order (totals pre post same late) computed)
      (fun _ member late _ computed => by
        obtain ⟨pre, post, same, -⟩ := inputs member
        exact consolidationChurnLimit_le_capAt order (totals pre post same late) computed)
  refine ⟨?_, consolidationTrace.left_le_cap _ (fun call member => by
    obtain ⟨y, inY, rfl⟩ := List.mem_map.mp member
    exact consolidationRates y inY) consolidationStart⟩
  -- The run crosses Izar, so the exit queue is traced through the upgrade.
  obtain ⟨-, -, pre, post, -, beforeTrace, -, carried, afterTrace⟩ :=
    exitCases.resolve_left fun ⟨notCrossed, _⟩ => notCrossed ⟨xIzar, Nat.le_trans (by decide) pq⟩
  have rates (called : List (IndexedDepartureCall preset config))
      (sub : ∀ y ∈ called, y ∈ exitsBefore ++ exitsAfter) :
      ∀ call ∈ called.map (·.call), call.rate.toNat ≤ exitCapAt config preset T := by
    intro call member
    obtain ⟨y, inY, rfl⟩ := List.mem_map.mp member
    exact exitRates y (sub y inY)
  have atPre := beforeTrace.left_le_cap _
    (rates exitsBefore fun y inY => List.mem_append_left _ inY) exitStart
  exact afterTrace.left_le_cap _ (rates exitsAfter fun y inY => List.mem_append_right _ inY)
    (by rw [carried]; exact atPre)

/-- **`Run.upgradeCarries_le` without `electra`, when Electra starts before PQ.**

`ForkEpochsSeparated` and two slots an epoch put a reached Electra before PQ.

Then the step that reaches PQ does not reach Electra (`crossing_before_izar`).

So `x` is from Electra. -/
theorem Run.upgradeCarries_le_of_separated {g x p : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (order : ExitChurnOrder config)
    (separated : config.ForkEpochsSeparated) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toX : Run config checks g x) (early : x.fork < .pq)
    (step : Step config checks x p) (pq : .pq ≤ p.fork) {T : Gwei}
    (totals : ∀ {u : ForkedBeaconState preset} (pre : Run config checks g u)
      (post : Run config checks u x), pre.append post = toX → .pectra ≤ u.fork →
        ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat) :
    let ep : .pectra ≤ p.fork := Nat.le_trans (by decide) pq
    (p.state.exitBalanceToConsume ep).toNat ≤ exitCapAt config preset T ∧
      (p.state.consolidationBalanceToConsume ep).toNat ≤ consolidationCapAt config preset T := by
  -- `p` is from Electra, and with two slots an epoch no slot is at the far future epoch.
  --
  -- So Electra's epoch is below the far future, and `ForkEpochsSeparated` puts it before Izar.
  have separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH := by
    rcases separated.2.1 with lt | far
    · exact lt
    · have reached := reachable_electra_epoch (toX.snoc step) genesis
        (Nat.le_trans (by decide) pq)
      have below := getCurrentEpoch_succ_lt_farFuture twoSlots p.state
      rw [far] at reached
      omega
  -- A step from before Electra ends before PQ, so `x` is from Electra.
  have electra : .pectra ≤ x.fork := Nat.le_of_not_lt fun before =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
      (Nat.lt_trans (crossing_before_izar step before separate) (by decide)) pq)
  exact Run.upgradeCarries_le genesis order separate toX electra early step pq totals

/-- **`Run.upgradeCarries_le` with no `electra` premise.**

A successful step into PQ starts at Heze (`Step.hegota_le_of_pq`), so `x` is from Electra. -/
theorem Run.upgradeCarries_le_of_run {g x p : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (order : ExitChurnOrder config)
    (separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH)
    (toX : Run config checks g x) (early : x.fork < .pq)
    (step : Step config checks x p) (pq : .pq ≤ p.fork) {T : Gwei}
    (totals : ∀ {u : ForkedBeaconState preset} (pre : Run config checks g u)
      (post : Run config checks u x), pre.append post = toX → .pectra ≤ u.fork →
        ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat) :
    let ep : .pectra ≤ p.fork := Nat.le_trans (by decide) pq
    (p.state.exitBalanceToConsume ep).toNat ≤ exitCapAt config preset T ∧
      (p.state.consolidationBalanceToConsume ep).toNat ≤ consolidationCapAt config preset T :=
  Run.upgradeCarries_le genesis order separate toX
    (Nat.le_trans (by decide) (step.hegota_le_of_pq early pq)) early step pq totals

end Bound
