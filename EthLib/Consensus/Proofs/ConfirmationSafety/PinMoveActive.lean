module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveDebit
public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveDue

/-!
# The floor on the active stake in the window

`pinFloor` is half of the steady stake in `fin`, if the window leaves at least that half.

Each epoch end charges votes at the active stake before it.

So the floor follows end by end: the stake is at least the floor before the first end.

What the steady validators can lose at the ends so far keeps it there before the next one.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Two amounts of each step add up along a run. -/
theorem runSum_add (f h k : {x y : ForkedBeaconState preset} → Step config checks x y → ℕ)
    (same : ∀ {x y : ForkedBeaconState preset} (step : Step config checks x y),
      f step + h step = k step) {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    runSum f run + runSum h run = runSum k run := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    simp only [runSum]
    have := same step
    omega

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- A validator active in `fin`'s epoch or later can't withdraw in the window. -/
theorem present_of_active (setup : Setup history state) {i : ℕ} {t : Epoch}
    (low : (getCurrentEpoch fin).toNat ≤ t.toNat)
    (high : t.toNat ≤ (getCurrentEpoch state).toNat + 1)
    (active : isActiveAt fin t i = true) :
    Present config ⟨.pq, fin⟩ i ((getCurrentEpoch state).toNat + 1) := by
  have seed := setup.seedReach
  have delay := setup.delayReach
  refine ⟨t, ?_, active, by omega⟩
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := t.toNat_lt
  dsimp only
  omega

/-- A validator in the registry of `fin` has an index of 64 bits. -/
theorem Setup.small (setup : Setup history state) {i : ℕ}
    (inside : i < fin.validators.data.size) : i < 2 ^ 64 :=
  Nat.lt_of_lt_of_le inside (setup.indexable .nil)

/-- A steady validator is in the registry, active, unslashed and without an exit. -/
theorem steady_facts {i : ℕ} (steady : i ∈ pinSteady fin) :
    isActiveAt fin (getCurrentEpoch fin) i = true ∧ ∃ v, fin.validators.data[i]? = some v ∧
      v.slashed = false ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
  simp only [pinSteady, Finset.mem_filter, Bool.and_eq_true] at steady
  obtain ⟨-, active, flags⟩ := steady
  refine ⟨active, ?_⟩
  cases found : fin.validators.data[i]? with
  | none => simp [found] at flags
  | some v =>
    refine ⟨v, rfl, ?_⟩
    simpa [found] using flags

/-- What a present validator loses up to the call's epoch, slashings aside. -/
theorem losses_le (setup : Setup history state) {y : ForkedBeaconState preset}
    -- A run from `fin` ends at `y`.
    (run : Run config checks ⟨.pq, fin⟩ y) {i T ends : ℕ}
    -- The validator is in the registry of `fin`.
    (inside : i < fin.validators.data.size)
    -- The run has at most three epoch ends.
    (deep : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + 3)
    -- It has at most `ends` of them.
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + ends)
    -- It ends no later than the call's epoch.
    (early : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch state).toNat)
    -- The base reward reads at least `T` before each epoch end.
    (active : ∀ {m : ForkedBeaconState preset} (_pre : Run config checks ⟨.pq, fin⟩ m)
      (_rest : Run config checks m y), getCurrentEpoch m.state < getCurrentEpoch y.state →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat) :
    -- The losses are within its own votes and the withdrawals due.
    runSum (stepLoss i) run ≤
      pinOwnLoss config (Nat.le_refl _) fin T ends i + pinDueByCall state fin i := by
  rw [← runSum_add (stepMissed i) (stepPaid i) (stepLoss i) (stepMissed_add_stepPaid i) run]
  exact Nat.add_le_add (own_votes setup run inside short (Apart.of_short deep) active).2
    (paid_le_due setup run early (setup.small inside))

/-- **A present, unslashed validator keeps its low balance up to the call's epoch.** -/
theorem low_of_present (setup : Setup history state) {m : ForkedBeaconState preset}
    -- A run from `fin` ends at `m`.
    (run : Run config checks ⟨.pq, fin⟩ m) {i T : ℕ} {v : Validator}
    -- `fin` shows the validator unslashed.
    (found : fin.validators.data[i]? = some v) (clean : v.slashed = false)
    -- It can't withdraw in the window.
    (present : Present config ⟨.pq, fin⟩ i ((getCurrentEpoch state).toNat + 1))
    -- The run ends no later than the call's epoch.
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat)
    -- The base reward reads at least `T` before each epoch end.
    (active : ∀ {k : ForkedBeaconState preset} (_pre : Run config checks ⟨.pq, fin⟩ k)
      (_rest : Run config checks k m), getCurrentEpoch k.state < getCurrentEpoch m.state →
      ∀ total, getBaseRewardTotal config k.state = .ok total → T ≤ total.toNat) :
    -- Its effective balance is at least its low balance.
    pinLowBalance config (Nat.le_refl _) state fin T i ≤ effectiveAt m i := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have shallow := setup.shallow
  obtain ⟨n, b, g1, l1, s1, q1, d1, t1, g', l', s', q', d', t', path, -, -, -, -, -, -, losses,
    -, -, debits, -⟩ := followed setup.genesis history run (Nat.le_refl _) setup.delays
      setup.twoSlots inside present (by omega)
      (setup.within m ⟨run⟩ early)
  have capped : effectiveAt ⟨.pq, fin⟩ i ≤ capAt ⟨.pq, fin⟩ i :=
    setup.effective_le_cap .nil inside
  have low := (path.low setup.bands.1 capped).2
  have lost := losses_le setup run inside (ends := 3) (by omega) (by omega) early active
  have taken := (debit_unslashed setup run (by omega) found clean).1
  have debit : runSum (stepDebit i) run ≤ capAt ⟨.pq, fin⟩ i /
      (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
    refine taken.trans ?_
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have effective : balanceAt fin i = effectiveAt ⟨.pq, fin⟩ i := rfl
  have cap : PinTerms.capAt ⟨.pq, fin⟩ i = capAt ⟨.pq, fin⟩ i := rfl
  unfold pinLowBalance
  rw [effective, cap]
  generalize capAt ⟨.pq, fin⟩ i / (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat =
    initial at debit ⊢
  omega

/-- **A steady validator keeps at least its low balance up to the call's epoch.** -/
theorem low_effective (setup : Setup history state) {m : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ m) {i T : ℕ} (steady : i ∈ pinSteady fin)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat)
    (active : ∀ {k : ForkedBeaconState preset} (_pre : Run config checks ⟨.pq, fin⟩ k)
      (_rest : Run config checks k m), getCurrentEpoch k.state < getCurrentEpoch m.state →
      ∀ total, getBaseRewardTotal config k.state = .ok total → T ≤ total.toNat) :
    pinLowBalance config (Nat.le_refl _) state fin T i ≤ effectiveAt m i := by
  obtain ⟨live, v, found, clean, -⟩ := steady_facts steady
  exact low_of_present setup run found clean
    (present_of_active setup (Nat.le_refl _) (by have := setup.call; omega) live) early active

/-- **Up to the call's epoch, the base reward reads at least the floor.** -/
theorem floor_le_total (setup : Setup history state) {m : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ m)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat) {total : Gwei}
    (based : getBaseRewardTotal config m.state = .ok total) :
    pinFloor config (Nat.le_refl _) state fin ≤ total.toNat := by
  unfold pinFloor
  dsimp only
  split
  swap
  · exact Nat.zero_le _
  rename_i enough
  set half := (∑ i ∈ pinSteady fin,
    min (balanceAt fin i) (actualBalanceAt ⟨.pq, fin⟩ i)) / 2
  induction count : (getCurrentEpoch m.state).toNat using Nat.strong_induction_on
    generalizing m total with
  | _ epoch ih =>
    have shallow := setup.shallow
    have seed := setup.seed
    have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
    dsimp only at fm
    have each : ∀ i ∈ pinSteady fin,
        pinLowBalance config (Nat.le_refl _) state fin half i ≤ effectiveAt m i := fun i steady =>
      low_effective setup run steady early fun pre _ lt total' based' => by
        have ltNat := UInt64.lt_iff_toNat_lt.mp lt
        exact ih _ (by omega) pre (by omega) based' rfl
    refine enough.trans ((Finset.sum_le_sum each).trans
      (active_le_total setup.bands.1 (Setup.pq run) based (pinSteady fin) fun i steady => ?_).2)
    -- A steady validator has no exit in `fin`, so it stays active in the window.
    obtain ⟨live, v, found, -, unset⟩ := steady_facts steady
    have fixed : getCurrentEpoch m.state ≤ activityFixedEpoch fin := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have := (getCurrentEpoch m.state).toNat_lt
      omega
    rw [activeKept_of_chainSteps_of_pq run.chainSteps (show Fork.izar ≤ Fork.pq by decide)
      _ fixed i]
    refine isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩
    obtain ⟨u, foundU, begun⟩ := isActiveAt_eq_true_iff.mp live
    obtain rfl : v = u := Option.some.inj (found.symm.trans foundU)
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at begun ⊢
    refine ⟨UInt64.le_trans begun.1 (UInt64.le_iff_toNat_le.mpr fm), ?_⟩
    rw [unset, UInt64.lt_iff_toNat_lt]
    have := getCurrentEpoch_succ_lt_farFuture setup.twoSlots m.state
    omega

end EthLib.Consensus.PinMove
