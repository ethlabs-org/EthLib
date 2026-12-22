module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBookedRiseByStep

/-!
# The booked sources' step rises, per epoch crossed

A step's end rise is `0` unless it is a slot step that crosses an epoch.

So the masked step sum of `Run.bookedRiseByStep` adds only at the run's epoch crossings.

A run crosses at most `epoch(fin) − epoch(split)` epochs, one or more at each crossing.

With a bound `r` on the masked sum of each crossing step, the whole sum is at most that many `r`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A step that crosses no epoch adds no end rise. -/
private theorem Step.keyEndRise_eq_zero {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (same : ¬getCurrentEpoch x.state < getCurrentEpoch y.state)
    (i : ℕ) : step.keyEndRise i = 0 := by
  cases step <;> simp [Step.keyEndRise, same]

/-- **The masked step sum is at most `r` per epoch the run crosses.**

`r` bounds the masked sum of each step that crosses an epoch, at each exact place in the run.

Those are slot steps; blocks and slots inside an epoch add nothing and need no bound.

The run may cross no epoch, and then the sum is `0`. Nothing here establishes `r`. -/
theorem _root_.EthLib.Consensus.Run.bookedRiseByStep_le_epochs_mul
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (S : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) (r : ℕ)
    (local_ : ∀ {mid after : ForkedBeaconState preset} (pre : Run config checks x mid)
      (step : Step config checks mid after) (post : Run config checks after y),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∑ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ r) :
    run.bookedRiseByStep S booked ≤
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * r := by
  induction run with
  | nil => simp [Run.bookedRiseByStep]
  | @snoc middle last pre step ih =>
    -- The steps of `pre` sit at the same places of the longer run.
    have inner := ih fun p s q split crossing =>
      local_ p s (q.snoc step) (by rw [split]; rfl) crossing
    have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have toLast := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    simp only [Run.bookedRiseByStep]
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · -- A crossing adds at most `r`, and moves the epoch on by at least one.
      have here := local_ pre step .nil rfl crossing
      have more := UInt64.lt_iff_toNat_lt.mp crossing
      have scaled := Nat.mul_le_mul_right r (show
        (getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat + 1 ≤
          (getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat by omega)
      rw [Nat.add_mul, Nat.one_mul] at scaled
      omega
    · -- Any other step adds nothing.
      have zero : ∑ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
          step.keyEndRise v.toNat = 0 :=
        Finset.sum_eq_zero fun v _ => Step.keyEndRise_eq_zero step crossing v.toNat
      have scaled := Nat.mul_le_mul_right r (show
        (getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat ≤
          (getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat by omega)
      omega

/-- **A run within one epoch adds no masked step rise.** -/
theorem _root_.EthLib.Consensus.Run.bookedRiseByStep_eq_zero_of_same_epoch
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (S : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    run.bookedRiseByStep S booked = 0 := by
  -- No step of the run crosses an epoch, so the per-crossing bound `0` holds vacuously.
  have bound := run.bookedRiseByStep_le_epochs_mul S booked 0 fun pre step post split crossing => by
    have toMid := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (pre.snoc step).chainSteps)
    have fromAfter := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    have up := UInt64.lt_iff_toNat_lt.mp crossing
    have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    rw [same] at fromAfter
    omega
  omega

/-- **From PQ, the pin's charged inflow fits its budgets, with rises bounded per epoch crossed.**

It is `Run.pinConsolidationInflow_le_step_budgets` with `R = (epoch(fin) − epoch(split)) · r`. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_epoch_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E r : ℕ} (bookedBudget : stake booked S ≤ B)
    (local_ : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∑ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ r)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * r + E :=
  run.pinConsolidationInflow_le_step_budgets pq call charged inflow bookedBudget
    (run.bookedRiseByStep_le_epochs_mul S booked r local_) excessBudget

end EthLib.Consensus.Models.Network
