module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinExcessHeadroom

/-!
# The pin's capped excess, bounded by both its sums

Each source's capped excess is the smaller of its actual excess and its cap headroom.

So the summed excess is at most the smaller of the two sums.

It is `0` for a mixed set: each source is at or above its cap, or has no actual excess.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The summed capped excess is at most the smaller of the summed actual excess and headroom.** -/
theorem pinExcess_le_min (fin : BeaconState preset fork) (S : Finset ValidatorIndex) :
    ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤
      min (∑ v ∈ S, ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat))
        (∑ v ∈ S, (pinInflowCap fin v.toNat - balanceAt fin v.toNat)) :=
  le_min (Finset.sum_le_sum fun _ _ => min_le_left _ _) (pinExcess_le_headroom fin S)

/-- **For a mixed set the capped excess is `0`.**

Each source is at or above its cap, or its actual balance is at most its effective balance. -/
theorem pinExcess_eq_zero_of_mixed (fin : BeaconState preset fork) (S : Finset ValidatorIndex)
    (mixed : ∀ v ∈ S, pinInflowCap fin v.toNat ≤ balanceAt fin v.toNat ∨
      ((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0 ≤ balanceAt fin v.toNat) :
    ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) = 0 := by
  refine Finset.sum_eq_zero fun v member => ?_
  have cap : pinInflowCap fin v.toNat = ((fin.validators.data[v.toNat]?).map fun w =>
      (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0 := rfl
  rcases mixed v member with capped | flat
  · rw [cap] at capped
    omega
  · omega

/-- **From PQ, the pin's charged inflow fits its budgets, with `E` the smaller sum.**

It is `Run.pinConsolidationInflow_le_epoch_budgets` with the excess budget discharged. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_min_excess_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B r : ℕ} (bookedBudget : stake booked S ≤ B)
    (local_ : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∑ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ r) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * r +
        min (∑ v ∈ S, ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
            balanceAt fin v.toNat))
          (∑ v ∈ S, (pinInflowCap fin v.toNat - balanceAt fin v.toNat)) :=
  run.pinConsolidationInflow_le_epoch_budgets pq call charged inflow bookedBudget local_
    (pinExcess_le_min fin S)

end EthLib.Consensus.Models.Network
