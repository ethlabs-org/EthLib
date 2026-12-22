module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBookedCappedResidual

/-!
# The pin's charged inflow, split into three budgets

The residual of each booked source is at most its end rises and its capped actual excess.

Neither term reads the booked price, so the summed residual splits into two sums.

With the booked stake, they bound the inflow by three budgets on the same set of sources.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **From PQ, the summed residual of the booked sources splits into rises and capped excess.**

The rises are the run's end rises of each key.

The excess is `min(actual − balanceAt, cap − balanceAt)`.

Neither sum reads the booked prices. -/
theorem _root_.EthLib.Consensus.Run.pinInflowResidual_le_rise_add_excess
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) :
    ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v) ≤
      ∑ v ∈ S, run.keyEndRise v.toNat +
        ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
            balanceAt fin v.toNat)
          ((((fin.validators.data[v.toNat]?).map fun w =>
              (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
            balanceAt fin v.toNat) := by
  rw [← Finset.sum_add_distrib]
  -- Each residual is at most its second bound, which does not read the price.
  refine Finset.sum_le_sum fun v member => ?_
  exact Nat.le_trans ((run.pinInflowMass_sub_booked_le_capped pq charged).1 v member)
    (min_le_right _ _)

/-- **From PQ, the pin's charged inflow fits three budgets on the same sources.**

`inflow` is the inequality of `Run.pinChargedSpend_carryExcess_le`, for the same `S` and `booked`.

`B` bounds the booked stake, `R` the end rises and `E` the capped actual excess. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B R E : ℕ} (bookedBudget : stake booked S ≤ B)
    (riseBudget : ∑ v ∈ S, run.keyEndRise v.toNat ≤ R)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤ B + R + E := by
  have residual := run.pinInflowResidual_le_rise_add_excess pq charged
  omega

end EthLib.Consensus.Models.Network
