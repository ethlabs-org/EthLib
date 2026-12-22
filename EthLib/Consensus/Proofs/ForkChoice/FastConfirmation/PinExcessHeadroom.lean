module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBookedRisePerEpoch

/-!
# The pin's capped excess, bounded by the sources' cap headroom

The inflow budgets charge each source `min(actual − balanceAt, cap − balanceAt)` at `fin`.

That is at most the source's cap headroom, `cap − balanceAt`, which reads no actual balance.

A source at or above its cap has no headroom, so when every source is, the excess is `0`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The withdrawal cap that `pinInflowMass` reads at a position, with `getD 0`. -/
def pinInflowCap (state : BeaconState preset fork) (i : ℕ) : ℕ :=
  ((state.validators.data[i]?).map fun w =>
    (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0

/-- **The sources' capped excess is at most their summed cap headroom.** -/
theorem pinExcess_le_headroom (fin : BeaconState preset fork) (S : Finset ValidatorIndex) :
    ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤
      ∑ v ∈ S, (pinInflowCap fin v.toNat - balanceAt fin v.toNat) :=
  Finset.sum_le_sum fun _ _ => min_le_right _ _

/-- **With every source at or above its cap, the headroom and the capped excess are `0`.** -/
theorem pinExcess_eq_zero_of_capped (fin : BeaconState preset fork) (S : Finset ValidatorIndex)
    (capped : ∀ v ∈ S, pinInflowCap fin v.toNat ≤ balanceAt fin v.toNat) :
    ∑ v ∈ S, (pinInflowCap fin v.toNat - balanceAt fin v.toNat) = 0 ∧
      ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
            balanceAt fin v.toNat)
          ((((fin.validators.data[v.toNat]?).map fun w =>
              (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
            balanceAt fin v.toNat) = 0 := by
  have headroom : ∑ v ∈ S, (pinInflowCap fin v.toNat - balanceAt fin v.toNat) = 0 :=
    Finset.sum_eq_zero fun v member => Nat.sub_eq_zero_of_le (capped v member)
  exact ⟨headroom, Nat.eq_zero_of_le_zero (headroom ▸ pinExcess_le_headroom fin S)⟩

/-- **From PQ, the pin's charged inflow fits its budgets, with `E` the sources' cap headroom.**

It is `Run.pinConsolidationInflow_le_epoch_budgets` with the excess budget discharged. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_headroom_budgets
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
        ∑ v ∈ S, (pinInflowCap fin v.toNat - balanceAt fin v.toNat) :=
  run.pinConsolidationInflow_le_epoch_budgets pq call charged inflow bookedBudget local_
    (pinExcess_le_headroom fin S)

end EthLib.Consensus.Models.Network
