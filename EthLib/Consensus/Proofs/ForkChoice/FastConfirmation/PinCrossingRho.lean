module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCrossingCount

/-!
# The per-source rise at each crossing, from balance bounds

A step's end rise of a key is at most its effective balance after the step less the one before.

So a floor `L` before each crossing and a ceiling `U` after it bound each booked source's rise.

That is `ρ = U − L` in `Nat`, which is `0` when `U ≤ L`. `L` need not be a protocol floor.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A step's end rise of a key is at most its effective balance after the step less before. -/
theorem _root_.EthLib.Consensus.Step.keyEndRise_le_sub {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (i : ℕ) :
    step.keyEndRise i ≤ effectiveAt y i - effectiveAt x i := by
  cases step with
  | slot _ =>
    simp only [Step.keyEndRise]
    split <;> omega
  | block _ _ _ _ => simp [Step.keyEndRise]

/-- **A floor `L` before a step and a ceiling `U` after it bound the step's rise by `U − L`.** -/
theorem _root_.EthLib.Consensus.Step.keyEndRise_le_of_bounds {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {i L U : ℕ} (floor : L ≤ effectiveAt x i)
    (ceiling : effectiveAt y i ≤ U) : step.keyEndRise i ≤ U - L := by
  have := step.keyEndRise_le_sub i
  omega

/-- **With `U ≤ L`, the step adds no end rise.** -/
theorem _root_.EthLib.Consensus.Step.keyEndRise_eq_zero_of_bounds {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {i L U : ℕ} (floor : L ≤ effectiveAt x i)
    (ceiling : effectiveAt y i ≤ U) (low : U ≤ L) : step.keyEndRise i = 0 := by
  have := step.keyEndRise_le_of_bounds floor ceiling
  omega

/-- **From PQ, the pin's charged inflow fits its budgets with `ρ = U − L` and `n = S.card`.**

Each booked source is at least `L` before each crossing and at most `U` after it. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_card_bound_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E n L U : ℕ} (bookedBudget : stake booked S ≤ B)
    (bounds : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        L ≤ effectiveAt mid v.toNat ∧ effectiveAt after v.toNat ≤ U)
    (count : S.card ≤ n)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * (n * (U - L)) + E :=
  run.pinConsolidationInflow_le_card_budgets pq call charged inflow bookedBudget
    (fun pre step post split crossing v member =>
      have held := bounds pre step post split crossing v member
      step.keyEndRise_le_of_bounds held.1 held.2)
    count excessBudget

/-- **From PQ, the pin's charged inflow fits its budgets with `ρ = U − L` and `n = B / p`.** -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_price_bound_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E p L U : ℕ} (bookedBudget : stake booked S ≤ B) (positive : 0 < p)
    (price : ∀ v ∈ S, p ≤ booked v)
    (bounds : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        L ≤ effectiveAt mid v.toNat ∧ effectiveAt after v.toNat ≤ U)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * (B / p * (U - L)) +
        E :=
  run.pinConsolidationInflow_le_price_budgets pq call charged inflow bookedBudget positive price
    (fun pre step post split crossing v member =>
      have held := bounds pre step post split crossing v member
      step.keyEndRise_le_of_bounds held.1 held.2)
    excessBudget

end EthLib.Consensus.Models.Network
