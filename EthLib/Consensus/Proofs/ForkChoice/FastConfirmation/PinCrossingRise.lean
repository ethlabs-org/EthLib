module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBookedRisePerEpoch

/-!
# The per-crossing bound of the booked sources' step rises

`Run.bookedRiseByStep_le_epochs_mul` takes a bound `r` on the masked sum at each epoch crossing.

At a crossing, that sum adds the step's rise of each source already booked.

So a bound `ρ` on each booked source's rise there and a bound `n` on their number give `r = n · ρ`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **At one crossing, the masked sum is at most the number of booked sources times `ρ`.** -/
theorem masked_sum_le_count_mul {x mid after : ForkedBeaconState preset}
    (pre : Run config checks x mid) (step : Step config checks mid after)
    (S : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ) {n ρ : ℕ}
    (rise : ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
      step.keyEndRise v.toNat ≤ ρ)
    (count : (S.filter (fun v => (pre.snoc step).bookedBy booked v = true)).card ≤ n) :
    ∑ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
      step.keyEndRise v.toNat ≤ n * ρ :=
  (Finset.sum_le_card_nsmul _ _ ρ rise).trans (by
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right ρ count)

/-- **The masked step sum is at most `n · ρ` per epoch the run crosses.**

At each crossing step, `ρ` bounds the step's rise of each booked source, and `n` their number.

Nothing here establishes `ρ` or `n`. -/
theorem _root_.EthLib.Consensus.Run.bookedRiseByStep_le_epochs_count_mul
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (S : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) (n ρ : ℕ)
    (rise : ∀ {mid after : ForkedBeaconState preset} (pre : Run config checks x mid)
      (step : Step config checks mid after) (post : Run config checks after y),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ ρ)
    (count : ∀ {mid after : ForkedBeaconState preset} (pre : Run config checks x mid)
      (step : Step config checks mid after) (post : Run config checks after y),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      (S.filter (fun v => (pre.snoc step).bookedBy booked v = true)).card ≤ n) :
    run.bookedRiseByStep S booked ≤
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * (n * ρ) :=
  run.bookedRiseByStep_le_epochs_mul S booked (n * ρ) fun pre step post split crossing =>
    masked_sum_le_count_mul pre step S booked (rise pre step post split crossing)
      (count pre step post split crossing)

/-- **From PQ, the pin's charged inflow fits its budgets, with `r = n · ρ` per epoch crossed.** -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_count_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E n ρ : ℕ} (bookedBudget : stake booked S ≤ B)
    (rise : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ ρ)
    (count : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      (S.filter (fun v => (pre.snoc step).bookedBy booked v = true)).card ≤ n)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * (n * ρ) + E :=
  run.pinConsolidationInflow_le_epoch_budgets pq call charged inflow bookedBudget
    (fun pre step post split crossing =>
      masked_sum_le_count_mul pre step S booked (rise pre step post split crossing)
        (count pre step post split crossing)) excessBudget

end EthLib.Consensus.Models.Network
