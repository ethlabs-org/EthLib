module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCrossingRise

/-!
# The count of booked sources at each crossing

`Run.pinConsolidationInflow_le_count_budgets` bounds the booked sources at each crossing by `n`.

They are a subset of `S`, so `S.card` bounds them.

If each booked price is at least `p > 0` and their stake at most `B`, then `B / p` bounds them too.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **Any part of `S` holds at most `B / p` sources, when each costs at least `p` and all `B`.** -/
theorem card_filter_le_div {S : Finset ValidatorIndex} (booked : ValidatorIndex → ℕ)
    (keep : ValidatorIndex → Prop) [DecidablePred keep] {p B : ℕ} (positive : 0 < p)
    (price : ∀ v ∈ S, p ≤ booked v) (budget : stake booked S ≤ B) :
    (S.filter keep).card ≤ B / p := by
  rw [Nat.le_div_iff_mul_le positive]
  -- Each kept source costs at least `p`, and the kept ones cost at most all of `S`.
  have kept := Finset.card_nsmul_le_sum (S.filter keep) booked p
    fun v member => price v (Finset.mem_filter.mp member).1
  rw [smul_eq_mul] at kept
  exact kept.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset keep S)).trans budget)

/-- **From PQ, the pin's charged inflow fits its budgets with `n = S.card` booked sources.** -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_card_budgets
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
    (count : S.card ≤ n)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * (n * ρ) + E :=
  -- The booked sources at a crossing are a subset of `S`.
  run.pinConsolidationInflow_le_count_budgets pq call charged inflow bookedBudget rise
    (fun _ _ _ _ _ => (Finset.card_filter_le _ _).trans count) excessBudget

/-- **From PQ, the pin's charged inflow fits its budgets with `n = B / p` booked sources.**

Each source's booked price is at least `p > 0`, and their booked stake at most `B`. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_price_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E p ρ : ℕ} (bookedBudget : stake booked S ≤ B) (positive : 0 < p)
    (price : ∀ v ∈ S, p ≤ booked v)
    (rise : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ ρ)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * (B / p * ρ) + E :=
  run.pinConsolidationInflow_le_count_budgets pq call charged inflow bookedBudget rise
    (fun _ _ _ _ _ => card_filter_le_div booked _ positive price bookedBudget) excessBudget

end EthLib.Consensus.Models.Network
