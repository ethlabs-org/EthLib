module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPostChargeRise
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBookedResidualBudget

/-!
# Each booked source's rise, counted from its own booking

`PinPostBooked` names a charge for each source, at its booked price.

That charge splits the run at its booking step (`Run.departureCharge_suffix_rise`).

The rise of the source over that suffix bounds its residual in place of the whole run's rise.

Summed over the sources, it is at most the sum of the whole run's rises.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A source's booked charge, with the run split at its booking step and the suffix's rise `r`. -/
theorem _root_.EthLib.Consensus.Run.exists_postBookedRise
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) {v : ValidatorIndex} (member : v ∈ S) :
    ∃ r : ℕ, ∃ charge ∈ run.departureCharges, charge.index = v.toNat ∧ charge.amount = booked v ∧
      ∃ (mid after : ForkedBeaconState preset) (pre : Run config checks ⟨fork, split⟩ mid)
        (step : Step config checks mid after) (post : Run config checks after ⟨fork, fin⟩),
        run = pre.append ((Run.nil.snoc step).append post) ∧ charge ∈ step.departureCharges ∧
        effectiveAt mid v.toNat = booked v ∧
        r = ((Run.nil.snoc step).append post).keyEndRise v.toNat := by
  obtain ⟨charge, member', index, amount⟩ := charged v member
  obtain ⟨mid, after, pre, step, post, split', charged', price, -⟩ :=
    run.departureCharge_suffix_rise charge member'
  exact ⟨_, charge, member', index, amount, mid, after, pre, step, post, split', charged',
    by rw [← index, price, amount], rfl⟩

open Classical in
/-- Each booked source's end rises over the suffix from its booking step; `0` outside `S`. -/
noncomputable def _root_.EthLib.Consensus.Run.postBookedRise
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) (v : ValidatorIndex) : ℕ :=
  if member : v ∈ S then Classical.choose (run.exists_postBookedRise charged member) else 0

/-- **From PQ, a booked source rises above its price by at most its suffix's rise.**

Its suffix's rise is at most the whole run's rise of the same key. -/
theorem _root_.EthLib.Consensus.Run.postBookedRise_bounds
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) {v : ValidatorIndex} (member : v ∈ S) :
    balanceAt fin v.toNat - booked v ≤ run.postBookedRise charged v ∧
      run.postBookedRise charged v ≤ run.keyEndRise v.toNat := by
  have spec := Classical.choose_spec (run.exists_postBookedRise charged member)
  obtain ⟨charge, member', index, amount, mid, after, pre, step, post, split', charged', price,
    rise⟩ := spec
  have value : run.postBookedRise charged v =
      ((Run.nil.snoc step).append post).keyEndRise v.toNat := by
    unfold Run.postBookedRise
    simp only [member, ↓reduceDIte]
    exact rise
  rw [value]
  constructor
  · -- The suffix's rise bounds the gap from the price at the step's input, `mid`.
    have suffix : ((Run.nil.snoc step).append post).keyEndRise v.toNat ≥
        effectiveAt ⟨fork, fin⟩ v.toNat - effectiveAt mid v.toNat := by
      have midPq : .pq ≤ mid.fork :=
        Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      exact ((Run.nil.snoc step).append post).effectiveAt_sub_le_keyEndRise midPq v.toNat
    have same : effectiveAt ⟨fork, fin⟩ v.toNat = balanceAt fin v.toNat := rfl
    omega
  · -- The whole run's rise is the prefix's plus the suffix's.
    have whole := Run.keyEndRise_append pre ((Run.nil.snoc step).append post) v.toNat
    rw [← split'] at whole
    omega

/-- **From PQ, the summed residual splits into suffix rises and capped excess.**

It is `Run.pinInflowResidual_le_rise_add_excess` with each source's rise over its own suffix. -/
theorem _root_.EthLib.Consensus.Run.pinInflowResidual_le_postBookedRise_add_excess
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) :
    ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v) ≤
      ∑ v ∈ S, run.postBookedRise charged v +
        ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
            balanceAt fin v.toNat)
          ((((fin.validators.data[v.toNat]?).map fun w =>
              (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
            balanceAt fin v.toNat) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have rise := (run.postBookedRise_bounds pq charged member).1
  have mass : pinInflowMass fin v.toNat = min (max (balanceAt fin v.toNat)
      (((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0))
      (((fin.validators.data[v.toNat]?).map fun w =>
        (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) := rfl
  rw [mass]
  omega

/-- **From PQ, the summed suffix rises are at most the whole run's rises of the same keys.** -/
theorem _root_.EthLib.Consensus.Run.sum_postBookedRise_le_keyEndRise
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) :
    ∑ v ∈ S, run.postBookedRise charged v ≤ ∑ v ∈ S, run.keyEndRise v.toNat :=
  Finset.sum_le_sum fun _ member => (run.postBookedRise_bounds pq charged member).2

/-- **From PQ, the pin's charged inflow fits three budgets, with rises counted from bookings.**

It is `Run.pinConsolidationInflow_le_budgets` with `R` bounding the summed suffix rises. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_suffix_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B R E : ℕ} (bookedBudget : stake booked S ≤ B)
    (riseBudget : ∑ v ∈ S, run.postBookedRise charged v ≤ R)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤ B + R + E := by
  have residual := run.pinInflowResidual_le_postBookedRise_add_excess pq charged
  omega

end EthLib.Consensus.Models.Network
