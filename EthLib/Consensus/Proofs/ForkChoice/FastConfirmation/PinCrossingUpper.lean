module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCrossingRho
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# The upper half of the crossing bounds, from the effective-balance cap

On a run from genesis, every validator's effective balance is at most the fork's `capMaxAt`.

A position past the registry reads `0`, which is below it too.

So the ceiling `U` of `Run.pinConsolidationInflow_le_card_bound_budgets` is `capMaxAt`.

The floor `L` stays a premise.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **A state reached from genesis reads at most `capMaxAt` at every position, `0` if absent.** -/
theorem effectiveAt_le_capMaxAt {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g x)
    (caps : CapOrder preset) (i : ℕ) : effectiveAt x i ≤ (capMaxAt preset x.fork).toNat := by
  unfold effectiveAt
  cases found : x.state.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp
      (run.effectiveBalance_capped genesis caps v (Array.mem_of_getElem? found))

/-- **From genesis, each crossing's output reads at most `capMaxAt` of the run's fork.**

The prefix through the step is reachable from genesis, and from PQ the fork stays the run's. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_crossing_le_capMaxAt
    {g : ForkedBeaconState preset} {split : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨fork, split⟩) (pq : .pq ≤ fork) (caps : CapOrder preset)
    {mid after : ForkedBeaconState preset} (pre : Run config checks ⟨fork, split⟩ mid)
    (step : Step config checks mid after) (i : ℕ) :
    effectiveAt after i ≤ (capMaxAt preset fork).toNat := by
  have reached := effectiveAt_le_capMaxAt genesis (history.append (pre.snoc step)) caps i
  have afterPq : .pq ≤ after.fork :=
    Nat.le_trans pq (fork_le_of_chainSteps (pre.snoc step).chainSteps)
  rw [capMaxAt_of_pq afterPq] at reached
  rw [capMaxAt_of_pq pq]
  exact reached

/-- **From genesis and PQ, the inflow fits its budgets with `U = capMaxAt` and `n` the count.**

Only the floor `L` before each crossing remains a premise. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_card_cap_budgets
    {g : ForkedBeaconState preset} {split fin : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨fork, split⟩) (caps : CapOrder preset)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E n L : ℕ} (bookedBudget : stake booked S ≤ B)
    (floor : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        L ≤ effectiveAt mid v.toNat)
    (count : S.card ≤ n)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) *
        (n * ((capMaxAt preset fork).toNat - L)) + E :=
  run.pinConsolidationInflow_le_card_bound_budgets pq call charged inflow bookedBudget
    (fun pre step post split crossing v member =>
      ⟨floor pre step post split crossing v member,
        Run.effectiveAt_crossing_le_capMaxAt genesis history pq caps pre step v.toNat⟩)
    count excessBudget

/-- **From genesis and PQ, the inflow fits its budgets with `U = capMaxAt` and `n = B / p`.** -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_price_cap_budgets
    {g : ForkedBeaconState preset} {split fin : BeaconState preset fork}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨fork, split⟩) (caps : CapOrder preset)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B E p L : ℕ} (bookedBudget : stake booked S ≤ B) (positive : 0 < p)
    (price : ∀ v ∈ S, p ≤ booked v)
    (floor : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∀ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        L ≤ effectiveAt mid v.toNat)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) *
        (B / p * ((capMaxAt preset fork).toNat - L)) + E :=
  run.pinConsolidationInflow_le_price_bound_budgets pq call charged inflow bookedBudget positive
    price
    (fun pre step post split crossing v member =>
      ⟨floor pre step post split crossing v member,
        Run.effectiveAt_crossing_le_capMaxAt genesis history pq caps pre step v.toNat⟩)
    excessBudget

end EthLib.Consensus.Models.Network
