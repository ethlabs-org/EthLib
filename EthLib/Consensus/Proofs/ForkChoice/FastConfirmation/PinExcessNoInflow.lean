module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinExcessSharpen
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedSpend

/-!
# The pin's charged inflow budgets, with no inflow premise

`Run.pinConsolidationInflow_le_min_excess_budgets` takes the inflow inequality as a premise.

For the sources that `fin`'s queue charges, the invariant at `fin` keeps them distinct.

The inflow is then the sum of their masses, each at most its booking plus what the booking leaves.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The inflow of the charged sources is at most their booked stake plus their residuals.**

The sources are those of `fin`'s charged queue, with any booking; their entries are distinct. -/
theorem pinConsolidationInflow_le_booked_add_residual (pq : .pq ≤ fork)
    {fin : BeaconState preset fork} (call : BeaconState preset fork)
    (invariant : PendingConsolidationInvariant config fin) (booked : ValidatorIndex → ℕ) :
    pinConsolidationInflow 1 call fin ≤
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset +
        ∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
          (pinInflowMass fin v.toNat - booked v) := by
  classical
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set queue := (fin.pendingConsolidations electra).data.toList with queueEq
  have charged : pinInflowQueue call fin = pinInflowEntries call fin queue := by
    simp only [pinInflowQueue, electra, ↓reduceDIte, queueEq]
  set S := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset with SEq
  -- The invariant keeps the sources of `fin`'s queue distinct, so the charged ones are too.
  have distinct : ((pinInflowQueue call fin).map (·.sourceIndex)).Nodup := by
    rw [charged]
    exact (invariant electra).1.sublist (List.filter_sublist.map _)
  have inflow : pinConsolidationInflow 1 call fin = ∑ v ∈ S, pinInflowMass fin v.toNat := by
    rw [SEq, List.sum_toFinset _ distinct, List.map_map]
    simp only [pinConsolidationInflow, electra, ↓reduceDIte, Nat.one_mul, ← queueEq, ← charged]
    rfl
  rw [inflow]
  unfold stake
  rw [← Finset.sum_add_distrib]
  -- Each source's mass is at most its booking plus what the booking leaves out.
  exact Finset.sum_le_sum fun v _ => by omega

/-- **From PQ, the charged sources' inflow fits its budgets, with no inflow premise.**

`S` is the set of `fin`'s charged sources, with any booking that `PinPostBooked` witnesses.

It is `Run.pinConsolidationInflow_le_min_excess_budgets` with the inflow inequality derived. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_min_excess_budgets_of_invariant
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork)
    (invariant : PendingConsolidationInvariant config fin) {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run
      ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset booked)
    {B r : ℕ}
    (bookedBudget : stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤ B)
    (local_ : ∀ {mid after : ForkedBeaconState preset}
      (pre : Run config checks ⟨fork, split⟩ mid) (step : Step config checks mid after)
      (post : Run config checks after ⟨fork, fin⟩),
      run = (pre.snoc step).append post →
      getCurrentEpoch mid.state < getCurrentEpoch after.state →
      ∑ v ∈ (((pinInflowQueue call fin).map (·.sourceIndex)).toFinset).filter
          (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat ≤ r) :
    pinConsolidationInflow 1 call fin ≤
      B + ((getCurrentEpoch fin).toNat - (getCurrentEpoch split).toNat) * r +
        min (∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
            ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat))
          (∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
            (pinInflowCap fin v.toNat - balanceAt fin v.toNat)) :=
  run.pinConsolidationInflow_le_min_excess_budgets pq call charged
    (pinConsolidationInflow_le_booked_add_residual pq call invariant booked) bookedBudget local_

end EthLib.Consensus.Models.Network
