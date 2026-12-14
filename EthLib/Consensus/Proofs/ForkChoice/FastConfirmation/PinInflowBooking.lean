module

public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: a queued consolidation books its source's effective balance in the churn

This is the booking case of the deep inflow's booking invariant (pq-orbit-swarm task 350).

It reads the consolidation churn of `queueConsolidation` (`Requests.lean`:140).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

-- The churn queue places the source's effective balance at its exit epoch.
--
-- The state after the request keeps that epoch and the churn left as its churn pair.
/-- Queueing a consolidation books the source's effective balance in the consolidation churn.

The new churn pair is the queue's result, and it is the source's exit epoch. -/
theorem queueConsolidation_booking {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ first churn epoch left : UInt64,
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
      getConsolidationChurnLimit config state = .ok churn ∧
      churnQueue (state.earliestConsolidationEpoch electra) first churn
        (state.consolidationBalanceToConsume electra) source.effectiveBalance = .ok (epoch, left) ∧
      after.earliestConsolidationEpoch electra = epoch ∧
      after.consolidationBalanceToConsume electra = left := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  refine ⟨run.churn.firstEpoch, run.churn.perEpochChurn, run.churn.epoch, run.churn.left,
    run.churn.firstEpochOk, run.churn.perEpochChurnOk, run.churn.placed, ?_, ?_⟩ <;>
  · simp only [written, BeaconState.putValidator]

end EthLib.Consensus
