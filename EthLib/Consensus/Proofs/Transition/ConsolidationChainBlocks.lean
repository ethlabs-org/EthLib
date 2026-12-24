module

public import EthLib.Consensus.Proofs.Transition.ConsolidationChain
public import EthLib.Consensus.Transition.ParentPayload
-- The kernel evaluates the payloads, so it reads the bodies of these definitions.
import all EthLib.Consensus.Accessors
import all EthLib.Consensus.Churn
import all EthLib.Consensus.Mutators
import all EthLib.Consensus.Transition.Requests
import all EthLib.Consensus.Transition.EpochUpdates
import all EthLib.Consensus.Transition.ParentPayload

/-!
# Proofs: the consolidation chain, requested in four payloads of two

A control for pq-orbit-swarm task 511, on the state of `ConsolidationChain`.

Each request of the chain `S1 → S2`, …, `S8 → T` arrives in a payload's requests.

`MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD` is 2 on the minimal preset, and its list type holds that.

So the eight requests come in four payloads of two, at slots 801 to 804, all in epoch 100.

Each payload applies through `applyParentExecutionPayload` (`process_parent_execution_payload`).

It settles the parent's payment and then runs `process_consolidation_request` on each request.

Every request is accepted before any pending consolidation is processed.

A source that a pending consolidation targets is still active and not exiting when it requests.

The bid and signature checks of a block, and the block's other operations, are not run.

The epochs then run the two passes of `ConsolidationChain`.

Those are `process_pending_consolidations`, then `process_effective_balance_updates`.

That is their order in PQ `process_epoch` at pq-orbit ca2ef0242.

This is the PQ payload path and the two passes, not a full PQ run.
-/

@[expose] public section

namespace EthLib.Consensus.ConsolidationChain

open Base

/-- The payload requests of block `k`: the requests of positions `2k` and `2k + 1`. -/
def payload (k : Nat) : ExecutionRequests Preset.minimal .pq :=
  { ExecutionRequests.empty Preset.minimal .pq with
    consolidations := ⟨#[request (2 * k), request (2 * k + 1)],
      Serialization.Ssz.withinBound_forkLimit_same
        (show 2 ≤ Preset.minimal.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat by decide)⟩ }

/-- The state after the four payloads, at slots 801 to 804 of epoch 100. -/
def payloads : Except TransitionError (BeaconState Preset.minimal .pq) :=
  (List.range 4).foldlM (fun s k => applyParentExecutionPayload Config.minimal .acceptAll
    { s with slot := UInt64.ofNat (801 + k) } (by decide) (payload k)) start

/-- The payloads' state after the passes of `n` epochs from epoch 360. -/
def afterPayloadPasses (n : Nat) : Except TransitionError (BeaconState Preset.minimal .pq) := do
  (List.range n).foldlM (fun s k => passAt s (360 + k)) (← payloads)

/-- **The four payloads book the chain as the direct requests do.**

The eight requests take effect, and the sources exit at epochs 105 to 112.

They are withdrawable from epoch 361 to 368, and the queue holds the eight consolidations.

The churn is used up at epoch 112, and no balance has moved. -/
theorem payloads_minimal :
    (payloads.map fun s => s.validators.data.toList.map (·.exitEpoch.toNat)).toOption =
      some ([105, 106, 107, 108, 109, 110, 111, 112] ++ [2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1]) ∧
    (payloads.map fun s => s.validators.data.toList.map (·.withdrawableEpoch.toNat)).toOption =
      some ([361, 362, 363, 364, 365, 366, 367, 368] ++ [2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64 - 1]) ∧
    (payloads.map fun s => (s.pendingConsolidations (by decide)).data.toList.map
        (fun c => (c.sourceIndex.toNat, c.targetIndex.toNat))).toOption =
      some [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)] ∧
    (payloads.map fun s => ((s.consolidationBalanceToConsume (by decide)).toNat,
      (s.earliestConsolidationEpoch (by decide)).toNat)).toOption = some (0, 112) ∧
    (payloads.map eth).toOption = some [256, 256, 256, 256, 256, 256, 256, 256, 2048] := by
  simp only [payloads, applyParentExecutionPayload, processParentRequests,
    processConsolidationRequest,
    queueConsolidation, computeConsolidationEpochAndUpdateChurn, getConsolidationChurnLimit,
    getTotalActiveBalance, getTotalBalance, getActiveValidatorIndicesChecked,
    members_eq_sortIndices, sumMarked_eq_zipWith, findValidatorByPubkey,
    Array.findFinIdx?_eq_pmap_findIdx?]
  decide +kernel

/-- **From the payloads, the chain moves 9,216 ETH against the 2,048 ETH its sources book.**

The pass of `Sk` moves `Sk`'s balance before it, `256 · k` ETH, and `T` ends at 4,096 ETH. -/
theorem payloads_moved_minimal :
    (List.range 8).map (fun k => ((afterPayloadPasses k).map fun s => (eth s)[k]!).toOption) =
      [some 256, some 512, some 768, some 1024, some 1280, some 1536, some 1792, some 2048] ∧
    ((afterPayloadPasses 8).map eth).toOption = some [0, 0, 0, 0, 0, 0, 0, 0, 4096] := by
  simp only [afterPayloadPasses, passAt, payloads, applyParentExecutionPayload,
    processParentRequests, processConsolidationRequest,
    queueConsolidation, computeConsolidationEpochAndUpdateChurn, getConsolidationChurnLimit,
    getTotalActiveBalance, getTotalBalance, getActiveValidatorIndicesChecked,
    members_eq_sortIndices, sumMarked_eq_zipWith, findValidatorByPubkey,
    Array.findFinIdx?_eq_pmap_findIdx?]
  decide +kernel

end EthLib.Consensus.ConsolidationChain
