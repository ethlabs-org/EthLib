import KernelControls.LeakWitnessRoots

/-!
# The cheap stages of the block of slot 98 in the leaking-run witness

Three of the five stages of the block, each checked in the kernel (pq-orbit-swarm task 442).

- `parent98`: the parent payload is empty, so the state is kept.
- `bid98`: the withdrawals and the self-built bid, 3.2 s and 2.4 GiB on the box.
- `operations98`: the four attestations of the online members.

The header and the VRF reveal hash more.

`LeakWitnessBlockHeader` and `LeakWitnessBlockReveal` check them as box jobs.

Each check leaves out the state roots, which the stage keeps by a frame lemma.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The empty parent payload of the block of slot 98. -/
theorem parent98 :
    processParentExecutionPayload config .acceptAll s98 gloasPq block98.body = .ok s98 :=
  ok_of_stateEq_kept (d := s98) (by decide +kernel)
    (fun _ => parentPayload_keeps) rfl

set_option maxHeartbeats 0 in
/-- The withdrawals and the self-built bid of the block of slot 98. -/
theorem bid98 :
    processBlockExecution config .acceptAll (.constant true) h98 block98.body bellatrixPq =
      .ok x98 :=
  ok_of_stateEq_kept (d := h98) (by decide +kernel) (fun _ => blockExecution_keeps)
    (by unfold x98; rfl)

set_option maxHeartbeats 0 in
/-- The operations of the block of slot 98: the attestations of the online members. -/
theorem operations98 :
    processOperations config .acceptAll r98 block98.body s98.latestBlockHeader.slot = .ok sF :=
  ok_of_stateEq_kept (d := r98) (by decide +kernel)
    (fun _ => EthLib.Consensus.processOperations_stateRoots)
    (by unfold sF; rfl)

end EthLib.Consensus.LeakWitness
