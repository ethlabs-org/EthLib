import KernelControls.LeakWitnessRoots

/-!
# The header stage of the block of slot 98 in the leaking-run witness

Checked in the kernel for pq-orbit-swarm task 442; a box job.

The header stage hashes the body of the block, which holds five leanXMSS signatures of 2,264 bytes.

That hash alone passed 14 GiB in a minute locally, so the stage runs on its own.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The header of the block of slot 98. -/
theorem header98 : processBlockHeader s98 block98 = .ok h98 :=
  ok_of_stateEq_kept (d := s98) (by decide +kernel) (fun _ => blockHeader_keeps)
    (by unfold h98; rfl)

end EthLib.Consensus.LeakWitness
