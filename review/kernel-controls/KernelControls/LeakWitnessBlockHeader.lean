import KernelControls.LeakWitnessBodyRoot

/-!
# The header stage of the block of slot 98 in the leaking-run witness

Checked in the kernel for pq-orbit-swarm task 442; a box job.

The header stage hashes the body of the block, which holds five leanXMSS signatures of 2,264 bytes.

That hash ran out of 30 GiB in the kernel, so `bodyRoot98` proves it in its own module.

This module rewrites with it, so the kernel here evaluates no body hash.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The header stage of the block of slot 98 gives `h98`, on every field but the state roots. -/
theorem header98_checked :
    (processBlockHeader s98 block98).toOption.map (stateEq · h98) = some true := by
  unfold processBlockHeader
  rw [bodyRoot98]
  decide +kernel

/-- The header of the block of slot 98. -/
theorem header98 : processBlockHeader s98 block98 = .ok h98 :=
  ok_of_stateEq_kept (d := s98) header98_checked (fun _ => blockHeader_keeps)
    (by unfold h98; rfl)

end EthLib.Consensus.LeakWitness
