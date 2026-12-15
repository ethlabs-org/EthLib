import KernelControls.LeakWitnessRoots

/-!
# The VRF reveal of the block of slot 98 in the leaking-run witness

Checked in the kernel for pq-orbit-swarm task 442; a box job.

The reveal climbs 32 levels of SHAKE256 to the proposer's VRF root.

The proof check alone took 85 s and 15.4 GiB locally, so the stage runs on its own.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The VRF reveal of the block of slot 98. -/
theorem reveal98 : processRandao config .acceptAll x98 block98.body = .ok r98 :=
  ok_of_stateEq_withoutHeader (d := x98) (by decide +kernel) (fun _ => randao_keeps)
    (fun _ => randao_header) (by unfold r98; rfl) (by unfold r98; rfl)

end EthLib.Consensus.LeakWitness
