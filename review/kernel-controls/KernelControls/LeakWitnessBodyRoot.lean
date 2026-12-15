import KernelControls.LeakWitnessRoots

/-!
# The body root of the block of slot 98 in the leaking-run witness

Checked in the kernel for pq-orbit-swarm task 442; a box job.

The body holds the bid's and four attestations' leanXMSS signatures and the VRF reveal.

Hashing it is the costly part of the header stage, so it runs on its own.

`LeakWitnessBlockHeader` rewrites with `bodyRoot98` and evaluates no body hash.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The root of the body of the block of slot 98 is the body root of the header in `h98`. -/
theorem bodyRoot98 : Serialization.Ssz.SszType.hashTreeRoot block98.body =
    .ok h98.latestBlockHeader.bodyRoot := by
  have checked : (Serialization.Ssz.SszType.hashTreeRoot block98.body).toOption =
      some h98.latestBlockHeader.bodyRoot := by
    decide +kernel
  revert checked
  cases Serialization.Ssz.SszType.hashTreeRoot block98.body <;> simp [Except.toOption]

end EthLib.Consensus.LeakWitness
