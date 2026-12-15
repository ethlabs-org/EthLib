import KernelControls.LeakWitnessStates
import EthLib.Consensus.Proofs.Containers.Attestation
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.Bid
import EthLib.Consensus.Proofs.Containers.Requests
import EthLib.Serialization.Proofs.Ssz.ListHasher

/-!
# Probe: the VRF reveal root of the block of slot 98, through the list hasher

A measurement for pq-orbit-swarm task 475, on the states of task 442; not for landing.
-/

namespace EthLib.Consensus.LeakWitness.Sha256Probe

open EthLib.Consensus EthLib.Consensus.LeakWitness EthLib.Serialization.Ssz

set_option maxHeartbeats 0 in
theorem root : (SszType.hashTreeRoot (block98.body.vrfReveal (by decide : EthLib.Base.Fork.pq ≤ .pq))).toOption.map (·.toList) = some [214, 108, 68, 2, 221, 109, 214, 86, 26, 169, 27, 72, 9, 107, 161, 147, 240, 227, 224, 241, 33, 98, 157, 42, 165, 194, 74, 142, 97, 98, 150, 21] := by
  rw [SszType.hashTreeRoot_eq_listHasher]
  decide +kernel
#print axioms root

end EthLib.Consensus.LeakWitness.Sha256Probe
