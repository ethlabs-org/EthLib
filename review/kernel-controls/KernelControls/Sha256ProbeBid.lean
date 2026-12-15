import KernelControls.LeakWitnessStates
import EthLib.Consensus.Proofs.Containers.Attestation
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.Bid
import EthLib.Consensus.Proofs.Containers.Requests
import EthLib.Serialization.Proofs.Ssz.ListHasher

/-!
# Probe: the signed execution payload bid root of the block of slot 98, through the list hasher

A measurement for pq-orbit-swarm task 475, on the states of task 442; not for landing.
-/

namespace EthLib.Consensus.LeakWitness.Sha256Probe

open EthLib.Consensus EthLib.Consensus.LeakWitness EthLib.Serialization.Ssz

set_option maxHeartbeats 0 in
theorem root : (SszType.hashTreeRoot (block98.body.signedExecutionPayloadBid (by decide : EthLib.Base.Fork.glamsterdam ≤ .pq))).toOption.map (·.toList) = some [180, 115, 253, 96, 54, 55, 78, 55, 30, 92, 66, 148, 191, 63, 133, 170, 103, 84, 63, 32, 48, 241, 34, 63, 83, 250, 188, 60, 50, 0, 188, 61] := by
  rw [SszType.hashTreeRoot_eq_listHasher]
  decide +kernel
#print axioms root

end EthLib.Consensus.LeakWitness.Sha256Probe
