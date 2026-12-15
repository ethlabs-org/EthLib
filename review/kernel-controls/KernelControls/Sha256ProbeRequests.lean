import KernelControls.LeakWitnessStates
import EthLib.Consensus.Proofs.Containers.Attestation
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.Bid
import EthLib.Consensus.Proofs.Containers.Requests
import EthLib.Serialization.Proofs.Ssz.ListHasher

/-!
# Probe: the parent execution requests root of the block of slot 98, through the list hasher

A measurement for pq-orbit-swarm task 475, on the states of task 442; not for landing.
-/

namespace EthLib.Consensus.LeakWitness.Sha256Probe

open EthLib.Consensus EthLib.Consensus.LeakWitness EthLib.Serialization.Ssz

set_option maxHeartbeats 0 in
theorem root : (SszType.hashTreeRoot (block98.body.parentExecutionRequests (by decide : EthLib.Base.Fork.glamsterdam ≤ .pq))).toOption.map (·.toList) = some [63, 169, 231, 225, 39, 92, 160, 197, 246, 25, 97, 166, 244, 1, 177, 126, 172, 246, 12, 22, 58, 167, 217, 61, 138, 104, 51, 54, 49, 36, 195, 144] := by
  rw [SszType.hashTreeRoot_eq_listHasher]
  decide +kernel
#print axioms root

end EthLib.Consensus.LeakWitness.Sha256Probe
