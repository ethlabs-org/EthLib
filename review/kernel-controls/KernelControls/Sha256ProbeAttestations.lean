import KernelControls.LeakWitnessStates
import EthLib.Consensus.Proofs.Containers.Attestation
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.Bid
import EthLib.Consensus.Proofs.Containers.Requests
import EthLib.Serialization.Proofs.Ssz.ListHasher

/-!
# Probe: the attestations root of the block of slot 98, through the list hasher

A measurement for pq-orbit-swarm task 475, on the states of task 442; not for landing.
-/

namespace EthLib.Consensus.LeakWitness.Sha256Probe

open EthLib.Consensus EthLib.Consensus.LeakWitness EthLib.Serialization.Ssz

/-- The minimal preset has committees in a slot, which the lawful attestation type needs. -/
instance : NeZero (Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat) := ⟨by decide⟩

set_option maxHeartbeats 0 in
theorem root : (SszType.hashTreeRoot block98.body.attestations).toOption.map (·.toList) = some [194, 55, 159, 75, 11, 110, 37, 17, 85, 221, 49, 201, 250, 195, 216, 110, 193, 54, 16, 80, 95, 233, 155, 128, 153, 115, 123, 28, 106, 21, 90, 131] := by
  rw [SszType.hashTreeRoot_eq_listHasher]
  decide +kernel
#print axioms root

end EthLib.Consensus.LeakWitness.Sha256Probe
