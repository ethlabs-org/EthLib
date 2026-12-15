import EthLib.Cryptography.Proofs.Hash.Sha256List

/-!
# Probe: one SHA-256 compression, through the list form

A measurement for pq-orbit-swarm task 475; not for landing.

A 55-byte message pads to one block, so the hash is one compression.
-/

namespace EthLib.Cryptography.Hash.Sha256.Probe

open EthLib.Cryptography.Hash.Sha256

/-- Fifty-five zero bytes. -/
def message : ByteArray := ⟨Array.replicate 55 0⟩

set_option maxHeartbeats 0 in
theorem one : (hash message).data.toList = [2, 119, 148, 102, 205, 236, 22, 56, 17, 208, 120, 129,
    92, 99, 63, 33, 144, 20, 19, 8, 20, 73, 0, 47, 36, 170, 62, 128, 240, 184, 142, 247] := by
  rw [hash_eq_hashList]
  decide +kernel
#print axioms one

end EthLib.Cryptography.Hash.Sha256.Probe
