import EthLib.Consensus.Proofs.HonestBlock

/-!
# Control: the PQ block signature check ignores the BLS field

An arbitrary-state control for the `fork < .pq` cut on `applySignedBlock_of_processBlock`.

At fork `.pq`, take any checks, state and message.

Then two BLS fields give the same `verifyBlockSignature` result.

The check reads only `xmssSignature`.

So the BLS signature from `getBlockSignature` cannot decide a PQ block's signature check.

That is the signature that the existing ownership premise supplies.
-/

namespace EthLib.Consensus

open Base

theorem pqBlockSignature_ignores_bls {preset : Preset} (config : Config)
    (checks : SignatureChecks) (state : BeaconState preset .pq)
    (message : BeaconBlock preset .pq)
    (one two : Until .pq .pq Cryptography.Bls.BLSSignature)
    (xmss : Since .pq .pq XMSSSignature) :
    verifyBlockSignature config checks state ⟨message, one, xmss⟩ =
      verifyBlockSignature config checks state ⟨message, two, xmss⟩ := by
  simp only [verifyBlockSignature, show Fork.pq ≤ Fork.pq from Nat.le_refl _,
    ↓reduceDIte]

#print axioms pqBlockSignature_ignores_bls

end EthLib.Consensus
