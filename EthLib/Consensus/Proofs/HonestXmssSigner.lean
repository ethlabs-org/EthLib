module

public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Cryptography.Proofs.Xmss.HonestSigner
public import EthLib.Cryptography.Proofs.Xmss.Serialization

/-!
# A model of the honest proposer's leanXMSS block signature

From PQ the proposer signs its block with leanXMSS.

The PQ validator guide states this in `get_block_signature` ([validator.md:515–527][guide]).

That function takes the spec's `privkey : Bytes32` and `leaf_index : Uint64`.

EthLib does not model how a leanXMSS key is derived from such a `privkey`.

So the specification layer has no PQ `get_block_signature`, and this module models it instead.

The model takes an already-derived key of the honest-signer model and a 32-bit leaf index.

That key is the public parameter and the seed.

It matches the guide only for a key that the spec's derivation would produce.

[guide]: https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#signature
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- The honest-signer model of `get_block_signature` from PQ, given an already-derived key.

It signs at a leaf the block's signing root, under the proposer domain at the epoch of its slot.

It gives nothing when no randomizer of the signer's search gives a codeword, or when a read fails.
-/
def honestSignerBlockSignature (config : Config) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) (key : Cryptography.Xmss.HonestSigner.SecretKey)
    (leafIndex : Cryptography.Xmss.LeafIndex) : Option XMSSSignature := do
  -- The domain of proposers at the epoch of the slot, and the signing root of the block.
  let domain ← (getDomain config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset block.slot))).toOption
  let signingRoot ← (computeSigningRoot block domain).toOption
  -- The signature of the 32 bytes of the root, which is the message `leanXmssVerify` reads.
  let signature ← Cryptography.Xmss.HonestSigner.sign key leafIndex
    (Cryptography.Hash.Keccak.Lanes4.read (packBytes signingRoot) 0)
  -- Every signature encodes to `XMSS_SIGNATURE_SIZE` bytes.
  return ⟨(Cryptography.Xmss.encodeSignature signature).data, by
    simp only [Cryptography.Xmss.encodeSignature, Cryptography.Xmss.encodeLayerSignature,
      Cryptography.Xmss.packDigests, Base.packBytes, ByteArray.data_append, Array.size_append,
      Vector.size_toArray]
    rfl⟩

/-- A computation that gives a value as an option succeeded with it. -/
private theorem ok_of_toOption {ε α : Type} {e : Except ε α} {a : α}
    (given : e.toOption = some a) : e = .ok a := by
  cases e <;> simp_all [Except.toOption]

/-- From PQ, the honest signer's block signature verifies.

This discharges `HonestXmssBlockSignature` for a block that `honestSignerBlockSignature` signs.

The state must register the encoding of the signer's public key for the proposer.

The leaf must not be reserved, and the slot of the block must be in the epoch of the state. -/
theorem honestXmssBlockSignature_of_honestSigner {config : Config}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {key : Cryptography.Xmss.HonestSigner.SecretKey} {leaf : Cryptography.Xmss.LeafIndex}
    {signature : XMSSSignature} (pq : .pq ≤ fork)
    (registered : packBytes (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq)
      block.proposerIndex) =
        Cryptography.Xmss.encodePublicKey (Cryptography.Xmss.HonestSigner.keyGen key))
    (unreserved : XMSS_RESERVED_LEAVES.toNat ≤ leaf.toNat)
    (current : computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    (signed : honestSignerBlockSignature config state block key leaf = some signature) :
    HonestXmssBlockSignature config state pq block signature := by
  unfold honestSignerBlockSignature at signed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at signed
  obtain ⟨domain, domained, root, rooted, sig, signs, rfl⟩ := signed
  replace domained := ok_of_toOption domained
  refine ⟨domain, root, ?_, ok_of_toOption rooted, ?_⟩
  · -- The epoch of the slot is the epoch of the state, which the check reads.
    rw [current] at domained
    exact domained
  -- The signer leaves the leaf index in its signature.
  have leafIs : sig.leafIndex = leaf :=
    Cryptography.Xmss.HonestSigner.sign_leafIndex key leaf _ signs
  -- The key and the signature decode to what the signer made, at a leaf that is not reserved.
  unfold leanXmssVerify
  rw [registered, Cryptography.Xmss.decodePublicKey_encodePublicKey, Base.packBytes_mk_data,
    Cryptography.Xmss.decodeSignature_encodeSignature]
  dsimp only
  rw [leafIs, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  exact Cryptography.Xmss.HonestSigner.verify_sign key leaf _ signs

end EthLib.Consensus
