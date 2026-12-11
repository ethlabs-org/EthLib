module

public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Cryptography.Proofs.Xmss.SingleTreeSigner

/-!
# A model of the honest proposer's leanXMSS block signature

From PQ the proposer signs its block with leanXMSS.

The PQ validator guide states this in [`get_block_signature`][guide].

The model uses a 32-byte seed and a 32-bit leaf index in the full key range.

[guide]: https://github.com/ethlabs-org/consensus-specs/blob/f90eeb4c2df145e83f3a1eba5ed2a069cece2c55/specs/_features/pq/validator.md#signature
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Cryptography.Xmss.SingleTree

variable {preset : Preset} {fork : Fork}

/-- The honest-signer model of `get_block_signature` from PQ, given a seed and leaf.

It signs at a leaf the block's signing root, under the proposer domain at the epoch of its slot.

It gives nothing when no randomizer of the signer's search gives a codeword, or when a read fails.
-/
def honestSignerBlockSignature (config : Config) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) (key : SecretKey) (leafIndex : UInt32) :
    Option XMSSSignature := do
  -- The domain of proposers at the epoch of the slot, and the signing root of the block.
  let domain ← (getDomain config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset block.slot))).toOption
  let signingRoot ← (computeSigningRoot block domain).toOption
  -- The verifier reads the root with four trailing zero bytes.
  let signature ← sign key leafIndex (pqSigningMessage signingRoot)
  -- Every signature encodes to `XMSS_SIGNATURE_SIZE` bytes.
  return ⟨(encodeSignature signature).data, size_encodeSignature signature⟩

/-- The check of a leanXMSS signature reads no leaf: it is the check of the decoded signature.

Whatever leaf the signature carries, a leaf below `2^15` included, the answer is that of `verify`.
-/
theorem leanXmssVerify_eq_verify {pubkey : XMSSPubkey} {message : Vector UInt8 36}
    {signature : XMSSSignature} {key : PublicKey} {decoded : Signature}
    (keyOk : decodePublicKey (packBytes pubkey) = some key)
    (signatureOk : decodeSignature (packBytes signature) = some decoded) :
    leanXmssVerify pubkey message signature = verify key message decoded := by
  unfold leanXmssVerify
  rw [keyOk, signatureOk]

/-- A computation that gives a value as an option succeeded with it. -/
private theorem ok_of_toOption {ε α : Type} {e : Except ε α} {a : α}
    (given : e.toOption = some a) : e = .ok a := by
  cases e <;> simp_all [Except.toOption]

/-- From PQ, the honest signer's block signature verifies.

This discharges `HonestXmssBlockSignature` for a block that `honestSignerBlockSignature` signs.

The state must register the encoding of the signer's public key for the proposer.

The slot of the block must be in the epoch of the state. Any leaf verifies. -/
theorem honestXmssBlockSignature_of_honestSigner {config : Config}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {key : SecretKey} {leaf : UInt32}
    {signature : XMSSSignature} (pq : .pq ≤ fork)
    (registered : packBytes (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq)
      block.proposerIndex) =
        encodePublicKey (keyGen key))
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
  -- The key and the signature decode to what the signer made.
  have size : (encodeSignature sig).data.size = XMSS_SIGNATURE_SIZE.toNat :=
    size_encodeSignature sig
  unfold leanXmssVerify
  rw [registered, decodePublicKey_encodePublicKey,
    Base.packBytes_mk_data (encodeSignature sig) size,
    decodeSignature_encodeSignature]
  dsimp only
  exact verify_sign key leaf _ signs

end EthLib.Consensus
