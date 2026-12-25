module

public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Cryptography.Proofs.Xmss.SingleTreeSigner

/-!
# The honest proposer's leanXMSS block signature verifies

From Izar the proposer signs its block with `get_block_signature`.

`getBlockXmssSignature` translates it.

A signature that `xmssSign` makes verifies under the public key of the signer's seed and leaves.

So a block signed by its proposer verifies under the key that the state registers for it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Cryptography.Xmss.SingleTree

variable {preset : Preset} {fork : Fork}

/-- The check of a leanXMSS signature reads no leaf: it is the check of the decoded signature.

Whatever leaf the signature carries, a leaf below `2^15` included, the answer is that of `verify`.
-/
theorem leanXmssVerify_eq_verify {pubkey : XMSSPubkey} {message : Vector UInt8 40}
    {signature : XMSSSignature} {key : PublicKey} {decoded : Signature}
    (keyOk : decodePublicKey (bytesOfVector pubkey) = some key)
    (signatureOk : decodeSignature (bytesOfVector signature) = some decoded) :
    leanXmssVerify pubkey message signature = verify key message decoded := by
  unfold leanXmssVerify
  rw [keyOk, signatureOk]

/-- A signature that `xmssSign` makes verifies under the public key of its seed and leaves.

The key must be the encoding of that public key. Any leaf of the key verifies. -/
theorem leanXmssVerify_xmssSign {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    {message : Vector UInt8 40} {signature : XMSSSignature} {pubkey : XMSSPubkey}
    (registered : bytesOfVector pubkey = encodePublicKey (publicKey privkey leaves))
    (signed : xmssSign leaves privkey leafIndex message = .ok signature) :
    leanXmssVerify pubkey message signature = true := by
  unfold xmssSign at signed
  split at signed
  · split at signed
    · rename_i sig signs
      cases signed
      unfold leanXmssVerify
      -- The key and the signature decode to what the signer made.
      have bytes : bytesOfVector ((signatureBytes sig).cast (by decide) : XMSSSignature) =
          encodeSignature sig := by
        rw [← packBytes_signatureBytes]
        rfl
      rw [registered, decodePublicKey_encodePublicKey, bytes, decodeSignature_encodeSignature]
      exact verify_sign signs
    · cases signed
  · cases signed

/-- From Izar, the honest proposer's block signature verifies.

This discharges `HonestXmssBlockSignature` for a block that `getBlockXmssSignature` signs.

The state must register the encoding of the signer's public key for the proposer.

The slot of the block must be in the epoch of the state. Any leaf of the key verifies. -/
theorem honestXmssBlockSignature_of_getBlockXmssSignature {config : Config}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork} {leaves : KeyLeaves}
    -- The fork is Izar or later.
    {privkey : Bytes32} {leafIndex : UInt64} {signature : XMSSSignature} (pq : .izar ≤ fork)
    -- The state registers the encoding of the signer's public key for the proposer.
    (registered : bytesOfVector (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq)
      block.proposerIndex) = encodePublicKey (publicKey privkey leaves))
    -- The slot of the block is in the current epoch of the state.
    (current : computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    -- The signer signs the block with the result `signature`.
    (signed : getBlockXmssSignature config state pq block leaves privkey leafIndex =
      .ok signature) :
    -- The signature of the block verifies under the registered key.
    HonestXmssBlockSignature config state pq block signature := by
  unfold getBlockXmssSignature xmssSignAtEpoch at signed
  rw [current] at signed
  -- The domain of the current epoch, the signing root of the block, and its signature.
  cases domained : getDomain config state DOMAIN_BEACON_PROPOSER (some (getCurrentEpoch state)) with
  | error error => simp [domained, Except.mapError, bind, Except.bind] at signed
  | ok domain =>
    cases rooted : computeSigningRoot block domain with
    | error error => simp [domained, rooted, Except.mapError, bind, Except.bind] at signed
    | ok root =>
      simp only [domained, rooted, Except.mapError, bind, Except.bind] at signed
      cases signs : xmssSign leaves privkey leafIndex (pqSigningMessage root) with
      | error error => simp [signs] at signed
      | ok sig =>
        simp only [signs, Except.ok.injEq] at signed
        subst signed
        exact ⟨domain, root, domained, rooted, leanXmssVerify_xmssSign registered signs⟩

end EthLib.Consensus
