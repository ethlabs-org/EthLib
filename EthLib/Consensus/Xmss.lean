module

public import EthLib.Consensus.Preset
public import EthLib.Serialization.Ssz.Typed.Collections

/-!
# `Consensus.Xmss`

From PQ, leanXMSS signs the messages of the beacon chain that BLS signed.

A STARK proof shows the signatures of many attestations at once, in place of an aggregate.

The specification holds the bytes of keys, signatures and proofs.

It takes both checks as an argument, since it cannot import leanVM's definitions.

Those import Mathlib and VCVio, which no specification imports.

[EIP-8530][eip-8530] specifies the change.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The bytes of a leanXMSS signature, of one tree of height 32.

leanVM's [leanXMSS][xmss] fixes this size.

[xmss]: https://github.com/leanEthereum/leanVM/blob/7784c66c30b7dd8e06423058190a7cb4f73511ef/formal/Statement/LeanXmss.lean -/
def XMSS_SIGNATURE_SIZE : UInt64 := 1556

/-- A leanXMSS public key: the 16-byte Merkle root, then the 16-byte public parameter.

The type names the role of the bytes, not their validity as a key. -/
structure XMSSPubkey where
  /-- The 32 bytes of the key. -/
  bytes : Vector UInt8 32
deriving DecidableEq, Repr, Inhabited

/-- A leanXMSS public key is a `Bytes32` in SSZ. -/
instance : SszType XMSSPubkey := .wrapper XMSSPubkey.mk XMSSPubkey.bytes

/-- A leanXMSS signature, as its bytes.

Every string of this length reads as a signature, at the leaf index that it carries. -/
abbrev XMSSSignature := Vector UInt8 XMSS_SIGNATURE_SIZE.toNat

/-- A leanXMSS signature has a nonzero number of bytes, which the laws of a byte vector need. -/
instance : NeZero XMSS_SIGNATURE_SIZE.toNat := ⟨by decide⟩

/-- A STARK proof of the leanXMSS signatures of attestations, as its bytes. -/
abbrev AttestationProof (preset : Preset) := SszList UInt8 preset.MAX_STARK_PROOF_SIZE.toNat

/-- Keys that signed one message, as a STARK proof states them. -/
structure XMSSAggregateStatement where
  /-- The keys, in order. -/
  pubkeys : Array XMSSPubkey
  /-- The message that each key signed. -/
  message : Bytes32
  deriving DecidableEq, Repr

/-- Read one fixed-width signature per claim, rejecting short chunks and trailing bytes. -/
def verifySignatureChunks (verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool) :
    List (XMSSPubkey × Bytes32) → List UInt8 → Bool
  | [], bytes => bytes.isEmpty
  | (key, message) :: rest, bytes =>
    let chunk := (bytes.take XMSS_SIGNATURE_SIZE.toNat).toArray
    if h : chunk.size = XMSS_SIGNATURE_SIZE.toNat then
      verify key message ⟨chunk, h⟩ && verifySignatureChunks verify rest (bytes.drop XMSS_SIGNATURE_SIZE.toNat)
    else false

/-- PQ `stark_verify_aggregates`: read signatures in statement and key order. -/
def verifyConcatenatedSignatures (verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool)
    (statements : Array XMSSAggregateStatement) (proof : ByteArray) : Bool :=
  verifySignatureChunks verify (statements.toList.flatMap fun s => s.pubkeys.toList.map (·, s.message)) proof.data.toList

/-- PQ `stark_prove_aggregates`: reject a missing or surplus signature group or signature. -/
def proveConcatenatedSignatures (statements : Array XMSSAggregateStatement)
    (signatures : Array (Array XMSSSignature)) : Option ByteArray := do
  guard (statements.toList.map (·.pubkeys.size) == signatures.toList.map (·.size))
  return ⟨(signatures.toList.flatMap fun group => group.toList.flatMap (·.toList)).toArray⟩

/-- PQ `stark_merge_proofs`: keep the order and multiplicity of the input proofs. -/
def mergeConcatenatedProofs (proofs : Array ByteArray) : ByteArray :=
  proofs.foldl (· ++ ·) .empty

/-- The checks of leanXMSS signatures and of their STARK proofs, which the beacon chain runs. -/
structure XMSSChecks where
  /-- Whether a signature is one of a message by a key, at the leaf that the signature carries.

  It accepts any leaf: a rule that restricts the leaf checks it apart. -/
  verify : XMSSPubkey → Bytes32 → XMSSSignature → Bool

/-- PQ top-N: the only cryptographic check in an aggregate is that of each signature. -/
def XMSSChecks.verifyAggregates (checks : XMSSChecks) := verifyConcatenatedSignatures checks.verify

/-- Checks that reject every signature and every proof.

A chain before PQ carries no leanXMSS signature, so its checks may reject them all. -/
def XMSSChecks.rejectAll : XMSSChecks where
  verify _ _ _ := false

/-- Checks that accept every signature and every proof.

Test vectors use them for the cases that carry placeholder signatures and proofs. -/
def XMSSChecks.acceptAll : XMSSChecks where
  verify _ _ _ := true

/-- The leanXMSS steps of an honest node: it signs, proves signatures and merges STARK proofs.

The specification takes them as an argument, as it takes the checks. -/
structure XMSSProver where
  /-- The signature of a message by a secret key, at a leaf of its tree. -/
  sign : Bytes32 → UInt64 → Bytes32 → XMSSSignature
  /-- A proof of signatures for statements: for each statement, one for each key, in order. -/
  proveAggregates : Array XMSSAggregateStatement → Array (Array XMSSSignature) → ByteArray
  /-- One proof of the union of the claims that some proofs prove. -/
  mergeProofs : Array ByteArray → ByteArray

/-- The prover that signs with zero bytes, and proves and merges into no bytes.

It is for code that checks no leanXMSS signature, such as the duties of a chain before PQ. -/
def XMSSProver.zero : XMSSProver where
  sign _ _ _ := default
  proveAggregates _ _ := .empty
  mergeProofs _ := .empty

end EthLib.Consensus
