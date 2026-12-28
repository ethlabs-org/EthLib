module

public import EthLib.Consensus.Proofs.HonestXmssSigner
public import EthLib.Cryptography.Proofs.Xmss.Leaves

/-!
# Proofs: a key whose leaves come from one counter signs one message per leaf

Izar leaves the choice of leaves to the client, and does not derive them from the duty or slot.

The theorems speak of the signatures in their lists, and assume that one counter gives the leaves.

They cover the whole key only if the lists hold every signature that it made.

No premise states that, so it is for the client to guarantee.

Sources: Izar validator guide, §Protection best practices, and draft ERC-8570, "Leaf ranges".
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz
open Cryptography.Xmss
open Cryptography.Xmss.SingleTree

/-! ## The signatures of a key -/

/-- A leanXMSS signature that a key made: the leaf it was requested at, the message, the bytes. -/
structure XmssRelease where
  /-- The leaf that the client gave to the signer. -/
  leafIndex : UInt64
  /-- The 40 bytes that the signature signs. -/
  message : Vector UInt8 40
  /-- The signature, as it is broadcast. -/
  signature : XMSSSignature

/-- `xmss_sign` returned the signature, for the key of a seed.

It holds for any message, so it does not say that a duty asked for the signature. -/
def XmssRelease.SignedBy (leaves : KeyLeaves) (privkey : Bytes32) (release : XmssRelease) : Prop :=
  xmssSign leaves privkey release.leafIndex release.message = .ok release.signature

/-- The leaf that the bytes of a signature carry, which every node can read. -/
def XmssRelease.carriedLeaf (release : XmssRelease) : Option Nat :=
  (decodeSignature (bytesOfVector release.signature)).map fun decoded => decoded.leafIndex.toNat

/-- The bytes of every signature carry the leaf that the client gave. -/
theorem XmssRelease.SignedBy.carriedLeaf_eq {leaves : KeyLeaves} {privkey : Bytes32}
    {release : XmssRelease} (signed : release.SignedBy leaves privkey) :
    release.carriedLeaf = some release.leafIndex.toNat := by
  unfold XmssRelease.SignedBy xmssSign at signed
  split at signed
  case isFalse => cases signed
  rename_i inKey
  split at signed
  case h_2 => cases signed
  rename_i sig signs
  -- The bytes are the encoding of what the signer made, at the leaf as a 32-bit word.
  have bytes : bytesOfVector release.signature = encodeSignature sig := by
    rw [← Except.ok.inj signed, ← packBytes_signatureBytes]
    rfl
  rw [XmssRelease.carriedLeaf, bytes, decodeSignature_encodeSignature, Option.map_some,
    sign_leafIndex signs, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using inKey.1)]

/-! ## The signing functions sign at the leaf that they are given

These are the signing functions of the Izar guides.

A signed exit and a proof of possession have no signing function here.

The theorems below cover them too, since they take any message. -/

variable {preset : Preset} {fork : Fork} {config : Config} {leaves : KeyLeaves}
  {privkey : Bytes32} {leaf : UInt64} {signature : XMSSSignature}

/-- A signature of an object at an epoch signs the signing root of the object at the leaf. -/
private theorem xmssSignAtEpoch_signs {α : Type} [SszType α] {state : BeaconState preset fork}
    {domainType : DomainType} {epoch : Epoch} {object : α}
    (signed : xmssSignAtEpoch config state domainType epoch object leaves privkey leaf =
      .ok signature) :
    ∃ root, signingRootAtEpoch config state domainType epoch object = .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature := by
  obtain ⟨domain, domained, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at domained rooted signs
  exact ⟨root, by simp [signingRootAtEpoch, domained, rooted, bind, Except.bind, Except.mapError],
    signs⟩

/-- The block signature signs the root of the block at the leaf. -/
theorem getBlockXmssSignature_signs {state : BeaconState preset fork} {izar : .izar ≤ fork}
    {block : BeaconBlock preset fork}
    (signed : getBlockXmssSignature config state izar block leaves privkey leaf = .ok signature) :
    ∃ root, signingRootAtEpoch config state DOMAIN_BEACON_PROPOSER
        (computeEpochAtSlot preset block.slot) block = .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature :=
  xmssSignAtEpoch_signs signed

/-- The attestation signature signs the root of the vote at the leaf. -/
theorem getAttestationXmssSignature_signs {state : BeaconState preset fork} {izar : .izar ≤ fork}
    {data : AttestationData}
    (signed : getAttestationXmssSignature config state izar data leaves privkey leaf =
      .ok signature) :
    ∃ root, signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER data.target.epoch data =
        .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature :=
  xmssSignAtEpoch_signs signed

/-- The signature of a payload vote signs the root of its data at the leaf. -/
theorem getPayloadAttestationMessageXmssSignature_signs {state : BeaconState preset fork}
    {izar : .izar ≤ fork} {vote : PayloadAttestationMessage fork}
    (signed : getPayloadAttestationMessageXmssSignature config state izar vote leaves privkey
      leaf = .ok signature) :
    ∃ root, signingRootAtEpoch config state DOMAIN_PTC_ATTESTER
        (computeEpochAtSlot preset vote.data.slot) vote.data = .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature :=
  xmssSignAtEpoch_signs signed

/-- The signature of preferences signs their root at the leaf, from a state of any fork. -/
theorem getProposerPreferencesXmssSignature_signs {state : BeaconState preset fork}
    {preferences : ProposerPreferences}
    (signed : getProposerPreferencesXmssSignature config state preferences leaves privkey leaf =
      .ok signature) :
    ∃ root, proposerPreferencesSigningRoot config state preferences = .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature := by
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at rooted signs
  exact ⟨root, rooted, signs⟩

/-- The signature of a bid signs its root at the leaf, from a state of any fork. -/
theorem getExecutionPayloadBidXmssSignature_signs {stateFork : Fork}
    {state : BeaconState preset stateFork} {bid : ExecutionPayloadBid preset fork}
    {izar : .izar ≤ fork}
    (signed : getExecutionPayloadBidXmssSignature config state bid izar leaves privkey leaf =
      .ok signature) :
    ∃ root, executionPayloadBidSigningRoot config state bid = .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature := by
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at rooted signs
  exact ⟨root, liftSsz_ok.mp rooted, signs⟩

/-- The signature of a payload envelope signs its root at the leaf. -/
theorem getExecutionPayloadEnvelopeXmssSignature_signs {state : BeaconState preset fork}
    {izar : .izar ≤ fork} {envelope : ExecutionPayloadEnvelope preset fork}
    (signed : getExecutionPayloadEnvelopeXmssSignature config state izar envelope leaves privkey
      leaf = .ok signature) :
    ∃ root, builderSigningRoot config state envelope = .ok root ∧
      xmssSign leaves privkey leaf (pqSigningMessage root) = .ok signature := by
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at rooted signs
  exact ⟨root, rooted, signs⟩

/-! ## One message per leaf -/

/-- Among the listed signatures of a key, two that carry one leaf sign one message.

This covers the whole key only if the client lists every signature that the key made.

The premises say how the client must take the leaves, and nothing here shows that it does.

The run may crash and restart, and take leaves that give no signature. -/
theorem XmssRelease.eq_of_carriedLeaf_eq {leaves : KeyLeaves} {privkey : Bytes32}
    -- Every signature that the key made before the run, and every one made in it.
    {earlier releases : List XmssRelease}
    {record : XMSSLeafCounter} {drawn : List UInt64} {last : XmssSigner}
    -- The client starts from the persisted counter `record`, and draws these leaves in order.
    (run : XmssSignerRun { record := record, memory := none } drawn last)
    -- Each signature of the run is at its own draw, listed in the order of the draws.
    (spent : (releases.map leafIndex).Sublist drawn)
    -- No two different messages before the run were signed at one leaf.
    (once : ∀ first ∈ earlier, ∀ second ∈ earlier,
      first.leafIndex = second.leafIndex → first.message = second.message)
    -- The leaves used before are all below the persisted counter.
    (above : ∀ release ∈ earlier, release.leafIndex < record.nextLeafIndex)
    -- The key of the seed made each of these signatures.
    (made : ∀ release ∈ earlier ++ releases, release.SignedBy leaves privkey)
    -- Take any two signatures of the key.
    {release other : XmssRelease} (released : release ∈ earlier ++ releases)
    -- The second one may be the first.
    (otherReleased : other ∈ earlier ++ releases)
    -- The two signatures carry one leaf.
    (same : release.carriedLeaf = other.carriedLeaf) : release = other := by
  rw [(made release released).carriedLeaf_eq, (made other otherReleased).carriedLeaf_eq,
    Option.some.injEq, UInt64.toNat_inj] at same
  -- The run avoids every earlier leaf.
  have apart : ∀ before ∈ earlier, ∀ after ∈ releases, before.leafIndex ≠ after.leafIndex :=
    fun before listed after drew equal => run.not_mem_of_lt (above before listed)
      (equal ▸ spent.subset (List.mem_map_of_mem drew))
  rcases List.mem_append.mp released with first | first <;>
    rcases List.mem_append.mp otherReleased with second | second
  · -- Two earlier signatures at one leaf sign one message, and the signer is a function.
    have message := once release first other second same
    have signature := made release released
    unfold XmssRelease.SignedBy at signature
    rw [same, message] at signature
    have bytes := Except.ok.inj (signature.symm.trans (made other otherReleased))
    cases release
    cases other
    simp_all
  · exact absurd same (apart release first other second)
  · exact absurd same.symm (apart other second release first)
  · -- The run repeats none of its own leaves.
    exact List.inj_on_of_nodup_map (run.nodup.sublist spent) first second same

/-! ## From the registration on -/

/-- The first leaf for the signers of recurring duties, in draft ERC-8570: `2^20`.

These are validator clients, remote signers and builders.

The leaves below are for tools that sign a few messages, such as the proof of possession. -/
def XMSS_DUTY_FIRST_LEAF : UInt64 := 2 ^ 20

/-- A key whose duty signer starts at `2^20` or later signs one message per leaf.

The other signatures are those of occasional tools, at leaves below `2^20`.

Those tools may sign before the duty signer starts or later, such as to register the key again.

That they never sign two messages at one leaf is a premise, which the draft makes only likely.

This covers the whole key only if the two lists hold every signature that the key made. -/
theorem XmssRelease.eq_of_carriedLeaf_eq_of_firstLeaf {leaves : KeyLeaves} {privkey : Bytes32}
    -- The signatures of the occasional tools, and those of the duty signer.
    {occasional duties : List XmssRelease}
    {record : XMSSLeafCounter} {drawn : List UInt64} {last : XmssSigner}
    -- The duty signer takes its leaves from one counter.
    (run : XmssSignerRun { record := record, memory := none } drawn last)
    -- That counter starts at `2^20` or later.
    (start : XMSS_DUTY_FIRST_LEAF ≤ record.nextLeafIndex)
    -- Each signature for a duty is at its own draw, listed in the order of the draws.
    (spent : (duties.map leafIndex).Sublist drawn)
    -- The tools never signed two different messages at one leaf.
    (once : ∀ first ∈ occasional, ∀ second ∈ occasional,
      first.leafIndex = second.leafIndex → first.message = second.message)
    -- The leaves of the tools are all below `2^20`.
    (below : ∀ release ∈ occasional, release.leafIndex < XMSS_DUTY_FIRST_LEAF)
    -- The key of the seed made each of these signatures.
    (made : ∀ release ∈ occasional ++ duties, release.SignedBy leaves privkey)
    -- Take any two signatures of the key.
    {release other : XmssRelease} (released : release ∈ occasional ++ duties)
    -- The second one may be the first.
    (otherReleased : other ∈ occasional ++ duties)
    -- The two signatures carry one leaf.
    (same : release.carriedLeaf = other.carriedLeaf) : release = other :=
  XmssRelease.eq_of_carriedLeaf_eq run spent once
    (fun tool listed => UInt64.lt_of_lt_of_le (below tool listed) start) made released
    otherReleased same

/-! ## Two roles -/

/-- Two unrestricted counters never take one leaf of one key exactly when their keys differ.

The keys may be those of two validators, or of a validator and a builder.

Nothing here keeps the counters apart.

So two roles of one key must share a counter, or take leaves from disjoint ranges. -/
theorem xmssSeparateCounters_iff {key otherKey : XMSSPubkey} {record otherRecord : XMSSLeafCounter}
    -- Each counter can still take a leaf of the key.
    (inKey : record.nextLeafIndex < XMSS_KEY_LEAVES)
    (otherInKey : otherRecord.nextLeafIndex < XMSS_KEY_LEAVES) :
    (∀ taken last more finish, XmssSignerRun { record := record, memory := none } taken last →
      XmssSignerRun { record := otherRecord, memory := none } more finish →
      ∀ leaf ∈ taken, ∀ other ∈ more, (key, leaf) ≠ (otherKey, other)) ↔ key ≠ otherKey := by
  constructor
  · rintro apart rfl
    obtain ⟨leaf, taken, last, more, finish, run, otherRun, hit, again⟩ :=
      XmssSignerRun.exists_shared_leaf inKey otherInKey
    exact apart taken last more finish run otherRun leaf hit leaf again rfl
  · intro differ _ _ _ _ _ _ _ _ _ _ same
    exact differ (Prod.mk.inj same).1

end EthLib.Consensus
