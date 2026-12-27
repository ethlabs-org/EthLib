module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainExtend
public import EthLib.Consensus.Proofs.BlockAccepted.HonestAttestations
public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunWide
import EthLib.Consensus.Proofs.HonestVrf

/-!
# Proofs: an honest proposer builds a valid Izar block

The proposer computes the header, the bid and the reveal from the state at its slot.

It also takes the requests that the parent bid commits to, and checks each attestation it adds.

So its block meets every condition of `ValidBlock` by construction.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset .pq} {key : Cryptography.Bls.Signatures.SecretKey}
  {block : BeaconBlock preset .pq}

/-- **From Izar a block is valid by its header, its parent payload, its bid and its votes.**

The body of an Izar block has no place for the other operations or for a sync aggregate. -/
theorem ValidBlock.of_izar (header : ValidHeader config checks state block)
    (parent : ValidParent config state (by decide) block.body)
    (bid : ValidBid config checks state (by decide) block.body)
    (votes : ValidVotes config checks state (by decide) block.body) :
    ValidBlock config checks state (by decide) block := by
  have late : ¬Fork.pq < Fork.izar := by decide
  have exits : block.body.exits = #[] := by simp [BeaconBlockBody.exits, late]
  have changes : block.body.credentialChanges = #[] := by
    simp [BeaconBlockBody.credentialChanges, late]
  have payloadVotes : block.body.payloadVotes = #[] := by
    simp [BeaconBlockBody.payloadVotes, late]
  refine
    { header, parent, bid, votes
      exits := ?_, exitsApart := ?_, exitsUnslashed := ?_, exitsOpen := ?_
      changes := ?_, changesApart := ?_, payloadVotes := ?_
      sync := fun during => absurd during.2 late }
  all_goals simp [exits, changes, payloadVotes]

/-- The header and the reveal of an honest block are valid.

The proposer holds a place in the registry, is not slashed, and proposes once at its slot. -/
theorem HonestBlock.validHeader (honest : HonestBlock config state key block)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The proposer is in the registry and not slashed.
    (unslashed : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false)
    (sized : Sized block.body)
    -- The slot is a leaf of the VRF tree of the proposer.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    -- The header and the reveal of the block are valid on the state.
    ValidHeader config checks state block := by
  obtain ⟨seed, root, reveal⟩ := honest.vrfReveal (by decide)
  refine ⟨honest.slot, fresh, honest.proposer, unslashed, honest.parent, sized,
    fun before => absurd before (by decide), fun _ => ?_⟩
  rw [root, reveal, honest.slot]
  exact isValidVrfProof_computeVrfProof seed inTree

/-- An honest block carries the requests that its parent bid commits to. -/
theorem HonestBlock.validParent (honest : HonestBlock config state key block) :
    ValidParent config state (by decide) block.body where
  empty other := ⟨honest.parentRequests (by decide),
    (honest.bidParentHash (by decide)).resolve_right other⟩
  full same := honest.parentRequestsRoot (by decide) same

/-- The bid of an honest block is a valid self-build. -/
theorem HonestBlock.validBid (honest : HonestBlock config state key block) :
    ValidBid config checks state (by decide) block.body where
  slot := honest.bidSlot (by decide)
  blockHash := honest.bidBlockHash (by decide)
  parentRoot := honest.bidParentRoot (by decide)
  randao := honest.bidRandao (by decide)
  blobs := honest.bidBlobs (by decide)
  selfBuilt _ := (honest.selfBuilt (by decide)).2
  outside other := absurd (honest.selfBuilt (by decide)).1 other

/-- **An honest block is a valid Izar block by construction.**

It is a block of `HonestBlock`, with the attestations that the collector emits.

That model has two restrictions:

- The proposer builds its own payload.
- When the block builds on its parent's payload, that payload had no request.

The block also carries no slashing.

The proposer's record holds the VRF root of its seed, and the slot is below `2^32`.

A slashed proposer has no valid block. -/
theorem HonestBlock.validIzarBlock (honest : HonestBlock config state key block)
    {singles : List SingleAttestationPq}
    {groups : List (AttestationData × List SingleAttestationPq)}
    -- The attestations are those that the collector emits, for a block with no slashing.
    (collected : CollectedGroups config checks state singles [] groups
      block.body.attestations.data)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The proposer is in the registry and not slashed.
    (unslashed : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false)
    (sized : Sized block.body)
    -- The slot is a leaf of the VRF tree of the proposer.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- A slot has at least one committee position.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    -- The block is a valid Izar block on the state.
    ValidBlock config checks state (by decide) block :=
  .of_izar (honest.validHeader fresh unslashed sized inTree) honest.validParent honest.validBid
    { signatureCounts := fun _ => CollectedGroups.hasValidSignatureCounts
        (by rw [honest.attesterSlashings]; exact collected)
        (by rw [honest.attesterSlashings]; exact Nat.zero_le _)
      proposerSlashings := by simp [honest.proposerSlashings]
      proposersApart := by simp [honest.proposerSlashings]
      attesterSlashings := by simp [honest.attesterSlashings]
      attestations := collected.validAttestations positions
      orbitCount := fun _ => collected.orbitCount positions }

/-- The envelope of an honest block is valid, at every fork.

The proposer runs the steps of its block, names the root of the state they give, then signs.

The check of its signature is a premise, and any signature that passes it is enough.

With the real checks `.bls`, `verifyBlockSignature_of_getBlockSignature` gives it before Izar.

With those checks, `verifyBlockSignature_of_honestXmss` gives it from Izar. -/
theorem ValidEnvelope.of_honest {fork : Fork} {engine : ExecutionEngine Preset.mainnet fork}
    {state after : BeaconState Preset.mainnet fork} {block : BeaconBlock Preset.mainnet fork}
    {root : Root} {signature : Until .izar fork Cryptography.Bls.BLSSignature}
    {xmssSignature : Since .izar fork XMSSSignature}
    -- The steps of the block take the state to the state after.
    (processed : processBlock config checks engine state block = .ok after)
    -- The state root is that of the state after the block, which never reads it.
    (rooted : hashTreeRoot after = .ok root)
    -- The signature of the block with that root passes its check on the state.
    (signatureOk : verifyBlockSignature config checks state
      { message := { block with stateRoot := root }, signature, xmssSignature } = .ok true) :
    -- The block with that root and signature is a valid envelope.
    ValidEnvelope config checks engine state
      { message := { block with stateRoot := root }, signature, xmssSignature } where
  signature := by
    unfold verifyBlockSignature at signatureOk
    split at signatureOk
    · rename_i izar
      -- The check finds the proposer, and its key is the one that the state registers.
      obtain ⟨proposer, found, signatureOk⟩ := bind_ok_iff.mp signatureOk
      obtain ⟨domain, domained, signatureOk⟩ := bind_ok_iff.mp signatureOk
      obtain ⟨signingRoot, signingRooted, verifies⟩ := bind_ok_iff.mp signatureOk
      rw [liftAccessor, mapError_ok_iff] at found domained
      rw [liftSsz, mapError_ok_iff] at signingRooted
      refine ⟨fun before => absurd izar (Nat.not_le_of_lt before), fun _ =>
        ⟨domain, signingRoot, domained, signingRooted, ?_⟩⟩
      simp only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found]
      exact Except.ok.inj verifies
    · rename_i notIzar
      obtain ⟨domain, domained, signatureOk⟩ := bind_ok_iff.mp signatureOk
      obtain ⟨signingRoot, signingRooted, signatureOk⟩ := bind_ok_iff.mp signatureOk
      obtain ⟨proposer, found, verifies⟩ := bind_ok_iff.mp signatureOk
      rw [liftAccessor, mapError_ok_iff] at found domained
      rw [liftSsz, mapError_ok_iff] at signingRooted
      refine ⟨fun _ validator named => ?_, fun izar => absurd izar notIzar⟩
      cases found.symm.trans named
      exact ⟨domain, signingRoot, domained, signingRooted, Except.ok.inj verifies⟩
  rooted other otherOk := by
    have same : processBlock config checks engine state { block with stateRoot := root } =
        processBlock config checks engine state block := rfl
    cases otherOk.symm.trans (same.trans processed)
    exact rooted

end EthLib.Consensus
