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

So its block meets every condition of `ValidIzarBlock` by construction.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset .pq} {key : Cryptography.Bls.Signatures.SecretKey}
  {block : BeaconBlock preset .pq}

/-- The header and the reveal of an honest block are valid.

The proposer holds a place in the registry, is not slashed, and proposes once at its slot. -/
theorem HonestBlock.validHeader (honest : HonestBlock config state key block)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (unslashed : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false)
    (sized : Sized block.body)
    -- The slot is a leaf of the VRF tree of the proposer.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) : ValidHeader state block := by
  obtain ⟨seed, root, reveal⟩ := honest.vrfReveal (by decide)
  refine ⟨honest.slot, fresh, honest.proposer, unslashed, honest.parent, sized, ?_⟩
  rw [root, reveal, honest.slot]
  exact isValidVrfProof_computeVrfProof seed inTree

/-- An honest block carries the requests that its parent bid commits to. -/
theorem HonestBlock.validParent (honest : HonestBlock config state key block) :
    ValidParent state block.body where
  empty other := ⟨honest.parentRequests (by decide),
    (honest.bidParentHash (by decide)).resolve_right other⟩
  full same := by
    have root := honest.parentRequestsRoot (by decide) same
    rw [parentRequestsRoot_of_pq (by decide)] at root
    exact liftSsz_ok.mp root

/-- The bid of an honest block is a valid self-build. -/
theorem HonestBlock.validBid (honest : HonestBlock config state key block) :
    ValidBid config checks state block.body where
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
    -- The proposer is not slashed, and the state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    (unslashed : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false)
    (sized : Sized block.body) (within : state.RegistryWithinLimit)
    -- The slot is a leaf of the VRF tree of the proposer.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- A slot has a committee position, and one attestation has room for the signature cap.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    ValidIzarBlock config checks state block where
  header := honest.validHeader fresh unslashed sized inTree
  parent := honest.validParent
  bid := honest.validBid
  operations :=
    { signatureCounts := CollectedGroups.hasValidSignatureCounts
        (by rw [honest.attesterSlashings]; exact collected)
        (by rw [honest.attesterSlashings]; exact Nat.zero_le _)
      proposerSlashings := by simp [honest.proposerSlashings]
      proposersApart := by simp [honest.proposerSlashings]
      attesterSlashings := by simp [honest.attesterSlashings]
      attestations := collected.validAttestations within positions budget
      orbitCount := collected.orbitCount within positions budget }

/-- **From Izar the slashings of a valid block name at most 144 validators.**

The attester slashings carry at most 128 signatures, and there are at most 16 proposer slashings. -/
theorem blockSlashingCount_le_of_signatures {body : BeaconBlockBody Preset.mainnet .pq}
    (signatures : hasValidSignatureCounts body = true) :
    blockSlashingCount body ≤ 2 ^ 7 + 2 ^ 4 := by
  have proposers := body.proposerSlashings.bound
  have proposerLimit : Preset.mainnet.MAX_PROPOSER_SLASHINGS.toNat = 16 := by decide
  have signatureLimit : Preset.mainnet.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat = 128 := by
    decide
  -- Each slashing carries a signature for each index of its first attestation.
  simp only [hasValidSignatureCounts, getAttesterSlashingSignatureCount, Bool.and_eq_true,
    decide_eq_true_eq, ← Array.foldl_toList] at signatures
  have sums : ∀ (items : List (AttesterSlashing Preset.mainnet .pq)) (first : Nat),
      first + (items.map fun s => s.attestation1.attestingIndices.data.size).sum ≤
        items.foldl (fun n s => n + s.attestation1.attestingIndices.data.size +
          s.attestation2.attestingIndices.data.size) first := by
    intro items
    induction items with
    | nil => simp
    | cons one rest ih =>
      intro first
      have := ih (first + one.attestation1.attestingIndices.data.size +
        one.attestation2.attestingIndices.data.size)
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      omega
  have := sums body.attesterSlashings.data.toList 0
  have capped := signatures.2
  unfold blockSlashingCount
  omega

/-- **Before Izar the slashings of a block body name at most 131,088 validators.**

The body types give it, so no block can pass it.

Before Electra a body has two attester slashings of at most `2^11` signers each.

From Electra it has one, of at most `2^17` signers. -/
theorem blockSlashingCount_le_of_lt_izar {fork : Fork} (early : fork < .izar)
    (body : BeaconBlockBody Preset.mainnet fork) :
    blockSlashingCount body ≤ 2 ^ 17 + 2 ^ 4 := by
  have proposers := body.proposerSlashings.bound
  have attesters := body.attesterSlashings.bound
  have names : (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size).sum ≤
        body.attesterSlashings.data.size * maxAttesters Preset.mainnet fork := by
    have summed := List.sum_le_length_nsmul (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size) (maxAttesters Preset.mainnet fork) (by
        intro size member
        obtain ⟨slashing, -, rfl⟩ := List.mem_map.mp member
        exact slashing.attestation1.attestingIndices.bound)
    simpa using summed
  have most : (parameters Preset.mainnet fork).MAX_ATTESTER_SLASHINGS.toNat *
      maxAttesters Preset.mainnet fork ≤ 2 ^ 17 := by
    revert early
    cases fork <;> decide
  have limit : Preset.mainnet.MAX_PROPOSER_SLASHINGS.toNat = 2 ^ 4 := by decide
  have total := names.trans ((Nat.mul_le_mul_right _ attesters).trans most)
  unfold blockSlashingCount
  omega

/-- **From Izar only the deposit requests can pass the limits of the wide scenario.**

Their amounts in Gwei and their count can each pass.

The cap on slashing signatures bounds the validators that the slashings name.

The body types bound the withdrawal and the consolidation requests, and allow no deposit of Eth1. -/
theorem BlockBounded.mainnetWide_of_deposits {body : BeaconBlockBody Preset.mainnet .pq}
    (signatures : hasValidSignatureCounts body = true)
    -- The deposit requests bring in at most 200,000 ETH.
    (amount : blockDepositAmount body ≤ 2 * 10 ^ 14)
    -- They are at most `2^14 - 2`.
    (count : (body.parentExecutionRequests (by decide)).deposits.data.size ≤ 2 ^ 14 - 2) :
    BlockBounded BlockLimits.mainnetWide body := by
  have early : ¬Fork.pq < Fork.glamsterdam := by decide
  have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
  have consolidations := (body.parentExecutionRequests (by decide)).consolidations.bound
  have withdrawals := (body.parentExecutionRequests (by decide)).withdrawals.bound
  have twoLimit : Preset.mainnet.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat = 2 := by decide
  have sixteenLimit : Preset.mainnet.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat = 16 := by decide
  refine ⟨amount, ?_, ?_, ?_, ?_⟩
  · simp only [blockDepositCount, early, ↓reduceDIte]
    exact Nat.zero_le _
  · simp only [blockLoadBound, blockDepositCount, blockRequestCount, early, gloas, and_false,
      ↓reduceDIte]
    change _ ≤ 2 ^ 14
    omega
  · exact (blockSlashingCount_le_of_signatures signatures).trans (by decide)
  · simp only [blockWithdrawalRequests, gloas, ↓reduceDIte, Array.length_toList]
    change _ ≤ 16
    omega

/-- The envelope of an honest block is valid.

The proposer runs the steps of its block, names the root of the state they give, then signs.

That its signature verifies is an assumption about the honest signer, not a proof. -/
theorem ValidIzarEnvelope.of_honest {engine : ExecutionEngine Preset.mainnet .pq}
    {state after : BeaconState Preset.mainnet .pq} {block : BeaconBlock Preset.mainnet .pq}
    {root : Root} {signature : XMSSSignature}
    -- The state root is that of the state after the block, which never reads it.
    (processed : processBlock config .bls engine state block = .ok after)
    (rooted : hashTreeRoot after = .ok root)
    (signs : HonestXmssBlockSignature config state (by decide) { block with stateRoot := root }
      signature) :
    ValidIzarEnvelope config .bls engine state
      { message := { block with stateRoot := root }
        signature := fun before => absurd before (by decide)
        xmssSignature := fun _ => signature } where
  signature := signs
  rooted other otherOk := by
    have same : processBlock config .bls engine state { block with stateRoot := root } =
        processBlock config .bls engine state block := rfl
    cases otherOk.symm.trans (same.trans processed)
    exact rooted

end EthLib.Consensus
