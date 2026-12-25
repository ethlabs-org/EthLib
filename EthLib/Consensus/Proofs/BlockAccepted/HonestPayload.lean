module

public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.HonestBuilder
public import EthLib.Consensus.HonestVrf
public import EthLib.Consensus.Proofs.BlockAccepted.HonestAttestations
public import EthLib.Consensus.Proofs.BlockAccepted.HonestProposer
public import EthLib.Consensus.Proofs.Gossip.Bid
import EthLib.Consensus.Proofs.HonestVrf
import EthLib.Consensus.Proofs.Transition.MixesKept

/-!
# Proofs: an honest proposer that takes any bid and any parent payload builds a valid block

`HonestBlock` builds its own payload, and carries no request of the parent payload.

The model here drops both restrictions, and lets the block carry slashings.

The proposer carries the requests of the parent payload that it saw revealed.

It takes its own bid, or a bid of a builder that passes the checks of the bid topic.

That topic ignores a bid for a slot more than one epoch after the parent block.

So the payment of the parent is still pending, and the block counts it as the topic does.

A bid that the proposer gets in another way needs one more check, for an older parent.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset .pq} {block : BeaconBlock preset .pq}

/-! ## The parent payload -/

/-- The parent payload on which an honest proposer builds, with the requests that it carries. -/
inductive HonestParent (state : BeaconState preset .pq) (body : BeaconBlockBody preset .pq) :
    Prop where
  /-- The proposer builds on the payload before that of the parent, and carries no request.

  The two hashes differ after any block with a bid, since a bid names a new block hash. -/
  | empty
    (requests : (body.parentExecutionRequests (by decide)).isEmpty (by decide) = true)
    (builds : (body.signedExecutionPayloadBid (by decide)).message.parentBlockHash =
      state.latestBlockHash (by decide))
    (apart : state.latestBlockHash (by decide) ≠
      (state.latestExecutionPayloadBid (by decide)).blockHash)
  /-- The proposer builds on the parent payload, and carries the requests of its envelope.

  The envelope matches the parent bid, which the node checks when the envelope arrives.

  Only the block hash and the root of the requests matter here.

  So the root and the slot of the parent block stay free. -/
  | full {envelope : ExecutionPayloadEnvelope preset .pq} {blockRoot parentRoot : Root}
    {slot : Slot} {parentHash : Hash32}
    (revealed : executionPayloadEnvelopeMatchesBlock (by decide) envelope blockRoot slot parentRoot
      parentHash (state.latestExecutionPayloadBid (by decide)) = .ok ())
    (requests : body.parentExecutionRequests (by decide) = envelope.executionRequests)
    (builds : (body.signedExecutionPayloadBid (by decide)).message.parentBlockHash =
      envelope.payload.blockHash)

/-- The parent payload of an honest block is valid. -/
theorem HonestParent.validParent {body : BeaconBlockBody preset .pq}
    (honest : HonestParent state body) : ValidParent config state (by decide) body := by
  cases honest with
  | empty requests builds apart =>
    exact ⟨fun _ => ⟨requests, builds⟩, fun same => absurd (builds.symm.trans same) apart⟩
  | full revealed requests builds =>
    obtain ⟨-, -, -, -, -, -, hash, -, root⟩ :=
      executionPayloadEnvelopeMatchesBlock_ok_iff.mp revealed
    exact ⟨fun other => absurd (builds.trans hash) other, fun _ => by
      rw [parentRequestsRoot_of_pq (by decide), requests]
      exact liftSsz_ok.mpr root⟩

/-! ## The bid -/

/-- A bid that an honest proposer takes from a builder.

The first five fields are checks of the bid topic, on the state at the slot of the block.

A bid that the topic accepts meets the last one too (`HonestBid.of_accept`).

For a bid from another source, the proposer checks it, for example by running its own block. -/
structure HonestOutsideBid (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (body : BeaconBlockBody preset .pq) (builder : Builder) :
    Prop where
  /-- The bid names the builder, which is a payload builder. -/
  found : getBuilder state (by decide)
    (body.signedExecutionPayloadBid (by decide)).message.builderIndex = .ok builder ∧
      builder.version = PAYLOAD_BUILDER_VERSION
  /-- The builder is active. -/
  active : isActiveBuilder state (by decide)
    (body.signedExecutionPayloadBid (by decide)).message.builderIndex = .ok true
  /-- Its balance covers the bid, the minimum deposit and what it owes. -/
  covered : canBuilderCoverBid state (by decide)
    (body.signedExecutionPayloadBid (by decide)).message.builderIndex
    (body.signedExecutionPayloadBid (by decide)).message.value = .ok true
  /-- The requests of the parent payload do not ask to exit the builder. -/
  staying : (body.parentExecutionRequests (by decide)).exitsBuilder (by decide) builder = false
  /-- The builder signed the bid. -/
  signed : verifyExecutionPayloadBidSignature config checks state (by decide)
    (body.signedExecutionPayloadBid (by decide)) = .ok true
  /-- The balance also covers the bid that the same builder made for the parent block.

  It asks this only if the block builds on the parent payload, from before the previous epoch.

  The parent payload then queues that value, after the checks of the bid topic. -/
  reserve : (body.signedExecutionPayloadBid (by decide)).message.parentBlockHash =
      (state.latestExecutionPayloadBid (by decide)).blockHash →
    parentPaymentPosition state = none →
    (state.latestExecutionPayloadBid (by decide)).builderIndex =
      (body.signedExecutionPayloadBid (by decide)).message.builderIndex →
      pendingBuilderTotal state (by decide)
          (body.signedExecutionPayloadBid (by decide)).message.builderIndex +
        (state.latestExecutionPayloadBid (by decide)).value.toNat +
        preset.MIN_DEPOSIT_AMOUNT.toNat +
        (body.signedExecutionPayloadBid (by decide)).message.value.toNat ≤ builder.balance.toNat

/-- The bid of an honest block: what every bid needs, and who made it. -/
structure HonestBid (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (body : BeaconBlockBody preset .pq) : Prop where
  /-- It is for the slot of the state. -/
  slot : (body.signedExecutionPayloadBid (by decide)).message.slot = state.slot
  /-- Its payload is a new block of the execution layer. -/
  blockHash : (body.signedExecutionPayloadBid (by decide)).message.blockHash ≠
    (body.signedExecutionPayloadBid (by decide)).message.parentBlockHash
  /-- It names the block root at the slot before that of the state. -/
  parentRoot : getBlockRootAtSlot state (state.slot - 1) =
    .ok (body.signedExecutionPayloadBid (by decide)).message.parentBlockRoot
  /-- It names the mix of the current epoch. -/
  randao : getRandaoMix state (getCurrentEpoch state) =
    .ok (body.signedExecutionPayloadBid (by decide)).message.prevRandao
  /-- It commits to at most the blobs of a block at the current epoch. -/
  blobs : (body.signedExecutionPayloadBid (by decide)).message.blobKzgCommitments.data.size ≤
    (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat
  /-- The proposer made it for its own payload, or takes it from a builder. -/
  maker : ((body.signedExecutionPayloadBid (by decide)).message.builderIndex =
        BUILDER_INDEX_SELF_BUILD ∧
      (body.signedExecutionPayloadBid (by decide)).message.value = 0 ∧
      (body.signedExecutionPayloadBid (by decide)).signatureEmpty = true) ∨
    (body.signedExecutionPayloadBid (by decide)).message.builderIndex ≠
        BUILDER_INDEX_SELF_BUILD ∧
      ∃ builder, HonestOutsideBid config checks state body builder

/-- The bid of an honest block is valid. -/
theorem HonestBid.validBid {body : BeaconBlockBody preset .pq}
    (honest : HonestBid config checks state body) :
    ValidBid config checks state (by decide) body where
  slot := honest.slot
  blockHash := honest.blockHash
  parentRoot := honest.parentRoot
  randao := honest.randao
  blobs := honest.blobs
  selfBuilt self := by
    rcases honest.maker with ⟨-, own⟩ | ⟨other, -⟩
    · exact own
    · exact absurd self other
  outside other := by
    obtain ⟨builder, taken⟩ := (honest.maker.resolve_left fun own => other own.1).2
    obtain ⟨found, version⟩ := taken.found
    have active := taken.active
    simp only [isActiveBuilder, found, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at active
    refine ⟨builder, found, active.1, active.2, version, fun request member key address => ?_, ?_,
      ?_⟩
    · -- A request with the key and the address would exit the builder.
      have staying := taken.staying
      simp only [ExecutionRequests.exitsBuilder, List.any_eq_false, Bool.and_eq_true,
        beq_iff_eq] at staying
      exact staying request (Array.mem_toList_iff.mpr member) ⟨key, address⟩
    · obtain ⟨same, pending, foundAgain, owed, enough⟩ :=
        canBuilderCoverBid_eq_ok_true_iff.mp taken.covered
      cases found.symm.trans foundAgain
      have total := (getPendingBalanceToWithdrawForBuilder_ok_iff.mp owed).2
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      unfold parentPayloadDebt lateParentValue
      dsimp only
      split
      · rename_i full
        split
        · rename_i late
          exact taken.reserve full late.1 late.2
        · omega
      · omega
    · have signed := taken.signed
      have izar : Fork.izar ≤ Fork.pq := by decide
      simp only [verifyExecutionPayloadBidSignature, builderSigningRoot, izar, ↓reduceDIte,
        getBuilderXmssPubkey, bind_ok_iff, liftAccessor_ok, liftSsz_ok, found, pure, Except.pure,
        Except.ok.injEq] at signed
      obtain ⟨root, ⟨domain, domainOk, rootOk⟩, key, ⟨_, rfl, rfl⟩, verified⟩ := signed
      exact ⟨fun before => absurd before (by decide),
        fun _ => ⟨domain, root, domainOk, rootOk, verified⟩⟩

/-- On a state at most one epoch after its latest block, that block has a pending payment entry. -/
private theorem parentPaymentPosition_ne_none {before advanced : BeaconState preset .pq}
    {slot : Slot} (slots : processSlots config checks before slot = .ok advanced)
    (posted : before.latestBlockHeader.slot = before.slot)
    (near : (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch before).toNat + 1) :
    parentPaymentPosition advanced ≠ none := by
  have reached := (processSlots_slot slots).2
  have earlier := UInt64.lt_iff_toNat_lt.mp (processSlots_slot slots).1
  have header : advanced.latestBlockHeader.slot = before.slot := by
    rw [← posted]
    simp only [processSlots, bind_ok_iff, ensure_ok_iff] at slots
    obtain ⟨_, -, run⟩ := slots
    clear posted near reached earlier
    generalize slot.toNat - before.slot.toNat = count at run
    induction count generalizing before with
    | zero =>
      simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at run
      rw [run]
    | succ count ih =>
      simp only [advanceSlots, bind_ok_iff] at run
      obtain ⟨next, first, rest⟩ := run
      obtain ⟨_, -, written⟩ := advanceSlot_latestBlockHeader first
      rw [ih rest, written]
      split <;> rfl
  have current : getCurrentEpoch advanced = computeEpochAtSlot preset slot := by
    simp only [getCurrentEpoch, reached]
  have parent : computeEpochAtSlot preset advanced.latestBlockHeader.slot =
      getCurrentEpoch before := by
    rw [header]
    rfl
  have order : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch advanced).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, reached]
    exact Nat.div_le_div_right earlier.le
  rw [← current] at near
  unfold parentPaymentPosition slotPaymentPosition
  dsimp only
  rw [parent]
  split
  · simp
  · rename_i other
    -- The parent is not of the current epoch, so it is of the one before.
    have apart : (getCurrentEpoch before).toNat ≠ (getCurrentEpoch advanced).toNat :=
      fun same => other (UInt64.toNat_inj.mp same)
    have previous : getCurrentEpoch before = getPreviousEpoch advanced := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat]
      omega
    simp [previous]

/-- **A bid that the bid topic accepts is a bid for an honest block**, with a few more checks.

The topic checks the bid on the state of its parent block, advanced to its slot.

The proposer builds on that state, and checks what the topic does not:

- `small`: fewer than `2^64` builders exist, so none has the index of a self-build;
- `root`: the bid names the block root at the slot before that of the state;
- `full`, `empty`: its block carries the requests of the parent payload in the store, or none;

The state in the store is that of its block, at the slot of that block (`posted`).

Every state that `on_block` stores meets `posted`.

The anchor meets it when its state is the one after the anchor block.

The root check of the store gives that up to a hash collision.

The topic ignores a bid more than `MIN_SEED_LOOKAHEAD` epochs after it, 1 in both presets.

So the payment of the parent is still pending, and the topic counted it. -/
theorem HonestBid.of_accept {seen : Seen} {store : Store preset .pq}
    {signed : SignedExecutionPayloadBid preset .pq} {currentTimeMs : UInt64}
    -- The seed lookahead is at most one epoch.
    (oneEpoch : preset.MIN_SEED_LOOKAHEAD.toNat ≤ 1)
    -- The bid topic accepts the bid.
    (valid : validateExecutionPayloadBid config checks seen store (by decide) signed
      currentTimeMs = .ok .accept) :
    -- The store holds the state `before` of the parent block.
    ∃ before advanced builder,
      store.blockStates[signed.message.parentBlockRoot]? = some before ∧
      -- That state, processed to the slot of the bid, is `advanced`.
      processSlots config checks before signed.message.slot = .ok advanced ∧
      -- In `advanced`, the builder of the bid is `builder`.
      getBuilder advanced (by decide) signed.message.builderIndex = .ok builder ∧
      -- Take a block body that carries the bid.
      ∀ body : BeaconBlockBody preset .pq,
        body.signedExecutionPayloadBid (by decide) = signed →
        -- In `advanced`, fewer than `2^64` builders exist.
        (small : (advanced.builders (by decide)).data.size < 2 ^ 64) →
        -- The bid names the block root at the slot before that of `advanced`.
        (root : getBlockRootAtSlot advanced (advanced.slot - 1) =
          .ok signed.message.parentBlockRoot) →
        -- With a full parent, the body carries the requests of the parent payload in the store.
        (full : signed.message.parentBlockHash =
            (advanced.latestExecutionPayloadBid (by decide)).blockHash →
          ∀ envelope, (store.payloads (by decide))[signed.message.parentBlockRoot]? =
            some envelope →
              body.parentExecutionRequests (by decide) = envelope.executionRequests) →
        -- With an empty parent, the body carries no parent requests.
        (empty : signed.message.parentBlockHash ≠
            (advanced.latestExecutionPayloadBid (by decide)).blockHash →
          (body.parentExecutionRequests (by decide)).isEmpty (by decide) = true) →
        -- The state `before` is at the slot of its latest block header.
        (posted : before.latestBlockHeader.slot = before.slot) →
        -- Then the bid is the bid of an honest block in `advanced`.
        HonestBid config checks advanced body := by
  obtain ⟨before, advanced, builder, _, held, slots, found, -, -, exit, fresh, blobs, mix,
    version, active, covered, signature, near⟩ :=
      exists_checks_of_validateExecutionPayloadBid_eq_accept valid
  refine ⟨before, advanced, builder, held, slots, getBuilder_eq_ok_iff.mpr found,
    fun body same small root full empty posted => ?_⟩
  subst same
  have slot : advanced.slot = (body.signedExecutionPayloadBid (by decide)).message.slot :=
    (processSlots_slot slots).2
  refine
    { slot := slot.symm
      blockHash := fresh
      parentRoot := root
      randao := getRandaoMix_current_processSlots (by decide) slots mix
      blobs := by simpa only [getCurrentEpoch, slot] using blobs
      maker := .inr ⟨fun self => ?_, builder,
        { found := ⟨getBuilder_eq_ok_iff.mpr found, version⟩
          active, covered
          reserve := fun _ old => absurd old (parentPaymentPosition_ne_none slots posted (by omega))
          staying := ?_
          signed := signature }⟩ }
  · -- The index of a self-build is the last one of 64 bits.
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    rw [self] at inside
    have last : BUILDER_INDEX_SELF_BUILD.toNat = 2 ^ 64 - 1 := by decide
    omega
  · have answer := builderMayExit_eq_ok_iff.mp exit
    split at answer
    · rename_i latest
      obtain ⟨envelope, stored, none⟩ := answer
      rw [full latest envelope stored]
      simp only [ExecutionRequests.exitsBuilder, List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
        Array.mem_toList_iff]
      simpa using none
    · rename_i other
      have requests := empty other
      simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff] at requests
      simp [ExecutionRequests.exitsBuilder, requests.1.2]

/-! ## The block -/

/-- An Izar block that an honest proposer may build at the slot of a state.

Its attestations are free here.

The fork choice picks the parent payload, and is not modelled. -/
structure HonestIzarBlock (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (block : BeaconBlock preset .pq) : Prop where
  /-- The block is at the slot of the state. -/
  slot : block.slot = state.slot
  /-- It names the proposer of that slot. -/
  proposer : getBeaconProposerIndex state = .ok block.proposerIndex
  /-- Its parent is the latest block header of the state. -/
  parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot
  /-- Its reveal is the honest VRF reveal of its slot, from the seed that the proposer registered.
  -/
  vrfReveal : ∃ seed, getValidatorVrfRoot state (by decide) block.proposerIndex =
      computeVrfRoot seed ∧
    block.body.vrfReveal (by decide) = computeVrfProof seed block.slot
  /-- It builds on the parent payload, or on the payload before it. -/
  parentPayload : HonestParent state block.body
  /-- Its bid is the proposer's own, or that of a builder. -/
  bid : HonestBid config checks state block.body
  /-- It carries only valid proposer slashings. -/
  proposerSlashings : ∀ slashing ∈ block.body.proposerSlashings.data,
    ValidProposerSlashing config checks state slashing
  /-- No two of them slash one proposer. -/
  proposersApart : (block.body.proposerSlashings.data.toList.map
    (·.signedHeader1.message.proposerIndex)).Nodup
  /-- It carries only valid attester slashings.

  Each one slashes a validator that the slashings before it in the block do not. -/
  attesterSlashings : ∀ (position : Nat) (slashing : AttesterSlashing preset .pq),
    block.body.attesterSlashings.data[position]? = some slashing →
    ValidAttesterSlashing config checks state
      (block.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex) ++
        (block.body.attesterSlashings.data.toList.take position).flatMap slashingIndices) slashing
  /-- The attester slashings carry at most the cap of signatures. -/
  slashingSignatures : slashingSignatureCount block.body.attesterSlashings.data.toList ≤
    preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat

/-- **An honest block is a valid Izar block**, with requests, an outside bid and slashings.

It drops the restrictions of `HonestBlock.validIzarBlock`: any slashings are covered too.

Its attestations are those that the collector emits.

That its slashings are valid is a condition on them (`HonestIzarBlock.proposerSlashings`).

The slot is below `2^32`, and a slashed proposer has no valid block. -/
theorem HonestIzarBlock.validIzarBlock (honest : HonestIzarBlock config checks state block)
    {singles : List SingleAttestationPq}
    {groups : List (AttestationData × List SingleAttestationPq)}
    -- The attestations are those that the collector emits, next to the slashings of the block.
    (collected : CollectedGroups config checks state singles
      block.body.attesterSlashings.data.toList groups block.body.attestations.data)
    -- The proposer is not slashed, and the state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The proposer is a validator that is not slashed.
    (unslashed : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false)
    (sized : Sized block.body) (within : state.RegistryWithinLimit)
    -- The slot is a leaf of the VRF tree of the proposer.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- A slot has a committee position, and one attestation has room for the signature cap.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The signature cap of a block is at most the seats of the committees of one slot.
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    -- The block is valid in the state.
    ValidBlock config checks state (by decide) block := by
  obtain ⟨seed, root, reveal⟩ := honest.vrfReveal
  refine .of_izar ⟨honest.slot, fresh, honest.proposer, unslashed, honest.parent, sized,
      fun before => absurd before (by decide), fun _ => ?_⟩
    honest.parentPayload.validParent honest.bid.validBid
    { signatureCounts := fun _ => collected.hasValidSignatureCounts honest.slashingSignatures
      proposerSlashings := honest.proposerSlashings
      proposersApart := honest.proposersApart
      attesterSlashings := honest.attesterSlashings
      attestations := collected.validAttestations within positions budget
      orbitCount := fun _ => collected.orbitCount within positions budget }
  rw [root, reveal, honest.slot]
  exact isValidVrfProof_computeVrfProof seed inTree

end EthLib.Consensus
