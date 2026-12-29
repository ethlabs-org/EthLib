module

public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.Gossip.Bid
public import EthLib.Consensus.Gossip.Operations
public import EthLib.Consensus.Gossip.Payload
public import EthLib.Consensus.Gossip.ProposerPreferences
public import EthLib.Consensus.Transition.ForkBoundary

/-!
# `Consensus.Gossip.Crossing`

What an Izar gossip message gets while a node still reads Heze blocks and states.

A fork choice store holds blocks and states of one fork.

Around the switch the head, the parent of a block or a dependent block can still be a Heze block.

A crossing view puts a Heze store and an Izar store side by side, with the root of the head.

A check that reads a Heze state for an Izar slot reads it across `upgrade_to_izar`.

Seven topics have their checks here.

They are votes, payload votes, blocks, bids, preferences and the two kinds of slashings.

The checks, their order and their reasons are those of the topic on a store of Izar alone.

A node runs these checks only once its clock reaches the first slot of Izar.

It can keep earlier messages until then, and the checks here do not test for that start.

Two choices are EthLib's own.

- The head is an input, since fork choice across the switch is not modelled.
- Processing slots crosses the upgrade in every check.

The specification says so for the state of a checkpoint, and for the committees of a client.

Its function `process_slots` alone never runs the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip

variable {preset : Preset}

/-- What a node reads around the switch: its Heze part, its Izar part and its head.

The clock and the finalized checkpoint are those of the Izar part.

In each part, a block without a state failed validation. -/
structure CrossingView (preset : Preset) where
  /-- The known Heze blocks, their states and their verified payloads. -/
  heze : Store preset .hegota
  /-- The known Izar blocks, their states and their verified payloads. -/
  izar : Store preset .pq
  /-- The root of the head, which can be a block of either part. -/
  head : Root

/-- The state as one of Izar, or an error when it is of another fork. -/
def ForkedBeaconState.toIzar (forked : ForkedBeaconState preset) :
    Except ForkChoiceError (BeaconState preset .pq) :=
  if same : forked.fork = .pq then .ok (same ▸ forked.state)
  else .error (.transition (.blockForkMismatch .pq forked.fork))

/-- The Izar state at a later slot, from a state of either fork, with the upgrade on the way. -/
def ForkedBeaconState.izarStateAt (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (slot : Slot) :
    Except ForkChoiceError (BeaconState preset .pq) := do
  (← (processSlotsAcross config checks forked slot).mapError .transition).toIzar

/-- The Izar state of a dependent block at the start of a lookahead, or later if it is later.

It is `lookaheadState` for a state of either fork. -/
def ForkedBeaconState.izarLookaheadState (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (start : Slot) :
    Except ForkChoiceError (BeaconState preset .pq) :=
  if forked.state.slot < start then forked.izarStateAt config checks start else forked.toIzar

/-- The hash of the latest execution block of a state, or none before Gloas. -/
def ForkedBeaconState.latestBlockHash? (forked : ForkedBeaconState preset) : Option Hash32 :=
  if gloas : .glamsterdam ≤ forked.fork then some (forked.state.latestBlockHash gloas) else none

namespace CrossingView

variable (config : Config) (checks : SignatureChecks) (view : CrossingView preset)

/-- The slot and the parent of a known block of either fork. -/
def header? (root : Root) : Option (Slot × Root) :=
  match view.izar.blocks[root]? with
  | some block => some (block.slot, block.parentRoot)
  | none => (view.heze.blocks[root]?).map fun block => (block.slot, block.parentRoot)

/-- The state after a known and valid block of either fork. -/
def state? (root : Root) : Option (ForkedBeaconState preset) :=
  match view.izar.blockStates[root]? with
  | some state => some ⟨.pq, state⟩
  | none => (view.heze.blockStates[root]?).map (ForkedBeaconState.mk .hegota)

/-- The state after a block of either fork, or an error when the node holds none. -/
def blockState (root : Root) : Except ForkChoiceError (ForkedBeaconState preset) :=
  match view.state? root with
  | some state => .ok state
  | none => .error (.unknownBlockState root)

/-- Whether the node holds the verified payload of a block of either fork. -/
def isPayloadVerified (root : Root) : Bool :=
  view.izar.isPayloadVerified (by decide) root || view.heze.isPayloadVerified (by decide) root

/-- The latest ancestor of a block at or below a slot, across the switch. -/
def ancestor (root : Root) (slot : Slot) : Except ForkChoiceError Root :=
  match _found : view.header? root with
  | none => .error (.unknownBlock root)
  | some (blockSlot, parentRoot) =>
    if blockSlot ≤ slot then .ok root
    else
      match _parentFound : view.header? parentRoot with
      | none => .error (.unknownBlock parentRoot)
      | some (parentSlot, _) =>
        -- A parent at a slot no lower than its block fails, so that the walk ends.
        if _lower : parentSlot < blockSlot then ancestor parentRoot slot
        else .error (.parentSlotNotLower root)
termination_by ((view.header? root).map (·.1.toNat)).getD 0
decreasing_by
  simp only [_found, _parentFound, Option.map_some, Option.getD_some]
  exact UInt64.lt_iff_toNat_lt.mp _lower

/-- The root of the checkpoint block of an epoch, on the chain of a block. -/
def checkpointBlock (root : Root) (epoch : Epoch) : Except ForkChoiceError Root := do
  let start ← (computeStartSlotAtEpoch preset epoch).mapError .arith
  view.ancestor root start

/-! ## Views of one node -/

/-- Whether each state of a store is at the slot of its known block.

No block is after the slot of the clock, and the epochs of the blocks satisfy a test. -/
def isPartConsistent {fork : Fork} (store : Store preset fork) (current : Slot)
    (inFork : Epoch → Bool) : Bool :=
  (store.blockStates.toList.all fun (root, state) =>
    store.blocks[root]?.any fun block => block.slot == state.slot) &&
  store.blocks.toList.all fun (_, block) =>
    decide (block.slot ≤ current) && inFork (computeEpochAtSlot preset block.slot)

/-- The known blocks of either fork whose parent is not known. -/
def orphans : List Root :=
  (view.heze.blocks.keys ++ view.izar.blocks.keys).filter fun root =>
    (view.header? root).any fun (_, parentRoot) => (view.header? parentRoot).isNone

/-- Whether a node could hold the two parts at one moment, as far as this library can say.

- The parts share the clock, the genesis time and the finalized checkpoint.
- Heze blocks are from before `IZAR_FORK_EPOCH`, and Izar blocks from then on.
- No block is after the slot of the clock, and each state is at the slot of its block.
- One block at most has an unknown parent: the anchor from which the node started.
- The head has a state, and it descends from the finalized block.

It does not say that fork choice chose the head, or that the blocks passed `on_block`. -/
def isConsistent : Bool :=
  view.heze.genesisTimeMs == view.izar.genesisTimeMs &&
  view.heze.timeMs == view.izar.timeMs &&
  view.heze.finalizedCheckpoint == view.izar.finalizedCheckpoint &&
  (match computeSlotAtTimeMs config view.izar.genesisTimeMs view.izar.timeMs with
    | .ok current => isPartConsistent view.heze current (· < config.IZAR_FORK_EPOCH) &&
        isPartConsistent view.izar current (config.IZAR_FORK_EPOCH ≤ ·)
    | .error _ => false) &&
  decide (view.orphans.length ≤ 1) &&
  (view.state? view.head).isSome &&
  match view.checkpointBlock view.head view.izar.finalizedCheckpoint.epoch with
    | .ok root => root == view.izar.finalizedCheckpoint.root
    | .error _ => false

/-- The head state that the block and payload vote topics read.

A head from before `IZAR_FORK_EPOCH` is processed to the first slot of that epoch.

It is `get_head_state` of the Izar networking text, which reads the state of a checkpoint. -/
def headState : Except ForkChoiceError (BeaconState preset .pq) := do
  let head ← view.blockState view.head
  if getCurrentEpoch head.state < config.IZAR_FORK_EPOCH then
    let start ← (computeStartSlotAtEpoch preset config.IZAR_FORK_EPOCH).mapError .arith
    head.izarStateAt config .bls start
  else head.toIzar

/-- The head state that the vote topic reads, processed to a target epoch when it is earlier. -/
def headStateAtEpoch (head : ForkedBeaconState preset) (target : Epoch) :
    Except ForkChoiceError (BeaconState preset .pq) := do
  if getCurrentEpoch head.state < target then
    let start ← (computeStartSlotAtEpoch preset target).mapError .arith
    head.izarStateAt config checks start
  else head.toIzar

/-! ## Votes -/

/-- Whether the block voted for is known in either fork, and passed validation. -/
def votedBlockOutcome (root : Root) : ValidationResult :=
  (ignoreUnless (view.header? root).isSome "block being voted for has not been seen").andThen
    fun _ => rejectUnless (view.state? root).isSome "block being voted for failed validation"

/-- The checks of the payload that a vote sees. -/
def payloadOutcome (statuses : PayloadStatuses) (data : AttestationData) :
    Except ForkChoiceError ValidationResult :=
  match view.header? data.beaconBlockRoot with
  | none => .error (.unknownBlock data.beaconBlockRoot)
  | some (blockSlot, _) =>
    -- REJECT when the vote is in the slot of its block and its index is not 0.
    (rejectUnless (blockSlot != data.slot || data.index == 0)
      "same-slot attestation must attest with index 0").andThenM fun _ =>
    if data.index != 1 then return .accept else
    -- IGNORE unless the payload of the block is seen and verified.
    (ignoreUnless (view.isPayloadVerified data.beaconBlockRoot)
      "execution payload envelope has not been seen").andThenM fun _ =>
    let status := statuses.get data.beaconBlockRoot
    -- IGNORE when the payload is optimistic, and REJECT when it is invalid.
    return (ignoreUnless (status != PAYLOAD_STATUS_NOT_VALIDATED)
      "attested payload is optimistic").andThen fun _ =>
      rejectUnless (status != PAYLOAD_STATUS_INVALIDATED) "attested payload is invalid"

/-- The last checks of a vote: its ancestors, then the payload that it sees. -/
def voteOutcome (statuses : PayloadStatuses) (data : AttestationData) :
    Except ForkChoiceError ValidationResult := do
  -- REJECT unless the target root is the ancestor of the block voted for at the target epoch.
  let targetBlock ← view.checkpointBlock data.beaconBlockRoot data.target.epoch
  (rejectUnless (targetBlock == data.target.root)
    "target block is not an ancestor of LMD vote block").andThenM fun _ => do
  -- IGNORE unless the finalized root is its ancestor at the finalized epoch.
  let finalized := view.izar.finalizedCheckpoint
  let finalizedBlock ← view.checkpointBlock data.beaconBlockRoot finalized.epoch
  (ignoreUnless (finalizedBlock == finalized.root)
    "finalized checkpoint is not an ancestor of block").andThenM fun _ => do
  view.payloadOutcome statuses data

/-- The checks of an Izar vote on the attestation subnet, with a head of either fork.

They are those of `validateSingleAttestationPq`, in the same order. -/
def validateSingleAttestation (seen : Seen) (statuses : PayloadStatuses)
    (attestation : SingleAttestationPq) (currentTimeMs subnetId : UInt64) :
    Except ForkChoiceError ValidationResult :=
  let data := attestation.data
  let index := attestation.committeeIndex
  -- IGNORE when a valid attestation of the attester for the target epoch was already seen.
  (ignoreUnless
    (!seen.attestationValidatorEpochs.contains (data.target.epoch, attestation.attesterIndex))
    "already seen attestation for this epoch and validator").andThenM fun _ =>
  -- REJECT unless the index in the data is 0 or 1.
  (dataIndexOutcome .pq data.index "attestation data index is non-zero"
    "attestation data index must be 0 or 1").andThenM fun _ =>
  -- IGNORE unless the block voted for is known, and REJECT unless it passed validation.
  (view.votedBlockOutcome data.beaconBlockRoot).andThenM fun _ => do
  -- IGNORE unless the clock allows the slot and the epoch of the vote.
  (← voteTimeOutcome config view.izar data.slot currentTimeMs
    "attestation slot is from a future slot"
    "attestation epoch is not current or previous epoch").andThenM fun _ =>
  -- REJECT unless the target epoch is the epoch of the slot.
  (rejectUnless (data.target.epoch == computeEpochAtSlot preset data.slot)
    "attestation epoch does not match target epoch").andThenM fun _ => do
  -- IGNORE unless the target epoch is the upgrade epoch or later.
  (ignoreUnless (config.IZAR_FORK_EPOCH ≤ data.target.epoch)
    "attestation epoch is before the izar upgrade").andThenM fun _ => do
  let head ← view.blockState view.head
  -- IGNORE when the target is more than one epoch before the head state.
  let next ← (addChecked data.target.epoch 1).mapError .arith
  (ignoreUnless (!(next < getCurrentEpoch head.state))
    "attestation epoch is older than the head state's previous epoch").andThenM fun _ => do
  -- The committees come from the head state at the target epoch, not from the block voted for.
  let state ← headStateAtEpoch config checks head data.target.epoch
  -- REJECT unless the committee index is below the committee count per slot of the target epoch.
  let committees ← (getCommitteeCountPerSlotChecked state data.target.epoch).mapError .accessor
  (rejectUnless (index < committees) "committee index out of range").andThenM fun _ => do
  -- REJECT unless the vote is on the one attestation subnet.
  (rejectUnless (subnetId == 0) "attestation is for wrong subnet").andThenM fun _ => do
  -- REJECT unless the attester is a member of the committee.
  let committee ← (getBeaconCommittee state data.slot index).mapError .accessor
  (rejectUnless (committee.contains attestation.attesterIndex)
    "attester is not a member of the committee").andThenM fun _ => do
  -- REJECT unless the XMSS key of the attester in that state signed the data.
  let attester ← (getValidator state attestation.attesterIndex).mapError .accessor
  let signingRoot ← signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER data.target.epoch data
  let valid := checks.xmssVerify attester.xmssPubkey (pqSigningMessage signingRoot)
    attestation.signature
  (rejectUnless valid "invalid attestation signature").andThenM fun _ =>
  view.voteOutcome statuses data

/-! ## Payload votes -/

/-- The checks of an Izar payload vote, with a head of either fork.

They are those of `validatePayloadAttestationMessage`, in the same order.

A Heze head is processed to the first slot of `IZAR_FORK_EPOCH`, not to the slot of the vote.

Its committees then reach the epoch after, and a vote for a later epoch is an error. -/
def validatePayloadAttestationMessage (seen : Seen) (message : PayloadAttestationMessage .pq)
    (currentTimeMs : UInt64) : Except ForkChoiceError ValidationResult :=
  let data := message.data
  let index := message.validatorIndex
  -- REJECT unless the slot is at or after the upgrade.
  (rejectUnless (payloadAttestationEpochFloor config .pq ≤ computeEpochAtSlot preset data.slot)
    (payloadAttestationEpochReason .pq)).andThenM fun _ =>
  -- IGNORE unless it is the first valid vote of the member at the slot.
  (ignoreUnless (!seen.payloadAttestationValidators.contains (data.slot, index))
    "already seen payload attestation from this validator").andThenM fun _ => do
  -- IGNORE unless the clock is in the slot, with the gossip clock disparity at both ends.
  let current ← view.izar.isCurrentSlot config data.slot currentTimeMs
  (ignoreUnless current "payload attestation is not for the current slot").andThenM fun _ =>
  -- IGNORE unless the block of the vote is known.
  match view.header? data.beaconBlockRoot with
  | none => return .ignore "payload attestation's block has not been seen"
  | some (blockSlot, _) =>
  -- REJECT unless the block has a state, since a block without one failed validation.
  match view.state? data.beaconBlockRoot with
  | none => return .reject "payload attestation's block failed validation"
  | some _ =>
  -- IGNORE unless the block is at the slot of the vote.
  (ignoreUnless (blockSlot == data.slot)
    "payload attestation's block is not at the assigned slot").andThenM fun _ => do
  -- REJECT unless the index names a validator of the head state.
  let state ← view.headState config
  match state.validators.data[index.toNat]? with
  | none => return .reject "validator index out of range"
  | some validator => do
  -- REJECT unless the validator sits on the payload committee of the slot, in that state.
  let committee ← (getPtc config state (by decide) data.slot).mapError .accessor
  (rejectUnless (committee.toList.contains index)
    "validator is not in the payload timeliness committee").andThenM fun _ => do
  -- REJECT unless it signed the data under its key in that state.
  let valid ← isValidForkSignatureAtSlot config checks state DOMAIN_PTC_ATTESTER data.slot data
    validator.pubkey index message.signature message.xmssSignature
  return rejectUnless valid "invalid payload attestation signature"

/-! ## Blocks -/

/-- The block hash in the bid of a known block of either fork. -/
def bidBlockHash? (root : Root) : Option Hash32 :=
  match view.izar.blocks[root]? with
  | some block => some (block.body.signedExecutionPayloadBid (by decide)).message.blockHash
  | none => (view.heze.blocks[root]?).map fun block =>
    (block.body.signedExecutionPayloadBid (by decide)).message.blockHash

/-- The checks of an Izar block, with a parent and a head of either fork.

They are those of `validateGloasBeaconBlock`, in the same order.

No check asks for a slot from `IZAR_FORK_EPOCH` on, since the networking text has none.

So an Izar block for a Heze slot can pass, though no state transition takes it. -/
def validateBeaconBlock (seen : Seen) (signed : SignedBeaconBlock preset .pq)
    (currentTimeMs : UInt64) : Except ForkChoiceError ValidationResult :=
  let block := signed.message
  let bid := (block.body.signedExecutionPayloadBid (by decide)).message
  -- IGNORE unless it is the first valid block of its proposer at its slot.
  (ignoreUnless (!seen.proposerSlots.contains (block.slot, block.proposerIndex))
    "block is not the first valid block for this slot and proposer").andThenM fun _ => do
  -- IGNORE unless its slot starts at most the disparity after the clock.
  let future ← view.izar.isFutureSlot config block.slot currentTimeMs
  (ignoreUnless (!future) "block is from a future slot").andThenM fun _ => do
  -- IGNORE unless its slot is after the first slot of the finalized epoch.
  let finalized := view.izar.finalizedCheckpoint
  let finalizedSlot ← (computeStartSlotAtEpoch preset finalized.epoch).mapError .arith
  (ignoreUnless (finalizedSlot < block.slot)
    "block is not from a slot greater than the latest finalized slot").andThenM fun _ =>
  -- REJECT unless the counts of signatures are within the limits, with one for each attester.
  (rejectUnless (hasValidSignatureCounts block.body) "too many signatures").andThenM fun _ =>
  (rejectUnless (attestationSignaturesMatch block.body)
    "attestation has the wrong number of signatures").andThenM fun _ =>
  (attesterSlashingSignaturesOutcome block.body).andThenM fun _ =>
  -- IGNORE unless the parent block is known, and REJECT unless it passed validation.
  match view.header? block.parentRoot, view.bidBlockHash? block.parentRoot with
  | none, _ | _, none => return .ignore "block's parent has not been seen"
  | some (parentSlot, _), some parentHash =>
  match view.state? block.parentRoot with
  | none => return .reject "block's parent is invalid"
  | some parentState => do
  -- REJECT unless the proposer index names a validator of the head state.
  let state ← view.headState config
  match state.validators.data[block.proposerIndex.toNat]? with
  | none => return .reject "proposer index out of range"
  | some proposer => do
  -- REJECT unless the proposer signed the block under its key in that state.
  let valid ← isValidForkSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER block.slot block
    proposer.pubkey block.proposerIndex signed.signature signed.xmssSignature
  (rejectUnless valid "invalid proposer signature").andThenM fun _ => do
  -- IGNORE when the parent is full and the node holds no verified payload of it.
  let full := bid.parentBlockHash == parentHash
  (ignoreUnless (!full || view.isPayloadVerified block.parentRoot)
    "parent payload is not verified").andThenM fun _ =>
  -- REJECT unless the parent is at an earlier slot than the block.
  (rejectUnless (parentSlot < block.slot)
    "block is not from a higher slot than its parent").andThenM fun _ => do
  -- REJECT unless the finalized checkpoint is on the chain of the parent.
  let finalizedBlock ← view.checkpointBlock block.parentRoot finalized.epoch
  (rejectUnless (finalizedBlock == finalized.root)
    "finalized checkpoint is not an ancestor of block").andThenM fun _ =>
  -- REJECT unless the bid commits to at most the most blobs of the epoch of the block.
  (rejectUnless (bid.blobKzgCommitments.data.size ≤
      (config.getBlobParameters (computeEpochAtSlot preset block.slot)).maxBlobsPerBlock.toNat)
    "too many blob kzg commitments").andThenM fun _ =>
  -- REJECT unless the parent block of the bid is the parent of the block.
  (rejectUnless (bid.parentBlockRoot == block.parentRoot)
    "bid's parent does not equal block's parent").andThenM fun _ => do
  -- The state of the parent at the slot of the block, with the upgrade when the slot is past it.
  let advanced ← (processSlotsAcross config checks parentState block.slot).mapError .transition
  -- REJECT unless the proposer of the block is the proposer of its slot in that state.
  let expected ← (getBeaconProposerIndex advanced.state).mapError .accessor
  (rejectUnless (block.proposerIndex == expected)
    "block proposer_index does not match expected proposer").andThenM fun _ =>
  -- When the parent is empty, REJECT unless the bid builds on the latest block hash of that state.
  return rejectUnless (full || some bid.parentBlockHash == advanced.latestBlockHash?)
    "bid does not build on the parent's execution head"

/-! ## Bids -/

/-- The root that fixes the proposer shuffling of an epoch, on the chain of a block. -/
def shufflingDependentRoot (root : Root) (epoch : Epoch) : Except ForkChoiceError Root := do
  let slot ← (computeShufflingDependentSlot preset epoch).mapError .arith
  view.ancestor root slot

/-- Whether an Izar bid builds on the branch of a head that a store of either fork holds.

The checks are those of `Store.isBidCompatibleWithHead`, with the head given. -/
def isBidCompatibleAt {fork : Fork} (store : Store preset fork) (gloas : .glamsterdam ≤ fork)
    (head : ForkChoiceNode) (bid : ExecutionPayloadBid preset .pq) :
    Except ForkChoiceError Bool := do
  let headBlock ← store.block head.root
  let headBid := (headBlock.body.signedExecutionPayloadBid gloas).message
  let onParentPayload := bid.parentBlockHash == headBid.parentBlockHash
  -- A bid on the parent of the head block, and on that payload, would reorg the head.
  if bid.parentBlockRoot == headBlock.parentRoot && onParentPayload then
    let nextSlot ← (addChecked headBlock.slot 1).mapError .arith
    let late ← store.isHeadLate head.root
    let equivocated ← store.isProposerEquivocation head.root
    return nextSlot == bid.slot && (late || equivocated)
  -- Otherwise the bid builds on the head block itself, and on the payload a proposer would choose.
  if bid.parentBlockRoot != head.root then return false
  if ← store.shouldBuildOnFull gloas head bid.slot then
    return bid.parentBlockHash == headBid.blockHash
  return onParentPayload

/-- Whether an Izar bid builds on the branch of the head, with the payload status of the head.

The arrival time, the payload votes and the rival blocks of the head are those of its own part. -/
def isBidCompatibleWithHead (headStatus : PayloadStatus) (bid : ExecutionPayloadBid preset .pq) :
    Except ForkChoiceError Bool :=
  let head : ForkChoiceNode := { root := view.head, payloadStatus := headStatus }
  if view.izar.blocks.contains view.head then isBidCompatibleAt view.izar (by decide) head bid
  else isBidCompatibleAt view.heze (by decide) head bid

/-- Whether the payload of the parent of a bid, of either fork, asks to exit its builder.

It is `EthLib.Consensus.builderMayExit` for a view.

After the upgrade the key of a builder is the request form of an XMSS key.

So a Heze request that names the old BLS key of the builder does not match. -/
def builderMayExit (state : BeaconState preset .pq) (bid : ExecutionPayloadBid preset .pq)
    (builder : Builder) : Except ForkChoiceError Bool := do
  if bid.parentBlockHash != (state.latestExecutionPayloadBid (by decide)).blockHash then
    return false
  match (view.izar.payloads (by decide))[bid.parentBlockRoot]? with
  | some envelope => return envelope.executionRequests.exitsBuilder (by decide) builder
  | none =>
  match (view.heze.payloads (by decide))[bid.parentBlockRoot]? with
  | some envelope => return envelope.executionRequests.exitsBuilder (by decide) builder
  | none => throw (.payloadNotVerified bid.parentBlockRoot)

/-- The checks of an Izar bid, with a parent and a head of either fork.

They are those of `validateExecutionPayloadBid`, in the same order.

The payload status of the head is an input, as the head is. -/
def validateExecutionPayloadBid (seen : Seen) (headStatus : PayloadStatus)
    (signed : SignedExecutionPayloadBid preset .pq) (currentTimeMs : UInt64) :
    Except ForkChoiceError ValidationResult :=
  let bid := signed.message
  -- IGNORE unless its value beats the best value of a valid bid for its slot and its parents.
  --
  -- Only the highest bid for a slot and a parent is forwarded, as EIP-7732 specifies.
  (ignoreUnless ((seen.bestExecutionPayloadBidFor
      (bid.slot, bid.parentBlockHash, bid.parentBlockRoot)).all (· < bid.value))
    "bid is not the highest value bid seen for this slot and parent").andThenM fun _ => do
  -- IGNORE unless the clock is in its slot or in the slot before it.
  let timely ← view.izar.isCurrentOrNextSlot config bid.slot currentTimeMs
  (ignoreUnless timely "bid's slot is not the current or next slot").andThenM fun _ => do
  -- IGNORE unless the payload votes of the slot before it were due.
  --
  -- The proposer of the slot does not select a bid that arrives earlier.
  let due ← view.izar.previousPayloadAttestationDueMs config bid.slot
  (ignoreUnless (due ≤ currentTimeMs)
    "bid is received before the payload attestation deadline").andThenM fun _ =>
  -- REJECT unless its execution payment is 0.
  --
  -- A bid carries no execution payment, as EIP-7732 specifies.
  (rejectUnless (bid.executionPayment == 0) "bid's execution payment must be zero").andThenM
    fun _ =>
  -- REJECT when its block hash is its parent block hash.
  (rejectUnless (bid.blockHash != bid.parentBlockHash)
    "bid's block hash equals its parent block hash").andThenM fun _ =>
  -- Let `e` be the epoch of the slot of the bid.
  let proposalEpoch := computeEpochAtSlot preset bid.slot
  -- REJECT unless it commits to at most the most blobs per block of the blob schedule at `e`.
  (rejectUnless (bid.blobKzgCommitments.data.size ≤
      (config.getBlobParameters proposalEpoch).maxBlobsPerBlock.toNat)
    "too many blob kzg commitments").andThenM fun _ =>
  -- IGNORE unless the parent block is known.
  match view.header? bid.parentBlockRoot with
  | none => return .ignore "bid's parent block root is not a known beacon block"
  | some (parentSlot, _) =>
  -- REJECT unless the parent block is at an earlier slot than the bid.
  (rejectUnless (parentSlot < bid.slot) "bid's slot is not higher than its parent's slot").andThenM
    fun _ =>
  -- IGNORE unless the parent block has a state, which it has once the node imports it.
  match view.state? bid.parentBlockRoot with
  | none => return .ignore "bid's parent block post-state is unavailable"
  | some parentState => do
  -- IGNORE unless `e` is at most the current epoch of that state plus `MIN_SEED_LOOKAHEAD`.
  let parentEpoch := getCurrentEpoch parentState.state
  let lookahead ← (addChecked parentEpoch preset.MIN_SEED_LOOKAHEAD).mapError .arith
  (ignoreUnless (proposalEpoch ≤ lookahead)
    "bid's slot is past the parent's proposer lookahead").andThenM fun _ => do
  -- IGNORE unless the node holds the preferences of the proposer for the slot.
  --
  -- They are keyed by the dependent root of `e` on the chain of the parent block.
  --
  -- A bid for a slot without the preferences of its proposer is not forwarded, as EIP-7732 says.
  let dependentRoot ← view.shufflingDependentRoot bid.parentBlockRoot proposalEpoch
  match seen.proposerPreferencesFor (bid.slot, dependentRoot) with
  | none => return .ignore "matching proposer preferences have not been seen"
  | some preferences =>
  -- IGNORE unless the fee recipient of the bid is the one of the preferences.
  (ignoreUnless (bid.feeRecipient == preferences.feeRecipient)
    "bid's fee recipient does not match the proposer's preference").andThenM fun _ =>
  -- IGNORE unless the node holds a valid envelope whose payload has the parent block hash.
  match seen.executionPayloadGasLimitFor bid.parentBlockHash with
  | none => return .ignore "bid's parent block hash is not a known execution payload"
  | some parentGasLimit => do
  -- IGNORE unless the gas limit moves from the limit of that payload toward the target.
  --
  -- The target is the target gas limit of the preferences.
  let compatible ← (isGasLimitTargetCompatible parentGasLimit bid.gasLimit
    preferences.targetGasLimit).mapError .arith
  (ignoreUnless compatible "bid's gas limit is not compatible with the proposer's target").andThenM
    fun _ => do
  -- IGNORE unless the bid builds on the branch of the head of the fork choice.
  let onHead ← view.isBidCompatibleWithHead headStatus bid
  (ignoreUnless onHead "bid is not compatible with the current head branch").andThenM fun _ => do
  -- REJECT unless its RANDAO mix is the mix of the current epoch of the parent state.
  let randao ← (getRandaoMix parentState.state
    (getCurrentEpoch parentState.state)).mapError .accessor
  (rejectUnless (bid.prevRandao == randao) "bid's previous randao is incorrect").andThenM
    fun _ => do
  -- The parent state at the slot of the bid, across the upgrade when it is a Heze state.
  let state ← parentState.izarStateAt config checks bid.slot
  -- REJECT unless the builder index names a builder of that state.
  match (state.builders (by decide)).data[bid.builderIndex.toNat]? with
  | none => return .reject "builder index out of range"
  | some builder =>
  -- REJECT unless the builder is a payload builder, of version `PAYLOAD_BUILDER_VERSION`.
  (rejectUnless (builder.version == PAYLOAD_BUILDER_VERSION)
    "builder is not a payload builder").andThenM fun _ => do
  -- REJECT unless the builder is active.
  let active ← (isActiveBuilder state (by decide) bid.builderIndex).mapError .accessor
  (rejectUnless active "builder is not active").andThenM fun _ => do
  -- IGNORE unless the builder has fewer valid bids for the slot and parents than its limit.
  let limit ← (getBuilderBidLimit state (by decide) bid.builderIndex).mapError .accessor
  (ignoreUnless (seen.executionPayloadBidCount
      (bid.slot, bid.parentBlockHash, bid.parentBlockRoot, bid.builderIndex) < limit.toNat)
    "builder has reached its bid limit for this slot and parent").andThenM fun _ => do
  -- IGNORE unless the balance of the builder covers the value of the bid.
  let covered ← (canBuilderCoverBid state (by decide) bid.builderIndex bid.value).mapError .accessor
  (ignoreUnless covered "builder cannot cover bid value").andThenM fun _ => do
  -- IGNORE when the parent payload asks to exit the builder.
  let exiting ← view.builderMayExit state bid builder
  (ignoreUnless (!exiting) "builder may exit").andThenM fun _ => do
  -- REJECT unless the builder signed the bid.
  let valid ←
    (verifyExecutionPayloadBidSignature config checks state (by decide) signed).mapError .transition
  return rejectUnless valid "invalid bid signature"

/-! ## Preferences of proposers -/

/-- Whether a block may be the last block at or before a slot, on some branch of either fork. -/
def isValidDependentRoot (root : Root) (dependentSlot : Slot) : Bool :=
  -- It may be when it is the head, or when a known block after the slot has it as parent.
  decide (root = view.head) ||
    (view.izar.blocks.toList.any fun (_, block) =>
      block.parentRoot = root ∧ dependentSlot < block.slot) ||
    view.heze.blocks.toList.any fun (_, block) =>
      block.parentRoot = root ∧ dependentSlot < block.slot

/-- The checks of Izar preferences, with a dependent block of either fork.

They are those of `validateProposerPreferences`, in the same order.

Preferences for the epoch after the upgrade depend on the last Heze block.

So their proposer and their key come from its state across the upgrade. -/
def validateProposerPreferences (seen : Seen) (signed : SignedProposerPreferences .pq)
    (currentTimeMs : UInt64) : Except ForkChoiceError ValidationResult :=
  let preferences := signed.message
  let proposalEpoch := computeEpochAtSlot preset preferences.proposalSlot
  -- IGNORE unless these are the first valid preferences for the proposal slot and dependent root.
  (ignoreUnless
    (seen.proposerPreferencesFor (preferences.proposalSlot, preferences.dependentRoot)).isNone
    "already seen preferences for this dependent root and proposal slot").andThenM fun _ =>
  -- IGNORE before Gloas, and for the upgrade epoch.
  (ignoreUnless (config.GLOAS_FORK_EPOCH ≤ proposalEpoch) "proposal epoch is pre-gloas").andThenM
    fun _ =>
  (ignoreUnless (!proposalAtUpgrade config .pq proposalEpoch)
    "proposal epoch is the upgrade epoch").andThenM fun _ => do
  -- IGNORE when the proposal slot has started, or when its proposer is not known yet.
  let past ← view.izar.isPastSlot config preferences.proposalSlot currentTimeMs
  (ignoreUnless (!past) "proposal slot has already started").andThenM fun _ => do
  let start ← (computeShufflingLookaheadStartSlot preset proposalEpoch).mapError .arith
  let future ← view.izar.isFutureSlot config start currentTimeMs
  (ignoreUnless (!future) "proposer for the proposal slot is not yet known").andThenM fun _ => do
  -- IGNORE unless the dependent block is known and has a state.
  match view.header? preferences.dependentRoot with
  | none => return .ignore "dependent block has not been seen"
  | some (blockSlot, _) =>
  match view.state? preferences.dependentRoot with
  | none => return .ignore "dependent block failed validation"
  | some dependentState => do
  -- REJECT when the dependent block is after the dependent slot.
  let dependentSlot ← (computeShufflingDependentSlot preset proposalEpoch).mapError .arith
  (rejectUnless (blockSlot ≤ dependentSlot)
    "dependent block is after the shuffling dependent slot").andThenM fun _ => do
  -- IGNORE unless the dependent block is a possible one.
  (ignoreUnless (view.isValidDependentRoot preferences.dependentRoot dependentSlot)
    "dependent block is not a possible dependent block").andThenM fun _ => do
  -- The state of the dependent block at the start of the lookahead, across the upgrade.
  let state ← dependentState.izarLookaheadState config checks start
  -- REJECT unless the validator is the proposer of the proposal slot in its lookahead.
  let proposer ← lookaheadProposer state (by decide) start preferences.proposalSlot
  (rejectUnless (proposer == preferences.validatorIndex)
    "validator is not the proposer for the given slot").andThenM fun _ => do
  -- REJECT unless the validator signed the preferences with its key in that state.
  let valid ← isValidProposerPreferencesSignature config checks state signed
  return rejectUnless valid "invalid proposer preferences signature"

/-! ## Slashings -/

/-- The checks of an Izar proposer slashing, with a head of either fork.

They are those of `validateProposerSlashing`, in the same order.

The proposer, its key and the current epoch come from `headState`. -/
def validateProposerSlashing (seen : Seen) (slashing : ProposerSlashing .pq) :
    Except ForkChoiceError ValidationResult :=
  let header1 := slashing.signedHeader1.message
  let header2 := slashing.signedHeader2.message
  let index := header1.proposerIndex
  -- IGNORE when a valid proposer slashing of the proposer was already seen.
  (ignoreUnless (!seen.proposerSlashingIndices.contains index)
    "already seen proposer slashing for this proposer").andThenM fun _ =>
  -- REJECT unless the two headers have one slot and one proposer, and differ.
  (rejectUnless (header1.slot == header2.slot) "header slots do not match").andThenM fun _ =>
  (rejectUnless (header1.proposerIndex == header2.proposerIndex)
    "header proposer indices do not match").andThenM fun _ =>
  (rejectUnless (header1 != header2) "headers are not different").andThenM fun _ => do
  let state ← view.headState config
  -- REJECT unless the proposer index names a validator of the head state.
  match state.validators.data[index.toNat]? with
  | none => return .reject "proposer index out of range"
  | some proposer =>
  -- REJECT unless the proposer is slashable at the current epoch of that state.
  (rejectUnless (isSlashableValidator proposer (getCurrentEpoch state))
    "proposer is not slashable").andThenM fun _ => do
  -- REJECT unless the proposer signed both headers, under its key in that state.
  let valid1 ← isValidHeaderSignature config checks state proposer.pubkey index
    slashing.signedHeader1
  (rejectUnless valid1 "invalid proposer slashing signature").andThenM fun _ => do
  let valid2 ← isValidHeaderSignature config checks state proposer.pubkey index
    slashing.signedHeader2
  return rejectUnless valid2 "invalid proposer slashing signature"

/-- The checks of an Izar attester slashing, with a head of either fork.

They are those of `validateAttesterSlashing` from Izar, in the same order.

The registry, the keys and the current epoch come from `headState`. -/
def validateAttesterSlashing (seen : Seen) (slashing : AttesterSlashing preset .pq)
    (currentTimeMs : UInt64) : Except ForkChoiceError ValidationResult := do
  -- IGNORE during the pause of attester slashings, which ends at Izar.
  let opened ← attesterSlashingsOpen config view.izar currentTimeMs
  (ignoreUnless opened "attester slashings are disabled").andThenM fun _ =>
  let slashable := slashableIndices slashing
  -- REJECT when both attestations together carry more signatures than a block can.
  (rejectUnless (attesterSlashingSignaturesFit slashing)
    "too many attester slashing signatures").andThenM fun _ =>
  -- IGNORE unless one validator that both name is not among the seen ones.
  (ignoreUnless (slashable.any (!seen.attesterSlashingIndices.contains ·))
    "all attester slashing indices already seen").andThenM fun _ =>
  -- REJECT unless the two data are slashable together.
  (rejectUnless (isSlashableAttestationData slashing.attestation1.data
    slashing.attestation2.data) "attestation data is not slashable").andThenM fun _ => do
  let state ← view.headState config
  -- REJECT unless every index names a validator of the head state.
  (rejectUnless (indicesInRange state slashing.attestation1)
    "validator index out of range in indexed attestation 1").andThenM fun _ => do
  (rejectUnless (indicesInRange state slashing.attestation2)
    "validator index out of range in indexed attestation 2").andThenM fun _ =>
  -- REJECT unless each attestation has sorted indices with one signature for each.
  (indexedAttestationStructure (by decide) 1 slashing.attestation1).andThenM fun _ =>
  (indexedAttestationStructure (by decide) 2 slashing.attestation2).andThenM fun _ =>
  -- REJECT unless one validator that both name is slashable at the epoch of that state.
  (rejectUnless (slashable.any (isSlashableIndex state))
    "no slashable validators in intersection").andThenM fun _ => do
  -- REJECT unless the signatures of both attestations are valid in that state.
  let valid1 ← (isValidIndexedAttestation config checks state slashing.attestation1).mapError
    .transition
  (rejectUnless valid1 "invalid indexed attestation 1").andThenM fun _ => do
  let valid2 ← (isValidIndexedAttestation config checks state slashing.attestation2).mapError
    .transition
  return rejectUnless valid2 "invalid indexed attestation 2"

end CrossingView

end EthLib.Consensus
