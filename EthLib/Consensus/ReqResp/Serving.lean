module

public import EthLib.Consensus.Accessors
public import EthLib.Consensus.ForkSchedule
public import EthLib.Consensus.ReqResp.Validity
public import EthLib.Consensus.Transition.Basic
public import EthLib.Consensus.Transition.Payload
public import EthLib.Consensus.Xmss

/-!
# `Consensus.ReqResp.Serving`

What a node serves to requests for blocks by range or by head, and how it backfills blocks.

A node holds the blocks of its chain from its earliest available slot.

A range request that starts below that slot gets ResourceUnavailable.

It must hold the blocks of the recent epochs of block requests, and those from its finalized epoch.

A node that starts from a checkpoint backfills the blocks before it, down from the anchor block.

Each backfilled block is the parent of the block after it, and carries its proposer's signature.

From Fulu, the status of a node gives the earliest slot that it serves.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-! ## The items of a range -/

/-- The items of a list that answer a request for a range of slots, up to a limit.

The given function reads the slot of each item.

The caller passes the items in increasing order of slot, and the answer keeps that order. -/
def itemsInRange {α : Type} (slotOf : α → Slot) (startSlot : Slot) (count : UInt64) (limit : Nat)
    (items : List α) : List α :=
  -- The items from the start slot, while they lie in the range.
  let fromStart := items.dropWhile (fun item => slotOf item < startSlot)
  let inRange := fromStart.takeWhile (fun item => InCountRange startSlot count (slotOf item))
  -- At most the count of the request, and at most the limit.
  inRange.take (min count.toNat limit)

/-! ## Serving blocks by range -/

/-- The blocks of its chain that a node holds, from its earliest available slot.

The model assumes the blocks in increasing order of slot; the theorems take it as a hypothesis. -/
structure BlockHistory where
  /-- The slot from which the node holds every block of its chain. -/
  earliestAvailableSlot : Slot
  /-- The blocks that the node holds, assumed in increasing order of slot. -/
  blocks : List ResponseBlock
  deriving DecidableEq, Repr

/-- The answer of a node to a request for blocks by range. -/
inductive BlocksByRangeAnswer where
  /-- The blocks of the response. -/
  | blocks (blocks : List ResponseBlock)
  /-- The error ResourceUnavailable: the node does not hold the start of the range. -/
  | resourceUnavailable
  deriving DecidableEq, Repr

/-- The answer of a node to a request for blocks by range, at a fork.

A range that starts below the earliest available slot gets ResourceUnavailable.

Otherwise the answer is the blocks of the range, in order, up to the count and the request limit. -/
def serveBlocksByRange (config : Config) (fork : Base.Fork) (history : BlockHistory)
    (request : BeaconBlocksByRangeRequest) : BlocksByRangeAnswer :=
  -- The node does not hold the blocks before its earliest available slot.
  if request.startSlot < history.earliestAvailableSlot then .resourceUnavailable
  -- Else the blocks of the range, at most the count of the request and the limit of the fork.
  else .blocks (itemsInRange ResponseBlock.slot request.startSlot request.count
    (config.maxRequestBlocks fork).toNat history.blocks)

/-- The first slot of the epochs of block requests; the caller passes the fork of the current epoch.

It is the first slot of epoch `max(0, e - m)`, for the current epoch `e` and `m` epochs of requests.

It fails when the epochs of block requests or the first slot have no 64-bit value. -/
def blockRequestWindowStart (config : Config) (fork : Base.Fork) (currentEpoch : Epoch) :
    Except ArithError Slot := do
  -- `max(GENESIS_EPOCH, e - m)`, for the current epoch `e` and the epochs `m` of block requests.
  --
  -- The genesis epoch is 0, so this is `e - m`, stopping at 0.
  let minEpochs ← config.computeMinEpochsForBlockRequests fork
  computeStartSlotAtEpoch preset (saturatingSub currentEpoch minEpochs)

/-- The first slot whose block a node must serve; the caller passes the fork of the current epoch.

It is the first slot of epoch `max(0, e - m)`, for the current epoch `e` and `m` epochs of requests.

It is the first slot of the finalized epoch when that slot is lower.

It fails when the epochs of block requests or a first slot have no 64-bit value. -/
def requiredEarliestSlot (config : Config) (fork : Base.Fork)
    (currentEpoch finalizedEpoch : Epoch) : Except ArithError Slot := do
  -- The first slot of the epochs of block requests.
  let windowStart ← blockRequestWindowStart (preset := preset) config fork currentEpoch
  -- The blocks after the finalized checkpoint are those after the first slot of its epoch.
  let finalizedStart ← computeStartSlotAtEpoch preset finalizedEpoch
  -- The lower of the two first slots.
  return if windowStart ≤ finalizedStart then windowStart else finalizedStart

/-! ## Serving blocks by head -/

/-- The held blocks along the ancestry of a root, newest first, at most `remaining` of them.

The walk stops at a block it does not hold or that lies below the given first slot.

The optional slot is that of the child; each block must lie below it. -/
def blocksByHeadFrom (lookup : Root → Option ResponseBlock) (earliestSlot : Slot) :
    (remaining : Nat) → (root : Root) → (childSlot : Option Slot) → List ResponseBlock
  | 0, _, _ => []
  | remaining + 1, root, childSlot =>
    -- A missing block ends the response.
    match lookup root with
    | none => []
    | some block =>
      -- The block must have the root it is held under, and lie at or after the first slot.
      --
      -- A parent must be below its child.
      if block.root = root ∧ earliestSlot ≤ block.slot ∧
          childSlot.all (fun slot => block.slot < slot) = true then
        -- The next block is the parent of this one.
        block :: blocksByHeadFrom lookup earliestSlot remaining block.parentRoot (some block.slot)
      else []

/-- The answer of a node to a request for blocks by head, a protocol of Fulu.

The caller passes the fork of the current epoch, and the blocks that the node holds by root.

It fails when the first slot of the epochs of block requests has no 64-bit value. -/
def serveBlocksByHead (config : Config) (fork : Base.Fork) (lookup : Root → Option ResponseBlock)
    (currentEpoch : Epoch) (request : BeaconBlocksByHeadRequest) :
    Except ArithError (List ResponseBlock) := do
  -- The first slot of the epochs that clients must serve.
  --
  -- The walk stops before an ancestor below it, and a head below it gets no blocks.
  let windowStart ← blockRequestWindowStart (preset := preset) config fork currentEpoch
  -- Start at the requested root and serve at most the count and the Deneb request limit.
  return blocksByHeadFrom lookup windowStart
    (min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat) request.beaconRoot none

/-! ## Backfill -/

/-- Why a backfilled block is rejected. -/
inductive BackfillError where
  /-- A root cannot be computed. -/
  | ssz (error : Err)
  /-- The proposer of a block is not a validator of the state. -/
  | accessor (error : AccessorError)
  /-- A block does not have the root that the block after it names as its parent.

  The error gives the expected root, then the root of the block. -/
  | unexpectedRoot (expected actual : Root)
  /-- A block is not at a lower slot than the block after it.

  The error gives the slot of the block, then the slot of the block after it. -/
  | notLower (slot childSlot : Slot)
  /-- The signature of the proposer of the block with the root does not verify. -/
  | invalidSignature (root : Root)
  /-- The state has no key of the scheme of the block with the root, so no signature is checked.

  It says nothing about the block or about the peer that sent it. -/
  | noKeyForScheme (root : Root)
  deriving Repr

/-- One backfilled block: it is the parent of the block after it, and its proposer signed it.

The state is the anchor state, which holds the key of the proposer.

The genesis block has no proposer, so its signature is not checked.

The fork of the block chooses the scheme: BLS before Izar, leanXMSS from Izar.

The BLS key and, from Heze, the registered XMSS key are read from the anchor state.

An Izar state holds no BLS key, since the upgrade of [EIP-8530] replaces each one.

So below an Izar anchor, a block from before Izar gives `noKeyForScheme`.

A node must check that signature, so it needs a BLS key from another source.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8530.md

The result is what a response check reads from the block. -/
def backfillBlock {blockFork : Base.Fork} (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) (expected : Root) (childSlot : Slot)
    (signed : SignedBeaconBlock preset blockFork) : Except BackfillError ResponseBlock := do
  let block ← (ResponseBlock.ofSigned signed).mapError .ssz
  -- The block is the parent that the block after it names, at a lower slot.
  unless block.root = expected do throw (.unexpectedRoot expected block.root)
  unless block.slot < childSlot do throw (.notLower block.slot childSlot)
  -- The genesis block carries no signature of a proposer.
  if block.slot = GENESIS_SLOT then return block
  -- The proposer signs at the fork version of the epoch of the block.
  let proposer ← (getValidator anchorState signed.message.proposerIndex).mapError .accessor
  let version := config.computeForkVersion (computeEpochAtSlot preset signed.message.slot)
  let domain ← (computeDomain config DOMAIN_BEACON_PROPOSER version
    anchorState.genesisValidatorsRoot).mapError .ssz
  let signingRoot ← (computeSigningRoot signed.message domain).mapError .ssz
  -- The signature is BLS before Izar, and leanXMSS from Izar.
  let valid ← if izar : .izar ≤ blockFork then
    if heze : .hegota ≤ fork then
      pure (checks.xmssVerify (getValidatorXmssPubkey anchorState heze signed.message.proposerIndex)
        (pqSigningMessage signingRoot) (signed.xmssSignature izar))
    else throw (.noKeyForScheme block.root)
    else if .izar ≤ fork then throw (.noKeyForScheme block.root)
    else pure (checks.verify proposer.pubkey (bytesOfVector signingRoot)
      (signed.signature (Nat.lt_of_not_le izar)))
  unless valid do
    throw (.invalidSignature block.root)
  return block

/-! ## Backfill of envelopes -/

/-- Why a backfilled envelope is rejected. -/
inductive BackfillEnvelopeError where
  /-- A root or a list of requests cannot be computed. -/
  | ssz (error : Err)
  /-- The signer of the envelope has no entry in its registry. -/
  | accessor (error : AccessorError)
  /-- The block after the block of the envelope does not name its block hash as the parent hash.

  The error gives the parent hash of that block, then the block hash of the payload. -/
  | notCanonicalChild (parentBlockHash blockHash : Hash32)
  /-- The envelope disagrees with its block or the bid of its block. -/
  | mismatch (error : TransitionError)
  /-- The execution layer rejects the block hash of the payload. -/
  | invalidBlockHash (blockHash : Hash32)
  /-- The signature of the envelope does not verify.

  The error gives the builder of the envelope, then the root of its block. -/
  | invalidSignature (builder : BuilderIndex) (blockRoot : Root)
  deriving Repr

/-- Gloas `verify_backfilled_execution_payload_envelope`.

The envelope of a block is checked against that block and its child in the canonical chain. -/
def verifyBackfilledExecutionPayloadEnvelope {nextConsensusFork : Base.Fork}
    (gloas : .glamsterdam ≤ fork)
    (nextGloas : .glamsterdam ≤ nextConsensusFork) (block : BeaconBlock preset fork)
    (nextBlock : BeaconBlock preset nextConsensusFork)
    (envelope : ExecutionPayloadEnvelope preset fork)
    (engine : ExecutionEngine preset fork) : Except BackfillEnvelopeError Unit := do
  -- The child of the block in the canonical chain builds on the payload of the envelope.
  let nextBid := (nextBlock.body.signedExecutionPayloadBid nextGloas).message
  ensure (nextBid.parentBlockHash = envelope.payload.blockHash)
    (.notCanonicalChild nextBid.parentBlockHash envelope.payload.blockHash)
  -- The envelope agrees with its block and the bid of that block.
  let bid := (block.body.signedExecutionPayloadBid gloas).message
  let blockRoot ← (SszType.hashTreeRoot block).mapError .ssz
  (executionPayloadEnvelopeMatchesBlock gloas envelope blockRoot block.slot block.parentRoot
    bid.parentBlockHash bid).mapError .mismatch
  -- The execution layer accepts the block hash of the payload.
  let requests ← (getExecutionRequestsList envelope.executionRequests).mapError .ssz
  ensure (engine.isValidBlockHash envelope.payload (fun _ => envelope.parentBeaconBlockRoot)
    (fun _ => requests) = true) (.invalidBlockHash envelope.payload.blockHash)

/-- Gloas `is_original_builder`.

It holds when the builder at the index in the state already held that index at the slot.

An index past the registry is not an original builder. -/
def isOriginalBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (builderIndex : BuilderIndex) (slot : Slot) : Bool :=
  match (state.builders gloas).data[builderIndex.toNat]? with
  | some builder => decide (builder.depositEpoch < computeEpochAtSlot preset slot)
  | none => false

/-- Gloas `verify_backfilled_execution_payload_envelope_signature`, with the PQ override.

The state is any state at or after the block, so the fork of the block is at most its fork. -/
def verifyBackfilledExecutionPayloadEnvelopeSignature {blockFork : Base.Fork} (config : Config)
    (checks : SignatureChecks) (state : BeaconState preset fork) (later : blockFork ≤ fork)
    (gloas : .glamsterdam ≤ blockFork) (block : BeaconBlock preset blockFork)
    (signed : SignedExecutionPayloadEnvelope preset blockFork) :
    Except BackfillEnvelopeError Unit := do
  let envelope := signed.message
  let stateGloas : .glamsterdam ≤ fork := Nat.le_trans gloas later
  -- A signer whose key the state does not know is not checked.
  --
  -- A self-build is signed by the proposer.
  --
  -- Any other envelope is signed by its builder, known when it already held its index.
  let invalid :=
    BackfillEnvelopeError.invalidSignature envelope.builderIndex envelope.beaconBlockRoot
  let original := isOriginalBuilder state stateGloas envelope.builderIndex block.slot
  -- The domain is that of builders at the fork version of the epoch of the block.
  let domain : Except BackfillEnvelopeError Domain := (computeDomain config DOMAIN_BEACON_BUILDER
    (config.computeForkVersion (computeEpochAtSlot preset block.slot))
    state.genesisValidatorsRoot).mapError .ssz
  if izar : .izar ≤ fork then
    -- [New in Izar:EIP8530] A block before the fork has a BLS signature.
    --
    -- The state holds no BLS key.
    --
    -- So it is not checked.
    if computeEpochAtSlot preset block.slot < config.IZAR_FORK_EPOCH then return
    let heze : .hegota ≤ fork := Nat.le_trans (by decide) izar
    let key? : Option XMSSPubkey ←
      if envelope.builderIndex = BUILDER_INDEX_SELF_BUILD then
        (getValidator state block.proposerIndex).mapError .accessor |>.map (some ·.xmssPubkey)
      else if original then
        (getBuilderXmssPubkey state heze envelope.builderIndex).mapError .accessor |>.map some
      else pure none
    let some key := key? | return
    let signingRoot ← (computeSigningRoot envelope (← domain)).mapError .ssz
    -- A block from the fork has an XMSS signature, so one of an earlier fork has none to check.
    let valid := if xmss : .izar ≤ blockFork then
      checks.xmssVerify key (pqSigningMessage signingRoot) (signed.xmssSignature xmss)
      else false
    unless valid do throw invalid
  else
    let key? : Option Cryptography.Bls.BLSPubkey ←
      if envelope.builderIndex = BUILDER_INDEX_SELF_BUILD then
        (getValidator state block.proposerIndex).mapError .accessor |>.map (some ·.pubkey)
      else if original then
        (getBuilder state stateGloas envelope.builderIndex).mapError .accessor
          |>.map (some ·.pubkey)
      else pure none
    let some key := key? | return
    let signingRoot ← (computeSigningRoot envelope (← domain)).mapError .ssz
    let before : blockFork < .izar := Nat.lt_of_le_of_lt later (Nat.lt_of_not_le izar)
    unless checks.verify key (bytesOfVector signingRoot) (signed.signature before) = true do
      throw invalid

/-- The backfill of blocks, newest first, below a block with a parent root and a slot.

The result lists the blocks in increasing order of slot. -/
def backfillBlocks (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) :
    (expectedRoot : Root) → (childSlot : Slot) →
      (blocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)) →
      Except BackfillError (List ResponseBlock)
  | _, _, [] => pure []
  | expectedRoot, childSlot, ⟨_, signed⟩ :: older => do
    -- The newest block is the parent of the block above, and the next one is its own parent.
    let block ← backfillBlock config checks anchorState expectedRoot childSlot signed
    let earlier ← backfillBlocks config checks anchorState block.parentRoot block.slot older
    return earlier ++ [block]

/-- The backfill below the anchor block: the newest block is the parent of the anchor block.

The anchor block is the latest block header of the anchor state; the node holds it already. -/
def backfillFromAnchor (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork)
    (blocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)) :
    Except BackfillError (List ResponseBlock) :=
  let anchor := anchorState.latestBlockHeader
  backfillBlocks config checks anchorState anchor.parentRoot anchor.slot blocks

/-! ## The earliest available slot of a status -/

/-- From Fulu: the earliest available slot that a node gives in its status.

It is the slot of its earliest block, from which it serves all blocks.

A node that serves all blocks of the retention period of sidecars, but not all sidecars, differs.

It gives the earliest slot from which it serves all sidecars instead.

The caller passes the retention start: the earlier start of the blob and column retention periods.

A node that lacks blocks of that period gives its earliest block, a case the source leaves open. -/
def advertisedEarliestSlot (blockEarliest sidecarEarliest retentionStart : Slot) : Slot :=
  -- All blocks of the retention period, but not all its sidecars: the earliest slot of sidecars.
  if blockEarliest ≤ retentionStart ∧ retentionStart < sidecarEarliest then sidecarEarliest
  -- Otherwise the slot of the earliest block.
  else blockEarliest

end EthLib.Consensus
