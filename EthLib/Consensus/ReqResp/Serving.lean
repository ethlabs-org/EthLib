module

public import EthLib.Consensus.Accessors
public import EthLib.Consensus.ForkChoice.Store
public import EthLib.Consensus.ForkSchedule
public import EthLib.Consensus.ReqResp.Validity
public import EthLib.Consensus.Transition.Basic
public import EthLib.Consensus.Transition.Payload
public import EthLib.Consensus.Xmss

/-!
# `Consensus.ReqResp.Serving`

What a node serves to a request for blocks by range, and how it backfills the blocks it serves.

A node holds the blocks of its chain from its earliest available slot.

It answers a request that starts below that slot with the error ResourceUnavailable.

It must hold the blocks of the recent epochs of block requests, and those from its finalized epoch.

A node that starts from a checkpoint backfills the blocks before it, down from the anchor block.

Each backfilled block is the parent of the block after it, and carries its proposer's signature.

From Gloas, a node serves the envelopes of the payloads that are part of its chain.

The next block of the chain, or the status of the head, says whether a payload is part of it.

From Fulu, the status of a node gives the earliest slot that it serves.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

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
  else
    -- The blocks from the start slot, while they lie in the range.
    let fromStart := history.blocks.dropWhile (fun block => block.slot < request.startSlot)
    let inRange := fromStart.takeWhile (fun block => request.containsSlot block.slot)
    -- At most the count of the request, and at most the request limit of the fork.
    .blocks (inRange.take (min request.count.toNat (config.maxRequestBlocks fork).toNat))

/-- The first slot whose block a node must serve; the caller passes the fork of the current epoch.

It is the first slot of epoch `max(0, e - m)`, for the current epoch `e` and `m` epochs of requests.

It is the first slot of the finalized epoch when that slot is lower.

It fails when the epochs of block requests or a first slot have no 64-bit value. -/
def requiredEarliestSlot (config : Config) (fork : Base.Fork)
    (currentEpoch finalizedEpoch : Epoch) : Except ArithError Slot := do
  -- `max(GENESIS_EPOCH, e - m)`, for the current epoch `e` and the epochs `m` of block requests.
  --
  -- The genesis epoch is 0, so this is `e - m`, stopping at 0.
  let minEpochs ← config.computeMinEpochsForBlockRequests fork
  let windowStart ← computeStartSlotAtEpoch preset (saturatingSub currentEpoch minEpochs)
  -- The blocks after the finalized checkpoint are those after the first slot of its epoch.
  let finalizedStart ← computeStartSlotAtEpoch preset finalizedEpoch
  -- The lower of the two first slots.
  return if windowStart ≤ finalizedStart then windowStart else finalizedStart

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

/-! ## Serving payload envelopes by range -/

/-- What a node reads from one block of its chain to serve payload envelopes, from Gloas. -/
structure EnvelopeBlock where
  /-- The slot of the block. -/
  slot : Slot
  /-- The root of the block, without its signature. -/
  root : Root
  /-- The hash of the parent execution block, from the bid of the block. -/
  parentBlockHash : Hash32
  /-- The hash of the execution block that the bid of the block commits to. -/
  blockHash : Hash32
  /-- The envelope of the block, when the node holds it. -/
  envelope : Option ResponseEnvelope
  deriving DecidableEq, Repr

/-- What a node reads from a signed block and the envelope that it holds for that block.

It fails when the root of the block cannot be computed. -/
def EnvelopeBlock.ofSigned (gloas : .glamsterdam ≤ fork) (block : SignedBeaconBlock preset fork)
    (envelope : Option (SignedExecutionPayloadEnvelope preset fork)) :
    Except Err EnvelopeBlock := do
  let bid := (block.message.body.signedExecutionPayloadBid gloas).message
  let root ← SszType.hashTreeRoot block.message
  return { slot := block.message.slot
           root
           parentBlockHash := bid.parentBlockHash
           blockHash := bid.blockHash
           envelope := envelope.map (ResponseEnvelope.ofSigned gloas) }

/-- The status of the payload of a block in a chain, given the next block of that chain.

It is full exactly when the bid of the next block builds on the payload of the block. -/
def EnvelopeBlock.payloadStatus (block next : EnvelopeBlock) : PayloadStatus :=
  if next.parentBlockHash = block.blockHash then .full else .empty

/-- The chain of a node from Gloas, up to its head, with the envelopes that the node holds.

The model assumes the blocks in increasing order of slot; the theorems take it as a hypothesis. -/
structure EnvelopeHistory where
  /-- The slot from which the node holds every block of its chain. -/
  earliestAvailableSlot : Slot
  /-- The blocks of the chain that the node holds, from the oldest to the head. -/
  blocks : List EnvelopeBlock
  /-- The payload status of the head node of the fork choice. -/
  headStatus : PayloadStatus
  deriving DecidableEq, Repr

/-- The blocks of a chain whose payloads are part of it, given the payload status of its head.

A block before the head is one when the next block builds on its payload.

The head is one when its node is full. -/
def EnvelopeHistory.fullBlocks (headStatus : PayloadStatus) :
    List EnvelopeBlock → List EnvelopeBlock
  | [] => []
  -- No block follows the head, so the fork choice gives its status.
  | [head] => if headStatus = .full then [head] else []
  -- The next block of the chain decides, even when it is past the requested slots.
  | block :: next :: rest =>
    if block.payloadStatus next = .full then block :: fullBlocks headStatus (next :: rest)
    else fullBlocks headStatus (next :: rest)

/-- The blocks in the requested slots whose payloads are part of the chain of the node.

It names a block even when the node does not hold its envelope. -/
def EnvelopeHistory.requestedBlocks (history : EnvelopeHistory)
    (request : ExecutionPayloadEnvelopesByRangeRequest) : List EnvelopeBlock :=
  (fullBlocks history.headStatus history.blocks).filter fun block =>
    decide (InCountRange request.startSlot request.count block.slot)

/-- Whether a list of envelopes follows the rule for a server of payload envelopes by range.

The rule covers a response of envelopes, and reads the chain of the server.

The requester check cannot tell whether the last envelope of a response belongs to that chain. -/
def FollowsEnvelopeServeRule (config : Config) (fork : Base.Fork) (history : EnvelopeHistory)
    (request : ExecutionPayloadEnvelopesByRangeRequest) (envelopes : List ResponseEnvelope) :
    Prop :=
  -- The envelopes MUST be of payloads of the chain, in the requested slots.
  --
  -- So the response MUST NOT have the envelope of a block that the chain leaves empty.
  --
  -- They MUST be consecutive in that chain, with no payload left out between two of them.
  ∃ blocks, blocks <:+: history.requestedBlocks request ∧
    -- They are the envelopes that the node holds for these blocks.
    blocks.map (·.envelope) = envelopes.map some ∧
    -- Each of them names the root of its block.
    envelopes.map (·.beaconBlockRoot) = blocks.map (·.root) ∧
    -- The response MUST NOT pass the request limits.
    blocks.length ≤ (config.maxRequestBlocks fork).toNat ∧
    blocks.length ≤ config.MAX_REQUEST_PAYLOADS.toNat ∧
    -- The response MUST start with the first payload of the range, if the node has its envelope.
    --
    -- The node MAY stop after any later envelope.
    ∀ first, (history.requestedBlocks request).head? = some first → first.envelope.isSome →
      blocks.head? = some first

/-- What a node answers to a request for payload envelopes by range. -/
inductive ExecutionPayloadEnvelopesByRangeAnswer where
  /-- The envelopes of the response. -/
  | envelopes (envelopes : List ResponseEnvelope)
  /-- The error ResourceUnavailable: the node does not hold the start of the range. -/
  | resourceUnavailable
  deriving DecidableEq, Repr

/-- The answer of a node to a request for payload envelopes by range, at a fork.

It refuses when `serveBlocksByRange` does, and when it lacks the first envelope of the range.

These refusals are a choice of this server: the source gives the error as a SHOULD.

It stops at the next envelope that it lacks, since the payload after it would not link. -/
def serveExecutionPayloadEnvelopesByRange (config : Config) (fork : Base.Fork)
    (history : EnvelopeHistory) (request : ExecutionPayloadEnvelopesByRangeRequest) :
    ExecutionPayloadEnvelopesByRangeAnswer :=
  let requested := history.requestedBlocks request
  -- The node does not hold the blocks before its earliest slot, or the first envelope due.
  if request.startSlot < history.earliestAvailableSlot ||
      requested.head?.any (·.envelope.isNone) then .resourceUnavailable
  else
    -- The envelopes from the first one on, up to one that it lacks and up to the request limits.
    let held := requested.takeWhile (·.envelope.isSome)
    .envelopes ((held.take (min (config.maxRequestBlocks fork).toNat
      config.MAX_REQUEST_PAYLOADS.toNat)).filterMap (·.envelope))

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
