module

public import EthLib.Consensus.Gossip.Block
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.Gossip.Block
public import EthLib.Consensus.Proofs.Gossip.BlockAttestationCount
public import EthLib.Consensus.Proofs.Gossip.Payload
public import EthLib.Consensus.Proofs.Transition.BlockRoots
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Networking.Proofs.Gossip.Validation
import EthLib.Consensus.Proofs.Transition.Execution

/-!
# Proofs: the block topic against the block handler

A block that the topic rejects is invalid, and its sender is penalized.

So a check that rejects a block that the block handler accepts penalizes an honest peer.

The topic rejects a new block that the handler accepts only for the reasons listed below.

Before PQ there are three; from PQ an attestation that fails `attestationSignaturesMatch` adds one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {store : Store preset fork} {sources : BlockSources preset fork}
  {signed : SignedBeaconBlock preset fork} {blockRoot : Root}

/-- From PQ, a new block that the block handler accepts passes the signature check of the topic.

The operations step checks the same counts.

So the topic rejects a new block for too many signatures only if the handler fails. -/
theorem hasValidSignatureCounts_of_onBlock (gloas : .glamsterdam ≤ fork)
    {after : Store preset fork} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    .pq ≤ fork → hasValidSignatureCounts signed.message.body = true := by
  obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, operatedOk⟩ := processBlock_operations gloas computed
  obtain ⟨run, -⟩ := processOperations_steps_of_gloas gloas operatedOk
  exact run.signaturesBounded

/-- From Gloas, take a new block that the block handler accepts.

It passes the attester slashing check of the topic.

The operations step checks both indexed attestations of each attester slashing.

From PQ a valid indexed attestation carries one signature for each attesting index. -/
theorem attesterSlashingSignaturesOutcome_of_onBlock (gloas : .glamsterdam ≤ fork)
    {after : Store preset fork} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    attesterSlashingSignaturesOutcome signed.message.body = .accept := by
  obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, operatedOk⟩ := processBlock_operations gloas computed
  obtain ⟨run, -⟩ := processOperations_steps_of_gloas gloas operatedOk
  refine attesterSlashingSignaturesOutcome_eq_accept.mpr fun pq slashing member => ?_
  -- The run processes the slashing on the state that the earlier slashings leave.
  obtain ⟨_, _, _, _, -, _, step⟩ :=
    foldlM_ok_of_mem (Array.mem_toList_iff.mpr member) run.attesterSlashedOk
  obtain ⟨-, valid1, valid2⟩ := processAttesterSlashing_checks step
  exact ⟨(isValidIndexedAttestation_xmss_size pq valid1).trans Array.length_toList,
    (isValidIndexedAttestation_xmss_size pq valid2).trans Array.length_toList⟩

/-- From Gloas, a new block that the block handler accepts passes the blob check of the topic.

Its bid commits to at most the blobs per block that the epoch of the block allows. -/
theorem blobKzgCommitments_size_le_of_onBlock (gloas : .glamsterdam ≤ fork)
    {after : Store preset fork} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    (signed.message.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data.size ≤
      (config.getBlobParameters
        (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat := by
  obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, _, _, _, -, headedOk, withdrawnOk, bid, -⟩ := processBlock_steps gloas computed
  obtain ⟨slot, -⟩ := processBlockHeader_checks headedOk
  -- The bid step of the handler checks the same blob limit, on a state at the slot of the block.
  obtain ⟨-, blobs, -⟩ := checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bid).1
  -- The header step checks the slot of the block, and the header and withdrawal steps keep it.
  rwa [getCurrentEpoch, (payloadInputs_processWithdrawals withdrawnOk).slot,
    (payloadInputs_processBlockHeader headedOk).slot, ← slot] at blobs

/-- Before Gloas, a new block that the block handler accepts passes the blob check of the topic.

From Deneb it commits to at most the blobs that its fork allows, from Fulu at its epoch. -/
theorem blobCountWithinLimit_of_onBlock (before : fork < .glamsterdam) {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    blobCountWithinLimit config before signed.message = true := by
  by_cases deneb : .dencun ≤ fork
  · obtain ⟨_, _, _, -, -, -, computed⟩ := processBlock_of_onBlock root new added
    obtain ⟨_, _, _, headedOk, withdrawnOk, paidOk⟩ :=
      processBlock_steps_of_lt_gloas (Nat.le_trans (by decide) deneb) before computed
    obtain ⟨slot, -⟩ := processBlockHeader_checks headedOk
    -- From Deneb to Fulu the payload step of the handler checks the same limit.
    --
    -- It runs on a state at the slot of the block.
    have blobs := processExecutionPayload_blobCommitments paidOk
    -- The header step checks the slot of the block, and the header and withdrawal steps keep it.
    rw [maxBlobsPerBlock, getCurrentEpoch, (payloadInputs_processWithdrawals withdrawnOk).slot,
      (payloadInputs_processBlockHeader headedOk).slot, ← slot] at blobs
    -- So the payload step reads the limit of the topic, from Fulu at the epoch of the block.
    simpa [blobCountWithinLimit, deneb, BeaconBlockBody.blobCommitments] using blobs
  · exact blobCountWithinLimit_of_lt_deneb deneb

/-- A new block that the block handler accepts has a parent with a state in the store.

So the handler fails on every new block whose parent has no state.

The topic rejects or ignores such a block. -/
theorem parentState_of_onBlock {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    ∃ parentState, store.blockStates[signed.message.parentRoot]? = some parentState := by
  obtain ⟨pre, -, -, stored, -⟩ := processBlock_of_onBlock root new added
  exact ⟨pre, stored⟩

/-- A new block that the handler accepts names the proposer that the topic expects. -/
theorem expectedProposer_of_onBlock {after : Store preset fork}
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- A state of the parent.
    {parentState : BeaconState preset fork}
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState) :
    -- That state, advanced to the slot of the block, expects the proposer of the block.
    expectedProposer config checks parentState signed.message.slot =
      .ok signed.message.proposerIndex := by
  obtain ⟨pre, advanced, _, stored, slots, -, computed⟩ := processBlock_of_onBlock root new added
  -- The topic and the handler read the same state of the parent.
  obtain rfl : pre = parentState := Option.some.inj (stored.symm.trans parentKnown)
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨_, _, _, _, _, parentOk, headedOk, -⟩ := processBlock_steps gloas computed
    -- The header step checks the same proposer, on the parent state advanced to that slot.
    obtain ⟨-, -, proposer, -⟩ := processBlockHeader_checks headedOk
    -- From Gloas the parent payload runs before the header step, and keeps that proposer.
    rw [getBeaconProposerIndex_processParentExecutionPayload parentOk] at proposer
    -- From Gloas the topic advances the parent state and reads its proposer in the same way.
    simp only [expectedProposer, slots, proposer, bind, Except.bind, Except.mapError]
  · obtain ⟨_, headedOk⟩ := processBlock_header_of_lt_gloas (Nat.lt_of_not_le gloas) computed
    -- The header step checks the same proposer, on the parent state advanced to that slot.
    obtain ⟨-, -, proposer, -⟩ := processBlockHeader_checks headedOk
    -- The topic advances that state as the handler does, then reads the same proposer.
    simp only [expectedProposer, slots, proposer, bind, Except.bind, Except.mapError]

/-- From Gloas, a new block that the handler accepts carries a bid on its own parent.

The bid step reads the root at the slot before the block.

The header step checks the parent root against the root of the latest header.

The slots leave the root of the latest block header at that slot, so the two roots agree. -/
theorem bidParentRoot_of_onBlock (gloas : .glamsterdam ≤ fork) {after : Store preset fork}
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after) :
    (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockRoot =
      signed.message.parentRoot := by
  obtain ⟨_, advanced, _, -, slots, slot, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨parented, headed, withdrawn, _, _, parentOk, headedOk, withdrawnOk, biddedOk, -⟩ :=
    processBlock_steps gloas computed
  -- The bid step reads the root at the slot before, in the buffer of the state it runs on.
  obtain ⟨-, -, -, -, -, -, rootOk, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok biddedOk).1
  obtain ⟨-, read⟩ := getBlockRootAtSlot_read rootOk
  -- The header step reads the root of the latest block header as the parent root.
  have parentRoot := (processBlockHeader_checks headedOk).2.2.2.1
  -- The parent, header and withdrawal steps keep the slot and the buffer of block roots.
  have parent := payloadInputs_processParentExecutionPayload parentOk
  have header := payloadInputs_processBlockHeader headedOk
  have withdrawal := payloadInputs_processWithdrawals withdrawnOk
  have sameSlot : withdrawn.slot = advanced.slot :=
    withdrawal.slot.trans (header.slot.trans parent.slot)
  have sameRoots : withdrawn.blockRoots = advanced.blockRoots :=
    withdrawal.blockRoots.trans (header.blockRoots.trans parent.blockRoots)
  have sameHeader : parented.latestBlockHeader = advanced.latestBlockHeader :=
    parent.latestBlockHeader
  -- The slots leave the root of the latest block header at the slot before the block.
  obtain ⟨latest, hashed, written⟩ := processSlots_latestBlockRoot slots
  rw [sameRoots, sameSlot, slot, written] at read
  rw [sameHeader, hashed] at parentRoot
  exact (Except.ok.inj read).symm.trans (Except.ok.inj parentRoot)

/-- From Capella to Fulu, a new block that the handler accepts carries the time of its slot. -/
theorem payloadTimestamp_of_onBlock
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- A store after the block handler.
    {after : Store preset fork}
    -- All the states that the store keeps have one genesis time.
    (oneTime : store.OneGenesisTime)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- A root and a state.
    {keptRoot : Root} {kept : BeaconState preset fork}
    -- The store keeps `kept`, such as the head state that the topic reads.
    (keptFound : store.blockStates[keptRoot]? = some kept) :
    -- The payload has the time of the slot of the block, from the genesis time of `kept`.
    computeTimeAtSlot config kept.genesisTime signed.message.slot =
      .ok (signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) capella, before⟩).timestamp := by
  obtain ⟨_, _, _, stored, slots, slot, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨_, _, _, headedOk, withdrawnOk, paidOk⟩ :=
    processBlock_steps_of_lt_gloas capella before computed
  have time := (processExecutionPayload_randao_time paidOk).2
  have header := payloadInputs_processBlockHeader headedOk
  have withdrawal := payloadInputs_processWithdrawals withdrawnOk
  -- The header and withdrawal steps keep the slot and the genesis time of the advanced state.
  rw [withdrawal.slot, header.slot, slot, withdrawal.genesisTime, header.genesisTime,
    processSlots_genesisTime slots, oneTime stored keptFound] at time
  exact time

/-- From Gloas, a block on an empty parent that the handler accepts bids on the execution head. -/
theorem bidParentHash_of_onBlock
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- A store after the block handler.
    {after : Store preset fork}
    -- Each kept state has its block; from Gloas it keeps its bid or builds on its own bid's hash.
    (bids : store.StatesKeepBids)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- A parent block, its state and that state advanced.
    {parent : BeaconBlock preset fork} {parentState advanced : BeaconState preset fork}
    -- The store holds the parent block `parent`.
    (parentKnown : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (stateKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- Processing the slots up to the slot of the block takes `parentState` to `advanced`.
    (advancedOk : processSlots config checks parentState signed.message.slot = .ok advanced)
    -- The parent is not full: the block builds on it without its payload.
    (empty : Store.parentPayloadStatus signed.message parent ≠ .full) :
    -- The bid of the block builds on the latest block hash of `advanced`.
    (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      advanced.latestBlockHash gloas := by
  obtain ⟨pre, advanced', _, stored, slots, -, computed⟩ := processBlock_of_onBlock root new added
  -- The handler reads the same parent state, and the slots advance it to the same state.
  have samePre : parentState = pre := Option.some.inj (stateKnown.symm.trans stored)
  subst samePre
  have sameAdvanced : advanced = advanced' := Except.ok.inj (advancedOk.symm.trans slots)
  subst sameAdvanced
  -- The parent state has the bid hash of the parent block, or a latest hash equal to its own.
  obtain ⟨block, blockFound, sameBid⟩ := bids stored
  have sameBlock : parent = block := Option.some.inj (parentKnown.symm.trans blockFound)
  subst sameBlock
  -- The slots keep the latest bid of the parent state, which the handler reads.
  have kept := processSlots_latestBid slots
  -- The topic finds the parent empty from the bid of the parent block.
  simp only [Store.parentPayloadStatus, gloas, ↓reduceDIte] at empty
  by_cases emptyHere :
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (advanced.latestExecutionPayloadBid gloas).blockHash
  swap
  -- A handler that finds the parent full needs a latest block hash equal to the hash of its bid.
  · have full := Classical.not_not.mp emptyHere
    rcases sameBid gloas with sameBlockBid | hashEq
    -- That bid may have the block hash of the bid of the parent block.
    · rw [kept.2, sameBlockBid] at full
      simp [full] at empty
    -- Otherwise the latest block hash of that state is the block hash of its bid.
    --
    -- The handler's test of a full parent is then the topic's test of the hash.
    · rw [full, kept.1, kept.2]
      exact hashEq.symm
  -- Otherwise the handler finds the parent empty too.
  --
  -- Its parent payload step then keeps the state, with its latest block hash.
  obtain ⟨parented, _, withdrawn, _, _, parentOk, headedOk, withdrawnOk, biddedOk, -⟩ :=
    processBlock_steps gloas computed
  have sameParented : parented = advanced := by
    cases requests : (signed.message.body.parentExecutionRequests gloas).isEmpty gloas
    · rw [processParentExecutionPayload_of_empty_requests emptyHere requests] at parentOk
      cases parentOk
    · rw [processParentExecutionPayload_of_empty emptyHere requests] at parentOk
      exact (Except.ok.inj parentOk).symm
  subst sameParented
  -- The bid step checks the parent hash against the latest block hash, which the steps keep.
  obtain ⟨-, -, -, -, parentHash, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok biddedOk).1
  rw [parentHash, (payloadInputs_processWithdrawals withdrawnOk).latestBlockHash,
    (payloadInputs_processBlockHeader headedOk).latestBlockHash]

/-- **From Izar, a head state from before `IZAR_FORK_EPOCH` is read at the Izar epoch.**

The head's checkpoint at `IZAR_FORK_EPOCH` is stored and read, as Izar's `get_head_state` does.

That is izar/p2p-interface.md:266-277 at 1880af939, and Izar's states have the tag `.pq`.

The store with the new checkpoint state is discarded; only the state read from it is returned. -/
theorem Store.getHeadState_of_izar (izar : .pq ≤ fork)
    {head : ForkChoiceNode} {state : BeaconState preset fork}
    (headOk : store.getHead config = .ok head) (stateOk : store.blockState head.root = .ok state)
    (early : getCurrentEpoch state < config.IZAR_FORK_EPOCH) :
    store.getHeadState config = (do
      let stored ← store.storeTargetCheckpointState config .bls
        ⟨config.IZAR_FORK_EPOCH, head.root⟩
      stored.checkpointState ⟨config.IZAR_FORK_EPOCH, head.root⟩) := by
  simp only [Store.getHeadState, headOk, stateOk, izar, early, and_self, ↓reduceIte, bind,
    Except.bind, Store.getCheckpointState]

/-- The head state is a state that the store keeps. -/
theorem Store.exists_blockStates_of_headState {state : BeaconState preset fork}
    (head : store.headState config = .ok state) :
    ∃ headRoot : Root, store.blockStates[headRoot]? = some state := by
  unfold Store.headState at head
  obtain ⟨_, -, found⟩ := bind_ok_iff.mp head
  exact ⟨_, Store.blockState_ok_iff.mp found⟩

/-- Before Gloas, only at Bellatrix can the payload checks reject a block the handler accepts. -/
theorem payloadOutcome_reject_of_onBlock
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- A store after the block handler.
    {after : Store preset fork}
    -- All the states that the store keeps have one genesis time.
    (oneTime : store.OneGenesisTime)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- A root and a state.
    {keptRoot : Root} {kept : BeaconState preset fork}
    -- The store keeps the state `kept`.
    (keptFound : store.blockStates[keptRoot]? = some kept)
    -- A payload status and a reason.
    {status : PayloadValidationStatus}
    {reason : String}
    -- The payload checks of the topic on `kept` reject the block for `reason`.
    (rejected : payloadOutcome config kept before signed.message status = .ok (.reject reason)) :
    -- The fork is Bellatrix or later.
    .bellatrix ≤ fork ∧
      -- The fork is before Capella.
      fork < .shapella ∧
      -- The reason is the time of the payload.
      reason = "incorrect execution payload timestamp" := by
  obtain ⟨bellatrix, timestamp⟩ := payloadOutcome_eq_reject rejected
  -- At Bellatrix the topic checks the time only when the kept state runs payloads.
  --
  -- The handler checks it only when the parent state runs payloads.
  --
  -- The two tests can differ, for example on an empty payload when only the kept state is merged.
  --
  -- So from Capella the payload checks cannot reject, which leaves Bellatrix.
  refine ⟨bellatrix, Nat.lt_of_not_le fun capella => ?_, timestamp⟩
  -- From Capella the topic checks that time on every payload, and the handler accepts it.
  exact payloadOutcome_ne_reject_of_capella capella
    (payloadTimestamp_of_onBlock capella before oneTime root new added keptFound) rejected

/-- Before Gloas, only for three reasons can the topic reject a new block the handler accepts. -/
theorem validateBeaconBlock_reject_of_onBlock_of_lt_gloas
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- A root, the parent of the orphan blocks.
    {orphanParent : Root}
    -- The seen keys, the payload statuses, the clock and a reason.
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    -- A store after the block handler.
    {after : Store preset fork}
    -- Kept states are at or after their blocks, parents are earlier, orphans share `orphanParent`.
    (linked : store.Linked orphanParent)
    -- All the states that the store keeps have one genesis time.
    (oneTime : store.OneGenesisTime)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The topic rejects the block for `reason`.
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    -- The reason is the proposer index, which the topic checks against the head state.
    reason = "proposer index out of range" ∨
      -- Or the reason is the signature of the proposer, which the topic checks on the head state.
      reason = "invalid proposer signature" ∨
      -- Or the fork is Bellatrix or later and before Capella.
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        -- And the reason is the time of the payload.
        reason = "incorrect execution payload timestamp") := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  obtain ⟨-, ⟨finalizedSlot, start, -⟩, checkpoint⟩ := Store.onBlock_checks root new added
  obtain ⟨parentState, parentKnown⟩ := parentState_of_onBlock root new added
  have proposerOf := expectedProposer_of_onBlock root new added parentKnown
  have blobs := blobCountWithinLimit_of_onBlock before root new added
  -- The handler checks the attester slashings as the topic does.
  obtain ⟨run⟩ := Store.onBlock_run root new added
  have allowed := Store.validateOnBlock_attesterSlashingsAllowed run.validOk
  unfold validateBeaconBlock at rejected
  simp only [gloas, dite_false, start, parentKnown, checkpoint, proposerOf, blobs, allowed, bind,
    Except.bind, Except.mapError, pure, Except.pure, ignoreUnless_andThenM,
    rejectUnless_andThenM] at rejected
  -- An unknown parent makes the block ignored.
  rcases parentFound : store.blocks[signed.message.parentRoot]? with _ | parent
  · simp only [parentFound] at rejected
    repeat' split at rejected
    -- The check of the attester slashings passes, so its branch that rejects has `¬True`.
    all_goals first | exact absurd trivial ‹¬True› | simp at rejected
  have parentSlot := parentSlot_of_onBlock linked root new added parentFound
  simp only [parentFound, parentSlot, decide_true, beq_self_eq_true, ite_true, rejectUnless]
    at rejected
  -- What is left reads the head state and its payload checks.
  --
  -- The topic checks the proposer index and the signature on the head state.
  --
  -- The head state may be on another branch than the parent.
  --
  -- It may then hold other validators or fork versions.
  --
  -- Before Gloas the fork is before PQ, so the lazy head read is the plain one.
  --
  -- The state it gives is one the store keeps.
  rcases head : store.getHeadState config with _ | state
  · simp only [head] at rejected
    repeat' split at rejected
    all_goals simp at rejected
  have headPlain : store.headState config = .ok state := by
    have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt (Nat.lt_trans before (by decide))
    have lazy : store.getHeadState config = store.headState config := by
      simp [Store.getHeadState, Store.headState, notPq]
    exact lazy.symm.trans head
  obtain ⟨_, headKept⟩ := Store.exists_blockStates_of_headState headPlain
  rcases outcome : payloadOutcome config state (Nat.lt_of_not_le gloas) signed.message
    (statuses.get signed.message.parentRoot) with _ | payload
  · simp only [head, outcome] at rejected
    repeat' split at rejected
    all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq] at rejected
    · exact .inl rejected.symm
    · exact .inr (.inl rejected.symm)
  -- A payload check that rejects does so for the time of the payload, at Bellatrix.
  have payloadReject : ∀ other, payload = .reject other →
      .bellatrix ≤ fork ∧ fork < .shapella ∧ other = "incorrect execution payload timestamp" :=
    fun other same => payloadOutcome_reject_of_onBlock before oneTime root new added headKept
      (outcome.trans (congrArg _ same))
  simp only [head, outcome] at rejected
  repeat' split at rejected
  all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq,
    ValidationResult.andThenM, pure, Except.pure] at rejected
  · exact .inl rejected.symm
  · cases payload <;> simp only [reduceCtorEq, Except.ok.injEq,
      ValidationResult.reject.injEq] at rejected
    obtain ⟨bellatrix, notCapella, rfl⟩ := payloadReject _ rfl
    exact .inr (.inr ⟨bellatrix, notCapella, rejected.symm⟩)
  · exact .inr (.inl rejected.symm)

/-- From Gloas, only for the reasons below can the topic reject a new block the handler accepts.

The first two read the head state.

From PQ, a third reason is an attestation that fails `attestationSignaturesMatch`.

The hypotheses leave this exception possible; no valid chain is known to exhibit it. -/
theorem validateGloasBeaconBlock_reject_of_onBlock
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- A root, the parent of the orphan blocks.
    {orphanParent : Root}
    -- The seen keys, the clock, a reason and a store after the block handler.
    {seen : Seen} {currentTimeMs : UInt64} {reason : String} {after : Store preset fork}
    -- Kept states are at or after their blocks, parents are earlier, orphans share `orphanParent`.
    (linked : store.Linked orphanParent)
    -- Each kept state has its block; from Gloas it keeps its bid or builds on its own bid's hash.
    (bids : store.StatesKeepBids)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The topic rejects the block for `reason`.
    (rejected : validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      .ok (.reject reason)) :
    -- The reason is the proposer index, which the topic checks against the head state.
    (reason = "proposer index out of range" ∨
      -- Or the reason is the signature of the proposer, which the topic checks on the head state.
      reason = "invalid proposer signature") ∨
      -- Or the fork is PQ or later, and an attestation has the wrong number of signatures.
      (.pq ≤ fork ∧ attestationSignaturesMatch signed.message.body = false ∧
        reason = "attestation has the wrong number of signatures") := by
  obtain ⟨-, ⟨finalizedSlot, start, -⟩, checkpoint⟩ := Store.onBlock_checks root new added
  obtain ⟨parentState, advanced, _, parentKnown, slots, -, -⟩ :=
    processBlock_of_onBlock root new added
  have proposerOf := expectedProposer_of_onBlock root new added parentKnown
  have proposerOk : getBeaconProposerIndex advanced = .ok signed.message.proposerIndex := by
    simp only [expectedProposer, slots, bind, Except.bind, Except.mapError] at proposerOf
    cases found : getBeaconProposerIndex advanced <;>
      simp only [found, Except.ok.injEq, reduceCtorEq] at proposerOf ⊢
    exact proposerOf
  have signatures : decide (fork < .pq ∨
      hasValidSignatureCounts signed.message.body = true) = true := by
    by_cases pq : .pq ≤ fork
    · exact decide_eq_true (.inr (hasValidSignatureCounts_of_onBlock gloas root new added pq))
    · exact decide_eq_true (.inl (Nat.lt_of_not_le pq))
  have blobs := blobKzgCommitments_size_le_of_onBlock gloas root new added
  have bidParent := bidParentRoot_of_onBlock gloas root new added
  have slashings := attesterSlashingSignaturesOutcome_of_onBlock gloas root new added
  -- The handler counts the attesting indices of an attestation as a set, not its set bits.
  --
  -- A repeated validator with two set bits makes them differ, and nothing here rules it out.
  --
  -- The handler checks the attester slashings as the topic does.
  obtain ⟨run⟩ := Store.onBlock_run root new added
  have allowed := Store.validateOnBlock_attesterSlashingsAllowed run.validOk
  unfold validateGloasBeaconBlock at rejected
  rcases parentFound : store.blocks[signed.message.parentRoot]? with _ | parent
  · simp only [parentFound, allowed, signatures, slashings, rejectUnless, ite_true, bind,
      Except.bind, pure, Except.pure, ignoreUnless_andThenM,
      ValidationResult.accept_andThenM] at rejected
    repeat' split at rejected
    all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq,
      ValidationResult.andThenM, pure, Except.pure] at rejected
    -- Without a parent only the attestation check can reject.
    subst rejected
    exact .inr ⟨pq_of_attestationSignaturesMatch_eq_false (Bool.eq_false_iff.mpr ‹_›),
      Bool.eq_false_iff.mpr ‹_›, rfl⟩
  have parentSlot := parentSlot_of_onBlock linked root new added parentFound
  have bidHash := bidParentHash_of_onBlock gloas bids root new added parentFound parentKnown slots
  simp only [start, parentKnown, parentFound, checkpoint, slots, proposerOk, signatures, slashings,
    blobs, bidParent,
    allowed, parentSlot, decide_true, beq_self_eq_true, ite_true,
    rejectUnless, bind, Except.bind, Except.mapError, pure, Except.pure, ignoreUnless_andThenM,
    ValidationResult.accept_andThenM] at rejected
  have onHead : (Store.parentPayloadStatus signed.message parent == .full ||
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ==
        advanced.latestBlockHash gloas) = true := by
    by_cases full : Store.parentPayloadStatus signed.message parent = .full
    · simp [full]
    · simp [bidHash full]
  simp only [onHead, ite_true] at rejected
  repeat' split at rejected
  all_goals simp only [reduceCtorEq, Except.ok.injEq, ValidationResult.reject.injEq,
    ValidationResult.andThenM, pure, Except.pure] at rejected
  all_goals subst rejected; first
    | exact .inl (.inl rfl)
    | exact .inl (.inr rfl)
    | exact .inr ⟨pq_of_attestationSignaturesMatch_eq_false (Bool.eq_false_iff.mpr ‹_›),
        Bool.eq_false_iff.mpr ‹_›, rfl⟩

/-- At any fork, only for the reasons below can the topic reject a new block the handler accepts.

Before PQ there are three.

From PQ an attestation that fails `attestationSignaturesMatch` is a fourth.

The hypotheses leave this exception possible; no valid chain is known to exhibit it. -/
theorem validateBeaconBlock_reject_of_onBlock {orphanParent : Root} {seen : Seen}
    -- The payload statuses, the clock and a reason.
    {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    -- A store after the block handler.
    {after : Store preset fork}
    -- Kept states are at or after their blocks, parents are earlier, orphans share `orphanParent`.
    (linked : store.Linked orphanParent)
    -- All the states that the store keeps have one genesis time.
    (oneTime : store.OneGenesisTime)
    -- Each kept state has its block; from Gloas it keeps its bid or builds on its own bid's hash.
    (bids : store.StatesKeepBids)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The topic rejects the block for `reason`.
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    -- The reason is the proposer index, which the topic checks against the head state.
    (reason = "proposer index out of range" ∨
      -- Or the reason is the signature of the proposer, which the topic checks on the head state.
      reason = "invalid proposer signature" ∨
      -- Or the fork is Bellatrix or later and before Capella.
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        -- And the reason is the time of the payload.
        reason = "incorrect execution payload timestamp")) ∨
      -- Or the fork is PQ or later, and an attestation has the wrong number of signatures.
      (.pq ≤ fork ∧ attestationSignaturesMatch signed.message.body = false ∧
        reason = "attestation has the wrong number of signatures") := by
  -- The handler reads the parent slot, genesis time and parent hash from the parent's kept state.
  by_cases gloas : .glamsterdam ≤ fork
  -- From Gloas the topic reads the parent hash from the parent block's bid.
  · rw [validateBeaconBlock_of_gloas gloas] at rejected
    exact (validateGloasBeaconBlock_reject_of_onBlock gloas linked bids root new added
      rejected).imp_left (·.imp_right .inl)
  -- The topic reads the parent slot from its block, and the genesis time from the head state.
  · exact .inl (validateBeaconBlock_reject_of_onBlock_of_lt_gloas (Nat.lt_of_not_le gloas) linked
      oneTime root new added rejected)

/-- The same reasons hold for a store that the handlers build from an anchor.

The hypotheses leave the attestation exception possible; no valid chain is known to exhibit it. -/
theorem Store.Reachable.validateBeaconBlock_reject
    -- An anchor state and an anchor block.
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The seen keys, the payload statuses, the clock and a reason.
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    -- A store after the block handler.
    {after : Store preset fork}
    -- The handlers build the store from the anchor state and the anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block comes at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent of the anchor block is not a block of the store.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- From Gloas the anchor state keeps the anchor block's bid, or builds on its own bid's hash.
    (anchorBid : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash)
    -- The block has the root `blockRoot`.
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    -- The store holds no block at that root.
    (new : ¬ store.blocks.contains blockRoot)
    -- The block handler accepts the block and gives the store `after`.
    (added : store.onBlock config checks sources signed = .ok after)
    -- The topic rejects the block for `reason`.
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    -- The reason is the proposer index, which the topic checks against the head state.
    (reason = "proposer index out of range" ∨
      -- Or the reason is the signature of the proposer, which the topic checks on the head state.
      reason = "invalid proposer signature" ∨
      -- Or the fork is Bellatrix or later and before Capella.
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        -- And the reason is the time of the payload.
        reason = "incorrect execution payload timestamp")) ∨
      -- Or the fork is PQ or later, and an attestation has the wrong number of signatures.
      (.pq ≤ fork ∧ attestationSignaturesMatch signed.message.body = false ∧
        reason = "attestation has the wrong number of signatures") := by
  have linked : store.Linked anchorBlock.parentRoot := by
    rcases reachable.linked anchorSlot with linked | known
    · exact linked
    · rw [Std.TreeMap.contains_eq_isSome_getElem?, unknown] at known
      cases known
  exact validateBeaconBlock_reject_of_onBlock linked reachable.oneGenesisTime
    (reachable.statesKeepBids anchorBid) root new added rejected

/-! ## Without repeated attesters

The handler reads a block on the state of its parent advanced to the slot of the block.

When the attesting sets of that state repeat no validator, the attestation exception is gone.
-/

/-- From Gloas, take a new block that the block handler accepts.

Let the state that it reads have attesting sets without repeats.

Then the block passes the attestation check of the topic.

Each attestation runs on that state after the earlier operations, which keep the sets. -/
theorem attestationSignaturesMatch_of_onBlock (gloas : .glamsterdam ≤ fork)
    {after : Store preset fork} (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (readNodup : ∀ pre advanced, store.blockStates[signed.message.parentRoot]? = some pre →
      processSlots config checks pre signed.message.slot = .ok advanced →
      AttestingSetsNodup advanced) :
    attestationSignaturesMatch signed.message.body = true := by
  refine attestationSignaturesMatch_iff.mpr fun pq attestation member => ?_
  obtain ⟨pre, advanced, _, found, slotsOk, -, computed⟩ := processBlock_of_onBlock root new added
  obtain ⟨input, _, started, operatedOk, -⟩ := processBlock_operationsInput computed
  obtain ⟨run, -⟩ := processOperations_steps_of_gloas gloas operatedOk
  -- The attestation runs on the state that the slashings and the earlier attestations leave.
  obtain ⟨_, _, before, _, -, earlier, step⟩ :=
    foldlM_ok_of_mem (Array.mem_toList_iff.mpr member) run.attestedOk
  -- No step before it writes the attesting sets.
  have kept : SetsKept advanced before :=
    (setsKept_operationsInput started).trans <|
      (foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => setsKept_processProposerSlashing ok) run.proposerSlashedOk).trans <|
      (foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => setsKept_processAttesterSlashing ok) run.attesterSlashedOk).trans <|
      foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => setsKept_processAttestation ok) earlier
  exact xmss_size_eq_count_of_processAttestation pq
    ((readNodup pre advanced found slotsOk).of_kept kept) step

/-- From Gloas, the original two reasons.

This needs the state that the handler reads to have attesting sets without repeats. -/
theorem validateGloasBeaconBlock_reject_of_onBlock_of_nodup (gloas : .glamsterdam ≤ fork)
    {orphanParent : Root}
    {seen : Seen} {currentTimeMs : UInt64} {reason : String} {after : Store preset fork}
    (linked : store.Linked orphanParent) (bids : store.StatesKeepBids)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (readNodup : ∀ pre advanced, store.blockStates[signed.message.parentRoot]? = some pre →
      processSlots config checks pre signed.message.slot = .ok advanced →
      AttestingSetsNodup advanced)
    (rejected : validateGloasBeaconBlock config checks seen store gloas signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" := by
  rcases validateGloasBeaconBlock_reject_of_onBlock gloas linked bids root new added rejected with
    old | ⟨-, mismatched, -⟩
  · exact old
  · rw [attestationSignaturesMatch_of_onBlock gloas root new added readNodup] at mismatched
    cases mismatched

/-- At any fork, the original three reasons.

This needs the state that the handler reads to have attesting sets without repeats. -/
theorem validateBeaconBlock_reject_of_onBlock_of_nodup {orphanParent : Root} {seen : Seen}
    {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    {after : Store preset fork} (linked : store.Linked orphanParent)
    (oneTime : store.OneGenesisTime) (bids : store.StatesKeepBids)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (readNodup : ∀ pre advanced, store.blockStates[signed.message.parentRoot]? = some pre →
      processSlots config checks pre signed.message.slot = .ok advanced →
      AttestingSetsNodup advanced)
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" ∨
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        reason = "incorrect execution payload timestamp") := by
  rcases validateBeaconBlock_reject_of_onBlock linked oneTime bids root new added rejected with
    old | ⟨pq, mismatched, -⟩
  · exact old
  · rw [attestationSignaturesMatch_of_onBlock (Nat.le_trans (by decide) pq) root new added
      readNodup] at mismatched
    cases mismatched

/-- For a store that the handlers build from an anchor, the original three reasons.

This needs the state that the handler reads to have attesting sets without repeats. -/
theorem Store.Reachable.validateBeaconBlock_reject_of_nodup
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    {after : Store preset fork} (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    (anchorBid : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (readNodup : ∀ pre advanced, store.blockStates[signed.message.parentRoot]? = some pre →
      processSlots config checks pre signed.message.slot = .ok advanced →
      AttestingSetsNodup advanced)
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" ∨
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        reason = "incorrect execution payload timestamp") := by
  rcases reachable.validateBeaconBlock_reject anchorSlot unknown anchorBid root new added
    rejected with old | ⟨pq, mismatched, -⟩
  · exact old
  · rw [attestationSignaturesMatch_of_onBlock (Nat.le_trans (by decide) pq) root new added
      readNodup] at mismatched
    cases mismatched

/-- The original three reasons when the state that the handler reads ends a run from before PQ.

`Run.attestingSetsNodup_of_lt` gives that state attesting sets without repeats.

Open: `Store.Reachable` does not record runs.

Tying each kept state of a reachable store to such a run is not proved here. -/
theorem Store.Reachable.validateBeaconBlock_reject_of_run
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {reason : String}
    {after : Store preset fork} (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    (anchorBid : ∀ gloas : .glamsterdam ≤ fork,
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash)
    (root : SszType.hashTreeRoot signed.message = .ok blockRoot)
    (new : ¬ store.blocks.contains blockRoot)
    (added : store.onBlock config checks sources signed = .ok after)
    (reached : ∀ pre advanced, store.blockStates[signed.message.parentRoot]? = some pre →
      processSlots config checks pre signed.message.slot = .ok advanced →
      ∃ first : ForkedBeaconState preset, first.fork < .pq ∧
        Nonempty (Run config checks first ⟨fork, advanced⟩))
    (rejected : validateBeaconBlock config checks seen store statuses signed currentTimeMs =
      .ok (.reject reason)) :
    reason = "proposer index out of range" ∨ reason = "invalid proposer signature" ∨
      (.bellatrix ≤ fork ∧ fork < .shapella ∧
        reason = "incorrect execution payload timestamp") :=
  reachable.validateBeaconBlock_reject_of_nodup anchorSlot unknown anchorBid root new added
    (fun pre advanced found slotsOk => by
      obtain ⟨first, early, ⟨run⟩⟩ := reached pre advanced found slotsOk
      exact run.attestingSetsNodup_of_lt early)
    rejected

end EthLib.Consensus
