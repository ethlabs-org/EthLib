module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseBlock
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants

/-!
# Proofs: builder reveal safety

An honest proposer whose head goes through a block builds on its payload when seen on time.

[EIP-7732] states builder reveal safety under "Fork choice"; this is the step of an honest proposer.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An honest proposer whose head is above a block with a timely payload builds on its full node. -/
theorem ProposalAt.extendsPayload_of_timely {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A slot has a duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- That validator proposes the block `signed` at the slot `next`, at the event `n`.
    (proposal : ProposalAt e v next time n signed)
    -- The parent root of the anchor names no block of the proposer's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {root : Root} {block : BeaconBlock preset fork}
    -- The proposer's store holds a block at `root`.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- That block is of the slot just before `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- That store has verified the payload of the block.
    (verified : ((e.world n).state v).isPayloadVerified gloas root = true)
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes of the payload committee for the block.
    (timelyFound : (((e.world n).state v).payloadTimelinessVote gloas)[root]? = some timelyVotes)
    -- More than half of the payload committee voted that the payload came on time.
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes of the payload committee for the block.
    (availableFound :
      (((e.world n).state v).payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its viable nodes.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- Its full node is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of that store goes through the block; under the duty, this is the first part below.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true) :
    -- The proposed block has the block as its parent.
    signed.message.parentRoot = root ∧
      -- Its bid builds on the block hash of the bid of the block, so its parent is full.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  -- The store of the proposer is reachable from the anchor, and linked under its parent root.
  have reachable := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  have linked := reachable.linked_of_unknown anchorSlot unknown
  -- The store is at the slot `next` when it proposes.
  obtain ⟨begin, beginOk, timeEq⟩ := proposal.atStart
  have current := e.getCurrentSlot_of_slot_start slots proposal.genesis beginOk
    (proposal.atTime.trans timeEq) (by rw [proposal.atTime]; exact proposal.upToDate)
  -- The head goes through the full node of the block.
  obtain ⟨head, parent, headOk, headRoot, parentFound, status⟩ := proposal.onHead
  have full := reachable.isAncestor_full_getHead_of_timely anchorSlot unknown found nextOk current
    verified timelyFound timely availableFound available tree fullIn headOk (through head headOk)
  -- The parent of the accepted block sits before the slot `next`.
  obtain ⟨after, added⟩ := proposal.accepted
  obtain ⟨blockRoot, rooted⟩ :
      ∃ blockRoot, Serialization.Ssz.SszType.hashTreeRoot signed.message = .ok blockRoot := by
    revert added
    unfold Store.onBlock
    cases Serialization.Ssz.SszType.hashTreeRoot signed.message <;>
      simp [Except.mapError, bind, Except.bind]
  have parentBelow : parent.slot < next := proposal.inSlot ▸
    parentSlot_of_onBlock linked rooted (by simp [proposal.fresh blockRoot rooted]) added
      parentFound
  -- So the parent sits at or before the slot of the block.
  have parentLe : parent.slot ≤ block.slot := by
    have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
    rw [UInt64.lt_iff_toNat_lt] at parentBelow
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at sum
    omega
  -- The head descends from the full node of the block, so its walk reaches that node.
  obtain ⟨reached, reachedFound, walked⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : reached = block := Option.some.inj (reachedFound.symm.trans found)
  -- The walk from the head to the slot of the block stops at the head, so the head is that node.
  rw [Store.getAncestor_of_le (headRoot ▸ parentFound) parentLe, Except.ok.injEq] at walked
  subst walked
  refine ⟨headRoot.symm, ?_⟩
  -- The parent is the block, and the head is its full node.
  rw [← headRoot, found, Option.some.injEq] at parentFound
  subst parentFound
  -- A full parent status means that the bid builds on the block hash of the parent bid.
  exact (Store.parentPayloadStatus_eq_full_iff gloas).mp status

/-- An honest proposer on a timely payload releases the parent payment through its block.

The parent is a block of the proposer's store other than the anchor block.

The payment of the parent must be open in the window of the state the proposal runs on. -/
theorem ProposalAt.paymentRelease_of_timely {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- That validator proposes the block `signed` at the slot `next`, at the event `n`.
    (proposal : ProposalAt e v next time n signed)
    -- The parent root of the anchor names no block of the proposer's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {root : Root} {block : BeaconBlock preset fork}
    -- The proposer's store holds a block at `root`.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- That block is of the slot just before `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes of the payload committee for the block.
    (timelyFound : (((e.world n).state v).payloadTimelinessVote gloas)[root]? = some timelyVotes)
    -- More than half of the payload committee voted that the payload came on time.
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes of the payload committee for the block.
    (availableFound :
      (((e.world n).state v).payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its viable nodes.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- Its full node is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of that store goes through the block.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The block is not the anchor block.
    (other : block ≠ anchorBlock)
    {pre advanced post : BeaconState preset fork}
    -- The proposer's store holds `pre` at `root`.
    (stored : ((e.world n).state v).blockStates[root]? = some pre)
    -- The builder debt invariant holds at `pre`.
    (holds : BuilderDebtCovered pre gloas)
    -- Slot processing advances `pre` to `next`, giving `advanced`.
    (advancedOk : processSlots config checks pre next = .ok advanced)
    -- The registry of validators holds at most 2^40 entries after the proposed block.
    (validatorsFit : post.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries after the proposed block.
    (buildersFit : (post.builders gloas).data.size ≤ 2 ^ 40)
    -- The payment of the block is in the window of `advanced`, with a positive amount.
    (opened : PaymentInWindow advanced gloas block.slot)
    -- The proposed block, processed on `advanced`, gives `post`.
    (computed : Consensus.processBlock config checks sources.engine advanced signed.message =
      .ok post) :
    -- The step of the parent payload succeeds with some state `parented`.
    ∃ parented : BeaconState preset fork,
      Consensus.processParentExecutionPayload config checks advanced gloas signed.message.body =
        .ok parented ∧
      -- It queues exactly the withdrawal of the payment of the block.
      PaymentRelease advanced parented gloas [block.slot] ∧
      -- The rest of the proposed block releases nothing.
      PaymentStep parented post gloas [] ∧
      -- The payment of the block is closed after the proposed block.
      ¬ PaymentOpen post gloas block.slot := by
  -- The proposer's store is reachable from the anchor.
  have reachable := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  -- The state that the proposal runs on has the latest bid and the header slot of the parent.
  obtain ⟨bid, header⟩ := reachable.processSlots_latestBid_headerSlot gloas found stored other
    advancedOk
  -- A slot has a duration: the store read its current slot when it accepted the proposal.
  have slots : 0 < config.SLOT_DURATION_MS := by
    obtain ⟨after, added⟩ := proposal.accepted
    obtain ⟨blockRoot, rooted⟩ :
        ∃ blockRoot, Serialization.Ssz.SszType.hashTreeRoot signed.message = .ok blockRoot := by
      revert added
      unfold Store.onBlock
      cases Serialization.Ssz.SszType.hashTreeRoot signed.message <;>
        simp [Except.mapError, bind, Except.bind]
    obtain ⟨⟨_, currentOk, -⟩, -⟩ :=
      Store.onBlock_checks rooted (by simp [proposal.fresh blockRoot rooted]) added
    exact Store.slotDuration_pos currentOk
  -- The store has verified the payload: its full node is viable.
  have verified : ((e.world n).state v).isPayloadVerified gloas root = true := by
    obtain ⟨-, -, isNode | ⟨parent, -, children, childrenOk, mem⟩⟩ :=
      Store.filterNodeTree_mem tree _ fullIn
    · -- The tree starts at a pending node, not at a full one.
      exact absurd (congrArg ForkChoiceNode.payloadStatus isNode) (by simp)
    · by_cases pending : parent.payloadStatus = .pending
      · -- A pending node has its full node as a child only once the payload is verified.
        rw [Store.getNodeChildren_of_pending gloas pending, Except.ok.injEq] at childrenOk
        subst childrenOk
        split at mem <;> simp_all
      · -- A node that is not pending has only pending children.
        exact absurd ((Store.mem_getNodeChildren_of_gloas gloas pending childrenOk).mp mem).1
          (by simp)
  -- The proposal's bid builds on the block hash of the parent's bid.
  obtain ⟨-, hash⟩ := proposal.extendsPayload_of_timely anchored start anchorSlot slots honest
    unknown found nextOk verified timelyFound timely availableFound available tree fullIn through
  have full : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (advanced.latestExecutionPayloadBid gloas).blockHash := by rw [bid]; exact hash
  -- A valued latest bid sits at the slot of the latest block.
  have bidAt : ValuedBidAtLatestBlock advanced gloas := by
    -- The stored state is the result of the block on the state of its parent.
    obtain ⟨post', postOk, -, produced⟩ := reachable.blockStatesFromParents found
    rw [stored, Option.some.injEq] at postOk
    subst post'
    obtain ⟨_, _, _, _, -, -, -, transitioned⟩ := produced other
    obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
    exact invariant_of_processSlots (fun s => ValuedBidAtLatestBlock s gloas)
      (fun held stepped => held.advanceSlot stepped)
      (ValuedBidAtLatestBlock.processBlock gloas run.block.processedOk) advancedOk
  have released := processBlock_paymentRelease_of_full positive twoSlots
    (holds.processSlots positive advancedOk) bidAt validatorsFit buildersFit full
    (.inl (header ▸ opened)) computed
  rw [header] at released
  exact released

end EthLib.Consensus.Models.Network
