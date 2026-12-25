module

public import EthLib.Consensus.Proofs.ForkChoice.BuilderReveal
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery

/-!
# Proofs: builder reveal safety whatever the next proposer does

Take a block with a timely payload, and honest voters of the next slot whose heads go through it.

Whatever the proposer of that slot does, their votes support the block's full node or a child of it.

If they cover the weight of the empty node, an honest proposer above the block keeps the payload.

[EIP-7732] states builder reveal safety under "Fork choice".

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz.SszType Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {anchor : Store preset fork}
  -- The anchor state and block give the anchor store.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  -- All honest validators start there.
  (start : ∀ w ∈ J, e.start w = anchor)
  -- The anchor block is no later than the anchor state.
  (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
  -- The execution is synchronous with delay `Δ`.
  {Δ : ℕ} (sync : e.Synchronous Δ)
  -- The delay fits between the attestation deadline and the next slot.
  (fits : DelayFits fork config genesisTimeMs Δ)
  -- The fork is Gloas or later.
  {gloas : .glamsterdam ≤ fork}

include anchored start anchorSlot sync fits

variable
  -- The proposer is honest, and proposes at slot `next`.
  {v : ValidatorIndex} (honest : v ∈ J) {voted next : Slot} {time n : ℕ}
  {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v next time n signed)
  -- The parent root of the anchor names no block of its store.
  (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
  -- Its store holds the block at `root`, two slots before the proposal.
  {root : Root} {block : BeaconBlock preset fork}
  (found : ((e.world n).state v).blocks[root]? = some block)
  -- The slot `voted` lies between the block and the proposal.
  (votedOk : Uint64.addChecked block.slot 1 = .ok voted)
  (nextOk : Uint64.addChecked voted 1 = .ok next)
  -- No two honest stores hold different blocks at one root through the proposal time.
  (agree : ¬ HonestCollision (e := e) time)
  -- The slot between has this attestation deadline.
  {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs voted d)
  {backers : Finset ValidatorIndex}
  -- Each selected validator is honest, and votes at that deadline.
  (votes : ∀ w ∈ backers, w ∈ J ∧ ∃ c k a i, VoteAt e w voted c d k a i ∧
    -- The vote passes the committee check.
    VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a ∧
    -- The proposer reads the target checkpoint of the vote on the voted block.
    ((e.world n).state v).getCheckpointBlock a.data.beaconBlockRoot a.data.target.epoch =
      .ok a.data.target.root ∧
    let s := (e.world k).state w
    -- The parent root of the anchor names no block of the voter's store.
    s.blocks[anchorBlock.parentRoot]? = none ∧
    -- Assumed: the voter's head goes through the block.
    (∀ h, s.getHead config = .ok h → s.isAncestor h { root } = .ok true) ∧
    ∃ ns tv av, s.getFilteredNodeTree config = .ok ns ∧
      -- The full node of the block is viable there.
      { root, payloadStatus := .full } ∈ ns ∧
      -- More than half of the payload committee voted that the payload came on time.
      (s.payloadTimelinessVote gloas)[root]? = some tv ∧
      ptcThreshold preset < tv.toList.countP (· == some true) ∧
      -- More than half voted that the data was available.
      (s.payloadDataAvailabilityVote gloas)[root]? = some av ∧
      ptcThreshold preset < av.toList.countP (· == some true))

include honest proposal unknown found votedOk nextOk agree deadline votes

omit unknown in
/-- After a timely payload, honest votes of the next slot count for it, whoever proposed there.

The proposer one slot later counts each of them for the full node of the block or a node below. -/
theorem ProposalAt.latestNode_full_of_next_slot_votes
    (lower : ((e.world n).state v).ParentsBelow) :
    ∀ w ∈ backers, ∃ node, ((e.world n).state v).latestNode w = some node ∧
      (Store.nodeTree lower).Ancestor (some root, some true) node := by
  intro w hw
  obtain ⟨voter, c, k, a, i, vote, committees, checkpoint, absent, above, ns, tv, av, filtered,
    viable, times, timely, data, available⟩ := votes w hw
  -- The votes reach the proposer before its slot starts.
  obtain ⟨_, beginOk, timeEq⟩ := proposal.atStart
  obtain ⟨_, _, prevOk, dueOk, -⟩ := id deadline
  have inside := fits.due_lt_slot nextOk prevOk beginOk dueOk
  have before : (e.world k).time ≤ time := by
    have := fits.before_boundary nextOk prevOk beginOk deadline
    rw [vote.atTime, timeEq]
    omega
  -- Honest stores agree on the blocks that they share.
  have same := (e.blocksAgree_or_collision time).resolve_right agree w voter v honest k n before
    proposal.atTime.le
  obtain ⟨dataSlot, -, head, headBlock, headOk, headFound, voted', bound⟩ :=
    vote.data_head anchored anchorSlot start voter deadline dueOk inside
  -- The voter holds the block, since its head goes through it.
  have held : ((e.world k).state w).blocks[root]? = some block := by
    have walk := above head headOk
    simp only [Store.isAncestor, gloas, ↓reduceIte, bind_ok_iff, Store.block_ok_iff] at walk
    obtain ⟨b, bFound, -⟩ := walk
    exact same _ _ _ bFound found ▸ bFound
  -- The proposer holds the voted block, since it reads a checkpoint on it.
  have known : ((e.world n).state v).blocks[a.data.beaconBlockRoot]? = some headBlock := by
    obtain ⟨_, _, -, walk, -⟩ := Store.getCheckpointBlock_walk_root checkpoint
    obtain ⟨b, bFound, -⟩ := Store.getAncestor_ok_cases walk
    exact same _ _ _ (voted' ▸ headFound) bFound ▸ bFound
  -- No slot lies between the vote and the proposal, so the vote is still the latest.
  have free s (epochLt : computeEpochAtSlot preset voted < computeEpochAtSlot preset s)
      (before : s < next) : assignment.committee w s = none := by
    have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
    simp only [UInt64.toNat_one] at sum
    have := epoch_le_of_slot_le (preset := preset) s voted
      (by rw [UInt64.lt_iff_toNat_lt] at before; omega)
    rw [UInt64.lt_iff_toNat_lt] at epochLt
    omega
  obtain ⟨-, count⟩ := vote.latestNode_at_proposal anchored start anchorSlot honest proposal gloas
    nextOk le_rfl proposal.currentSlot (by rw [proposal.atTime]; exact proposal.upToDate) sync fits
    agree deadline voter committees free known bound checkpoint
  have sum := (Uint64.addChecked_ok_iff.mp votedOk).2
  simp only [UInt64.toNat_one] at sum
  have earlier : block.slot < voted := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The payload committee puts the voter's head on the full node or on a child that builds on it.
  obtain ⟨h, read, named, -, cases⟩ := vote.head_full_of_timely anchored start anchorSlot voter
    deadline dueOk inside absent held votedOk times timely data available filtered viable above
  obtain rfl : h = head := Except.ok.inj (read.symm.trans headOk)
  rcases cases with ⟨rfl, index⟩ | ⟨child, childFound, atVoted, parentEq, index, hash⟩
  · -- The block predates the vote, so index 1 counts for the full node.
    change a.data.beaconBlockRoot = root at named
    rw [named] at known
    have supported := Store.getSupportedNode_of_lt_slot (message := LatestMessage.ofAttestation a)
      gloas (named ▸ known) (by
        rw [Option.some.inj (known.symm.trans found)]
        change block.slot < a.data.slot
        rwa [dataSlot])
    refine ⟨_, count _ supported, ?_⟩
    simp only [LatestMessage.ofAttestation, index, named]
    exact .refl _
  · -- The child is of the voted slot, so the vote counts for its pending node.
    obtain rfl : child = headBlock := Option.some.inj (childFound.symm.trans headFound)
    have supported := Store.getSupportedNode_of_same_slot
      (message := LatestMessage.ofAttestation a) gloas known
      (UInt64.le_of_eq (dataSlot.trans atVoted.symm))
    refine ⟨_, count _ supported, ?_⟩
    -- That node is a child of the full node, because the child builds on the payload.
    have link := Store.nodeTree_parent_of (lower := lower) known (parentEq ▸ found)
    rw [(Store.parentPayloadStatus_eq_full_iff gloas).mpr hash, parentEq] at link
    exact ⟨1, link⟩

/-- A timely payload is in the chain of an honest proposal two slots after its block.

This holds whatever the proposer of the slot between does.

The heads of the proposer and of the honest voters of the slot between must go through the block.

These voters' stake must cover the votes for the block without its payload. -/
theorem ProposalAt.payload_included_of_next_slot_votes
    {state : BeaconState preset fork}
    -- The proposer holds the state of its justified checkpoint.
    (stateOk : ((e.world n).state v).checkpointState
      ((e.world n).state v).justifiedCheckpoint = .ok state)
    -- The selected validators are active and unslashed in that state.
    (active : backers.image UInt64.toNat ⊆ Store.voters state)
    {nodes : List ForkChoiceNode}
    -- These are the viable nodes at the proposal.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- The full node of the block is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- Assumed: the proposer's head goes through the block.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true)
    -- If the empty node is viable, their stake covers its weight, including any boost it receives.
    --
    -- A boost at this event names a block of the proposal slot, not of the slot between.
    (light : { root, payloadStatus := .empty } ∈ nodes →
      let s := (e.world n).state v
      ∀ lower : s.ParentsBelow,
        weight (Store.voters state).insertNone
          (boostStake (balanceAt state) (s.boostScoreOfGloas config gloas))
          ((Store.nodeView lower nodes).withBoost (s.boostedNode config gloas))
          (some root, some false) ≤ stake (balanceAt state) (backers.image UInt64.toNat)) :
    -- Either the proposal builds on the block and on its payload.
    (signed.message.parentRoot = root ∧
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash) ∨
      -- Or it builds on a block of the slot between, which builds on the block and on its payload.
      ∃ child, ((e.world n).state v).blocks[signed.message.parentRoot]? = some child ∧
        child.slot = voted ∧ child.parentRoot = root ∧
        (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  classical
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  have lower := reach.parentsBelow anchorSlot unknown
  have first := (Uint64.addChecked_ok_iff.mp votedOk).2
  have second := (Uint64.addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at first second
  obtain ⟨head, parent, headOk, headRoot, parentFound, status⟩ := proposal.onHead
  -- At the proposal the two nodes have their ordinary weights, and full wins a tie.
  have full := Store.isAncestor_full_getHead_of_empty_weight_le lower gloas found votedOk
    proposal.currentSlot (UInt64.ne_of_lt (UInt64.lt_iff_toNat_lt.mpr (by omega)))
    stateOk tree fullIn (by
      intro emptyIn
      refine (light emptyIn lower).trans ?_
      rw [weight_withBoost]
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      apply stake_mono
      intro j member
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨node, latest, below⟩ := proposal.latestNode_full_of_next_slot_votes anchored start
        anchorSlot sync fits honest found votedOk nextOk agree deadline votes lower w hw
      refine Finset.mem_filter.mpr ⟨active member, node, ?_, below⟩
      show ((e.world n).state v).latestNode w.toNat.toUInt64 = _
      rwa [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]) headOk (through head headOk)
  -- The head is before the proposal slot.
  obtain ⟨h, b, _, _, read, held, earlier, -⟩ := proposal.names
  obtain rfl : h = head := Except.ok.inj (read.symm.trans headOk)
  obtain rfl : b = parent := Option.some.inj (held.symm.trans (headRoot ▸ parentFound))
  rw [UInt64.lt_iff_toNat_lt] at earlier
  -- The walk from the head to the full node of the block takes at most one step.
  obtain ⟨reached, reachedFound, walk⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : block = reached := Option.some.inj (found.symm.trans reachedFound)
  obtain ⟨from', fromFound, cases⟩ := Store.getAncestor_ok_cases walk
  obtain rfl : from' = b := Option.some.inj (fromFound.symm.trans held)
  rcases cases with stop | ⟨above, prev, prevFound, under, rest⟩
  · -- The head is the full node itself, so the bid builds on the payload.
    have same := Except.ok.inj ((Store.getAncestor_of_le held stop).symm.trans walk)
    subst same
    rw [← headRoot, found, Option.some.injEq] at parentFound
    subst parentFound
    exact .inl ⟨headRoot.symm, (Store.parentPayloadStatus_eq_full_iff gloas).mp status⟩
  · -- The head is a block of the slot between, and its parent node is the full node.
    rw [UInt64.le_iff_toNat_le] at above
    rw [UInt64.lt_iff_toNat_lt] at under
    have atVoted : from'.slot = voted := UInt64.toNat_inj.mp (by omega)
    rw [Store.getAncestor_of_le prevFound (UInt64.le_iff_toNat_le.mpr (by omega))] at rest
    have eq := Except.ok.inj rest
    have rootEq : from'.parentRoot = root := congrArg ForkChoiceNode.root eq
    have onFull := congrArg ForkChoiceNode.payloadStatus eq
    rw [rootEq] at prevFound
    obtain rfl : prev = block := Option.some.inj (prevFound.symm.trans found)
    exact .inr ⟨from', parentFound, atVoted, rootEq,
      (Store.parentPayloadStatus_eq_full_iff gloas).mp onFull⟩

end EthLib.Consensus.Models.Network
