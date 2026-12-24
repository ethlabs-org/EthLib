module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Committees
public import EthLib.Consensus.Proofs.ForkChoice.Ghost

/-!
# Proofs: two sibling blocks weigh at most what the fast confirmation rule counts

The proof of Lemma 2 of [arXiv 2405.00549v4][fcr], Appendix A.1, bounds two sibling blocks together.

Take a block `c` with parent `p`, and another child `c'` of `p`.

The rule counts the committees of the slots from the one after `p` to the one before now.

Both blocks weigh at most that count plus the score of the boost.

From PQ the rule has no shortcut for a range with a whole epoch.

So from PQ the bound asks for a range without one.

Only then is a vote on the sibling's branch drawn from a shuffle the head's branch shares.

All of this is before Gloas, with the weights of the model of the store.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- A slot of a range without a whole epoch is at most one epoch after the slot before the range.

So is the slot after the end. -/
theorem epochAtSlot_le_of_not_isFullValidatorSetCovered_of_addChecked
    {before startSlot endSlot slot : Slot} (startOk : addChecked before 1 = .ok startSlot)
    (partialRange : isFullValidatorSetCovered preset startSlot endSlot = .ok false)
    (le : slot.toNat ≤ endSlot.toNat + 1) :
    (computeEpochAtSlot preset slot).toNat ≤ (computeEpochAtSlot preset before).toNat + 1 := by
  simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff] at partialRange
  obtain ⟨afterFirst, first, lastOfFirst, last, afterEnd, after, notLater⟩ := partialRange
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [Uint64.addChecked_ok_iff] at first after startOk
  rw [Uint64.subChecked_ok_iff] at last
  rw [one] at last after startOk
  have notLater : (afterEnd / preset.SLOTS_PER_EPOCH).toNat ≤
      (lastOfFirst / preset.SLOTS_PER_EPOCH).toNat := by
    simpa [pure, Except.pure, computeEpochAtSlot, UInt64.lt_iff_toNat_lt] using notLater
  rw [UInt64.toNat_div, UInt64.toNat_div] at notLater
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · simp [zero]
  calc slot.toNat / preset.SLOTS_PER_EPOCH.toNat
      ≤ afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat := Nat.div_le_div_right (by omega)
    _ ≤ lastOfFirst.toNat / preset.SLOTS_PER_EPOCH.toNat := notLater
    _ ≤ (before.toNat + preset.SLOTS_PER_EPOCH.toNat) / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    _ = before.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := Nat.add_div_right _ positive

namespace Store

variable {lower : store.ParentsBelow}

/-- A known block that descends from another in the tree descends in the store.

The other block must be known too. -/
theorem isAncestor_of_blockTree_ancestor {root ancestor : Root}
    {block ancestorBlock : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (ancestorFound : store.blocks[ancestor]? = some ancestorBlock)
    (above : (blockTree lower).Ancestor (some ancestor) (some root)) :
    store.isAncestor { root } { root := ancestor } = .ok true := by
  obtain ⟨n, chain⟩ := above
  induction n generalizing root block with
  | zero =>
    cases chain
    exact isAncestor_self (node := ⟨ancestor, .pending⟩) ancestorFound
  | succ n ih =>
    rw [Function.iterate_succ_apply, blockTree_parent_of found] at chain
    cases parentFound : store.blocks[block.parentRoot]? with
    | none =>
      have := (show (blockTree lower).Ancestor (some ancestor) (some block.parentRoot) from
        ⟨n, chain⟩).height_le
      rw [blockTree_height_of ancestorFound] at this
      simp [blockTree, treeHeight, parentFound] at this
    | some parent =>
      exact isAncestor_of_parent found parentFound (lower _ block parent found parentFound)
        (ih parentFound chain)

end Store

/-- On a range that is not empty, the store's check of a whole epoch returns false unless true.

That holds when the store computes the weight of the committees of the range. -/
private theorem isFullValidatorSetCovered_eq_false {head : Root} {state : BeaconState preset fork}
    (before : fork < .pq)
    {startSlot endSlot : Slot} {weight : Gwei}
    (weightOk : store.computeCommitteeWeightBetweenSlots config head state startSlot endSlot = .ok weight)
    (notEmpty : startSlot ≤ endSlot)
    (whole : ¬ isFullValidatorSetCovered preset startSlot endSlot = .ok true) :
    isFullValidatorSetCovered preset startSlot endSlot = .ok false := by
  have notGt : ¬startSlot > endSlot := UInt64.not_lt.mpr notEmpty
  simp only [Store.computeCommitteeWeightBetweenSlots, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at weightOk
  obtain ⟨⟨_, members⟩, weightOk, rfl⟩ := weightOk
  simp only [Store.computeCommitteeWeightAndMembers, show ¬ .pq ≤ fork from Nat.not_le_of_lt before, ↓reduceDIte, notGt, ↓reduceIte, bind_ok_iff] at weightOk
  obtain ⟨covered, coveredOk, -⟩ := weightOk
  cases covered
  · exact coveredOk
  · exact absurd coveredOk whole

/-- The store's weight of the committees of a range covers the stake of a set of validators. -/
private theorem stake_le_of_active_of_reads {head : Root} {state : BeaconState preset fork}
    {startSlot endSlot : Slot} {weight : Gwei} {W : Finset ValidatorIndex}
    -- With `state` as the source of balances, the committees of the range weigh `weight`.
    (weightOk : store.computeCommitteeWeightBetweenSlots config head state startSlot endSlot = .ok weight)
    -- Before PQ each member of `W` is active in `state` at its current epoch.
    --
    -- From PQ each member is a voter of fork choice there.
    (counted : ∀ v ∈ W, ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      (fork < .pq → isAttestingAtFork state v validator (getCurrentEpoch state) = true) ∧
      ∀ (pq : .pq ≤ fork) indices,
        getForkChoiceIndices state pq = .ok indices → v ∈ indices)
    -- Each member is in the committees read for the range.
    --
    -- Before PQ a range with a whole epoch needs no such membership.
    (reads : (fork < .pq → ¬ isFullValidatorSetCovered preset startSlot endSlot = .ok true) →
      ∀ v ∈ W, ∀ participants,
        store.getCommitteesBetweenSlots config head startSlot endSlot = .ok participants →
          v ∈ participants) :
    -- The effective balances of `W` in `state` sum to at most `weight`.
    stake (fun v => balanceAt state v.toNat) W ≤ weight.toNat := by
  -- From PQ the store weighs the members of the committees that are voters of fork choice.
  by_cases pq : .pq ≤ fork
  · refine Store.stake_le_computeCommitteeWeightBetweenSlots_of_reads weightOk fun v member => ?_
    exact ⟨reads (fun before => absurd pq (Nat.not_le_of_lt before)) v member, counted v member⟩
  have before : fork < .pq := Nat.lt_of_not_le pq
  by_cases whole : isFullValidatorSetCovered preset startSlot endSlot = .ok true
  -- A range with a whole epoch counts every active validator.
  · refine (stake_mono fun v member => List.mem_toFinset.mpr ?_).trans
      (Store.stake_le_computeCommitteeWeightBetweenSlots_of_covered before whole weightOk)
    obtain ⟨validator, atIndex, attesting, -⟩ := counted v member
    exact mem_getActiveValidatorIndices_of_attesting atIndex (attesting before)
  -- A range without a whole epoch counts the members of its committees.
  --
  -- The store reads those committees in the state of the head.
  · apply Store.stake_le_computeCommitteeWeightBetweenSlots_of_reads weightOk
    intro v member
    exact ⟨reads (fun _ => whole) v member, counted v member⟩

/-- Take a range without a whole epoch, from the slot after a parent to the slot before now.

It puts the current slot at most one epoch after the parent.

So a range without a whole epoch gives the epoch bound that the sibling caps take from PQ. -/
theorem near_of_partialRange {parentSlot currentSlot firstSlot lastSlot : Slot}
    (firstOk : addChecked parentSlot 1 = .ok firstSlot) (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    (partialRange : .pq ≤ fork → isFullValidatorSetCovered preset firstSlot lastSlot = .ok false) :
    .pq ≤ fork → (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset parentSlot).toNat + 1 := fun pq =>
  epochAtSlot_le_of_not_isFullValidatorSetCovered_of_addChecked firstOk (partialRange pq) (by
    obtain ⟨-, value⟩ := subChecked_ok_iff.mp lastOk
    simp only [UInt64.toNat_one] at value
    omega)

/-- A vote in the subtree of a child of a known parent is from after the parent and before now. -/
theorem Store.slot_mem_range_of_voteOrigin
    -- Each known block with a known parent sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    -- The child and parent roots and blocks, the slots, a validator and an attestation.
    {child parentRoot : Root} {childBlock parentBlock : BeaconBlock preset fork}
    {currentSlot firstSlot lastSlot : Slot} {v : ValidatorIndex}
    {attestation : Attestation preset fork}
    -- The store holds `parentBlock` at `parentRoot`.
    (parentFound : store.blocks[parentRoot]? = some parentBlock)
    -- The store holds `childBlock` at `child`.
    (childFound : store.blocks[child]? = some childBlock)
    -- The parent root of `childBlock` is `parentRoot`.
    (childParent : childBlock.parentRoot = parentRoot)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The slot after the parent is `firstSlot`, without overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, without underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The attestation carries the facts behind a latest vote of `v` in the store.
    (origin : store.VoteOrigin config v attestation)
    -- The block that the attestation votes for is `child` or a descendant of it.
    (above : (Store.blockTree lower).Ancestor (some child)
      (some attestation.data.beaconBlockRoot)) :
    -- The slot of the attestation is at least the slot after the parent.
    firstSlot ≤ attestation.data.slot ∧
    -- It is at most the slot before the current slot.
    attestation.data.slot ≤ lastSlot := by
  obtain ⟨voted, votedFound, votedLe⟩ := origin.voted
  have heights := above.height_le
  rw [Store.blockTree_height_of childFound, Store.blockTree_height_of votedFound] at heights
  have parentLower := lower _ childBlock parentBlock childFound
    (by rw [childParent]; exact parentFound)
  obtain ⟨current, currentOk, past⟩ := origin.past
  rw [slotOk] at currentOk
  cases currentOk
  rw [Uint64.addChecked_ok_iff] at firstOk
  obtain ⟨le, eq⟩ := subChecked_ok_iff.mp lastOk
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  have := UInt64.lt_iff_toNat_lt.mp past
  have := UInt64.lt_iff_toNat_lt.mp parentLower
  have := UInt64.le_iff_toNat_le.mp votedLe
  simp only [UInt64.toNat_one] at le eq firstOk
  omega

/-- A vote in the subtree of a child of a known block is from a member of the committees read. -/
private theorem mem_committees_of_voteOrigin {checks : SignatureChecks}
    -- Each known block with a known parent sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    -- The anchor block must not be after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store must be built with one setting of the checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The lookahead `MIN_SEED_LOOKAHEAD` of the seed must be at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The lookahead `MAX_SEED_LOOKAHEAD` of the seed must be at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes must be longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head child parentRoot : Root} {childBlock parentBlock : BeaconBlock preset fork}
    {currentSlot firstSlot lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} {attestation : Attestation preset fork}
    -- The store holds `parentBlock` at `parentRoot`.
    (parentFound : store.blocks[parentRoot]? = some parentBlock)
    -- The store holds `childBlock` at `child`.
    (childFound : store.blocks[child]? = some childBlock)
    -- The parent root of `childBlock` is `parentRoot`.
    (childParent : childBlock.parentRoot = parentRoot)
    -- The head descends from the parent.
    (descends : store.isAncestor { root := head } { root := parentRoot } = .ok true)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The range starts after the parent.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- It ends before the current slot.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The current slot is at most one epoch after that block.
    (currentNear : (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset parentBlock.slot).toNat + 1)
    -- The rule reads its committees in the state of the head.
    (participantsOk : store.getCommitteesBetweenSlots config head firstSlot lastSlot = .ok participants)
    -- The attestation carries the facts behind a latest vote of `v` in the store.
    (origin : store.VoteOrigin config v attestation)
    -- The block that the attestation votes for is `child` or a descendant of it.
    (above : (Store.blockTree lower).Ancestor (some child)
      (some attestation.data.beaconBlockRoot))
    -- From PQ the ring of attesting sets holds three epochs, written one epoch ahead.
    (window : .pq ≤ fork → RingWindow preset) :
    -- The validator `v` is a member of the committees read.
    v ∈ participants := by
  obtain ⟨low, high⟩ := Store.slot_mem_range_of_voteOrigin lower parentFound childFound childParent
    slotOk firstOk lastOk origin above
  obtain ⟨voted, votedFound, -⟩ := origin.voted
  have isChild : (Store.blockTree lower).IsChild (some child) (some parentRoot) :=
    Store.blockTree_isChild_iff.mpr ⟨childBlock, childFound, childParent⟩
  have voteDescends := Store.isAncestor_of_blockTree_ancestor (lower := lower) votedFound
    parentFound (isChild.ancestor.trans above)
  -- The head has a state, at or before the current slot.
  obtain ⟨headBlock, headBlockFound, -⟩ := Store.slot_le_of_isAncestor parentFound descends
  obtain ⟨headState, headFound, -, -⟩ := reached.reachable.blockStatesFromParents headBlockFound
  have headLe := reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound
    slotOk
  -- The vote and the head state are each at most one epoch after the parent.
  have firstOk' := firstOk
  rw [Uint64.addChecked_ok_iff] at firstOk'
  obtain ⟨lastLe, lastValue⟩ := subChecked_ok_iff.mp lastOk
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [one] at lastLe lastValue firstOk'
  rw [UInt64.le_iff_toNat_le] at low high headLe
  -- The vote is before the current slot, so at most one epoch after the parent too.
  have voteNear := (epoch_le_of_slot_le (preset := preset) attestation.data.slot currentSlot
    (by omega)).trans currentNear
  have parentVote : (computeEpochAtSlot preset parentBlock.slot).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right (by omega)
  have headCurrent : (getCurrentEpoch headState).toNat ≤
      (computeEpochAtSlot preset currentSlot).toNat := by
    rw [getCurrentEpoch_toNat]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right headLe
  -- The store checks the vote against the committees in the state of its target.
  obtain ⟨targetState, index, committee, targetFound, below, committeeOk, member⟩ :=
    origin.exists_mem_committee
  have headRing : (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by omega
  rw [← UInt64.le_iff_toNat_le] at low high
  by_cases pq : .pq ≤ fork
  -- From PQ the rule reads the slot of the vote in its shuffling source on the head's branch.
  --
  -- That source and the target state agree on the committees of the vote, on any branch.
  · obtain ⟨members, membersOk⟩ :=
      Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots participantsOk low high
    obtain ⟨shuffled, sourceOk, -⟩ := Store.exists_slotShufflingSource_of_getSlotCommittee pq membersOk
    obtain ⟨kept, count⟩ := reached.committeesKept_of_slotShufflingSource_of_voteOrigin anchorSlot
      (window pq) maxLookahead (by omega) parentFound descends origin
      (voted := ⟨attestation.data.beaconBlockRoot, .pending⟩) rfl voteDescends voteNear targetFound
      sourceOk
    exact Store.mem_getCommitteesBetweenSlots_of_pq pq participantsOk low high sourceOk
      (count ▸ below) ((kept _ _ rfl).trans committeeOk) member
  -- Before PQ the rule reads the shuffle from the head state.
  --
  -- The target state and the head state agree on the committees of the vote.
  · have before : fork < .pq := Nat.lt_of_not_le pq
    obtain ⟨kept, count⟩ := reached.committeesKept_of_voteOrigin anchorSlot minLookahead
      maxLookahead (by omega) parentFound descends origin
      (voted := ⟨attestation.data.beaconBlockRoot, .pending⟩) rfl voteDescends voteNear targetFound
      headFound headRing (fun pq => absurd pq (Nat.not_le_of_lt before))
    exact Store.mem_getCommitteesBetweenSlots before participantsOk low high
      (Store.blockState_ok_iff.mpr headFound) (count ▸ below)
      ((kept _ _ rfl).trans committeeOk) member

/-- A supporter of a child of a root voted with an attestation that the store checked. -/
theorem Store.ForwardReachableWith.exists_voteOrigin_of_mem_supporters {checks : SignatureChecks}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- Each known block with a known parent sits at a later slot than its parent.
    {lower : store.ParentsBelow}
    -- The state of the voters, the nodes of the view, the child, its parent root and a position.
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode}
    {c : Option Root} {parentRoot : Root} {i : ℕ}
    -- In the tree of the store, `c` is a child of `parentRoot`.
    (isChild : (Store.blockTree lower).IsChild c (some parentRoot))
    -- Position `i` is a voter of `state` whose latest vote in the view is in the subtree of `c`.
    (supporter : i ∈ supporters (Store.voters state) (Store.view lower nodes) c) :
    -- The child `c` is a root `child`, with a block and an attestation behind the vote.
    ∃ child childBlock attestation, c = some child ∧
      -- The store holds `childBlock` at `child`.
      store.blocks[child]? = some childBlock ∧
      -- The parent root of `childBlock` is `parentRoot`.
      childBlock.parentRoot = parentRoot ∧
      -- The attestation carries the facts behind a latest vote of position `i` in the store.
      store.VoteOrigin config i.toUInt64 attestation ∧
      -- The block that the attestation votes for is `child` or a descendant of it.
      (Store.blockTree lower).Ancestor (some child) (some attestation.data.beaconBlockRoot) := by
  classical
  simp only [supporters, Finset.mem_filter] at supporter
  obtain ⟨-, m, latest, above⟩ := supporter
  change store.latestVote i.toUInt64 = some m at latest
  unfold Store.latestVote at latest
  split at latest
  · exact absurd latest (by simp)
  cases messageFound : store.latestMessages[i.toUInt64]? with
  | none => simp [messageFound] at latest
  | some message =>
    simp only [messageFound, Option.map_some, Option.some.injEq] at latest
    subst latest
    obtain ⟨attestation, rfl, origin⟩ := reached.forwardReachable.votesHaveOrigins messageFound
    rcases c with _ | child
    · exact absurd rfl isChild.1
    obtain ⟨childBlock, childFound, childParent⟩ := Store.blockTree_isChild_iff.mp isChild
    exact ⟨child, childBlock, attestation, rfl, childFound, childParent, origin, above⟩

/-- A validator whose latest vote is for a block supports no child of that block.

It must not be a known equivocator. -/
private theorem not_mem_supporters_of_latest {lower : store.ParentsBelow}
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {c : Option Root}
    {parentRoot : Root} {v : ValidatorIndex} {message : LatestMessage fork}
    (isChild : (Store.blockTree lower).IsChild c (some parentRoot))
    (honest : v ∉ store.equivocatingIndices)
    (latest : store.latestMessages[v]? = some message) (voteRoot : message.root = parentRoot) :
    v.toNat ∉ supporters (Store.voters state) (Store.view lower nodes) c := by
  classical
  intro supporter
  simp only [supporters, Finset.mem_filter] at supporter
  obtain ⟨-, m, vote, above⟩ := supporter
  change store.latestVote v.toNat.toUInt64 = some m at vote
  have contains : store.equivocatingIndices.contains v = false := by simpa using honest
  simp only [Store.latestVote, UInt64.ofNat_toNat, contains, latest, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, Option.some.injEq] at vote
  subst vote
  rw [voteRoot] at above
  exact absurd isChild.height_lt (Nat.not_lt.mpr above.height_le)

/-- A voter counted for a parent supports no child of that parent. -/
theorem Store.not_mem_supporters_of_mem_parentVotersOf {lower : store.ParentsBelow}
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {c : Option Root}
    {block parentBlock : BeaconBlock preset fork} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex}
    (isChild : (Store.blockTree lower).IsChild c (some block.parentRoot))
    (member : v ∈ store.parentVotersOf state participants block parentBlock) :
    v.toNat ∉ supporters (Store.voters state) (Store.view lower nodes) c := by
  obtain ⟨-, -, honest, message, supported, latest, supportedOk, isParent⟩ :=
    Store.mem_parentVotersOf.mp member
  have voteRoot : message.root = block.parentRoot := by
    rw [← Store.getSupportedNode_root supportedOk]
    rcases isParent with rfl | rfl <;> rfl
  exact not_mem_supporters_of_latest isChild honest latest voteRoot

/-- Each model voter is a registry index that counts in the active stake of the balance state.

Before PQ it is active there, and from PQ it attests. -/
theorem Store.attesting_of_mem_voters {state : BeaconState preset fork} {i : ℕ}
    (member : i ∈ Store.voters state) :
    i < state.validators.data.size ∧ ∃ validator,
      state.validators.data[i]? = some validator ∧
        isAttestingAtFork state i.toUInt64 validator (getCurrentEpoch state) = true := by
  simp only [Store.voters, Finset.mem_filter, Finset.mem_range] at member
  obtain ⟨lt, countsOk⟩ := member
  unfold Store.counts at countsOk
  cases atIndex : state.validators.data[i]? with
  | none => simp [atIndex] at countsOk
  | some validator =>
    simp only [atIndex, Bool.and_eq_true] at countsOk
    refine ⟨lt, validator, rfl, ?_⟩
    have active := countsOk.1
    by_cases pq : .pq ≤ fork
    · simp only [listActiveAt, pq, ↓reduceIte, Array.getD_eq_getD_getElem?,
        getElem?_markIndices, lt, Option.getD_some, List.any_eq_true] at active
      obtain ⟨index, inside, atI⟩ := active
      rw [← beq_iff_eq.mp atI]
      simpa [isAttestingAtFork, pq, Nat.toUInt64_eq, UInt64.ofNat_toNat] using inside
    · simpa [listActiveAt, isAttestingAtFork, pq] using active

/-- Two siblings and a set supporting neither weigh at most a finite window, plus one boost. -/
theorem Store.weight_add_weight_add_stake_le_stake_withBoost_of_isChild {β : Type}
    -- Any tree, view and state serve, with no committee read or history of the store.
    {T : BlockTree β} (G : View ℕ β T) {state : BeaconState preset fork}
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable) (boosted : Option β) (score : ℕ)
    {parent child sibling : β} {N window : Finset ValidatorIndex}
    -- The node `child` is a child of `parent` in the tree.
    (isChild : T.IsChild child parent)
    -- The node `sibling` is a child of `parent` too.
    (siblingIsChild : T.IsChild sibling parent)
    -- The sibling is not `child`.
    (distinct : sibling ≠ child)
    -- The window contains every supporter index.
    (supportersInside : ∀ i ∈ supporters (voters state) G child ∪
      supporters (voters state) G sibling, i.toUInt64 ∈ window)
    -- It also contains every member of the additional set.
    (inside : N ⊆ window)
    -- No member of `N` supports `child` or the sibling.
    (neither : ∀ v ∈ N, v.toNat ∉ supporters (voters state) G child ∧
      v.toNat ∉ supporters (voters state) G sibling) :
    -- Take the weight of `child` in the view with the boost.
    weight (voters state).insertNone (boostStake (balanceAt state) score)
        (G.withBoost boosted) child +
      -- Add the weight of the sibling in the same view.
      weight (voters state).insertNone (boostStake (balanceAt state) score)
        (G.withBoost boosted) sibling +
      -- Add the stake of `N`.
      stake (fun v => balanceAt state v.toNat) N ≤
    -- The sum is at most the window's stake plus the score, as in arXiv 2405.00549v4, Lemma 2.
    stake (fun v => balanceAt state v.toNat) window + score := by
  classical
  -- The boost counts once for both siblings.
  refine (Nat.add_le_add_right (weight_withBoost_add_le isChild siblingIsChild (Ne.symm distinct)
    boosted score) _).trans ?_
  suffices key :
      weight (Store.voters state) (balanceAt state) G child +
      weight (Store.voters state) (balanceAt state) G sibling +
      stake (fun v => balanceAt state v.toNat) N ≤
        stake (fun v => balanceAt state v.toNat) window by omega
  set S := supporters (Store.voters state) G child with hS
  set S' := supporters (Store.voters state) G sibling with hS'
  -- The registry bound makes each conversion to UInt64 reversible on these supporters.
  have back : ∀ i ∈ S ∪ S', i.toUInt64.toNat = i := by
    intro i member
    have member : i ∈ Store.voters state := by
      rcases Finset.mem_union.mp member with h | h <;> exact Finset.mem_of_mem_filter _ h
    exact toNat_toUInt64_of_indexable indexable (Store.attesting_of_mem_voters member).1
  -- A latest vote cannot lie in the subtrees of two distinct children.
  --
  -- So the supporters of the two siblings are disjoint.
  have apart : Disjoint S S' := by
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    simp only [hS, hS', supporters, Finset.mem_filter] at hv hv'
    obtain ⟨-, m, hm, hcm⟩ := hv
    obtain ⟨-, m', hm', hcm'⟩ := hv'
    rw [hm, Option.some_inj] at hm'
    subst hm'
    exact isChild.disjoint siblingIsChild (Ne.symm distinct) hcm hcm'
  have apartN : Disjoint ((S ∪ S').image Nat.toUInt64) N := by
    refine Finset.disjoint_left.mpr fun v hv hN => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨n, n'⟩ := neither _ hN
    rw [back i hi] at n n'
    rcases Finset.mem_union.mp hi with h | h
    exacts [n h, n' h]
  have injective : Set.InjOn Nat.toUInt64 ↑(S ∪ S') := fun i hi j hj same => by
    have := congrArg UInt64.toNat same
    rwa [back i hi, back j hj] at this
  -- Sum the disjoint supporter images and the additional set before enlarging to the window.
  have split : weight (Store.voters state) (balanceAt state) G child +
      weight (Store.voters state) (balanceAt state) G sibling +
      stake (fun v => balanceAt state v.toNat) N =
      stake (fun v => balanceAt state v.toNat) ((S ∪ S').image Nat.toUInt64 ∪ N) := by
    simp only [weight, stake]
    rw [Finset.sum_union apartN, Finset.sum_image injective, ← hS, ← hS',
      ← Finset.sum_union apart]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [back i hi]
  rw [split]
  refine stake_mono fun v member => ?_
  rcases Finset.mem_union.mp member with image | hN
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp image
    exact supportersInside i hi
  · exact inside hN

/-- Two sibling blocks and a set supporting neither weigh at most a window, plus one boost. -/
theorem Store.weight_add_weight_add_stake_le_stake_withBoost
    -- Each known block with a known parent sits at a later slot than its parent.
    (lower : store.ParentsBelow) {state : BeaconState preset fork}
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    -- The nodes of the view, the boosted block and the score of the boost.
    (nodes : List ForkChoiceNode) (boosted : Option (Option Root)) (score : ℕ)
    -- A block, its parent root, a sibling, and the sets `N` and `window`.
    {root parent : Root} {sibling : Option Root} {block : BeaconBlock preset fork}
    {N window : Finset ValidatorIndex}
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The parent root of `block` is `parent`.
    (parentRoot : block.parentRoot = parent)
    -- The sibling is a child of `parent` in the view of the nodes.
    (siblingChild : sibling ∈ children (view lower nodes) (some parent))
    -- The sibling is not the block at `root`.
    (distinct : sibling ≠ some root)
    -- The window contains the index of every supporter of the block or of the sibling.
    (supportersInside : ∀ i ∈ supporters (voters state) (view lower nodes) (some root) ∪
      supporters (voters state) (view lower nodes) sibling, i.toUInt64 ∈ window)
    -- The window contains every member of `N`.
    (inside : N ⊆ window)
    -- No member of `N` supports the block or the sibling.
    (neither : ∀ v ∈ N, v.toNat ∉ supporters (voters state) (view lower nodes) (some root) ∧
      v.toNat ∉ supporters (voters state) (view lower nodes) sibling) :
    -- Take the weight of the block in the view with the boost.
    weight (voters state).insertNone (boostStake (balanceAt state) score)
        ((view lower nodes).withBoost boosted) (some root) +
      -- Add the weight of the sibling in the same view.
      weight (voters state).insertNone (boostStake (balanceAt state) score)
        ((view lower nodes).withBoost boosted) sibling +
      -- Add the stake of `N`.
      stake (fun v => balanceAt state v.toNat) N ≤
    -- The sum is at most the stake of the window plus the score of the boost.
    stake (fun v => balanceAt state v.toNat) window + score :=
  weight_add_weight_add_stake_le_stake_withBoost_of_isChild (view lower nodes) indexable boosted
    score (Store.blockTree_isChild_iff.mpr ⟨block, found, parentRoot⟩)
    (mem_children.mp siblingChild).2 distinct supportersInside inside neither

/-- Two children of a block weigh together at most the rule's count, plus the score of the boost. -/
theorem Store.ForwardReachableWith.weight_add_weight_add_stake_le_withBoost
    {checks : SignatureChecks}
    -- Each known block with a known parent sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    -- The anchor block must not be after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store uses one setting of the checks, and each latest vote is from a checked attestation.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The lookahead `MIN_SEED_LOOKAHEAD` of the seed must be at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The lookahead `MAX_SEED_LOOKAHEAD` of the seed must be at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes must be longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- In `state`, an unslashed validator of the active stake counts, with its effective balance.
    --
    -- Before PQ that stake is of the active validators, and from PQ of those that attest.
    {state : BeaconState preset fork}
    -- Each position of the state's registry must fit a 64-bit index.
    (indexable : state.RegistryIndexable)
    -- The weights are those of the model of the store, with any boosted block and score.
    (nodes : List ForkChoiceNode) (boosted : Option (Option Root)) (score : ℕ)
    {head root : Root} {sibling : Option Root} {block parentBlock : BeaconBlock preset fork}
    {currentSlot firstSlot lastSlot : Slot} {maximumSupport : Gwei}
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentFound : store.blocks[block.parentRoot]? = some parentBlock)
    -- The sibling is a child of the parent in the view of the nodes.
    (siblingChild : sibling ∈ children (view lower nodes) (some block.parentRoot))
    -- The sibling is not the block at `root`.
    (distinct : sibling ≠ some root)
    -- The rule reads the committees in the state of the head, which descends from the parent.
    (descends : store.isAncestor { root := head } { root := block.parentRoot } = .ok true)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The slot after the parent is `firstSlot`, without overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, without underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The count is the weight in `state` of the committees from `firstSlot` to `lastSlot`.
    (maximumOk : store.computeCommitteeWeightBetweenSlots config head state firstSlot lastSlot =
      .ok maximumSupport)
    {N : Finset ValidatorIndex}
    -- Each validator of `N` is a member of the committees read over the range.
    (inside : ∀ v ∈ N, (∀ participants,
      store.getCommitteesBetweenSlots config head firstSlot lastSlot = .ok participants →
        v ∈ participants) ∧
      -- It is in the registry of `state`: active before PQ, a voter of fork choice from PQ.
      ∃ validator,
      state.validators.data[v.toNat]? = some validator ∧
        (fork < .pq → isAttestingAtFork state v validator (getCurrentEpoch state) = true) ∧
        ∀ (pq : .pq ≤ fork) indices,
          getForkChoiceIndices state pq = .ok indices → v ∈ indices)
    -- No member of `N` supports the block or the sibling.
    (neither : ∀ v ∈ N, v.toNat ∉ supporters (voters state) (view lower nodes) (some root) ∧
      v.toNat ∉ supporters (voters state) (view lower nodes) sibling)
    -- From PQ the ring of attesting sets holds three epochs, written one epoch ahead.
    (window : .pq ≤ fork → RingWindow preset)
    -- At PQ the bound counts the two children's supporters only when the current core covers them.
    (cover : Store.ForkChoiceVotersCover state
      ((supporters (voters state) (view lower nodes) (some root) ∪
        supporters (voters state) (view lower nodes) sibling).image Nat.toUInt64))
    -- From PQ the current slot must be at most one epoch after the parent.
    --
    -- The store then reads the committees of every slot, with no shortcut for a whole epoch.
    --
    -- A vote on another branch is drawn from a shuffle the two branches share only near the parent.
    --
    -- `near_of_partialRange` gives it from a range without a whole epoch.
    (near : .pq ≤ fork → (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset parentBlock.slot).toNat + 1) :
    -- Take the weight of the block in the view with the boost.
    weight (voters state).insertNone (boostStake (balanceAt state) score)
        ((view lower nodes).withBoost boosted) (some root) +
      -- Add the weight of the sibling in the same view.
      weight (voters state).insertNone (boostStake (balanceAt state) score)
        ((view lower nodes).withBoost boosted) sibling +
      -- Add the stake of `N`, a set of validators that support neither child.
      stake (fun v => balanceAt state v.toNat) N ≤
    -- The sum is at most the count plus the score of the boost.
    maximumSupport.toNat + score := by
  classical
  have isChild : (Store.blockTree lower).IsChild (some root) (some block.parentRoot) :=
    Store.blockTree_isChild_iff.mpr ⟨block, found, rfl⟩
  have siblingIsChild := (mem_children.mp siblingChild).2
  set S := supporters (Store.voters state) (Store.view lower nodes) (some root) with hS
  set S' := supporters (Store.voters state) (Store.view lower nodes) sibling with hS'
  -- The finite pool holds both supporter images and the validators supporting neither child.
  set pool := (S ∪ S').image Nat.toUInt64 ∪ N with hPool
  have cap := Store.weight_add_weight_add_stake_le_stake_withBoost lower indexable nodes boosted
    score found rfl siblingChild distinct
    (window := pool) (fun i hi => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    (fun _ member => Finset.mem_union_right _ member) neither
  suffices bound : stake (fun v => balanceAt state v.toNat) pool ≤ maximumSupport.toNat by
    exact cap.trans (Nat.add_le_add_right bound score)
  -- Each supporter counts in the state: it is in the registry and in the active stake there.
  have voter : ∀ i ∈ S ∪ S', i < state.validators.data.size ∧ ∃ validator,
      state.validators.data[i]? = some validator ∧
        isAttestingAtFork state i.toUInt64 validator (getCurrentEpoch state) = true := by
    intro i member
    apply Store.attesting_of_mem_voters
    rcases Finset.mem_union.mp member with h | h <;> exact Finset.mem_of_mem_filter _ h
  have back : ∀ i ∈ S ∪ S', i.toUInt64.toNat = i := fun i member =>
    toNat_toUInt64_of_indexable indexable (voter i member).1
  refine stake_le_of_active_of_reads maximumOk (fun v member => ?_) (fun whole v member => ?_)
  · rcases Finset.mem_union.mp member with image | hN
    -- At PQ the cover puts each supporter in the current core.
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp image
      rw [back i hi]
      obtain ⟨validator, found, attesting⟩ := (voter i hi).2
      exact ⟨validator, found, fun _ => attesting, fun pq indices indicesOk =>
        cover pq indices indicesOk _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    · exact (inside v hN).2
  rcases Finset.mem_union.mp member with image | hN
  swap
  · exact (inside v hN).1
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp image
  intro participants participantsOk
  -- The supporter voted with a checked attestation in the subtree of one of the children.
  obtain ⟨c, cIsChild, supporter⟩ : ∃ c, (Store.blockTree lower).IsChild c
      (some block.parentRoot) ∧ i ∈ supporters (Store.voters state) (Store.view lower nodes) c := by
    rcases Finset.mem_union.mp hi with h | h
    exacts [⟨_, isChild, h⟩, ⟨_, siblingIsChild, h⟩]
  obtain ⟨child, childBlock, attestation, -, childFound, childParent, origin, above⟩ :=
    reached.exists_voteOrigin_of_mem_supporters cIsChild supporter
  -- The supporter voted at or after the slot of its child, so after the parent, and before now.
  obtain ⟨low, high⟩ := Store.slot_mem_range_of_voteOrigin lower parentFound childFound childParent
    slotOk firstOk lastOk origin above
  -- So it is a member of the committees read, since the head descends from the parent.
  --
  -- That holds for a sibling off the chain of the head too.
  --
  -- The current slot is at most one epoch after the parent.
  --
  -- From PQ that holds by assumption.
  --
  -- Before PQ it holds since the count read a range without a whole epoch.
  have currentNear : (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset parentBlock.slot).toNat + 1 := by
    by_cases pq : .pq ≤ fork
    · exact near pq
    · have before : fork < .pq := Nat.lt_of_not_le pq
      exact epochAtSlot_le_of_not_isFullValidatorSetCovered_of_addChecked firstOk
        (isFullValidatorSetCovered_eq_false before maximumOk (UInt64.le_trans low high)
          (whole before)) (by
          obtain ⟨-, value⟩ := subChecked_ok_iff.mp lastOk
          simp only [UInt64.toNat_one] at value
          omega)
  exact mem_committees_of_voteOrigin lower anchorSlot reached minLookahead maxLookahead
    ring parentFound childFound childParent descends slotOk firstOk lastOk currentNear
    participantsOk origin above window

/-- Two children of a block and the rule's discount weigh at most its count, plus a boost score. -/
theorem Store.ForwardReachableWith.weight_add_weight_le_withBoost
    {checks : SignatureChecks}
    -- Each known block with a known parent sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    -- The anchor block must not be after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store uses one setting of the checks, and each latest vote is from a checked attestation.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The lookahead `MIN_SEED_LOOKAHEAD` of the seed must be at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The lookahead `MAX_SEED_LOOKAHEAD` of the seed must be at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes must be longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- In `state`, an unslashed validator of the active stake counts, with its effective balance.
    --
    -- Before PQ that stake is of the active validators, and from PQ of those that attest.
    {state : BeaconState preset fork}
    -- Each position of the state's registry must fit a 64-bit index.
    (indexable : state.RegistryIndexable)
    -- The weights are those of the model of the store, with any boosted block and score.
    (nodes : List ForkChoiceNode) (boosted : Option (Option Root)) (score : ℕ)
    {head root : Root} {sibling : Option Root} {block parentBlock : BeaconBlock preset fork}
    {currentSlot firstSlot lastSlot : Slot} {maximumSupport discount : Gwei}
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentFound : store.blocks[block.parentRoot]? = some parentBlock)
    -- The sibling is a child of the parent in the view of the nodes.
    (siblingChild : sibling ∈ children (view lower nodes) (some block.parentRoot))
    -- The sibling is not the block at `root`.
    (distinct : sibling ≠ some root)
    -- The count and the discount both read the state of the head, which descends from the parent.
    (descends : store.isAncestor { root := head } { root := block.parentRoot } = .ok true)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The slot after the parent is `firstSlot`, without overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, without underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The count is the weight in `state` of the committees from `firstSlot` to `lastSlot`.
    (maximumOk : store.computeCommitteeWeightBetweenSlots config head state firstSlot lastSlot =
      .ok maximumSupport)
    -- The discount is that of the block at `root` in `state`, for the empty slots before it.
    (discountOk : store.computeEmptySlotSupportDiscount config head state root = .ok discount)
    -- From PQ the ring of attesting sets holds three epochs, written one epoch ahead.
    (window : .pq ≤ fork → RingWindow preset)
    -- At PQ the bound counts the two children's supporters only when the current core covers them.
    (cover : Store.ForkChoiceVotersCover state
      ((supporters (voters state) (view lower nodes) (some root) ∪
        supporters (voters state) (view lower nodes) sibling).image Nat.toUInt64))
    -- From PQ the current slot must be at most one epoch after the parent.
    (near : .pq ≤ fork → (computeEpochAtSlot preset currentSlot).toNat ≤
      (computeEpochAtSlot preset parentBlock.slot).toNat + 1) :
    -- Take the weight of the block in the view with the boost.
    weight (voters state).insertNone (boostStake (balanceAt state) score)
        ((view lower nodes).withBoost boosted) (some root) +
      -- Add the weight of the sibling in the same view.
      weight (voters state).insertNone (boostStake (balanceAt state) score)
        ((view lower nodes).withBoost boosted) sibling +
      -- Add the discount.
      discount.toNat ≤
    -- The sum is at most the count plus the score, so the discount alone is too.
    maximumSupport.toNat + score := by
  -- The block is at or before the current slot.
  obtain ⟨blockState, blockStateFound, -, -⟩ := reached.reachable.blockStatesFromParents found
  have blockLe := Store.Reachable.slot_le_of_blockState anchorSlot reached.reachable found
    blockStateFound
  have stateLe := reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot
    blockStateFound slotOk
  have parentBelow := UInt64.lt_iff_toNat_lt.mp (lower _ block parentBlock found parentFound)
  have firstValue := firstOk
  rw [Uint64.addChecked_ok_iff] at firstValue
  obtain ⟨-, lastValue⟩ := subChecked_ok_iff.mp lastOk
  simp only [UInt64.toNat_one] at firstValue lastValue
  rw [UInt64.le_iff_toNat_le] at blockLe stateLe
  by_cases empty : lastSlot < firstSlot
  -- An empty count leaves no slot between the parent and the block, so the discount is 0.
  · rw [UInt64.lt_iff_toNat_lt] at empty
    have next : firstSlot = block.slot := UInt64.toNat_inj.mp (by omega)
    have zero : discount = 0 := by
      simp only [Store.computeEmptySlotSupportDiscount, Store.block_ok_iff.mpr found,
        Store.block_ok_iff.mpr parentFound, firstOk, next, Except.mapError, bind, Except.bind,
        ↓reduceIte, pure, Except.pure, Except.ok.injEq] at discountOk
      exact discountOk.symm
    have bound := reached.weight_add_weight_add_stake_le_withBoost lower anchorSlot
      minLookahead maxLookahead ring indexable nodes boosted score found parentFound siblingChild
      distinct descends slotOk firstOk lastOk maximumOk (N := ∅) (by simp) (by simp)
      window cover near
    rw [zero, stake_empty] at *
    simpa using bound
  -- From PQ the count read the voters of fork choice.
  have readers : ∀ pq : .pq ≤ fork, ∃ indices,
      getForkChoiceIndices state pq = .ok indices := by
    intro pq
    have notGt : ¬ firstSlot > lastSlot := empty
    have read := maximumOk
    simp only [Store.computeCommitteeWeightBetweenSlots, Store.computeCommitteeWeightAndMembers,
      notGt, ↓reduceIte, pq, ↓reduceDIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at read
    obtain ⟨_, ⟨-, -, indices, indicesOk, -⟩, -⟩ := read
    exact ⟨indices, indicesOk⟩
  obtain ⟨shortLast, participants, adversary, shortOk, participantsOk, -, discountValue, -⟩ :=
    Store.exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount
      (Store.block_ok_iff.mpr found) (Store.block_ok_iff.mpr parentFound) firstOk readers
      discountOk
  -- The range of the discount ends in the count.
  have shortLe : shortLast ≤ lastSlot := by
    obtain ⟨-, shortValue⟩ := subChecked_ok_iff.mp shortOk
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at shortValue
    omega
  have bound := reached.weight_add_weight_add_stake_le_withBoost lower anchorSlot
    minLookahead maxLookahead ring indexable nodes boosted score found parentFound siblingChild
    distinct descends slotOk firstOk lastOk maximumOk
    -- The votes for the parent from the empty slots before the block support neither child.
    --
    -- So they come off the count, and they bound the discount of the rule.
    (N := store.parentVotersOf state participants block parentBlock)
    (fun v member => by
      obtain ⟨inShort, ⟨validator, atIndex, -, attesting, voter⟩, -⟩ :=
        Store.mem_parentVotersOf.mp member
      exact ⟨fun read readOk =>
        Store.mem_getCommitteesBetweenSlots_of_le participantsOk readOk shortLe inShort,
        validator, atIndex, attesting, fun pq indices indicesOk => by
          obtain ⟨read, readOk, inRead⟩ := voter pq
          rw [readOk, Except.ok.injEq] at indicesOk
          exact indicesOk ▸ inRead⟩)
    (fun v member =>
      ⟨Store.not_mem_supporters_of_mem_parentVotersOf
        (Store.blockTree_isChild_iff.mpr ⟨block, found, rfl⟩) member,
      Store.not_mem_supporters_of_mem_parentVotersOf (mem_children.mp siblingChild).2 member⟩)
    window cover near
  omega

end EthLib.Consensus
