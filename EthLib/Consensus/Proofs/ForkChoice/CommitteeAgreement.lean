module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
public import EthLib.Consensus.Proofs.Transition.RingHolds

/-!
# Proofs: the target state of a vote and the head state agree on the committees of its epoch

A vote passed the committee check in the state of its target.

The fast confirmation rule reads the committees of the slot of the vote in the state of the head.

Take a block that both the voted block and the head descend from.

When the vote is at most one epoch after that block, the two states agree on those committees.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- A walk from another payload status of the start reaches the same root. -/
private theorem Store.getAncestor_ok_of_status {node reached : ForkChoiceNode} {slot : Slot}
    (status : PayloadStatus) (walk : store.getAncestor node slot = .ok reached) :
    ∃ other, store.getAncestor ⟨node.root, status⟩ slot = .ok other ∧
      other.root = reached.root := by
  have same := Store.getAncestor_root (store := store) node status slot
  rw [walk] at same
  cases other : store.getAncestor ⟨node.root, status⟩ slot with
  | error e => simp [other, Functor.map, Except.map] at same
  | ok other' =>
    rw [other] at same
    simp only [Functor.map, Except.map, Except.ok.injEq] at same
    exact ⟨other', rfl, same.symm⟩

/-- A state at the start of the epoch of a slot is in that epoch. -/
private theorem getCurrentEpoch_eq_of_start {slot start : Slot} {state : BeaconState preset fork}
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start)
    (atStart : state.slot = start) :
    (getCurrentEpoch state).toNat = (computeEpochAtSlot preset slot).toNat := by
  obtain ⟨-, value⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
  rw [getCurrentEpoch_toNat, atStart, value]
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · rw [computeEpochAtSlot, UInt64.toNat_div, zero, Nat.div_zero, Nat.div_zero]
  · exact Nat.mul_div_cancel _ positive

/-- An epoch at most one after the current epoch is within the fixed epoch of activity. -/
theorem le_activityFixedEpoch {state : BeaconState preset fork} {epoch : Epoch}
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1) :
    epoch ≤ activityFixedEpoch state := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := epoch.toNat_lt
  omega

/-- A known block's state runs to the head state and to the state of a vote's target block.

When the block is after the start of the target epoch, the target state runs to the head state. -/
private theorem Store.ForwardReachableWith.runs_of_voteOrigin {checks : SignatureChecks}
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {root head : Root} {block : BeaconBlock preset fork} {voted : ForkChoiceNode}
    {validator : ValidatorIndex} {attestation : Attestation preset fork}
    {targetState headState base : BeaconState preset fork} {start : Slot}
    (found : store.blocks[root]? = some block)
    (headDescends : store.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    (origin : store.VoteOrigin config validator attestation)
    (votedRoot : voted.root = attestation.data.beaconBlockRoot)
    (voteDescends : store.isAncestor voted ⟨root, .pending⟩ = .ok true)
    (targetFound : store.checkpointStates[attestation.data.target]? = some targetState)
    (headFound : store.blockStates[head]? = some headState)
    (baseFound : store.blockStates[attestation.data.target.root]? = some base)
    (startOk : computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok start) :
    (block.slot ≤ start ∧ ∃ common targetBlock,
        store.blockStates[root]? = some common ∧
        store.blocks[attestation.data.target.root]? = some targetBlock ∧
        targetBlock.slot ≤ start ∧ RunKept common base ∧ RunKept common headState ∧
        (targetBlock = anchorBlock → RunKept base headState)) ∨
      (start < block.slot ∧ RunKept targetState headState) := by
  have reachable := reached.reachable
  -- The target is the ancestor of the voted block at the start of the epoch of the vote.
  have targetWalk := origin.targetRoot
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at targetWalk
  obtain ⟨start', startOk', node, walk, rooted⟩ := targetWalk
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  -- The voted block and the head walk back to the block at its slot.
  obtain ⟨votedReach, votedWalk, votedRooted⟩ := Store.getAncestor_of_isAncestor found voteDescends
  obtain ⟨voteReach, voteWalk, voteRooted⟩ :=
    Store.getAncestor_ok_of_status .pending votedWalk
  rw [votedRoot] at voteWalk
  obtain ⟨headReach, headWalk, headRooted⟩ := Store.getAncestor_of_isAncestor found headDescends
  obtain ⟨headBlock, headBlockFound, headAbove⟩ := Store.slot_le_of_isAncestor found headDescends
  rw [← rooted] at baseFound
  by_cases low : block.slot ≤ start
  · -- The block is the ancestor of the target block at its slot: both states run from its state.
    rw [Store.getAncestor_trans low walk] at voteWalk
    obtain ⟨targetBlock, targetBlockFound, targetBlockLe⟩ := Store.getAncestor_le walk
    obtain ⟨common, commonFound, -, -⟩ := reachable.blockStatesFromParents found
    have commonAt := commonFound
    rw [← votedRooted, ← voteRooted] at commonFound
    have toTarget := reachable.runKept_of_getAncestor anchorSlot voteWalk baseFound commonFound
    rw [voteRooted, votedRooted, ← headRooted] at commonFound
    have toHead := reachable.runKept_of_getAncestor anchorSlot headWalk headFound commonFound
    refine .inl ⟨low, common, targetBlock, commonAt, rooted ▸ targetBlockFound, targetBlockLe,
      toTarget, toHead, fun anchor => ?_⟩
    -- The target block is the anchor, so it is the block, and its state runs to the head.
    have anchorLe := reachable.anchorSlot_le anchorSlot found
    rw [Store.getAncestor_of_le targetBlockFound (anchor ▸ anchorLe), Except.ok.injEq]
      at voteWalk
    subst voteWalk
    rw [voteRooted, votedRooted, ← headRooted] at baseFound
    exact reachable.runKept_of_getAncestor anchorSlot headWalk headFound baseFound
  · -- The target block is the ancestor of the head at the start, so the target state runs on.
    have above := UInt64.not_le.mp low
    have voteTrans := Store.getAncestor_trans (UInt64.le_of_lt above) voteWalk
    rw [walk] at voteTrans
    obtain ⟨reach, reachWalk, reachRooted⟩ :=
      Store.getAncestor_ok_of_status headReach.payloadStatus voteTrans.symm
    have sameNode : (⟨voteReach.root, headReach.payloadStatus⟩ : ForkChoiceNode) = headReach := by
      rw [voteRooted, votedRooted, ← headRooted]
    rw [sameNode] at reachWalk
    have checkpoint : store.getCheckpointBlock head attestation.data.target.epoch =
        .ok attestation.data.target.root := by
      simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq]
      exact ⟨start, startOk, reach,
        (Store.getAncestor_trans (UInt64.le_of_lt above) headWalk).trans reachWalk,
        reachRooted.trans rooted⟩
    exact .inr ⟨above, reached.runKept_of_checkpointState anchorSlot checkpoint headBlockFound
      startOk (UInt64.le_trans (UInt64.le_of_lt above) headAbove) targetFound headFound⟩

/-- A preset with the ring window turns a bound on the head's epoch, asked only from PQ, into the
`headRecent` premise of the readers below. -/
theorem RingWindow.headRecent (window : RingWindow preset) {head bound : Nat}
    (recent : .pq ≤ fork → head ≤ bound + 1) :
    .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD = 1 ∧ preset.ATTESTING_SET_EPOCHS = 3 ∧
      head ≤ bound + 1 :=
  fun pq => ⟨window.1, window.2, recent pq⟩

/-- The target state of a vote and the state of the head agree on the committees of its epoch.

They also agree on the count of committees per slot of that epoch.

From PQ the committees read the attesting set of the epoch, which a run keeps while no epoch
transition of it writes the ring slot of the epoch (`RingApart`). With `MIN_SEED_LOOKAHEAD = 1`
and three slots, that holds while the head state is at most one epoch after the vote. -/
theorem Store.ForwardReachableWith.committeesKept_of_voteOrigin {checks : SignatureChecks}
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built with one setting of the signature checks.
    --
    -- It runs every handler with that setting.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- Both lookaheads of the seed are at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {root head : Root} {block : BeaconBlock preset fork} {voted : ForkChoiceNode}
    {validator : ValidatorIndex} {attestation : Attestation preset fork}
    {targetState headState : BeaconState preset fork}
    -- The voted node and the head descend from a known block.
    (found : store.blocks[root]? = some block)
    (headDescends : store.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    -- The vote passed the committee check in the state of its target.
    (origin : store.VoteOrigin config validator attestation)
    (votedRoot : voted.root = attestation.data.beaconBlockRoot)
    (voteDescends : store.isAncestor voted ⟨root, .pending⟩ = .ok true)
    -- The epoch of the vote is at most one after the epoch of that block.
    (near : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 1)
    (targetFound : store.checkpointStates[attestation.data.target]? = some targetState)
    -- The fast confirmation rule reads the committees of the vote's slot in the head state.
    (headFound : store.blockStates[head]? = some headState)
    -- The head state must be before the mix that the seed of the epoch reads is written again.
    (headInRing : (getCurrentEpoch headState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From PQ the ring holds three epochs and is written `MIN_SEED_LOOKAHEAD + 1` ahead, so the
    -- head state is at most one epoch after the vote.
    (headRecent : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD = 1 ∧ preset.ATTESTING_SET_EPOCHS = 3 ∧
      (getCurrentEpoch headState).toNat ≤
        (computeEpochAtSlot preset attestation.data.slot).toNat + 1) :
    CommitteesKept (computeEpochAtSlot preset attestation.data.slot) targetState headState ∧
      getCommitteeCountPerSlot headState (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot targetState (computeEpochAtSlot preset attestation.data.slot) := by
  have reachable := reached.reachable
  -- The target state is the state of the target block, perhaps processed to the start.
  obtain ⟨base, start, baseFound, startOk, fromBlock⟩ :=
    reached.checkpointStatesFromBlocks targetFound
  have startEpoch := startOk
  rw [origin.targetEpoch] at startEpoch
  -- The epoch of the vote is that of its first slot, which is no later than the target state.
  have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
  -- From PQ a run keeps the set of the vote's epoch when it starts at most one epoch before it
  -- and ends at most one epoch after it.
  have apart : ∀ {a b : BeaconState preset fork}, .pq ≤ fork →
      (computeEpochAtSlot preset attestation.data.slot).toNat ≤ (getCurrentEpoch a).toNat + 1 →
      (getCurrentEpoch b).toNat ≤ (computeEpochAtSlot preset attestation.data.slot).toNat + 1 →
      RingApart a b (computeEpochAtSlot preset attestation.data.slot) := fun pq high ends =>
    RingApart.of_window (headRecent pq).1 (headRecent pq).2.1 high ends
  rcases reached.runs_of_voteOrigin anchorSlot found headDescends origin votedRoot voteDescends
      targetFound headFound baseFound startOk with
    ⟨-, common, targetBlock, commonFound, targetBlockFound, targetBlockLe, toTarget, toHead,
      anchorRun⟩ | ⟨-, run⟩
  · have commonLe := reachable.slot_le_of_blockState anchorSlot found commonFound
    have blockEpochLe : (computeEpochAtSlot preset block.slot).toNat ≤
        (getCurrentEpoch common).toNat := by
      rw [getCurrentEpoch_toNat]
      exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp commonLe)
    have final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
        (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by omega
    have fixed := le_activityFixedEpoch (state := common)
      (epoch := computeEpochAtSlot preset attestation.data.slot) maxLookahead (by omega)
    rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨-, _, -, slotsOk⟩
    · by_cases anchor : targetBlock = anchorBlock
      · -- The target block is the anchor, and its state runs on to the head.
        exact (anchorRun anchor).committees_count (by omega)
          (le_activityFixedEpoch maxLookahead (by omega)) headInRing
          fun pq => apart pq (by omega) (headRecent pq).2.2
      · -- Otherwise the target state is at the slot of the target block, the start.
        obtain ⟨kept, keptFound, -, notAnchor⟩ := reachable.blockStatesFromParents targetBlockFound
        rw [baseFound, Option.some.injEq] at keptFound
        subst keptFound
        obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
        have atStart : targetState.slot = start := UInt64.le_antisymm
          ((stateTransition_slot transition).2 ▸ message ▸ targetBlockLe) baseLe
        have targetAt := getCurrentEpoch_eq_of_start startEpoch atStart
        exact toTarget.committees_agree toHead final fixed (by omega) headInRing fun pq =>
          have := (headRecent pq).1
          ⟨apart pq (by rw [this] at final; omega) (by omega),
            apart pq (by rw [this] at final; omega) (headRecent pq).2.2⟩
    · have targetAt := getCurrentEpoch_eq_of_start startEpoch (processSlots_slot slotsOk).2
      exact (toTarget.trans (runKept_processSlots slotsOk)).committees_agree toHead final fixed
        (by omega) headInRing fun pq =>
          have := (headRecent pq).1
          ⟨apart pq (by rw [this] at final; omega) (by omega),
            apart pq (by rw [this] at final; omega) (headRecent pq).2.2⟩
  · exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
      headInRing fun pq => apart pq (by omega) (headRecent pq).2.2

/-- The shuffling source of a slot agrees with the checkpoint state of the slot's epoch on the
committees of that epoch, and on their count per slot.

From PQ the fast confirmation rule reads the committees of a slot in its shuffling source: the
state of the head's ancestor at the slot, processed to the start of the epoch when it is older.
The checkpoint must be the head's checkpoint at that epoch.

When the ancestor is at or after the start, the checkpoint state runs to its state within the epoch,
which keeps the ring slot of the epoch (`RingApart`). Otherwise the ancestor is the checkpoint
block, and the source is the checkpoint state itself.

Both replays use `.bls`, so successful runs from the same state to the same slot return the same
state. With different checks, pending-deposit processing can differ. -/
theorem Store.ForwardReachableWith.committeesKept_of_slotShufflingSource
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store runs every handler with the real signature checks, which the rule runs.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    (window : RingWindow preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head : Root} {slot : Slot} {checkpoint : Checkpoint}
    {checkpointState shuffled : BeaconState preset fork}
    -- The checkpoint is the head's checkpoint at the epoch of the slot.
    (target : store.getCheckpointBlock head checkpoint.epoch = .ok checkpoint.root)
    (inEpoch : computeEpochAtSlot preset slot = checkpoint.epoch)
    (checkpointFound : store.checkpointStates[checkpoint]? = some checkpointState)
    (sourceOk : store.SlotShufflingSource config head slot shuffled) :
    CommitteesKept checkpoint.epoch checkpointState shuffled ∧
      getCommitteeCountPerSlot shuffled checkpoint.epoch =
        getCommitteeCountPerSlot checkpointState checkpoint.epoch := by
  have reachable := reached.reachable
  obtain ⟨ancestor, source, ancestorOk, stateOk, cases⟩ := sourceOk
  have sourceFound := Store.blockState_ok_iff.mp stateOk
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at target
  obtain ⟨start, startOk, node, walk, rooted⟩ := target
  rw [inEpoch] at cases
  -- Epochs against the start of the epoch, which is at or before the slot.
  obtain ⟨-, startValue⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
  have epochValue : checkpoint.epoch.toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [← inEpoch, computeEpochAtSlot, UInt64.toNat_div]
  have startLe : start ≤ slot := by
    rw [UInt64.le_iff_toNat_le, startValue, epochValue]
    exact Nat.div_mul_le_self _ _
  have epochGe : ∀ s : BeaconState preset fork, start ≤ s.slot →
      checkpoint.epoch.toNat ≤ (getCurrentEpoch s).toNat := by
    intro s le
    rw [UInt64.le_iff_toNat_le, startValue] at le
    rw [getCurrentEpoch_toNat]
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [epochValue, zero, Nat.div_zero]
      exact Nat.zero_le _
    · exact (Nat.le_div_iff_mul_le positive).mpr le
  have epochLt : ∀ s : BeaconState preset fork, s.slot < start →
      (getCurrentEpoch s).toNat < checkpoint.epoch.toNat := by
    intro s lt
    rw [UInt64.lt_iff_toNat_lt, startValue] at lt
    rw [getCurrentEpoch_toNat]
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mul_zero] at lt
      exact absurd lt (Nat.not_lt_zero _)
    · exact (Nat.div_lt_iff_lt_mul positive).mpr lt
  -- The head's ancestor at the start is the ancestor's own ancestor there.
  rw [Store.getAncestor_trans startLe ancestorOk] at walk
  obtain ⟨block, found, blockLe⟩ := Store.getAncestor_le ancestorOk
  -- The checkpoint state is at or after the epoch of the checkpoint.
  have checkpointGe := reached.epoch_le_of_checkpointState checkpointFound inEpoch.symm
  rw [inEpoch] at checkpointGe
  by_cases low : start ≤ block.slot
  · obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
    rw [sourceFound, Option.some.injEq] at keptFound
    subst kept
    -- The source is at or after the start, so it is not behind and is read as it is.
    have sourceGe := epochGe source (UInt64.le_trans low (reachable.slot_le_of_blockState
      anchorSlot found sourceFound))
    obtain ⟨-, same⟩ | ⟨behind, -⟩ := cases
    swap
    · exact absurd behind (by rw [UInt64.lt_iff_toNat_lt]; omega)
    subst shuffled
    by_cases anchor : block = anchorBlock
    · -- The anchor block is the first block, so it is the checkpoint block, with its own state.
      subst anchor
      obtain ⟨targetBlock, targetFound, targetLe⟩ := Store.getAncestor_le walk
      have atStart : block.slot ≤ start :=
        UInt64.le_trans (reachable.anchorSlot_le anchorSlot targetFound) targetLe
      rw [Store.getAncestor_of_le found atStart, Except.ok.injEq] at walk
      subst walk
      obtain ⟨base, start', baseFound, startOk', fromBlock⟩ :=
        reached.checkpointStatesFromBlocks checkpointFound
      rw [startOk, Except.ok.injEq] at startOk'
      subst startOk'
      rw [← rooted, sourceFound, Option.some.injEq] at baseFound
      subst baseFound
      rcases fromBlock with ⟨-, rfl⟩ | ⟨below, -⟩
      · exact ⟨CommitteesKept.refl _ _, rfl⟩
      · rw [isAnchor rfl] at below
        exact absurd (UInt64.le_trans low anchorSlot) (UInt64.not_le.mpr below)
    -- Otherwise the source is at the slot of the block, inside the epoch.
    obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
    have sourceAt : source.slot = block.slot := by
      rw [(stateTransition_slot transition).2, message]
    have sourceLe : (getCurrentEpoch source).toNat ≤ checkpoint.epoch.toNat := by
      rw [getCurrentEpoch_toNat, epochValue, sourceAt]
      exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp blockLe)
    -- The ancestor's checkpoint at the epoch is the head's, so the checkpoint state runs to it.
    obtain ⟨other, otherWalk, otherRooted⟩ := Store.getAncestor_ok_of_status .pending walk
    have checkpointOf : store.getCheckpointBlock ancestor.root checkpoint.epoch =
        .ok checkpoint.root := by
      simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq]
      exact ⟨start, startOk, other, otherWalk, otherRooted.trans rooted⟩
    have run := reached.runKept_of_checkpointState anchorSlot checkpointOf found startOk low
      checkpointFound sourceFound
    exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
      (by omega) fun _ => RingApart.of_window window.1 window.2 (by omega) (by omega)
  · -- The ancestor is before the start, so it is the checkpoint block.
    have below := UInt64.not_le.mp low
    rw [Store.getAncestor_of_le found (UInt64.le_of_lt below), Except.ok.injEq] at walk
    subst walk
    obtain ⟨base, start', baseFound, startOk', fromBlock⟩ :=
      reached.checkpointStatesFromBlocks checkpointFound
    rw [startOk, Except.ok.injEq] at startOk'
    subst startOk'
    rw [← rooted, sourceFound, Option.some.injEq] at baseFound
    subst baseFound
    rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨baseBelow, checks', same, slotsOk⟩
    · -- The source is at or after the start: it is the checkpoint state, read as it is.
      obtain ⟨-, rfl⟩ | ⟨behind, -⟩ := cases
      · exact ⟨CommitteesKept.refl _ _, rfl⟩
      · exact absurd (epochGe _ baseLe) (by rw [UInt64.lt_iff_toNat_lt] at behind; omega)
    · -- The source is before the start: both process its slots to the start with one setting.
      subst same
      obtain ⟨notBehind, -⟩ | ⟨-, start'', startOk'', processed⟩ := cases
      · exact absurd (epochLt _ baseBelow) (by rw [UInt64.lt_iff_toNat_lt] at notBehind; omega)
      · rw [startOk, Except.ok.injEq] at startOk''
        subst startOk''
        rw [slotsOk, Except.ok.injEq] at processed
        subst processed
        exact ⟨CommitteesKept.refl _ _, rfl⟩

/-- The shuffling source of a slot agrees with the lookahead of the slot's checkpoint block.

The lookahead is the checkpoint block's state, processed to the start of the slot's epoch.

It agrees on the committees of that epoch, and on their count per slot.

It is `committeesKept_of_slotShufflingSource`, with the checkpoint state built from the block.

The store's cache of checkpoint states need not hold that state.

Its conclusion has the same shape.

The checkpoint must be the head's checkpoint at the slot's epoch.

When the ancestor is at or after the start, the checkpoint state runs to its state in the epoch.

Otherwise the ancestor is the checkpoint block, and the source is the checkpoint state itself.

Both replays use `.bls`, so successful runs from one state to one slot return the same state. -/
theorem Store.ForwardReachableWith.committeesKept_of_slotShufflingSource_of_lookahead
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store runs every handler with the real signature checks, which the rule runs.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    (window : RingWindow preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head : Root} {slot : Slot} {checkpoint : Checkpoint}
    {base checkpointState shuffled : BeaconState preset fork} {lookStart : Slot}
    -- The checkpoint is the head's checkpoint at the epoch of the slot.
    (target : store.getCheckpointBlock head checkpoint.epoch = .ok checkpoint.root)
    (inEpoch : computeEpochAtSlot preset slot = checkpoint.epoch)
    -- The checkpoint state is the lookahead of the checkpoint block's state to the epoch's start.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    (lookStartOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok lookStart)
    (lookOk : lookaheadState config .bls base lookStart = .ok checkpointState)
    (sourceOk : store.SlotShufflingSource config head slot shuffled) :
    CommitteesKept checkpoint.epoch checkpointState shuffled ∧
      getCommitteeCountPerSlot shuffled checkpoint.epoch =
        getCommitteeCountPerSlot checkpointState checkpoint.epoch := by
  have reachable := reached.reachable
  obtain ⟨ancestor, source, ancestorOk, stateOk, cases⟩ := sourceOk
  have sourceFound := Store.blockState_ok_iff.mp stateOk
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at target
  obtain ⟨start, startOk, node, walk, rooted⟩ := target
  have sameStart : start = lookStart := Except.ok.inj (startOk.symm.trans lookStartOk)
  subst sameStart
  -- The lookahead is the base when it is at or after the start, and its slots processed otherwise.
  have fromBlock : (start ≤ base.slot ∧ checkpointState = base) ∨
      (base.slot < start ∧ ∃ checks' : SignatureChecks, checks' = .bls ∧
        processSlots config checks' base start = .ok checkpointState) := by
    unfold lookaheadState at lookOk
    split at lookOk
    · rename_i below
      exact .inr ⟨below, .bls, rfl, mapError_ok_iff.mp lookOk⟩
    · rename_i notBelow
      simp only [pure, Except.pure, Except.ok.injEq] at lookOk
      exact .inl ⟨UInt64.not_lt.mp notBelow, lookOk.symm⟩
  rw [inEpoch] at cases
  -- Epochs against the start of the epoch, which is at or before the slot.
  obtain ⟨-, startValue⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
  have epochValue : checkpoint.epoch.toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [← inEpoch, computeEpochAtSlot, UInt64.toNat_div]
  have startLe : start ≤ slot := by
    rw [UInt64.le_iff_toNat_le, startValue, epochValue]
    exact Nat.div_mul_le_self _ _
  have epochGe : ∀ s : BeaconState preset fork, start ≤ s.slot →
      checkpoint.epoch.toNat ≤ (getCurrentEpoch s).toNat := by
    intro s le
    rw [UInt64.le_iff_toNat_le, startValue] at le
    rw [getCurrentEpoch_toNat]
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [epochValue, zero, Nat.div_zero]
      exact Nat.zero_le _
    · exact (Nat.le_div_iff_mul_le positive).mpr le
  have epochLt : ∀ s : BeaconState preset fork, s.slot < start →
      (getCurrentEpoch s).toNat < checkpoint.epoch.toNat := by
    intro s lt
    rw [UInt64.lt_iff_toNat_lt, startValue] at lt
    rw [getCurrentEpoch_toNat]
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mul_zero] at lt
      exact absurd lt (Nat.not_lt_zero _)
    · exact (Nat.div_lt_iff_lt_mul positive).mpr lt
  -- The head's ancestor at the start is the ancestor's own ancestor there.
  rw [Store.getAncestor_trans startLe ancestorOk] at walk
  obtain ⟨block, found, blockLe⟩ := Store.getAncestor_le ancestorOk
  -- The checkpoint state is at or after the epoch of the checkpoint.
  have checkpointGe : checkpoint.epoch.toNat ≤ (getCurrentEpoch checkpointState).toNat := by
    refine epochGe _ ?_
    rcases fromBlock with ⟨le, rfl⟩ | ⟨-, checks', -, slotsOk⟩
    · exact le
    · exact (processSlots_slot slotsOk).2 ▸ UInt64.le_refl _
  by_cases low : start ≤ block.slot
  · obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
    rw [sourceFound, Option.some.injEq] at keptFound
    subst kept
    -- The source is at or after the start, so it is not behind and is read as it is.
    have sourceGe := epochGe source (UInt64.le_trans low (reachable.slot_le_of_blockState
      anchorSlot found sourceFound))
    obtain ⟨-, same⟩ | ⟨behind, -⟩ := cases
    swap
    · exact absurd behind (by rw [UInt64.lt_iff_toNat_lt]; omega)
    subst shuffled
    by_cases anchor : block = anchorBlock
    · -- The anchor block is the first block, so it is the checkpoint block, with its own state.
      subst anchor
      obtain ⟨targetBlock, targetFound, targetLe⟩ := Store.getAncestor_le walk
      have atStart : block.slot ≤ start :=
        UInt64.le_trans (reachable.anchorSlot_le anchorSlot targetFound) targetLe
      rw [Store.getAncestor_of_le found atStart, Except.ok.injEq] at walk
      subst walk
      rw [← rooted, sourceFound, Option.some.injEq] at baseFound
      subst baseFound
      rcases fromBlock with ⟨-, rfl⟩ | ⟨below, -⟩
      · exact ⟨CommitteesKept.refl _ _, rfl⟩
      · rw [isAnchor rfl] at below
        exact absurd (UInt64.le_trans low anchorSlot) (UInt64.not_le.mpr below)
    -- Otherwise the source is at the slot of the block, inside the epoch.
    obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
    have sourceAt : source.slot = block.slot := by
      rw [(stateTransition_slot transition).2, message]
    have sourceLe : (getCurrentEpoch source).toNat ≤ checkpoint.epoch.toNat := by
      rw [getCurrentEpoch_toNat, epochValue, sourceAt]
      exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp blockLe)
    -- The ancestor's checkpoint at the epoch is the head's, so the checkpoint state runs to it.
    obtain ⟨other, otherWalk, otherRooted⟩ := Store.getAncestor_ok_of_status .pending walk
    have checkpointOf : store.getCheckpointBlock ancestor.root checkpoint.epoch =
        .ok checkpoint.root := by
      simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq]
      exact ⟨start, startOk, other, otherWalk, otherRooted.trans rooted⟩
    obtain ⟨boundary, boundaryOk, run⟩ := reached.relation_of_checkpointPrefix RunKept
      RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
      (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
      anchorSlot checkpointOf found startOk low baseFound sourceFound
    obtain rfl : boundary = checkpointState := Except.ok.inj (boundaryOk.symm.trans lookOk)
    exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
      (by omega) fun _ => RingApart.of_window window.1 window.2 (by omega) (by omega)
  · -- The ancestor is before the start, so it is the checkpoint block.
    have below := UInt64.not_le.mp low
    rw [Store.getAncestor_of_le found (UInt64.le_of_lt below), Except.ok.injEq] at walk
    subst walk
    rw [← rooted, sourceFound, Option.some.injEq] at baseFound
    subst baseFound
    rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨baseBelow, checks', same, slotsOk⟩
    · -- The source is at or after the start: it is the checkpoint state, read as it is.
      obtain ⟨-, rfl⟩ | ⟨behind, -⟩ := cases
      · exact ⟨CommitteesKept.refl _ _, rfl⟩
      · exact absurd (epochGe _ baseLe) (by rw [UInt64.lt_iff_toNat_lt] at behind; omega)
    · -- The source is before the start: both process its slots to the start with one setting.
      subst same
      obtain ⟨notBehind, -⟩ | ⟨-, start'', startOk'', processed⟩ := cases
      · exact absurd (epochLt _ baseBelow) (by rw [UInt64.lt_iff_toNat_lt] at notBehind; omega)
      · rw [startOk, Except.ok.injEq] at startOk''
        subst startOk''
        rw [slotsOk, Except.ok.injEq] at processed
        subst processed
        exact ⟨CommitteesKept.refl _ _, rfl⟩

/-- The start of the epoch of a slot is at or before the slot. -/
private theorem start_le_of_computeStartSlotAtEpoch {slot start : Slot}
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start) :
    start ≤ slot := by
  rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp startOk).2, computeEpochAtSlot,
    UInt64.toNat_div]
  exact Nat.div_mul_le_self _ _

/-- A state at or after the start of the epoch of a slot is in that epoch or a later one. -/
private theorem le_epoch_of_start_le {slot start : Slot} {state : BeaconState preset fork}
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start)
    (le : start ≤ state.slot) :
    (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch state).toNat := by
  rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp startOk).2] at le
  rw [getCurrentEpoch_toNat]
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · rw [computeEpochAtSlot, UInt64.toNat_div, zero, Nat.div_zero]
    exact Nat.zero_le _
  · exact (Nat.le_div_iff_mul_le positive).mpr le

/-- The pulled-up state of a head is in the current epoch of the store. -/
theorem Store.ForwardReachableWith.getCurrentEpoch_getPulledUpHeadState {checks : SignatureChecks}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {head : Root} {current : Slot} {pulled : BeaconState preset fork}
    (slotOk : store.getCurrentSlot config = .ok current)
    (pulledOk : store.getPulledUpHeadState config head = .ok pulled) :
    getCurrentEpoch pulled = computeEpochAtSlot preset current := by
  unfold Store.getPulledUpHeadState at pulledOk
  simp only [bind_ok_iff] at pulledOk
  obtain ⟨headState, headOk, storeEpoch, epochOk, pulledRest⟩ := pulledOk
  rw [Store.getCurrentStoreEpoch_eq slotOk epochOk] at pulledRest
  apply UInt64.toNat_inj.mp
  split at pulledRest
  · obtain ⟨start, startOk, processed⟩ := bind_ok_iff.mp pulledRest
    exact getCurrentEpoch_eq_of_start (mapError_ok_iff.mp startOk)
      (processSlots_slot (mapError_ok_iff.mp processed)).2
  · rename_i notBehind
    simp only [pure, Except.pure, Except.ok.injEq] at pulledRest
    subst pulledRest
    have headEpoch :
        (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset current).toNat := by
      rw [getCurrentEpoch_toNat]
      exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp
        (reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot
          (Store.blockState_ok_iff.mp headOk) slotOk))
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notBehind)
    omega

/-- The shuffling source of a slot and the pulled-up state of the head have the same active
indices in the slot's epoch, when that is the current epoch of the store.

From PQ those are the members of the attesting set of the epoch. A source that is not behind runs
to the head state within one epoch of it. A source that is behind is the state of the head's
checkpoint block processed to the start of the epoch, which runs to the head state when the head is
above the slot, and is the pulled-up state itself otherwise.

The store must run the real signature checks (`SignatureChecks.bls`), which the rule runs: both
replays then return the same state. -/
theorem Store.ForwardReachableWith.activeIndices_of_slotShufflingSource
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    (window : RingWindow preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {head : Root} {slot current : Slot} {shuffled pulled : BeaconState preset fork}
    (slotOk : store.getCurrentSlot config = .ok current)
    -- The slot is in the current epoch of the store.
    (inEpoch : computeEpochAtSlot preset slot = computeEpochAtSlot preset current)
    (pulledOk : store.getPulledUpHeadState config head = .ok pulled)
    (sourceOk : store.SlotShufflingSource config head slot shuffled) :
    getActiveValidatorIndices pulled (computeEpochAtSlot preset slot) =
      getActiveValidatorIndices shuffled (computeEpochAtSlot preset slot) := by
  have reachable := reached.reachable
  have apart : ∀ {a b : BeaconState preset fork}, .pq ≤ fork →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch a).toNat + 1 →
      (getCurrentEpoch b).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1 →
      RingApart a b (computeEpochAtSlot preset slot) :=
    fun _ high ends => RingApart.of_window window.1 window.2 high ends
  -- The pulled-up state is the head state, perhaps processed to the start of the epoch.
  unfold Store.getPulledUpHeadState at pulledOk
  simp only [bind_ok_iff] at pulledOk
  obtain ⟨headState, headOk, storeEpoch, epochOk, pulledRest⟩ := pulledOk
  rw [Store.getCurrentStoreEpoch_eq slotOk epochOk, ← inEpoch] at pulledRest
  have headFound := Store.blockState_ok_iff.mp headOk
  have headEpoch : (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    rw [getCurrentEpoch_toNat, inEpoch]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp
      (reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound slotOk))
  have toPulled : RunKept headState pulled ∧
      (getCurrentEpoch pulled).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    split at pulledRest
    · obtain ⟨start, startOk, processed⟩ := bind_ok_iff.mp pulledRest
      have slotsOk := mapError_ok_iff.mp processed
      exact ⟨runKept_processSlots slotsOk, Nat.le_of_eq (getCurrentEpoch_eq_of_start
        (mapError_ok_iff.mp startOk) (processSlots_slot slotsOk).2)⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at pulledRest
      subst pulledRest
      exact ⟨RunKept.refl _, headEpoch⟩
  obtain ⟨ancestor, source, ancestorOk, stateOk, cases⟩ := sourceOk
  have sourceFound := Store.blockState_ok_iff.mp stateOk
  rcases cases with ⟨notBehind, same⟩ | ⟨behind, start, startOk, processed⟩
  · -- The source is in the epoch or later, and runs to the head state.
    subst shuffled
    have sourceGe := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notBehind)
    have run := reachable.runKept_of_getAncestor anchorSlot ancestorOk headFound sourceFound
    exact ((run.trans toPulled.1).activeIndices (le_activityFixedEpoch maxLookahead (by omega))
      fun pq => apart pq (by omega) (by omega)).1
  · -- The source is behind, and is processed to the start of the epoch.
    have shuffledEpoch := getCurrentEpoch_eq_of_start startOk (processSlots_slot processed).2
    have sourceBelow : source.slot < start := UInt64.not_le.mp fun le =>
      absurd (le_epoch_of_start_le startOk le)
        (Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp behind))
    obtain ⟨block, found, -⟩ := Store.getAncestor_le ancestorOk
    obtain ⟨headBlock, headBlockFound⟩ := reachable.known_of_blockState headFound
    by_cases low : headBlock.slot ≤ slot
    · -- The head is its own ancestor at the slot, and both replays process its state alike.
      rw [Store.getAncestor_of_le headBlockFound low, Except.ok.injEq] at ancestorOk
      subst ancestorOk
      rw [headFound, Option.some.injEq] at sourceFound
      subst sourceFound
      simp only [behind, ↓reduceIte] at pulledRest
      obtain ⟨start', startOk', processed'⟩ := bind_ok_iff.mp pulledRest
      have sameStart := mapError_ok_iff.mp startOk'
      rw [startOk, Except.ok.injEq] at sameStart
      subst sameStart
      rw [mapError_ok_iff.mp processed', Except.ok.injEq] at processed
      subst processed
      rfl
    · -- The ancestor is the head's checkpoint block, and its processed state runs to the head.
      have sourceBlockLe := reachable.slot_le_of_blockState anchorSlot found sourceFound
      have startLe := start_le_of_computeStartSlotAtEpoch startOk
      have checkpoint : store.getCheckpointBlock head (computeEpochAtSlot preset slot) =
          .ok ancestor.root := by
        simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
          Except.ok.injEq]
        refine ⟨start, startOk, ancestor, ?_, rfl⟩
        rw [Store.getAncestor_trans startLe ancestorOk]
        exact Store.getAncestor_of_le found
          (UInt64.le_of_lt (UInt64.lt_of_le_of_lt sourceBlockLe sourceBelow))
      obtain ⟨boundary, prefixOk, run⟩ := reached.relation_of_checkpointPrefix RunKept
        RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
        (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
        anchorSlot (checkpoint := ⟨computeEpochAtSlot preset slot, ancestor.root⟩) checkpoint
        headBlockFound startOk
        (UInt64.le_trans startLe (UInt64.le_of_lt (UInt64.not_le.mp low))) sourceFound headFound
      simp only [lookaheadState, sourceBelow, ↓reduceIte, processed, Except.mapError,
        Except.ok.injEq] at prefixOk
      subst prefixOk
      exact ((run.trans toPulled.1).activeIndices (le_activityFixedEpoch maxLookahead (by omega))
        fun pq => apart pq (by omega) (by omega)).1

/-- The rule's shuffling source for the slot of a vote keeps the committees of the vote's epoch that
the vote's target state holds, and their count per slot, for a head on another branch.

The head and the voted node descend from a known block at most one epoch before the vote, the
bound the caps already take. No checkpoint of the two branches needs to agree. With the minimum
lookahead one epoch, the epoch's seed reads the mix two epochs before it, and the transition of that
epoch writes its attesting set; both are final in the state of the common block, which is at most
one epoch before the vote. The head's ancestor at the slot descends from the common block, so its
state runs from that state as the target state does (`committeesKept_of_voteOrigin`).

The store may run any signature checks. A source behind the epoch is the ancestor's state processed
to the start with the rule's checks, a run within the ring window that keeps the epoch's fixed
inputs, so the two replays need not be compared. -/
theorem Store.ForwardReachableWith.committeesKept_of_slotShufflingSource_of_voteOrigin
    {checks : SignatureChecks}
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store runs every handler with one setting of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    (window : RingWindow preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {root head : Root} {block : BeaconBlock preset fork} {voted : ForkChoiceNode}
    {validator : ValidatorIndex} {attestation : Attestation preset fork}
    {targetState shuffled : BeaconState preset fork}
    -- The voted node and the head descend from a known block.
    (found : store.blocks[root]? = some block)
    (headDescends : store.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    -- The vote passed the committee check in the state of its target.
    (origin : store.VoteOrigin config validator attestation)
    (votedRoot : voted.root = attestation.data.beaconBlockRoot)
    (voteDescends : store.isAncestor voted ⟨root, .pending⟩ = .ok true)
    -- The epoch of the vote is at most one after the epoch of that block.
    (near : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 1)
    (targetFound : store.checkpointStates[attestation.data.target]? = some targetState)
    -- The rule reads the slot of the vote in its shuffling source on the head's branch.
    (sourceOk : store.SlotShufflingSource config head attestation.data.slot shuffled) :
    CommitteesKept (computeEpochAtSlot preset attestation.data.slot) targetState shuffled ∧
      getCommitteeCountPerSlot shuffled (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot targetState (computeEpochAtSlot preset attestation.data.slot) := by
  have reachable := reached.reachable
  have lookahead : preset.MIN_SEED_LOOKAHEAD.toNat = 1 := by rw [window.1]; rfl
  have epochLe : ∀ {s : BeaconState preset fork}, s.slot ≤ attestation.data.slot →
      (getCurrentEpoch s).toNat ≤ (computeEpochAtSlot preset attestation.data.slot).toNat :=
    fun le => by
      rw [getCurrentEpoch_toNat]
      exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le)
  obtain ⟨ancestor, source, ancestorOk, stateOk, cases⟩ := sourceOk
  have sourceFound := Store.blockState_ok_iff.mp stateOk
  obtain ⟨ancestorBlock, ancestorFound, ancestorLe⟩ := Store.getAncestor_le ancestorOk
  -- The common block is at or before the voted block, which is at or before the vote's slot.
  obtain ⟨votedBlock, votedFound, votedLe⟩ := origin.voted
  obtain ⟨reachedBlock, reachedFound, blockLeVoted⟩ := Store.slot_le_of_isAncestor found voteDescends
  rw [votedRoot, votedFound, Option.some.injEq] at reachedFound
  subst reachedFound
  have blockLe := UInt64.le_trans blockLeVoted votedLe
  -- The head's ancestor at the vote's slot descends from the common block.
  obtain ⟨headReach, headWalk, headRooted⟩ := Store.getAncestor_of_isAncestor found headDescends
  rw [Store.getAncestor_trans blockLe ancestorOk] at headWalk
  obtain ⟨other, otherWalk, otherRooted⟩ := Store.getAncestor_ok_of_status .pending headWalk
  have ancestorDescends : store.isAncestor ⟨ancestor.root, .pending⟩ ⟨root, .pending⟩ =
      .ok true :=
    Store.isAncestor_of_getAncestor_root found rfl otherWalk (otherRooted.trans headRooted)
  -- The source is at or after the common block, so at most one epoch before the vote.
  obtain ⟨descendant, descendantFound, blockLeAncestor⟩ :=
    Store.slot_le_of_isAncestor found ancestorDescends
  have sourceAbove : (computeEpochAtSlot preset block.slot).toNat ≤
      (getCurrentEpoch source).toNat := by
    rw [getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp (UInt64.le_trans blockLeAncestor
      (reachable.slot_le_of_blockState anchorSlot descendantFound sourceFound)))
  by_cases recent : (getCurrentEpoch source).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat
  · -- The target state and the ancestor's state agree, as for a head on the ancestor.
    obtain ⟨kept, count⟩ := reached.committeesKept_of_voteOrigin anchorSlot (by omega)
      maxLookahead ring found ancestorDescends origin votedRoot voteDescends near targetFound
      sourceFound (by omega) fun _ => ⟨window.1, window.2, by omega⟩
    rcases cases with ⟨-, same⟩ | ⟨-, start, startOk, processed⟩
    · subst shuffled
      exact ⟨kept, count⟩
    · -- A source behind the epoch runs to its start, inside the ring window.
      have shuffledEpoch := getCurrentEpoch_eq_of_start startOk (processSlots_slot processed).2
      obtain ⟨keptOn, countOn⟩ := (runKept_processSlots processed).committees_count
        (epoch := computeEpochAtSlot preset attestation.data.slot) (by omega)
        (le_activityFixedEpoch maxLookahead (by omega)) (by omega) fun _ =>
          RingApart.of_window window.1 window.2 (by omega) (by omega)
      exact ⟨kept.trans keptOn, countOn.trans count⟩
  · -- The source is after the vote's epoch, so it is the anchor state.
    have far := Nat.lt_of_not_le recent
    obtain ⟨-, same⟩ | ⟨behind, -⟩ := cases
    swap
    · exact absurd (UInt64.lt_iff_toNat_lt.mp behind) (by omega)
    subst shuffled
    obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ :=
      reachable.blockStatesFromParents ancestorFound
    rw [sourceFound, Option.some.injEq] at keptFound
    subst kept
    by_cases anchor : ancestorBlock = anchorBlock
    swap
    · obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
      have := epochLe (s := source) (by
        rw [(stateTransition_slot transition).2, message]
        exact ancestorLe)
      omega
    have sourceAnchor := isAnchor anchor
    subst sourceAnchor
    -- The target block is at or before the start of the vote's epoch, so it is the anchor too.
    have targetWalk := origin.targetRoot
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at targetWalk
    obtain ⟨start, startOk, node, walk, rooted⟩ := targetWalk
    have startOk' := startOk
    rw [origin.targetEpoch] at startOk'
    have startLe := start_le_of_computeStartSlotAtEpoch startOk'
    obtain ⟨targetBlock, targetBlockFound, targetLe⟩ := Store.getAncestor_le walk
    obtain ⟨targetKept, targetKeptFound, targetIsAnchor, targetNotAnchor⟩ :=
      reachable.blockStatesFromParents targetBlockFound
    by_cases targetAnchor : targetBlock = anchorBlock
    swap
    · obtain ⟨parentState, _, _, _, -, message, parentFound, transition⟩ :=
        targetNotAnchor targetAnchor
      have parentBelow := (stateTransition_slot transition).1
      rw [message] at parentBelow
      have := epochLe (s := source) (UInt64.le_trans
        (reachable.anchorSlot_le_of_blockState parentFound)
        (UInt64.le_of_lt (UInt64.lt_of_lt_of_le parentBelow (UInt64.le_trans targetLe startLe))))
      omega
    rw [targetIsAnchor targetAnchor, rooted] at targetKeptFound
    -- The target state is the anchor state, read at or after the start of the epoch.
    obtain ⟨base, start', baseFound, startOk'', fromBlock⟩ :=
      reached.checkpointStatesFromBlocks targetFound
    rw [targetKeptFound, Option.some.injEq] at baseFound
    subst baseFound
    rw [startOk, Except.ok.injEq] at startOk''
    subst startOk''
    rcases fromBlock with ⟨-, rfl⟩ | ⟨below, -⟩
    · exact ⟨CommitteesKept.refl _ _, rfl⟩
    · have := epochLe (s := source) (UInt64.le_of_lt (UInt64.lt_of_lt_of_le below startLe))
      omega

/-- A voter was active in the head state in the epoch before its target, or started at the target.

It started there when its validator activated at the target, or from PQ when it joined the
attesting set at the target: in the set of the target epoch and not in that of the epoch before.
The orbit is drawn again every epoch, so from PQ that last case is common, not an edge case.

The target is at most two epochs after a known block that the vote and the head descend from.

From PQ the head is at most one epoch after the epoch before the target, so that no epoch
transition between the states writes the ring slot of that epoch (`RingApart`). -/
theorem Store.ForwardReachableWith.active_or_newlyActive_of_voteOrigin {checks : SignatureChecks}
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store must run every handler with one setting of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {root head : Root} {block : BeaconBlock preset fork} {validator : ValidatorIndex}
    {attestation : Attestation preset fork} {targetState headState : BeaconState preset fork}
    {previous : Epoch}
    (found : store.blocks[root]? = some block)
    (headDescends : store.isAncestor ⟨head, .pending⟩ ⟨root, .pending⟩ = .ok true)
    (origin : store.VoteOrigin config validator attestation)
    (voteDescends : store.isAncestor ⟨attestation.data.beaconBlockRoot, .pending⟩
      ⟨root, .pending⟩ = .ok true)
    -- The target is at most two epochs after that block.
    --
    -- The two states then agree on activity before the target.
    --
    -- That covers the epoch before the vote.
    (horizon : attestation.data.target.epoch.toNat ≤
      (computeEpochAtSlot preset block.slot).toNat + 2)
    (before : previous.toNat + 1 = attestation.data.target.epoch.toNat)
    (targetFound : store.checkpointStates[attestation.data.target]? = some targetState)
    (headFound : store.blockStates[head]? = some headState)
    -- From PQ the ring holds three epochs and is written `MIN_SEED_LOOKAHEAD + 1` ahead, so the
    -- head state is at most one epoch after the epoch before the target.
    (headRecent : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD = 1 ∧ preset.ATTESTING_SET_EPOCHS = 3 ∧
      (getCurrentEpoch headState).toNat ≤ previous.toNat + 1) :
    validator ∈ getActiveValidatorIndices headState previous ∨
      (∃ voter : Validator, targetState.validators.data[validator.toNat]? = some voter ∧
        voter.activationEpoch = attestation.data.target.epoch) ∨
      ∃ _ : .pq ≤ fork,
        validator ∈ getActiveValidatorIndices targetState attestation.data.target.epoch ∧
          validator ∉ getActiveValidatorIndices targetState previous := by
  have reachable := reached.reachable
  -- From PQ a run keeps the set of the epoch before the target when it starts at most one epoch
  -- before it and ends at most one epoch after it.
  have apart : ∀ {a b : BeaconState preset fork}, .pq ≤ fork →
      previous.toNat ≤ (getCurrentEpoch a).toNat + 1 →
      (getCurrentEpoch b).toNat ≤ previous.toNat + 1 → RingApart a b previous :=
    fun pq high ends => RingApart.of_window (headRecent pq).1 (headRecent pq).2.1 high ends
  -- The target state is the state of the target block, perhaps processed to the start.
  obtain ⟨base, start, baseFound, startOk, fromBlock⟩ :=
    reached.checkpointStatesFromBlocks targetFound
  -- The two states have the same active validators in the epoch before the target.
  have same : getActiveValidatorIndices headState previous =
      getActiveValidatorIndices targetState previous := by
    -- The target state is at or after the start of the target epoch.
    have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
    rw [← origin.targetEpoch] at targetEpochLe
    rcases reached.runs_of_voteOrigin anchorSlot found headDescends origin rfl voteDescends
        targetFound headFound baseFound startOk with
      ⟨-, common, targetBlock, commonFound, targetBlockFound, targetBlockLe, toTarget, toHead,
        anchorRun⟩ | ⟨-, run⟩
    · -- Both states run from the state of the block, which keeps activity a little past it.
      have commonLe := reachable.slot_le_of_blockState anchorSlot found commonFound
      have blockEpochLe : (computeEpochAtSlot preset block.slot).toNat ≤
          (getCurrentEpoch common).toNat := by
        rw [getCurrentEpoch_toNat]
        exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp commonLe)
      have fixed := le_activityFixedEpoch (state := common) (epoch := previous) maxLookahead
        (by omega)
      obtain ⟨-, startValue⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
      -- The target state is at the start of the target epoch, unless it is the anchor state.
      have baseToTarget : RunKept base targetState ∧ (targetState.slot.toNat ≤ start.toNat ∨
          targetBlock = anchorBlock ∧ base = targetState) := by
        rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨-, _, -, slotsOk⟩
        · refine ⟨RunKept.refl _, ?_⟩
          by_cases anchor : targetBlock = anchorBlock
          · exact .inr ⟨anchor, rfl⟩
          obtain ⟨kept, keptFound, -, notAnchor⟩ :=
            reachable.blockStatesFromParents targetBlockFound
          rw [baseFound, Option.some.injEq] at keptFound
          subst keptFound
          obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
          exact .inl (UInt64.le_iff_toNat_le.mp
            ((stateTransition_slot transition).2 ▸ message ▸ targetBlockLe))
        · exact ⟨runKept_processSlots slotsOk,
            .inl (Nat.le_of_eq (by rw [(processSlots_slot slotsOk).2]))⟩
      rcases baseToTarget with ⟨baseToTarget, atStart | ⟨anchor, rfl⟩⟩
      · have targetAtMost : (getCurrentEpoch targetState).toNat ≤ previous.toNat + 1 := by
          rw [getCurrentEpoch_toNat, before]
          exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm, ← startValue]; exact atStart)
        rw [(toHead.activeIndices fixed fun pq => apart pq (by omega) (headRecent pq).2.2).1,
          ((toTarget.trans baseToTarget).activeIndices fixed fun pq =>
            apart pq (by omega) (by omega)).1]
      · -- The target block is the anchor, and the target state runs on to the head.
        exact ((anchorRun anchor).activeIndices (le_activityFixedEpoch maxLookahead (by omega))
          fun pq => apart pq (by omega) (headRecent pq).2.2).1
    · -- The target state is at or after the start of the target epoch, and runs to the head.
      exact (run.activeIndices (le_activityFixedEpoch maxLookahead (by omega)) fun pq =>
        apart pq (by omega) (headRecent pq).2.2).1
  rw [same]
  -- The voter is in a committee of the target epoch, so it counts then in the target state.
  obtain ⟨stored, index, committee, storedFound, -, committeeOk, member⟩ :=
    origin.exists_mem_committee
  rw [targetFound, Option.some.injEq] at storedFound
  subst storedFound
  have activeAtTarget := mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk member
  by_cases pq : .pq ≤ fork
  · -- From PQ it is in the set of the target epoch; it was in the set before, or joined at the
    -- target.
    by_cases before : validator ∈ getActiveValidatorIndices targetState previous
    · exact .inl before
    · exact .inr (.inr ⟨pq, origin.targetEpoch ▸ activeAtTarget, before⟩)
  have early := Nat.lt_of_not_le pq
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  obtain ⟨voter, voterFound, counts⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok
    (AttestingSetsInRange.of_lt early targetState)
    (getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk)).mp activeAtTarget
  rw [← origin.targetEpoch] at counts
  have isActive := isActiveValidator_of_isAttestingAtFork
    (AttestingSetsWellFormed.of_lt early targetState).active voterFound counts
  by_cases fresh : voter.activationEpoch = attestation.data.target.epoch
  · exact .inr (.inl ⟨voter, voterFound, fresh⟩)
  have notSame : voter.activationEpoch.toNat ≠ attestation.data.target.epoch.toNat :=
    fun eq => fresh (UInt64.toNat_inj.mp eq)
  -- Active at the target epoch and activated before it, so active in the epoch before.
  have activeBefore : isActiveValidator voter previous = true := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at isActive ⊢
    omega
  refine .inl (mem_getActiveValidatorIndices_of_attesting voterFound ?_)
  rw [isAttestingAtFork_of_lt early]
  exact activeBefore

end EthLib.Consensus
