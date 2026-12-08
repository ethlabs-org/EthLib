module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins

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

/-- In a reachable store, each block state has attester records that are unique and follow
activation, when the anchor state has.

That holds trivially before PQ. -/
theorem Store.Reachable.recordsKept_of_blockState
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorRecords : ∀ pq : .pq ≤ fork, RecordsKept anchorState pq) {root : Root}
    {state : BeaconState preset fork} (found : store.blockStates[root]? = some state) :
    ∀ pq : .pq ≤ fork, RecordsKept state pq :=
  reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ state => ∀ pq : .pq ≤ fork, RecordsKept state pq) (fun _ _ => anchorRecords)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ transition previous pq =>
      (runKept_stateTransition transition).records pq (previous pq))
    found

/-- In a store reached from an anchor, each checkpoint state has attester records that are unique
and follow activation, when the anchor state has. -/
theorem Store.ForwardReachableWith.recordsKept_of_checkpointState {checks : SignatureChecks}
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    (anchorRecords : ∀ pq : .pq ≤ fork, RecordsKept anchorState pq) {checkpoint : Checkpoint}
    {state : BeaconState preset fork}
    (found : store.checkpointStates[checkpoint]? = some state) :
    ∀ pq : .pq ≤ fork, RecordsKept state pq := by
  obtain ⟨base, _, baseFound, _, fromBlock⟩ := reached.checkpointStatesFromBlocks found
  have baseRecords := reached.reachable.recordsKept_of_blockState anchorRecords baseFound
  rcases fromBlock with ⟨_, rfl⟩ | ⟨-, _, -, slotsOk⟩
  · exact baseRecords
  · exact fun pq => (runKept_processSlots slotsOk).records pq (baseRecords pq)

/-- The target state of a vote and the state of the head agree on the committees of its epoch.

They also agree on the count of committees per slot of that epoch.

From PQ the committees read the attesting set, which a state keeps from its previous epoch on: the
prune at the start of an epoch drops only the records that no longer attest at the epoch before.
So the head state is at most two epochs after the vote, and the records of the anchor state are
unique and follow activation. -/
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
    -- From PQ a state keeps the attester records that attest at its previous epoch or later.
    --
    -- So the head state is at most two epochs after the vote.
    (headRecent : .pq ≤ fork → (getCurrentEpoch headState).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat + 2)
    -- From PQ the attester records of the anchor state are unique and follow activation.
    (anchorRecords : ∀ pq : .pq ≤ fork, RecordsKept anchorState pq) :
    CommitteesKept (computeEpochAtSlot preset attestation.data.slot) targetState headState ∧
      getCommitteeCountPerSlot headState (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot targetState (computeEpochAtSlot preset attestation.data.slot) := by
  have reachable := reached.reachable
  have targetRecords := reached.recordsKept_of_checkpointState anchorRecords targetFound
  -- The target state is the state of the target block, perhaps processed to the start.
  obtain ⟨base, start, baseFound, startOk, fromBlock⟩ :=
    reached.checkpointStatesFromBlocks targetFound
  have startEpoch := startOk
  rw [origin.targetEpoch] at startEpoch
  -- The epoch of the vote is that of its first slot, which is no later than the target state.
  have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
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
    have commonRecords := reachable.recordsKept_of_blockState anchorRecords commonFound
    rcases fromBlock with ⟨baseLe, rfl⟩ | ⟨-, _, -, slotsOk⟩
    · by_cases anchor : targetBlock = anchorBlock
      · -- The target block is the anchor, and its state runs on to the head.
        exact (anchorRun anchor).committees_count (by omega)
          (le_activityFixedEpoch maxLookahead (by omega)) headInRing
          fun pq => ⟨targetRecords pq, headRecent pq⟩
      · -- Otherwise the target state is at the slot of the target block, the start.
        obtain ⟨kept, keptFound, -, notAnchor⟩ := reachable.blockStatesFromParents targetBlockFound
        rw [baseFound, Option.some.injEq] at keptFound
        subst keptFound
        obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor anchor
        have atStart : targetState.slot = start := UInt64.le_antisymm
          ((stateTransition_slot transition).2 ▸ message ▸ targetBlockLe) baseLe
        have targetAt := getCurrentEpoch_eq_of_start startEpoch atStart
        exact toTarget.committees_agree toHead final fixed (by omega) headInRing fun pq =>
          ⟨commonRecords pq, by omega, headRecent pq⟩
    · have targetAt := getCurrentEpoch_eq_of_start startEpoch (processSlots_slot slotsOk).2
      exact (toTarget.trans (runKept_processSlots slotsOk)).committees_agree toHead final fixed
        (by omega) headInRing fun pq => ⟨commonRecords pq, by omega, headRecent pq⟩
  · exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
      headInRing fun pq => ⟨targetRecords pq, headRecent pq⟩

/-- A voter was active in the head state in the epoch before its target, or started at the target.

It started there when its validator activated at the target, or from PQ when its attester record
starts there.

The target is at most two epochs after a known block that the vote and the head descend from.

From PQ the head is at most two epochs after the epoch before the target, since a state keeps the
attester records that attest at its previous epoch or later, and the records of the anchor state are
unique and follow activation. -/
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
    -- From PQ a state keeps the attester records that attest at its previous epoch or later.
    --
    -- So the head state is at most two epochs after the epoch before the target.
    (headRecent : .pq ≤ fork → (getCurrentEpoch headState).toNat ≤ previous.toNat + 2)
    -- From PQ the attester records of the anchor state are unique and follow activation.
    (anchorRecords : ∀ pq : .pq ≤ fork, RecordsKept anchorState pq) :
    validator ∈ getActiveValidatorIndices headState previous ∨
      (∃ voter : Validator, targetState.validators.data[validator.toNat]? = some voter ∧
        voter.activationEpoch = attestation.data.target.epoch) ∨
      ∃ (pq : .pq ≤ fork) (record : AttesterRecord),
        getAttesterRecord? targetState pq validator = some record ∧
          record.attesterActivationEpoch = attestation.data.target.epoch := by
  have reachable := reached.reachable
  have targetRecords := reached.recordsKept_of_checkpointState anchorRecords targetFound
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
      have commonRecords := reachable.recordsKept_of_blockState anchorRecords commonFound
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
        rw [(toHead.activeIndices fixed fun pq => ⟨commonRecords pq, headRecent pq⟩).1,
          ((toTarget.trans baseToTarget).activeIndices fixed fun pq =>
            ⟨commonRecords pq, by omega⟩).1]
      · -- The target block is the anchor, and the target state runs on to the head.
        exact ((anchorRun anchor).activeIndices (le_activityFixedEpoch maxLookahead (by omega))
          fun pq => ⟨targetRecords pq, headRecent pq⟩).1
    · -- The target state is at or after the start of the target epoch, and runs to the head.
      exact (run.activeIndices (le_activityFixedEpoch maxLookahead (by omega)) fun pq =>
        ⟨targetRecords pq, headRecent pq⟩).1
  rw [same]
  -- The voter is in a committee of the target epoch, so it counts then in the target state.
  obtain ⟨stored, index, committee, storedFound, -, committeeOk, member⟩ :=
    origin.exists_mem_committee
  rw [targetFound, Option.some.injEq] at storedFound
  subst storedFound
  have activeAtTarget := mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk member
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  obtain ⟨voter, voterFound, counts⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk)).mp activeAtTarget
  rw [← origin.targetEpoch] at counts
  have isActive := isActiveValidator_of_isAttestingAtFork voterFound counts
  by_cases fresh : voter.activationEpoch = attestation.data.target.epoch
  · exact .inr (.inl ⟨voter, voterFound, fresh⟩)
  have notSame : voter.activationEpoch.toNat ≠ attestation.data.target.epoch.toNat :=
    fun eq => fresh (UInt64.toNat_inj.mp eq)
  -- Active at the target epoch and activated before it, so active in the epoch before.
  have activeBefore : isActiveValidator voter previous = true := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at isActive ⊢
    omega
  by_cases pq : .pq ≤ fork
  · -- From PQ its record covers the target epoch, and starts there or before.
    obtain ⟨record, voter', recordFound, read, -, starts, ends⟩ :=
      (isAttestingValidator_eq_true_iff pq).mp (by simpa [isAttestingAtFork, pq] using counts)
    rw [voterFound, Option.some.injEq] at read
    subst read
    by_cases begins : record.attesterActivationEpoch = attestation.data.target.epoch
    · exact .inr (.inr ⟨pq, record, recordFound, begins⟩)
    have notBegins : record.attesterActivationEpoch.toNat ≠ attestation.data.target.epoch.toNat :=
      fun eq => begins (UInt64.toNat_inj.mp eq)
    refine .inl ((mem_getActiveValidatorIndices_pq pq).mpr
      ((isAttestingValidator_eq_true_iff pq).mpr ⟨record, voter, recordFound, voterFound,
        activeBefore, ?_, ?_⟩))
    · rw [UInt64.le_iff_toNat_le] at starts ⊢
      omega
    · rw [UInt64.lt_iff_toNat_lt] at ends ⊢
      omega
  · refine .inl (mem_getActiveValidatorIndices_of_attesting voterFound ?_)
    rw [isAttestingAtFork_of_lt (Nat.lt_of_not_le pq)]
    exact activeBefore

end EthLib.Consensus
