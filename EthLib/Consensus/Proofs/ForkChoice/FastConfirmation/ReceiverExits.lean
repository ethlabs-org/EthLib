module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement

/-!
# The exits that a near receiver's window can see

A fast confirmation reads its stake from a checkpoint state, the source.

A receiver near the call reads the committees of an epoch at most three epochs after the source.

The stake that leaves the active set by then must fit the near exit reserve of the source.

Each member of a shorter window of a receiver above the parent is held by the source.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- Active stake of the source state already scheduled to leave within `epochs` epochs.

It counts the active validators whose exit epoch is at most `epochs` after the current one.

From PQ it also counts each attesting validator whose first attester record ends by then.
That is a handover that the source already scheduled.

Take a validator in the source's attesting set, and a run from the source that keeps the
source's active indices, as a run of covered blocks does.
An exit or handover that the run places for it lands at least `MAX_SEED_LOOKAHEAD + 1` epochs
after the source's epoch.
So within `epochs ≤ MAX_SEED_LOOKAHEAD` epochs no other current attester leaves. -/
def exitReserveWithin (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  stake (fun v => balanceAt source v.toNat)
    {v ∈ activeVoters source | ((source.validators.data[v.toNat]?).any fun validator =>
      validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs) ||
      if pq : .pq ≤ fork then (getAttesterRecord? source pq v).any fun record =>
        record.attesterExitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs
      else false}

/-- The base value of a bound on the reserve over `epochs` epochs, from Gloas.

It is taken at a total active balance, for a source at `fork`.

It holds the churn of the window and one overshoot per queue.

An overshoot is one departure, of at most the largest effective balance at the fork, `capMaxAt`.

That is `MAX_EFFECTIVE_BALANCE_ELECTRA` before PQ, and `MAX_EFFECTIVE_BALANCE_PQ` from PQ.

From Electra, `Run.exitReserveWithin_le` bounds the reserve by it plus two further terms.

They are the exits assigned before Electra, and a rise `R` per validator of the window.

From PQ the handovers fall in the consolidation churn.

From PQ it adds one more exit churn per epoch and one more overshoot.

The PQ upgrade restarts the exit queue (r930).

Exits queued before the upgrade and exits of the restarted queue can fall in one window. -/
def exitReserveBoundWithin (config : Config) (p : Preset) (fork : Fork) (total : Gwei)
    (epochs : ℕ) : ℕ :=
  -- Each epoch adds the exit churn and the consolidation churn of that balance.
  --
  -- Two largest effective balances cover the exit and the consolidation that overshoot their churn.
  epochs * ((roundToIncrement p (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (total / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat +
    (roundToIncrement p (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat) +
  2 * (capMaxAt p fork).toNat +
  -- From PQ the restarted exit queue adds its churn and its overshoot.
  if .pq ≤ fork then
    epochs * (roundToIncrement p (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (total / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat + (capMaxAt p fork).toNat
  else 0

/-- On mainnet before PQ with 16384 seats of 2048 ETH, the base value over three epochs is 8704 ETH.

That is three epochs of 1024 ETH of exit churn and 512 ETH of consolidation churn, then 4096 ETH.
It is a known answer for the formula, not a proved cap on the reserve. -/
theorem exitReserveBoundWithin_mainnet :
    exitReserveBoundWithin Config.mainnet Preset.mainnet .glamsterdam (16384 * 2048 * 10 ^ 9) 3 =
      8704 * 10 ^ 9 := by
  decide

/-- On mainnet from PQ, at the same total, the base value over three epochs is 32256 ETH.

The churn is the same, and the restarted exit queue adds three epochs of 1024 ETH.

The three overshoots are 8192 ETH each. -/
theorem exitReserveBoundWithin_mainnet_pq :
    exitReserveBoundWithin Config.mainnet Preset.mainnet .pq (16384 * 2048 * 10 ^ 9) 3 =
      32256 * 10 ^ 9 := by
  decide

/-- Active stake of the source state already scheduled to leave within three epochs. -/
abbrev exitReserveNear (source : BeaconState preset fork) : ℕ :=
  exitReserveWithin source 3

/-- Stake active at the source and outside the active indices of a near epoch fits the reserve.

The later state must have the source's active indices at that epoch, as a run keeps them. -/
private theorem exitStake_le_exitReserveNear {source later : BeaconState preset fork}
    (within : source.RegistryWithinLimit)
    -- The epoch is from the source's epoch to three epochs after it.
    {epoch : Epoch} (low : getCurrentEpoch source ≤ epoch)
    (high : epoch.toNat ≤ (getCurrentEpoch source).toNat + 3)
    (same : getActiveValidatorIndices later epoch = getActiveValidatorIndices source epoch) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ activeVoters source | v ∉ getActiveValidatorIndices later epoch} ≤
      exitReserveNear source := by
  apply stake_mono
  intro v member
  rw [Finset.mem_filter] at member ⊢
  obtain ⟨active, absent⟩ := member
  refine ⟨active, ?_⟩
  rw [same] at absent
  unfold activeVoters at active
  rw [List.mem_toFinset, mem_getActiveValidatorIndices within] at active
  obtain ⟨validator, found, current⟩ := active
  -- The validator attests at the source's epoch but not at the near epoch.
  have gone : isAttestingAtFork source v validator epoch = false := by
    cases now : isAttestingAtFork source v validator epoch
    · rfl
    · exact absurd ((mem_getActiveValidatorIndices within).mpr ⟨validator, found, now⟩) absent
  rw [UInt64.le_iff_toNat_le] at low
  simp only [found, Option.any_some, Bool.or_eq_true, decide_eq_true_eq]
  by_cases pq : Fork.pq ≤ fork
  · -- From PQ its exit is due, or its first record ends, by the near epoch.
    simp only [isAttestingAtFork, pq, ↓reduceDIte, isAttestingValidator, found] at current gone
    simp only [pq, ↓reduceDIte]
    cases record : getAttesterRecord? source pq v with
    | none => simp [record] at current
    | some r =>
      simp only [record, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, isActiveValidator, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt] at current gone
      simp only [Option.any_some, decide_eq_true_eq]
      omega
  · -- Before PQ its exit is due by the near epoch.
    simp only [isAttestingAtFork, pq, ↓reduceDIte, isActiveValidator, Bool.and_eq_true,
      Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at current gone
    left
    omega

/-- A head state with the source's active indices omits at most the near reserve per epoch.

Each full epoch of the window must lie between the source's epoch and three epochs after it, and
the head state must have the source's active indices there.

The committees of a full epoch hold every active index of the head state.

So each omitted source validator is not active there, and the near reserve bounds their stake. -/
private theorem windowExitBoundWith_of_sameIndices (store : Store preset fork)
    (source : BeaconState preset fork) (head : Root) (first last : Slot)
    {headState : BeaconState preset fork} (within : source.RegistryWithinLimit)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (headOk : store.blockState head = .ok headState)
    (near : ∀ (epoch : Epoch) (epochStart next epochEnd : Slot),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      addChecked epochStart preset.SLOTS_PER_EPOCH = .ok next →
      subChecked next 1 = .ok epochEnd → first ≤ epochStart → epochEnd ≤ last →
      getCurrentEpoch source ≤ epoch ∧ epoch.toNat ≤ (getCurrentEpoch source).toNat + 3 ∧
        getActiveValidatorIndices headState epoch = getActiveValidatorIndices source epoch) :
    WindowExitBoundWith store source head first last (exitReserveNear source) := by
  intro epoch epochStart next epochEnd members startOk nextOk endOk firstLe lastLe membersOk
  obtain ⟨low, high, same⟩ :=
    near epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  refine Nat.le_trans (stake_mono ?_) (exitStake_le_exitReserveNear within low high same)
  intro v member
  simp only [Finset.mem_filter] at member ⊢
  refine ⟨member.1, fun active => ?_⟩
  · -- The window's slots cover the whole epoch, so its committees hold the active validator.
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    have endNat := (subChecked_ok_iff.mp endOk)
    simp only [UInt64.toNat_one] at endNat
    exact member.2 (Store.mem_getCommitteesBetweenSlots_of_active (store := store) positive
      membersOk headOk (by omega) (by rw [Nat.succ_mul]; omega) active)

/-- Every member of a successful slot committee is an active index of the head state at that slot.
-/
private theorem attesting_of_slotCommittee {store : Store preset fork} {head : Root} {slot : Slot}
    {state : BeaconState preset fork} {members : Std.TreeSet ValidatorIndex}
    (held : store.blockState head = .ok state)
    (read : store.getSlotCommittee head slot = .ok members) :
    ∀ v ∈ members, v ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot) := by
  simp only [Store.getSlotCommittee, held, bind, Except.bind] at read
  apply foldlM_ok_invariant
    (fun set => ∀ v ∈ set, v ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot))
    (fun set index next old step => ?_) (by simp) read
  obtain ⟨committee, computed, result⟩ := bind_ok_iff.mp step
  cases result
  -- A member of the new set is an old member or a member of the committee.
  intro v member
  rcases mem_array_foldl_insert.mp member with previous | seated
  · exact old v previous
  · exact mem_getActiveValidatorIndices_of_getBeaconCommittee (mapError_ok_iff.mp computed) seated

/-- A window member is an active index of the held head state at the epoch of one of the window's
slots.

From PQ that is the attesting set, which `active_at_slot_of_committeeWindow` does not read. -/
private theorem attesting_at_slot_of_committeeWindow {store : Store preset fork} {head : Root}
    {first last : Slot} {state : BeaconState preset fork} {members : Std.TreeSet ValidatorIndex}
    (held : store.blockState head = .ok state)
    (read : store.getCommitteesBetweenSlots head first last = .ok members) :
    ∀ v ∈ members, ∃ slot, first ≤ slot ∧ slot ≤ last ∧
      v ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot) := by
  simp only [Store.getCommitteesBetweenSlots, bind_ok_iff, mapError_ok_iff] at read
  obtain ⟨after, afterOk, folded⟩ := read
  intro v member
  rcases (mem_foldlM_committees_iff folded).mp member with
    empty | ⟨offset, range, set, read, inside⟩
  · simp at empty
  · obtain ⟨low, high⟩ := (exists_offset_eq_iff afterOk).mp ⟨offset, range, rfl⟩
    exact ⟨_, low, high, attesting_of_slotCommittee held read v inside⟩

/-- The balance source of a call is a checkpoint on the parent's chain, recent for the parent.

The checkpoint block is the parent's ancestor at the start of the checkpoint's epoch.

The checkpoint's epoch is at most two epochs before the parent's, and not after it.

It is a fact about the call, which the near exit bound of its receivers reads. -/
def SourceOnParentChain (store : Store preset fork) (checkpoint : Checkpoint)
    (parentRoot : Root) (parent : BeaconBlock preset fork) : Prop :=
  checkpoint.epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat ∧
    (computeEpochAtSlot preset parent.slot).toNat ≤ checkpoint.epoch.toNat + 2 ∧
    store.getCheckpointBlock parentRoot checkpoint.epoch = .ok checkpoint.root

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A receiver's head above the parent has a state that the call's source runs on to.

The source is at the checkpoint's epoch, and from PQ its records are unique and follow
activation, as the anchor's are.

The caller's and the receiver's stores must agree on their blocks. -/
private theorem Execution.headRun_of_sourceOnParentChain {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    (same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (parentOk : ((e.world n).state u).block parentRoot = .ok parent)
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    {head : ForkChoiceNode}
    (descends : ((e.world k).state w).isAncestor head ⟨parentRoot, .pending⟩ = .ok true) :
    ∃ headState, ((e.world k).state w).blockStates[head.root]? = some headState ∧
      RunKept source headState ∧ getCurrentEpoch source = checkpoint.epoch ∧
      ∀ pq : .pq ≤ fork, RecordsHeld source pq := by
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) i a honest
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  have callerParent := Store.block_ok_iff.mp parentOk
  -- The caller's checkpoint block, at or before the first slot of the checkpoint's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have boundaryLe : boundary ≤ parent.slot :=
    computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow
  -- The receiver holds the parent as the caller does.
  have receiverParent : ((e.world k).state w).blocks[parentRoot]? = some parent := by
    have read := descends
    simp only [Store.isAncestor, bind_ok_iff] at read
    obtain ⟨held, heldOk, -⟩ := read
    have heldFound := Store.block_ok_iff.mp heldOk
    rw [same _ parent held callerParent heldFound]
    exact heldFound
  obtain ⟨headBlock, headFound, parentLeHead⟩ := Store.slot_le_of_isAncestor receiverParent descends
  -- The receiver's head reads the same checkpoint block.
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((reached u caller n).anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks (reached w receiver k) same
    boundaryOk aboveAnchor ⟨parent, receiverParent⟩ callerRead
  have headRead := Store.getCheckpointBlock_of_isAncestor receiverParent descends
    boundaryOk boundaryLe receiverRead
  -- The block states of the checkpoint block and of the head.
  obtain ⟨-, receiverCheckpoint, -, receiverCheckpointFound, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock headRead
  obtain ⟨base, baseFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents receiverCheckpointFound
  obtain ⟨headState, headStateFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents headFound
  -- In the receiver's store, the checkpoint block's state runs on to the head's state.
  obtain ⟨boundaryState, boundaryStateOk, run⟩ := forward.relation_of_checkpointPrefix RunKept
    RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
    (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
    (UInt64.le_of_eq anchorSlot) headRead headFound boundaryOk
    (UInt64.le_trans boundaryLe parentLeHead) baseFound headStateFound
  -- In the caller's store, the source is the same state processed with the same checks.
  obtain ⟨callerBase, slot, callerBaseFound, slotOk, sourceComputed⟩ :=
    e.checkpointStates_fixedChecks anchored start caller (Store.checkpointState_ok_iff.mp sourceOk)
  rw [boundaryOk, Except.ok.injEq] at slotOk
  subst slot
  have sameBase : callerBase = base :=
    e.blockStates_eq anchored (start u caller) (start w receiver) same
      callerBaseFound baseFound
  subst sameBase
  have sameSource : boundaryState = source :=
    Except.ok.inj (boundaryStateOk.symm.trans sourceComputed)
  subst sameSource
  -- The checkpoint block's state has the anchor's records, and the lookahead keeps them.
  have records : ∀ pq : .pq ≤ fork, RecordsHeld boundaryState pq := by
    intro pq
    have baseRecords := (reached w receiver k).recordsHeld_of_blockState sound baseFound pq
    unfold lookaheadState at boundaryStateOk
    split at boundaryStateOk
    · exact (runKept_processSlots (mapError_ok_iff.mp boundaryStateOk)).records pq baseRecords
    · simp only [pure, Except.pure, Except.ok.injEq] at boundaryStateOk
      subst boundaryStateOk
      exact baseRecords
  -- The source is at the first slot of the checkpoint's epoch.
  have baseSlot := (reached u caller n).blockState_slot_eq anchorSlot checkpointFound
    callerBaseFound
  have sourceSlot := lookaheadState_slot (baseSlot ▸ checkpointLe) sourceComputed
  refine ⟨headState, headStateFound, run, ?_, records⟩
  rw [getCurrentEpoch, sourceSlot]
  exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
    boundaryOk

/-- The near exit bound of a call, from the call's source on the parent's chain.

Each full epoch of a near receiver's window omits some active source stake.

That omitted stake is at most the near exit reserve.

The alternative is a block collision between two honest stores by the horizon. -/
theorem Execution.receiverWindowExitsNear_of_sourceOnParentChain
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- From PQ the anchor's records are unique and follow activation.
    (sound : Invariant anchorState)
    -- The bound needs a seed lookahead of at least three.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {block parent : BeaconBlock preset fork} {first : Slot}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- The source state's registry is within the limit.
    --
    -- From Gloas the type of the registry does not give it.
    (within : source.RegistryWithinLimit)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    (firstOk : addChecked parent.slot 1 = .ok first)
    -- The bound needs a checkpoint at most two epochs before the parent.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint block.parentRoot parent)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1)) :
    ReceiverWindowExitsNearWith (e := e) (computeEpochAtSlot preset parent.slot) source first
        (e.world n).time time (exitReserveNear source) ∨
      HonestCollision (e := e) time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head current finish receiverEpoch lowK highK upToDate headOk currentOk
    finishOk epochOk nearParent
  have same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right :=
    agree u caller w receiver n k callerTime highK
  have parentLow := onChain.1
  have parentHigh := onChain.2.1
  have parentEpochNat : (computeEpochAtSlot preset parent.slot).toNat =
      parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The receiver's head descends from the parent.
  have descends : ((e.world k).state w).isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true :=
    parentCovers _ lowK (by omega) w receiver k head rfl upToDate headOk
  obtain ⟨headState, headStateFound, run, sourceEpoch, records⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot sound positive caller
      receiver same sourceOk parentOk onChain descends
  -- The head state is at or before the receiver's current slot.
  have headLe := (e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w
    receiver).forwardReachable.slot_le_of_blockState_of_getCurrentSlot headStateFound currentOk
  refine windowExitBoundWith_of_sameIndices _ source head.root first finish within
    positive (Store.blockState_ok_iff.mpr headStateFound) ?_
  -- A full epoch of the window is after the parent's epoch and before the receiver's.
  intro epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have endNat := subChecked_ok_iff.mp endOk
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  have finishNat := subChecked_ok_iff.mp finishOk
  simp only [UInt64.toNat_one] at endNat firstNat finishNat
  have firstLe' := UInt64.le_iff_toNat_le.mp firstLe
  have lastLe' := UInt64.le_iff_toNat_le.mp lastLe
  have receiverNat : receiverEpoch.toNat = current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The epoch starts after the parent's slot, so it is after the parent's epoch.
  have afterParent : (computeEpochAtSlot preset parent.slot).toNat < epoch.toNat := by
    rw [parentEpochNat]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  -- The epoch ends before the receiver's slot, so it is before the receiver's epoch.
  have beforeReceiver : epoch.toNat + 1 ≤ receiverEpoch.toNat := by
    rw [receiverNat]
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.succ_mul]
    omega
  -- The head state is at most at the receiver's epoch, one epoch after the window's epoch.
  have headEpoch : (getCurrentEpoch headState).toNat ≤ receiverEpoch.toNat := by
    rw [receiverNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp headLe)
  have low : getCurrentEpoch source ≤ epoch := by
    rw [sourceEpoch, UInt64.le_iff_toNat_le]
    omega
  have high : epoch.toNat ≤ (getCurrentEpoch source).toNat + 3 := by
    rw [sourceEpoch]
    omega
  -- The seed lookahead fixes the source's activity up to the epoch.
  have fixed : epoch ≤ activityFixedEpoch source := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  exact ⟨low, high, (run.activeIndices fixed fun pq => ⟨records pq, by omega⟩).1⟩

/-- The source reads of a call's later windows, from the call's source on the parent's chain.

The alternative is a block collision between two honest stores by the horizon. -/
theorem Execution.sourceWindowReadsAbove_of_sourceOnParentChain
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- From PQ the anchor's records are unique and follow activation.
    (sound : Invariant anchorState)
    -- The members' activity needs a seed lookahead of at least three.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {parentRoot : Root} {parent : BeaconBlock preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- The source state's registry is within the limit.
    (within : source.RegistryWithinLimit)
    (parentOk : ((e.world n).state u).block parentRoot = .ok parent)
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time) :
    SourceWindowReadsAbove (e := e) parentRoot parent n time source ∨
      HonestCollision (e := e) time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head state current first finish maximum lowK highK headOk descends currentOk
    firstOk finishOk stateOk read
  obtain ⟨headState, headStateFound, run, sourceEpoch, records⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot sound positive caller
      receiver (agree u caller w receiver n k callerTime highK) sourceOk parentOk onChain descends
  -- The head state is at or before the receiver's current slot.
  have headLe := (e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w
    receiver).forwardReachable.slot_le_of_blockState_of_getCurrentSlot headStateFound currentOk
  -- A window that covers a whole epoch weighs the source's total active stake.
  --
  -- The stake ceiling keeps that total within 64 bits.
  have stakeBound := ceiling u caller n checkpoint source callerTime sourceOk
  obtain ⟨total, totalOk⟩ := getTotalActiveBalance_exists within
    (by change _ ≤ _ at stakeBound; omega)
  refine Store.computeCommitteeWeightBetweenSlots_exists_of_read read totalOk ?_
  -- A shorter window reads each member in the source.
  --
  -- Each member is active in the head state at the epoch of one of the window's slots.
  intro uncovered participants windowOk v member
  obtain ⟨slot, slotLow, slotLe, active⟩ := attesting_at_slot_of_committeeWindow
    (Store.blockState_ok_iff.mpr headStateFound) windowOk v member
  -- That epoch is at most the epoch after the parent's, at most three epochs after the source.
  --
  -- The head state is at most one epoch after it.
  --
  -- So the head state has the source's active indices there, and the source holds the member.
  have near : computeEpochAtSlot preset slot ≤ activityFixedEpoch source ∧
      (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset slot).toNat + 2 := by
    simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff] at uncovered
    obtain ⟨afterFirst, afterFirstOk, lastOfFirst, lastOfFirstOk, afterEnd, afterEndOk, later⟩ :=
      uncovered
    -- The window ends no later than the epoch of the slot before the epoch after its start.
    have notLater : (afterEnd / preset.SLOTS_PER_EPOCH).toNat ≤
        (lastOfFirst / preset.SLOTS_PER_EPOCH).toNat := by
      simpa [pure, Except.pure, computeEpochAtSlot, UInt64.lt_iff_toNat_lt] using later
    rw [UInt64.toNat_div, UInt64.toNat_div] at notLater
    have afterFirstNat := (addChecked_ok_iff.mp afterFirstOk).2
    have lastOfFirstNat := (subChecked_ok_iff.mp lastOfFirstOk).2
    have afterEndNat := (addChecked_ok_iff.mp afterEndOk).2
    have firstNat := (addChecked_ok_iff.mp firstOk).2
    simp only [UInt64.toNat_one] at lastOfFirstNat afterEndNat firstNat
    -- That epoch is the one after the parent's.
    have lastOfFirstEq : lastOfFirst.toNat = parent.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
      omega
    rw [lastOfFirstEq, Nat.add_div_right _ positive] at notLater
    have slotEpoch : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by have := UInt64.le_iff_toNat_le.mp slotLe; omega)
    have parentHigh := onChain.2.1
    have epochBound := (computeEpochAtSlot preset slot).toNat_lt
    -- The window ends at the slot before the current one, so the head is no later.
    have finishNat := subChecked_ok_iff.mp finishOk
    simp only [UInt64.toNat_one] at finishNat
    have headNat := UInt64.le_iff_toNat_le.mp headLe
    have lowNat := UInt64.le_iff_toNat_le.mp slotLow
    have headEpoch : (getCurrentEpoch headState).toNat ≤
        current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      rw [getCurrentEpoch_toNat]
      exact Nat.div_le_div_right headNat
    have slotParent : parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    have currentLe : current.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, sourceEpoch]
    simp only [computeEpochAtSlot, UInt64.toNat_div] at parentHigh epochBound ⊢
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  rw [(run.activeIndices near.1 fun pq => ⟨records pq, near.2⟩).1] at active
  have inside := lt_size_of_mem_getActiveValidatorIndices active
  exact ⟨_, validatorAt_ok_iff.mpr (Array.getElem?_eq_getElem inside)⟩

end EthLib.Consensus.Models.Network
