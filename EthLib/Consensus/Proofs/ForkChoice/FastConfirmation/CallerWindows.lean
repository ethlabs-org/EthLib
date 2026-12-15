module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.EpochWindowCoverage
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.Network
import EthLib.Consensus.Proofs.DirectSafety.Provenance
import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.ForkChoice.AnchorRegistryRoomRun

/-!
# Proofs: from PQ the caller's window of an epoch reads and covers the epoch

From PQ the fast confirmation rule reads the committees of each slot in its shuffling source.

That source is the state of the head's ancestor at the slot.

When that state is behind the slot's epoch, the rule processes it to the epoch's start.

The caller's head descends from a block of the window's epoch.

So each behind source is the parent state of a block of the head's chain after the epoch's start.

That block's transition processed the source through the epoch's start, so the source advances.

Then the window reads (WindowReads).

The read holds the epoch's active validators (EpochWindowCoverage).

That is `Execution.callerEpochWindowsRead_of_run`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A walk back stays at its start, or it passes a known block above the slot.

The parent of that block is the ancestor that the walk reaches. -/
private theorem exists_child_of_getAncestor {store : Store preset fork}
    {node ancestor : ForkChoiceNode} {slot : Slot}
    (walk : store.getAncestor node slot = .ok ancestor) :
    ancestor = node ∨ ∃ (child : Root) (childBlock : BeaconBlock preset fork),
      store.blocks[child]? = some childBlock ∧ slot < childBlock.slot ∧
        childBlock.parentRoot = ancestor.root := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found le => exact .inl rfl
  | step node ancestor block parent found above parentFound lower walk ih =>
    right
    rcases ih with same | ⟨child, childBlock, childFound, childAbove, childParent⟩
    · exact ⟨node.root, block, found, UInt64.not_le.mp above, by subst same; rfl⟩
    · exact ⟨child, childBlock, childFound, childAbove, childParent⟩

/-- **From PQ each caller's window of an epoch reads and covers the epoch's active validators.**

The run starts at genesis and reaches the anchor with real signature checks.

Honest stores stay within the horizon, and the anchor's registry leaves room up to it. -/
theorem Execution.callerEpochWindowsRead_of_run {time : ℕ} {horizon : Epoch}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} (pq : .pq ≤ fork)
    (window : RingWindow preset) (fit : config.CommitteeWindowsFit preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slots : 0 < config.SLOT_DURATION_MS)
    (pre : Run config .bls g ⟨fork, anchorState⟩) (genesis : Genesis config .bls g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (start : ∀ w ∈ J, e.start w = anchor)
    (absent : AnchorParentAbsent (e := e) time)
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (room : AnchorRegistryRoom preset anchorState horizon) :
    CallerEpochWindowsRead (e := e) time := by
  intro u caller k hd headState epoch next first last boundary kBound headOk headStateOk slotOk
    nextOk boundaryOk firstOk lastOk anchorLe _ origin originBlock originKnown originEpoch descends
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k u caller
  have reachable := forward.reachable
  -- The run starts at genesis, before PQ, so the anchor holds its ring and well formed sets.
  have genesisBefore : g.fork < .pq := by
    rw [genesis.phase0]
    decide
  have anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat :=
    pre.ringHolds window.1 window.2 (.of_lt genesisBefore _ _)
  have anchorSets : AttestingSetsWellFormed anchorState :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom pre genesisBefore
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have unknown := absent u caller k kBound
  have lower := reachable.parentsBelow (UInt64.le_of_eq anchorSlot) unknown
  obtain ⟨registries, -⟩ := e.honestRegistries_of_room slots gloas anchored start
    (UInt64.le_of_eq anchorSlot) sound bounded room u caller k kBound
  -- The head is a known block at or after the origin, so at or after the window's first slot.
  obtain ⟨headBlock, headKnown, originLe⟩ := Store.slot_le_of_isAncestor originKnown descends
  have positive := fit.positive
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  have lastPos := (subChecked_ok_iff.mp lastOk).1
  simp only [UInt64.toNat_one] at nextNat lastNat lastPos
  have originNat : epoch.toNat = originBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [← originEpoch]
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have firstLe : first.toNat ≤ headBlock.slot.toNat := by
    have := UInt64.le_iff_toNat_le.mp originLe
    have := Nat.div_mul_le_self originBlock.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [firstNat, originNat]
    omega
  -- The window is the whole epoch.
  have whole : last.toNat + 1 = first.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    rw [nextNat, Nat.succ_mul] at boundaryNat
    omega
  have past : last < boundary := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The store's epoch is the one after the window's, so it is within the horizon.
  have storeEpochOk : ((e.world k).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset boundary) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have boundaryEpoch : computeEpochAtSlot preset boundary = next :=
    computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) boundaryOk
  have nextHorizon := UInt64.le_iff_toNat_le.mp
    (boundaryEpoch ▸ bounded u caller k _ kBound storeEpochOk)
  -- Each behind shuffling source of the window advances to its epoch's start.
  have advance : ((e.world k).state u).ShufflingSourcesAdvance config hd.root first last := by
    intro slot low high ancestor source shuffleStart walk sourceOk behind startOk
    obtain ⟨ancestorBlock, ancestorFound, -⟩ := Store.getAncestor_le walk
    have sourceFound := Store.blockState_ok_iff.mp sourceOk
    have sourceSlot := reachable.blockState_slot_eq anchorSlot ancestorFound sourceFound
    have lowNat := UInt64.le_iff_toNat_le.mp low
    have highNat := UInt64.le_iff_toNat_le.mp high
    -- The slot is in the window's epoch, so its epoch starts at the window's first slot.
    have slotEpoch : (computeEpochAtSlot preset slot).toNat = epoch.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_eq_of_lt_le (by rw [← firstNat]; exact lowNat)
        (by rw [Nat.succ_mul, ← firstNat]; omega)
    have startNat : shuffleStart.toNat = first.toNat := by
      rw [(computeStartSlotAtEpoch_ok_iff.mp startOk).2, slotEpoch, firstNat]
    -- The source is behind the epoch, so it is before the window's first slot.
    have sourceBelow : source.slot.toNat < first.toNat := by
      have behindNat := UInt64.lt_iff_toNat_lt.mp behind
      rw [getCurrentEpoch_toNat, slotEpoch] at behindNat
      rw [firstNat]
      exact (Nat.div_lt_iff_lt_mul positive).mp behindNat
    rcases exists_child_of_getAncestor walk with same | ⟨child, childBlock, childFound, above,
        parentRoot⟩
    · -- The head itself is at or after the first slot, so it is not behind.
      subst same
      rw [headKnown, Option.some.injEq] at ancestorFound
      subst ancestorFound
      rw [sourceSlot] at sourceBelow
      omega
    -- Otherwise the source is the parent state of a block of the chain above the slot.
    obtain ⟨childState, -, -, notAnchor⟩ := forward.blockStatesFromParents childFound
    have notAnchorBlock : childBlock ≠ anchorBlock := by
      rintro rfl
      rw [parentRoot, ancestorFound] at unknown
      cases unknown
    obtain ⟨parentState, checks', engine, signed, rfl, message, parentFound, transition⟩ :=
      notAnchor notAnchorBlock
    rw [parentRoot, sourceFound, Option.some.injEq] at parentFound
    subst parentFound
    -- That block's transition processed the source through the epoch's start.
    obtain ⟨run, -⟩ := stateTransition_steps transition
    have aboveNat := UInt64.lt_iff_toNat_lt.mp above
    have startBelow : shuffleStart < signed.message.slot := by
      rw [message]
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨mid, midOk, -⟩ := processSlots_split (middle := shuffleStart)
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) startBelow run.advancedOk
    refine ⟨mid, midOk, ?_⟩
    -- Its registry grows only by pending deposits, from the anchor's, within the horizon.
    have midSlot := (processSlots_slot midOk).2
    have midEpoch : (getCurrentEpoch mid).toNat = epoch.toNat := by
      rw [getCurrentEpoch_toNat, midSlot, startNat, firstNat, Nat.mul_div_cancel _ positive]
    obtain ⟨sourceLe, grow⟩ := processSlots_validators_size_le midOk
    have sourceSize := (reachable.validators_size_le_of_gloas gloas).1 _ _ sourceFound
    have anchorLeSource : (getCurrentEpoch anchorState).toNat ≤ (getCurrentEpoch source).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact Nat.div_le_div_right
        (UInt64.le_iff_toNat_le.mp (reachable.anchorSlot_le_of_blockState sourceFound))
    refine registryWithinLimit_of_anchorRoom ?_
      (UInt64.le_iff_toNat_le.mpr (by omega)) room
    have split : (getCurrentEpoch mid).toNat - (getCurrentEpoch anchorState).toNat =
        ((getCurrentEpoch source).toNat - (getCurrentEpoch anchorState).toNat) +
          ((getCurrentEpoch mid).toNat - (getCurrentEpoch source).toNat) := by omega
    have swap := Nat.mul_comm ((getCurrentEpoch mid).toNat - (getCurrentEpoch source).toNat)
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
    rw [split, Nat.mul_add]
    omega
  -- So the window reads, and the read holds the epoch's active validators.
  obtain ⟨participants, read⟩ := reachable.getCommitteesBetweenSlots_exists_of_pq pq window fit
    anchorSlot anchorRing anchorSets lower registries headKnown anchorLe slotOk past advance
  exact ⟨participants, read, fun v active =>
    forward.mem_getCommitteesBetweenSlots_of_active_of_pq pq (UInt64.le_of_eq anchorSlot)
      anchorRing window ring headStateOk firstOk whole read active⟩

/-- A form that derives the anchor's registry room from the run from genesis.

It is `callerEpochWindowsRead_of_run`, with `room` replaced.

The genesis registry plus the run's growth up to the horizon fits the limit.

That is `AnchorRegistryRoom.of_genesis`. -/
theorem Execution.callerEpochWindowsRead_of_run_of_genesisRoom {time : ℕ} {horizon : Epoch}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} (pq : .pq ≤ fork)
    (window : RingWindow preset) (fit : config.CommitteeWindowsFit preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slots : 0 < config.SLOT_DURATION_MS)
    (pre : Run config .bls g ⟨fork, anchorState⟩) (genesis : Genesis config .bls g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (start : ∀ w ∈ J, e.start w = anchor)
    (absent : AnchorParentAbsent (e := e) time)
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    -- The genesis registry plus the run's growth up to the horizon fits the limit.
    (slotsPositive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (roomFits : g.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          max horizon.toNat (getCurrentEpoch anchorState).toNat ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat) :
    CallerEpochWindowsRead (e := e) time :=
  Execution.callerEpochWindowsRead_of_run (room := AnchorRegistryRoom.of_genesis genesis pre
    slotsPositive roomFits) pq window fit ring slots pre genesis anchored anchorSlot start absent
    bounded

end EthLib.Consensus.Models.Network
