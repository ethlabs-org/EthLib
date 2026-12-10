module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads

/-!
# Proofs: from PQ the caller's window of an epoch holds the epoch's active validators

From PQ the fast confirmation rule reads each slot's committees in its shuffling source.

Both results are derived facts, not protocol rules.

In a store reached with the real signature checks, a whole window's read holds the active set.

In an execution of these stores, `CallerEpochWindowsRead` follows from anchor and preset premises.

It also needs each behind source to advance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- **From PQ a read of an epoch's whole window holds the head state's active validators.**

A head state that lists the epoch's set holds it in its ring, so it is at most one epoch after it.

Each slot's shuffling source then keeps the head state's committees of the epoch. -/
theorem ForwardReachableWith.mem_getCommitteesBetweenSlots_of_active_of_pq (pq : .pq ≤ fork)
    -- The anchor block is not after its state, and the anchor state holds its ring window.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    -- The store runs every handler with the real signature checks, which the rule runs.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head : Root} {headState : BeaconState preset fork}
    (headOk : store.blockState head = .ok headState)
    -- The window is every slot of the epoch.
    {epoch : Epoch} {first last : Slot}
    (firstOk : computeStartSlotAtEpoch preset epoch = .ok first)
    (whole : last.toNat + 1 = first.toNat + preset.SLOTS_PER_EPOCH.toNat)
    {participants : Std.TreeSet ValidatorIndex}
    (read : store.getCommitteesBetweenSlots config head first last = .ok participants)
    {validator : ValidatorIndex} (active : validator ∈ getActiveValidatorIndices headState epoch) :
    validator ∈ participants := by
  have reachable := reached.reachable
  obtain ⟨-, firstValue⟩ := computeStartSlotAtEpoch_ok_iff.mp firstOk
  -- A whole window has a slot, so an epoch has one.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mul_zero] at firstValue
      omega
    · exact positive
  -- The longest lookahead exceeds the least one, so it is at least one epoch.
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := window.seedRoom
    omega
  -- The head state lists the epoch's set, so the epoch is in its ring window.
  have held : ∃ attestingSet, getAttestingSet headState pq epoch = .ok attestingSet := by
    unfold getActiveValidatorIndices at active
    simp only [pq, ↓reduceDIte] at active
    split at active
    · exact ⟨_, ‹_›⟩
    · simp at active
  -- So the head state is at most one epoch from the window's epoch.
  obtain ⟨near, headHigh⟩ := ((reachable.ringHolds_of_blockState window anchorRing
    (blockState_ok_iff.mp headOk)) pq epoch).mp held
  -- Each slot's shuffling source keeps the head state's committees of the epoch.
  refine mem_getCommitteesBetweenSlots_of_active_of_sources pq positive read (by omega)
    (by rw [Nat.succ_mul]; omega) (fun slot shuffled inEpoch source => ?_) active
  subst inEpoch
  exact reached.headCommittees_of_shufflingSource anchorSlot window maxLookahead ring headOk
    (by omega) (by omega) source

end Store

namespace Models.Network

variable {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- **From PQ the caller windows read once their behind shuffling sources advance.**

Each honest store reads the window of an epoch at the next boundary, from the anchor's slot on.

The read then holds every validator that the head state lists as active in the epoch. -/
theorem callerEpochWindowsRead_of_advance {anchor : Store preset fork} {time : ℕ}
    -- The stores run every handler with the real signature checks, which the rule runs.
    (bls : checks = .bls)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- From PQ the anchor state holds the ring of its epoch and well formed attesting sets.
    (anchorRing : .pq ≤ fork → RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorSets : .pq ≤ fork → AttestingSetsWellFormed anchorState)
    -- From PQ the preset has the ring window, and the committee windows fit.
    (ringWindow : .pq ≤ fork → RingWindow preset)
    (pqWindows : .pq ≤ fork → config.CommitteeWindowsFit preset)
    -- From PQ the ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : .pq ≤ fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (absent : AnchorParentAbsent (e := e) time)
    -- From Gloas, honest held registries stay within the limit up to `time`.
    (registries : .glamsterdam ≤ fork → ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      HeldRegistriesWithinLimit ((e.world k).state w))
    -- From PQ each behind shuffling source of a caller's window advances to its epoch's start.
    (advance : .pq ≤ fork → ∀ u ∈ J, ∀ k (hd : ForkChoiceNode) (epoch next : Epoch)
      (first last boundary : Slot), (e.world k).time ≤ time →
      ((e.world k).state u).getHead config = .ok hd →
      ((e.world k).state u).getCurrentSlot config = .ok boundary →
      addChecked epoch 1 = .ok next → computeStartSlotAtEpoch preset next = .ok boundary →
      computeStartSlotAtEpoch preset epoch = .ok first → subChecked boundary 1 = .ok last →
      anchorBlock.slot ≤ first →
      ((e.world k).state u).ShufflingSourcesAdvance config hd.root first last) :
    CallerEpochWindowsRead (e := e) time := by
  intro u caller k hd headState epoch next first last boundary kBound headOk headStateOk slotOk
    nextOk boundaryOk firstOk lastOk anchorLe pq
  subst bls
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k u caller
  have reachable := forward.reachable
  obtain ⟨headBlock, headKnown⟩ := Store.getHead_known headOk
  -- The registries are within the limit: by their type before Gloas, held from Gloas.
  have within : HeldRegistriesWithinLimit ((e.world k).state u) := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact registries gloas u caller k kBound
    · exact fun _ state _ => BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) state
  -- The window is every slot of the epoch, and ends before the current slot.
  have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have lastNat := (subChecked_ok_iff.mp lastOk).2
  have lastPos := (subChecked_ok_iff.mp lastOk).1
  simp only [UInt64.toNat_one] at nextNat lastNat lastPos
  rw [nextNat, Nat.succ_mul] at boundaryNat
  have ended : last < boundary := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have whole : last.toNat + 1 = first.toNat + preset.SLOTS_PER_EPOCH.toNat := by omega
  -- The caller's store reads the window, which then covers the epoch's active validators.
  obtain ⟨participants, read⟩ := reachable.getCommitteesBetweenSlots_exists_of_pq pq
    (ringWindow pq) (pqWindows pq) anchorSlot (anchorRing pq) (anchorSets pq)
    (reachable.parentsBelow (UInt64.le_of_eq anchorSlot) (absent u caller k kBound)) within
    headKnown anchorLe slotOk ended
    (advance pq u caller k hd epoch next first last boundary kBound headOk slotOk nextOk
      boundaryOk firstOk lastOk anchorLe)
  exact ⟨participants, read, fun v active =>
    forward.mem_getCommitteesBetweenSlots_of_active_of_pq pq (UInt64.le_of_eq anchorSlot)
      (anchorRing pq) (ringWindow pq) (ring pq) headStateOk firstOk whole read active⟩

end Models.Network

end EthLib.Consensus
