module

public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads

/-!
# Proofs: from PQ the caller's window of an epoch holds the epoch's active validators

From PQ the fast confirmation rule reads the committees of each slot in its shuffling source.

A head state that lists the epoch's set is at most one epoch after the epoch.

Each slot's source and the head state agree with the head's checkpoint state of the epoch.

So the window holds every validator that the head state lists as active in the epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Each validator active at an epoch is in a committee of the epoch, in one state.

The last committee of the epoch's last slot must read in that state.

That read bounds the active validators and the committees of the epoch, as the cut needs. -/
theorem exists_mem_getBeaconCommittee_of_last {state : BeaconState preset fork} {epoch : Epoch}
    {lastSlot : Slot} {committee : Array ValidatorIndex} {validator : ValidatorIndex}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (lastEpoch : computeEpochAtSlot preset lastSlot = epoch)
    (lastPlace : (lastSlot % preset.SLOTS_PER_EPOCH).toNat = preset.SLOTS_PER_EPOCH.toNat - 1)
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (committeeOk : getBeaconCommittee state lastSlot
      ((getCommitteeCountPerSlot state epoch).toNat - 1).toUInt64 = .ok committee)
    (active : validator ∈ getActiveValidatorIndices state epoch) :
    ∃ slot index committee, computeEpochAtSlot preset slot = epoch ∧
      index < getCommitteeCountPerSlot state epoch ∧
      getBeaconCommittee state slot index = .ok committee ∧ validator ∈ committee := by
  have perPos := UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot state epoch)
  -- Its checked cut gives the bound on the active validators times the committees.
  obtain ⟨active', shuffled, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  have indicesFit := getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk
  obtain ⟨seed, position, count, seedOk, positionEq, countEq, cut⟩ :=
    getBeaconCommittee_ok committeeOk
  rw [lastEpoch] at indicesFit seedOk positionEq countEq cut
  simp only [computeCommittee, bind_ok_iff] at cut
  obtain ⟨permuted, permutedOk, sliced⟩ := cut
  have bound := fits_of_shuffledCommittee sliced
  simp only [List.size_toArray] at bound
  have countLt := (getCommitteeCountPerSlot state epoch).toNat_lt
  rw [positionEq, lastPlace, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)] at bound
  -- The last position plus one is the count of committees of the epoch.
  have fits : (getActiveValidatorIndices state epoch).length *
      ((getCommitteeCountPerSlot state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) <
        2 ^ 64 := by
    simp only [UInt64.toNat_one] at perPos
    obtain ⟨s, hs⟩ : ∃ s, preset.SLOTS_PER_EPOCH.toNat = s + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
    obtain ⟨c, hc⟩ : ∃ c, (getCommitteeCountPerSlot state epoch).toNat = c + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos perPos).symm⟩
    rw [hs, hc, Nat.add_sub_cancel, Nat.add_sub_cancel] at bound
    rw [hs, hc]
    have same : s * (c + 1) + c + 1 = (c + 1) * (s + 1) := by
      rw [Nat.mul_comm s, Nat.mul_succ]
      omega
    rw [← same]
    exact bound
  -- So the active validators number below `2^64`, and the shuffle bounds them by `2^40`.
  have lengthLt : (getActiveValidatorIndices state epoch).length < 2 ^ 64 := by
    simp only [UInt64.toNat_one] at perPos
    have countPos : 1 ≤ (getCommitteeCountPerSlot state epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat := Nat.mul_pos perPos positive
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ countPos) fits
  have small := (computeShuffledPermutation_ok permutedOk).1
  simp only [List.size_toArray, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lengthLt] at small
  exact exists_mem_getBeaconCommittee indicesFit seedOk (by
    intro zero
    rw [zero] at positive
    simp at positive) slotsFit small fits active

namespace Store

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- **From PQ a read of an epoch's whole window holds the head state's active validators.**

A head state that lists the epoch's set holds it in its ring, so it is at most one epoch after it.

Each slot reads its committees in its shuffling source.

Each source and the head state agree on the epoch's committees with the head's checkpoint state.

That checkpoint state is the source of the epoch's first slot. -/
theorem ForwardReachableWith.mem_getCommitteesBetweenSlots_of_active_of_pq (pq : .pq ≤ fork)
    -- The anchor block is not after its state, and the anchor state holds its ring window.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    -- The store runs every handler with the real signature checks, which the rule runs.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    (window : RingWindow preset) (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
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
  have headFound := blockState_ok_iff.mp headOk
  obtain ⟨-, firstValue⟩ := computeStartSlotAtEpoch_ok_iff.mp firstOk
  have lastLt := last.toNat_lt
  -- A whole window has a slot, so an epoch has one.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mul_zero] at firstValue
      omega
    · exact positive
  have minOne : preset.MIN_SEED_LOOKAHEAD.toNat = 1 := by rw [window.1]; rfl
  have posU : 0 < preset.SLOTS_PER_EPOCH := UInt64.lt_iff_toNat_lt.mpr positive
  have epochOf : ∀ slot : Slot, (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := fun slot => by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  have firstEpoch : computeEpochAtSlot preset first = epoch :=
    computeEpochAtSlot_computeStartSlotAtEpoch posU firstOk
  have firstLast : first ≤ last := UInt64.le_iff_toNat_le.mpr (by omega)
  -- A slot of the window is in the epoch.
  have inWindowEpoch : ∀ slot : Slot, first ≤ slot → slot ≤ last →
      computeEpochAtSlot preset slot = epoch := fun slot low high => by
    apply UInt64.toNat_inj.mp
    have low := UInt64.le_iff_toNat_le.mp low
    have high := UInt64.le_iff_toNat_le.mp high
    rw [epochOf]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  -- The head state lists the epoch's set, so the epoch is in its ring window.
  have held : ∃ attestingSet, getAttestingSet headState pq epoch = .ok attestingSet := by
    unfold getActiveValidatorIndices at active
    simp only [pq, ↓reduceDIte] at active
    split at active
    · exact ⟨_, ‹_›⟩
    · simp at active
  have headWindow := ((reachable.ringHolds_of_blockState window anchorRing headFound) pq epoch).mp
    held
  -- So the head state is at most one epoch after the window's epoch.
  obtain ⟨near, headHigh⟩ := headWindow
  -- The source of the first slot is the head's checkpoint state of the epoch.
  obtain ⟨firstMembers, firstRead⟩ :=
    getSlotCommittee_ok_of_getCommitteesBetweenSlots read (UInt64.le_refl _) firstLast
  obtain ⟨checkpointState, firstSource, -⟩ :=
    exists_slotShufflingSource_of_getSlotCommittee pq firstRead
  obtain ⟨ancestor, base, ancestorOk, baseOk, firstCases⟩ := id firstSource
  have baseFound := blockState_ok_iff.mp baseOk
  rw [firstEpoch] at firstCases
  have target : store.getCheckpointBlock head epoch = .ok ancestor.root := by
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq]
    exact ⟨first, firstOk, ancestor, ancestorOk, rfl⟩
  have lookOk : lookaheadState config .bls base first = .ok checkpointState := by
    unfold lookaheadState
    rcases firstCases with ⟨notBehind, same⟩ | ⟨behind, start, startOk, processed⟩
    · rw [same]
      have ge := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notBehind)
      rw [getCurrentEpoch_toNat] at ge
      have : ¬ base.slot < first := by
        rw [UInt64.lt_iff_toNat_lt, firstValue]
        intro lt
        have := (Nat.le_div_iff_mul_le positive).mp ge
        omega
      simp [this, pure, Except.pure]
    · rw [firstOk, Except.ok.injEq] at startOk
      subst startOk
      have lt := UInt64.lt_iff_toNat_lt.mp behind
      rw [getCurrentEpoch_toNat] at lt
      have : base.slot < first := by
        rw [UInt64.lt_iff_toNat_lt, firstValue]
        exact (Nat.div_lt_iff_lt_mul positive).mp lt
      simp [this, processed, Except.mapError]
  -- The checkpoint state is in the epoch or later.
  have checkpointGe : epoch.toNat ≤ (getCurrentEpoch checkpointState).toNat := by
    rcases firstCases with ⟨notBehind, same⟩ | ⟨-, start, startOk, processed⟩
    · rw [same]
      exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notBehind)
    · rw [firstOk, Except.ok.injEq] at startOk
      subst startOk
      rw [getCurrentEpoch_toNat, (processSlots_slot processed).2, firstValue,
        Nat.mul_div_cancel _ positive]
  -- The head state and the checkpoint state agree on the epoch's committees and their count.
  have headKept : CommitteesKept epoch checkpointState headState ∧
      getCommitteeCountPerSlot headState epoch =
        getCommitteeCountPerSlot checkpointState epoch := by
    obtain ⟨headBlock, headBlockFound⟩ := reachable.known_of_blockState headFound
    by_cases atOrAfter : first ≤ headBlock.slot
    · obtain ⟨boundary, boundaryOk, run⟩ := reached.relation_of_checkpointPrefix RunKept
        RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
        (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
        anchorSlot (checkpoint := ⟨epoch, ancestor.root⟩) target headBlockFound firstOk
        atOrAfter baseFound headFound
      obtain rfl : boundary = checkpointState := Except.ok.inj (boundaryOk.symm.trans lookOk)
      exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
        (by omega) fun _ => RingApart.of_window window.1 window.2 (by omega) near
    · -- The head is before the epoch's start, so it is its own ancestor there.
      have self := getAncestor_of_le (store := store) (node := ⟨head, .pending⟩) headBlockFound
        (UInt64.le_of_lt (UInt64.not_le.mp atOrAfter))
      rw [self, Except.ok.injEq] at ancestorOk
      subst ancestorOk
      obtain rfl : base = headState := Option.some.inj (baseFound.symm.trans headFound)
      unfold lookaheadState at lookOk
      split at lookOk
      · have processed := mapError_ok_iff.mp lookOk
        have run := runKept_processSlots processed
        have atFirst : (getCurrentEpoch checkpointState).toNat = epoch.toNat := by
          rw [getCurrentEpoch_toNat, (processSlots_slot processed).2, firstValue,
            Nat.mul_div_cancel _ positive]
        have finalLe : epoch.toNat ≤ (getCurrentEpoch base).toNat +
            preset.MIN_SEED_LOOKAHEAD.toNat := by
          rw [minOne]
          exact headHigh
        obtain ⟨kept, count⟩ := run.committees_count finalLe
          (le_activityFixedEpoch maxLookahead (by omega)) (by omega)
          fun _ => RingApart.of_window window.1 window.2 (by omega) (by omega)
        exact ⟨fun slot index inEpoch => (kept slot index inEpoch).symm, count.symm⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at lookOk
        subst lookOk
        exact ⟨CommitteesKept.refl _ _, rfl⟩
  -- Each slot's source agrees with the checkpoint state too.
  have sourceKept : ∀ slot, first ≤ slot → slot ≤ last → ∀ shuffled,
      store.SlotShufflingSource config head slot shuffled →
      CommitteesKept epoch checkpointState shuffled ∧
        getCommitteeCountPerSlot shuffled epoch =
          getCommitteeCountPerSlot checkpointState epoch := fun slot low high shuffled source =>
    reached.committeesKept_of_slotShufflingSource_of_lookahead anchorSlot window maxLookahead
      (by omega) (checkpoint := ⟨epoch, ancestor.root⟩) target (inWindowEpoch slot low high)
      baseFound firstOk lookOk source
  -- The last slot of the epoch reads its last committee, in its source and so in the head state.
  have lastEpoch := inWindowEpoch last firstLast (UInt64.le_refl _)
  have lastPlace : (last % preset.SLOTS_PER_EPOCH).toNat = preset.SLOTS_PER_EPOCH.toNat - 1 := by
    rw [UInt64.toNat_mod]
    have : last.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
        (preset.SLOTS_PER_EPOCH.toNat - 1) := by omega
    rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by
    rw [Nat.succ_mul]
    omega
  obtain ⟨lastMembers, lastRead⟩ :=
    getSlotCommittee_ok_of_getCommitteesBetweenSlots read firstLast (UInt64.le_refl _)
  obtain ⟨lastShuffled, lastSource, -⟩ := exists_slotShufflingSource_of_getSlotCommittee pq lastRead
  obtain ⟨lastKept, lastCount⟩ :=
    sourceKept last firstLast (UInt64.le_refl _) lastShuffled lastSource
  rw [getSlotCommittee_eq_of_source pq lastSource] at lastRead
  obtain ⟨count, countOk, folded⟩ := bind_ok_iff.mp lastRead
  obtain rfl := getCommitteeCountPerSlotChecked_ok (mapError_ok_iff.mp countOk)
  rw [lastEpoch] at folded
  have perPos := UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot lastShuffled epoch)
  simp only [UInt64.toNat_one] at perPos
  obtain ⟨lastCommittee, lastCommitteeOk⟩ := foldlM_forall_of_ok
    (P := fun index : Nat => ∃ committee, getBeaconCommittee lastShuffled last
      index.toUInt64 = .ok committee)
    (fun _ _ _ stepOk => by
      obtain ⟨committee, committeeOk, -⟩ := bind_ok_iff.mp stepOk
      exact ⟨committee, mapError_ok_iff.mp committeeOk⟩)
    _ _ _ folded ((getCommitteeCountPerSlot lastShuffled epoch).toNat - 1)
    (List.mem_range.mpr (by omega))
  rw [lastKept last _ lastEpoch, ← headKept.1 last _ lastEpoch, lastCount, ← headKept.2]
    at lastCommitteeOk
  -- The committees of the head state hold the validator, at a slot of the epoch.
  obtain ⟨slot, index, committee, slotEpoch, below, committeeOk, member⟩ :=
    exists_mem_getBeaconCommittee_of_last positive lastEpoch lastPlace slotsFit lastCommitteeOk
      active
  have slotNat := congrArg UInt64.toNat slotEpoch
  rw [epochOf] at slotNat
  have low : first ≤ slot := by
    rw [UInt64.le_iff_toNat_le, firstValue, ← slotNat]
    exact Nat.div_mul_le_self _ _
  have high : slot ≤ last := by
    rw [UInt64.le_iff_toNat_le]
    have := Nat.lt_mul_of_div_lt
      (Nat.lt_succ_self (slot.toNat / preset.SLOTS_PER_EPOCH.toNat)) positive
    rw [slotNat, Nat.succ_mul] at this
    omega
  -- That slot's source reads the same committee, so the window holds the validator.
  obtain ⟨members, membersOk⟩ := getSlotCommittee_ok_of_getCommitteesBetweenSlots read low high
  obtain ⟨shuffled, source, -⟩ := exists_slotShufflingSource_of_getSlotCommittee pq membersOk
  obtain ⟨kept, sameCount⟩ := sourceKept slot low high shuffled source
  have inMembers := mem_getSlotCommittee_of_pq pq membersOk source
    (by rw [slotEpoch, sameCount, ← headKept.2]; exact below)
    (by rw [kept slot index slotEpoch, ← headKept.1 slot index slotEpoch]; exact committeeOk)
    member
  exact (mem_getCommitteesBetweenSlots_iff read validator).mpr
    ⟨slot, low, high, members, membersOk, inMembers⟩

end Store

end EthLib.Consensus
