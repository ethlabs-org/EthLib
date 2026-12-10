module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From PQ, how many members a window of a store reads

`getSlotCommittee` reads every committee of a slot from one state, the slot's shuffling source. So
its members are among the `slotCommitteeMembers` of that state, which
`size_slotCommitteeMembers_le_ceil` bounds by that state's active indices of the slot's epoch, cut
over the epoch's slots. On mainnet that is 256 when the state's set has at most `CORE_SIZE` core and
`ORBIT_SIZE` orbit members.

A window of slots reads at most the sum over its slots. No other state's sets enter: each slot is
bounded in its own shuffling source (lane E, r932).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset fork}

/-- From PQ, the members that a store reads for a slot are among the members of the slot's
committees in its shuffling source, and that read succeeds. -/
theorem Store.getSlotCommittee_subset_slotCommitteeMembers {head : Root} {slot : Slot}
    {members : Std.TreeSet ValidatorIndex} (pq : .pq ≤ fork)
    (computed : store.getSlotCommittee config head slot = .ok members) :
    ∃ shuffled arr, store.SlotShufflingSource config head slot shuffled ∧
      slotCommitteeMembers shuffled slot = .ok arr ∧ ∀ v ∈ members, v ∈ arr := by
  unfold Store.getSlotCommittee at computed
  simp only [pq, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨ancestor, ancestorOk, source, stateOk, branch⟩ := computed
  -- In a state that reads the count, a fold that succeeds reads every committee of the slot.
  have fold : ∀ shuffled : BeaconState preset fork, ∀ count : UInt64,
      (getCommitteeCountPerSlotChecked shuffled (computeEpochAtSlot preset slot)).mapError
        ForkChoiceError.accessor = .ok count →
      List.foldlM (fun (participants : Std.TreeSet ValidatorIndex) (index : Nat) => do
          let committee ← (getBeaconCommittee shuffled slot index.toUInt64).mapError
            ForkChoiceError.accessor
          pure (Array.foldl (fun x1 x2 => x1.insert x2) participants committee))
        ∅ (List.range count.toNat) = (.ok members : Except ForkChoiceError _) →
      ∃ arr, slotCommitteeMembers shuffled slot = .ok arr ∧ ∀ v ∈ members, v ∈ arr := by
    intro shuffled count countOk folded
    obtain rfl := getCommitteeCountPerSlotChecked_ok (mapError_ok_iff.mp countOk)
    -- Every committee of the slot reads.
    have each := foldlM_forall_of_ok
      (P := fun index : Nat =>
        ∃ committee, getBeaconCommittee shuffled slot index.toUInt64 = .ok committee)
      (fun _ _ _ stepOk => by
        obtain ⟨committee, read, -⟩ := bind_ok_iff.mp stepOk
        exact ⟨committee, mapError_ok_iff.mp read⟩)
      _ _ _ folded
    obtain ⟨arr, arrOk⟩ : ∃ arr, slotCommitteeMembers shuffled slot = .ok arr := by
      rw [slotCommitteeMembers_eq]
      refine foldlM_exists_ok_of_invariant (P := fun _ => True) (fun acc index inside _ => ?_) _
        trivial
      obtain ⟨committee, read⟩ := each index inside
      exact ⟨acc ++ committee, by simp [read, bind, Except.bind, pure, Except.pure], trivial⟩
    refine ⟨arr, arrOk, ?_⟩
    -- Each member came from a committee of the slot with an index below the count.
    refine foldlM_ok_invariant_of_mem
      (P := fun acc : Std.TreeSet ValidatorIndex => ∀ w ∈ acc, w ∈ arr)
      (fun acc index next inside before stepOk => ?_)
      (fun _ member => absurd member Std.TreeSet.not_mem_emptyc) folded
    obtain ⟨committee, read, done⟩ := bind_ok_iff.mp stepOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    intro w member
    rcases mem_array_foldl_insert.mp member with old | new
    · exact before w old
    · exact (mem_slotCommitteeMembers arrOk).mpr
        ⟨index, List.mem_range.mp inside, committee, mapError_ok_iff.mp read, new⟩
  split at branch
  · rename_i behind
    simp only [bind_ok_iff] at branch
    obtain ⟨start, startOk, shuffled, processed, count, countOk, folded⟩ := branch
    obtain ⟨arr, arrOk, sub⟩ := fold shuffled count countOk folded
    exact ⟨shuffled, arr, ⟨ancestor, source, ancestorOk, stateOk,
      .inr ⟨behind, start, mapError_ok_iff.mp startOk, mapError_ok_iff.mp processed⟩⟩, arrOk, sub⟩
  · rename_i notBehind
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at branch
    obtain ⟨shuffled, rfl, count, countOk, folded⟩ := branch
    obtain ⟨arr, arrOk, sub⟩ := fold source count countOk folded
    exact ⟨source, arr, ⟨ancestor, source, ancestorOk, stateOk, .inl ⟨notBehind, rfl⟩⟩, arrOk,
      sub⟩

/-- From PQ, a store reads at most a slot's share of its shuffling source's active indices for a
slot: their count over the epoch's slots, rounded up. -/
theorem Store.card_getSlotCommittee_le {head : Root} {slot : Slot}
    {members : Std.TreeSet ValidatorIndex} (pq : .pq ≤ fork)
    (computed : store.getSlotCommittee config head slot = .ok members) :
    ∃ shuffled, store.SlotShufflingSource config head slot shuffled ∧
      members.toList.toFinset.card ≤
        ((getActiveValidatorIndices shuffled (computeEpochAtSlot preset slot)).length +
          (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨shuffled, arr, source, arrOk, sub⟩ :=
    Store.getSlotCommittee_subset_slotCommitteeMembers pq computed
  refine ⟨shuffled, source, le_trans ?_ (size_slotCommitteeMembers_le_ceil arrOk)⟩
  calc members.toList.toFinset.card ≤ arr.toList.toFinset.card :=
        Finset.card_le_card fun v member => List.mem_toFinset.mpr (Array.mem_toList_iff.mpr
          (sub v (Std.TreeSet.mem_toList.mp (List.mem_toFinset.mp member))))
    _ ≤ arr.toList.length := List.toFinset_card_le _
    _ = arr.size := Array.length_toList

/-- A window whose slots each read at most `k` members reads at most `k` per slot. -/
theorem Store.card_getCommitteesBetweenSlots_le {head : Root} {first finish : Slot}
    {members : Std.TreeSet ValidatorIndex} {k : ℕ}
    (perSlot : ∀ slot, first ≤ slot → slot ≤ finish → ∀ committee,
      store.getSlotCommittee config head slot = .ok committee → committee.toList.toFinset.card ≤ k)
    (read : store.getCommitteesBetweenSlots config head first finish = .ok members) :
    members.toList.toFinset.card ≤ k * (finish.toNat + 1 - first.toNat) := by
  classical
  -- The slots of the window, as offsets from its first slot.
  set slots := (Finset.range (finish.toNat + 1 - first.toNat)).image
    (fun offset : ℕ => first + offset.toUInt64) with slotsEq
  -- The members that a slot reads, or none when its read fails.
  let ofSlot := fun slot : Slot =>
    match store.getSlotCommittee config head slot with
    | .ok committee => committee.toList.toFinset
    | .error _ => (∅ : Finset ValidatorIndex)
  have cover : members.toList.toFinset ⊆ slots.biUnion ofSlot := by
    intro v member
    obtain ⟨slot, low, high, committee, committeeOk, inCommittee⟩ :=
      (Store.mem_getCommitteesBetweenSlots_iff read v).mp
        (Std.TreeSet.mem_toList.mp (List.mem_toFinset.mp member))
    refine Finset.mem_biUnion.mpr
      ⟨slot, Finset.mem_image.mpr ⟨slot.toNat - first.toNat, ?_, ?_⟩, ?_⟩
    · rw [UInt64.le_iff_toNat_le] at low high
      exact Finset.mem_range.mpr (by omega)
    · rw [UInt64.le_iff_toNat_le] at low
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) slot.toNat_lt),
        Nat.add_sub_cancel' low, Nat.mod_eq_of_lt slot.toNat_lt]
    · simp only [ofSlot, committeeOk]
      exact List.mem_toFinset.mpr (Std.TreeSet.mem_toList.mpr inCommittee)
  have each : ∀ slot ∈ slots, (ofSlot slot).card ≤ k := by
    intro slot inside
    obtain ⟨offset, inRange, rfl⟩ := Finset.mem_image.mp inside
    have bound := Finset.mem_range.mp inRange
    -- The slot lies in the window, as no offset overflows past its end.
    have fits : first.toNat + offset < 2 ^ 64 := by
      have := finish.toNat_lt
      omega
    have value : (first + offset.toUInt64).toNat = first.toNat + offset := by
      rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64), Nat.mod_eq_of_lt fits]
    have low : first ≤ first + offset.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, value]
      omega
    have high : first + offset.toUInt64 ≤ finish := by
      rw [UInt64.le_iff_toNat_le, value]
      omega
    simp only [ofSlot]
    split
    · rename_i committee committeeOk
      exact perSlot _ low high committee committeeOk
    · simp
  calc members.toList.toFinset.card ≤ (slots.biUnion ofSlot).card := Finset.card_le_card cover
    _ ≤ ∑ slot ∈ slots, (ofSlot slot).card := Finset.card_biUnion_le
    _ ≤ ∑ _slot ∈ slots, k := Finset.sum_le_sum each
    _ = slots.card * k := by simp
    _ ≤ (finish.toNat + 1 - first.toNat) * k :=
        Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by simp))
    _ = k * (finish.toNat + 1 - first.toNat) := Nat.mul_comm _ _

end EthLib.Consensus
