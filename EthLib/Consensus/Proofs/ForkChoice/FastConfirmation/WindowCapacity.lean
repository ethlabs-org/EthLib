module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
public import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads
import Batteries.Data.UInt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From PQ, how many members a window of a store reads

`getSlotCommittee` reads every committee of a slot from one state, the slot's shuffling source.

So its members are among the `slotCommitteeMembers` of that state.

Take that state's active indices of the slot's epoch, cut over the epoch's slots.

`size_slotCommitteeMembers_le_ceil` bounds the members by that amount.

On mainnet that is 256 under a size condition.

It suffices that the state's set has at most `CORE_SIZE` core and `ORBIT_SIZE` orbit members.

A window of slots reads at most the sum over its slots.

No other state's sets enter:

each slot is bounded in its own shuffling source.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset fork}

/-- The committees of an epoch are at most its active validators, or one for each slot. -/
private theorem count_mul_slots_le (preset : Preset) (active : UInt64) :
    (committeeCountOf preset active).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      max preset.SLOTS_PER_EPOCH.toNat active.toNat := by
  have bound : (committeeCountOf preset active).toNat ≤
      max 1 (active.toNat / preset.SLOTS_PER_EPOCH.toNat) := by
    have cut := Nat.div_le_self (active.toNat / preset.SLOTS_PER_EPOCH.toNat)
      preset.TARGET_COMMITTEE_SIZE.toNat
    rw [committeeCountOf, UInt64.toNat_max, UInt64.toNat_min, UInt64.toNat_div, UInt64.toNat_div,
      show (1 : UInt64).toNat = 1 from rfl]
    omega
  refine (Nat.mul_le_mul_right _ bound).trans ?_
  rcases max_choice 1 (active.toNat / preset.SLOTS_PER_EPOCH.toNat) with one | many
  · rw [one, Nat.one_mul]
    exact le_max_left _ _
  · rw [many]
    exact (Nat.div_mul_le_self _ _).trans (le_max_right _ _)

/-- A slot whose first committee reads has a shuffle of its epoch, even if the committee is empty.

An empty first committee means fewer active validators than committees in the epoch. -/
private theorem shuffle_ok_of_first_read
    -- The shuffle runs at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- An epoch has at most `2 ^ 40` slots.
    (slots : preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 40)
    {state : BeaconState preset fork} {slot : Slot}
    -- The first committee of the slot reads.
    {committee : Array ValidatorIndex} (read : getBeaconCommittee state slot 0 = .ok committee) :
    -- The shuffle of the epoch has a value.
    ∃ active shuffled,
      attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled) := by
  -- A committee with a member read the shuffle.
  by_cases nonempty : 0 < committee.size
  · exact attesterShuffle_ok_of_getBeaconCommittee read nonempty
  obtain ⟨checked, fits, seed, seedOk, -, -, -⟩ := getBeaconCommittee_eq_ok_iff.mp read
  -- With more than `2 ^ 40` active validators, the first committee has a member.
  have few :
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length ≤ 2 ^ 40 := by
    by_contra big
    apply nonempty
    obtain ⟨_, position, count, -, -, countEq, cut⟩ := getBeaconCommittee_ok read
    have whole := count_mul_slots_le preset
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length.toUInt64
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits, ← Nat.toUInt64_eq] at whole
    have one := UInt64.le_iff_toNat_le.mp
      (one_le_getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
    have slotsPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => preset.SLOTS_PER_EPOCH_ne_zero (UInt64.toNat_inj.mp zero)
    have countPos : 0 < count.toNat := by
      rw [countEq]
      exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one one) slotsPos
    have enough : count.toNat ≤
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length := by
      rw [countEq]
      change (committeeCountOf preset _).toNat * _ ≤ _
      omega
    rw [size_of_computeCommittee cut, Shuffle.committeeSize, List.size_toArray]
    generalize (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length = n at *
    have step : n * position.toNat / count.toNat + 1 ≤ n * (position.toNat + 1) / count.toNat := by
      rw [← Nat.add_div_right _ countPos]
      exact Nat.div_le_div_right (by rw [Nat.mul_succ]; omega)
    omega
  -- So the shuffle is within its two limits, on the count and on the rounds.
  have sizeFits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size <
      2 ^ 64 := by simpa using fits
  have countNat := UInt64.toNat_ofNat_of_lt' sizeFits
  have permuted := computeShuffledPermutation_eq (preset := preset) (seed := seed)
    (count :=
      UInt64.ofNat (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size)
    (by rw [countNat]; exact .inr (by simpa using few)) rounds
  refine ⟨(getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray,
    Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed
      (UInt64.ofNat
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size).toNat,
    ?_⟩
  simp only [attesterShuffle, seedOk, checked, liftArith, bind, Except.bind, Except.mapError,
    Base.Uint64.ofNatChecked_of_lt sizeFits, Nat.toUInt64_eq, permuted, pure, Except.pure]

/-- Within the shuffle's limits, the members of a slot read when each of its committees does.

An empty committee reads no shuffle, but the members of the slot always do.

So the claim fails above 256 rounds, for a state without active validators. -/
theorem slotCommitteeMembers_ok_of_reads
    -- The shuffle runs at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- An epoch has at most `2 ^ 40` slots.
    (slots : preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 40)
    {state : BeaconState preset fork} {slot : Slot}
    -- Each committee of the slot reads.
    (each : ∀ index ∈ List.range
      (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat,
      ∃ committee, getBeaconCommittee state slot index.toUInt64 = .ok committee) :
    -- The members of the slot read.
    ∃ arr, slotCommitteeMembers state slot = .ok arr := by
  have one := UInt64.le_iff_toNat_le.mp
    (one_le_getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
  obtain ⟨_, first⟩ := each 0 (List.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one one))
  obtain ⟨_, _, shuffleOk⟩ := shuffle_ok_of_first_read rounds slots first
  rw [slotCommitteeMembers_eq_of_attesterShuffle shuffleOk]
  refine foldlM_exists_ok_of_invariant (P := fun _ => True) (fun acc index inside _ => ?_) _ trivial
  obtain ⟨committee, read⟩ := each index inside
  exact ⟨acc ++ committee, by simp [read, bind, Except.bind, pure, Except.pure], trivial⟩

/-- Take the members that a store reads for a slot.

From PQ there are none, or they are among the members of the slot's committees.

Those committees come from the shuffling source of the slot, and their read then succeeds.

When every committee is empty, the store reads no shuffle, so the shuffle may fail.

`Store.getSlotCommittee_subset_slotCommitteeMembers_of_preset` rules that out on mainnet. -/
theorem Store.getSlotCommittee_subset_slotCommitteeMembers {head : Root} {slot : Slot}
    {members : Std.TreeSet ValidatorIndex} (pq : .pq ≤ fork)
    (computed : store.getSlotCommittee config head slot = .ok members) :
    ∃ shuffled, store.SlotShufflingSource config head slot shuffled ∧
      ((∀ v, v ∉ members) ∨
        ∃ arr, slotCommitteeMembers shuffled slot = .ok arr ∧ ∀ v ∈ members, v ∈ arr) := by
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
      (∀ v, v ∉ members) ∨
        ∃ arr, slotCommitteeMembers shuffled slot = .ok arr ∧ ∀ v ∈ members, v ∈ arr := by
    intro shuffled count countOk folded
    obtain rfl := getCommitteeCountPerSlotChecked_ok (mapError_ok_iff.mp countOk)
    by_cases seated : ∃ index ∈ List.range
        (getCommitteeCountPerSlot shuffled (computeEpochAtSlot preset slot)).toNat,
        ∃ committee, getBeaconCommittee shuffled slot index.toUInt64 = .ok committee ∧
          0 < committee.size
    swap
    · -- No committee has a member, so the fold inserts none.
      refine .inl (foldlM_ok_invariant_of_mem
        (P := fun acc : Std.TreeSet ValidatorIndex => ∀ w, w ∉ acc)
        (fun acc index next inside before stepOk => ?_)
        (fun _ => Std.TreeSet.not_mem_emptyc) folded)
      obtain ⟨committee, read, done⟩ := bind_ok_iff.mp stepOk
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      intro w member
      rcases mem_array_foldl_insert.mp member with old | new
      · exact before w old
      · exact seated ⟨index, inside, committee, mapError_ok_iff.mp read,
          Array.size_pos_of_mem new⟩
    -- A committee with a member read the shuffle of the epoch.
    obtain ⟨_, -, _, seatedOk, nonempty⟩ := seated
    obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee seatedOk nonempty
    -- Every committee of the slot reads.
    have each := foldlM_forall_of_ok
      (P := fun index : Nat =>
        ∃ committee, getBeaconCommittee shuffled slot index.toUInt64 = .ok committee)
      (fun _ _ _ stepOk => by
        obtain ⟨committee, read, -⟩ := bind_ok_iff.mp stepOk
        exact ⟨committee, mapError_ok_iff.mp read⟩)
      _ _ _ folded
    obtain ⟨arr, arrOk⟩ : ∃ arr, slotCommitteeMembers shuffled slot = .ok arr := by
      rw [slotCommitteeMembers_eq_of_attesterShuffle shuffleOk]
      refine foldlM_exists_ok_of_invariant (P := fun _ => True) (fun acc index inside _ => ?_) _
        trivial
      obtain ⟨committee, read⟩ := each index inside
      exact ⟨acc ++ committee, by simp [read, bind, Except.bind, pure, Except.pure], trivial⟩
    refine .inr ⟨arr, arrOk, ?_⟩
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
    exact ⟨shuffled, ⟨ancestor, source, ancestorOk, stateOk,
      .inr ⟨behind, start, mapError_ok_iff.mp startOk, mapError_ok_iff.mp processed⟩⟩,
      fold shuffled count countOk folded⟩
  · rename_i notBehind
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at branch
    obtain ⟨shuffled, rfl, count, countOk, folded⟩ := branch
    exact ⟨source, ⟨ancestor, source, ancestorOk, stateOk, .inl ⟨notBehind, rfl⟩⟩,
      fold source count countOk folded⟩

/-- For a preset within the shuffle's limits, the members that a store reads are of the committees.

This is `Store.getSlotCommittee_subset_slotCommitteeMembers` without its empty case.

There the committees have no member, and the shuffle still succeeds.

Mainnet and minimal meet both limits, so a caller there needs no further premise. -/
theorem Store.getSlotCommittee_subset_slotCommitteeMembers_of_preset
    -- The shuffle runs at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- An epoch has at most `2 ^ 40` slots.
    (slots : preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 40)
    {head : Root} {slot : Slot} {members : Std.TreeSet ValidatorIndex}
    -- The fork is PQ or later, and the store reads the members of the slot.
    (pq : .pq ≤ fork) (computed : store.getSlotCommittee config head slot = .ok members) :
    -- The slot has a shuffling source, whose committees read, and each member is in one of them.
    ∃ shuffled arr, store.SlotShufflingSource config head slot shuffled ∧
      slotCommitteeMembers shuffled slot = .ok arr ∧ ∀ v ∈ members, v ∈ arr := by
  obtain ⟨shuffled, source, none | ⟨arr, arrOk, sub⟩⟩ :=
    Store.getSlotCommittee_subset_slotCommitteeMembers pq computed
  · rw [Store.getSlotCommittee_eq_of_source pq source] at computed
    obtain ⟨count, countOk, folded⟩ := bind_ok_iff.mp computed
    obtain rfl := getCommitteeCountPerSlotChecked_ok (mapError_ok_iff.mp countOk)
    have each := foldlM_forall_of_ok
      (P := fun index : Nat =>
        ∃ committee, getBeaconCommittee shuffled slot index.toUInt64 = .ok committee)
      (fun _ _ _ stepOk => by
        obtain ⟨committee, read, -⟩ := bind_ok_iff.mp stepOk
        exact ⟨committee, mapError_ok_iff.mp read⟩)
      _ _ _ folded
    obtain ⟨arr, arrOk⟩ := slotCommitteeMembers_ok_of_reads rounds slots each
    exact ⟨shuffled, arr, source, arrOk, fun v member => absurd member (none v)⟩
  · exact ⟨shuffled, arr, source, arrOk, sub⟩

/-- Take a slot and its shuffling source.

From PQ, a store reads at most a slot's share of the source's active indices:

their count over the epoch's slots, rounded up. -/
theorem Store.card_getSlotCommittee_le {head : Root} {slot : Slot}
    {members : Std.TreeSet ValidatorIndex} (pq : .pq ≤ fork)
    (computed : store.getSlotCommittee config head slot = .ok members) :
    ∃ shuffled, store.SlotShufflingSource config head slot shuffled ∧
      members.toList.toFinset.card ≤
        ((getActiveValidatorIndices shuffled (computeEpochAtSlot preset slot)).length +
          (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨shuffled, source, none | ⟨arr, arrOk, sub⟩⟩ :=
    Store.getSlotCommittee_subset_slotCommitteeMembers pq computed
  · refine ⟨shuffled, source, ?_⟩
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun v member =>
      none v (Std.TreeSet.mem_toList.mp (List.mem_toFinset.mp member)))]
    exact Nat.zero_le _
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

/-- Take a state whose sets keep their sizes.

It reads at most a slot's share of `CORE_SIZE + ORBIT_SIZE` for the committees of a slot. -/
theorem size_slotCommitteeMembers_le_share {state : BeaconState preset fork} {slot : Slot}
    {arr : Array ValidatorIndex} (pq : .pq ≤ fork) (sized : AttestingSetsSized config state)
    (found : slotCommitteeMembers state slot = .ok arr) :
    arr.size ≤ (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat := by
  cases read : getAttestingSet state pq (computeEpochAtSlot preset slot) with
  | ok set =>
    obtain ⟨core, orbit⟩ := sized pq _ set read
    exact (size_slotCommitteeMembers_le_of_attestingSet pq read found).trans
      (Nat.div_le_div_right (by omega))
  | error _ =>
    -- No set is read, so there are no active indices to cut.
    have bound := size_slotCommitteeMembers_le_ceil found
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, read, List.length_nil,
      Nat.zero_add] at bound
    exact bound.trans (Nat.div_le_div_right (by omega))

/-- Take a store whose held block states keep their sets within the sizes.

From PQ it reads at most a slot's share of `CORE_SIZE + ORBIT_SIZE` for a slot:

256 on mainnet.

Each slot's shuffling source is a held block state.

Or it is one processed forward (`AttestingSetsSized.of_processSlots`). -/
theorem Store.card_getSlotCommittee_le_of_sized {head : Root} {slot : Slot}
    {members : Std.TreeSet ValidatorIndex} (pq : .pq ≤ fork)
    (heldSized : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state → AttestingSetsSized config state)
    (computed : store.getSlotCommittee config head slot = .ok members) :
    members.toList.toFinset.card ≤ (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨shuffled, ⟨ancestor, base, -, baseOk, cases⟩, none | ⟨arr, arrOk, sub⟩⟩ :=
    Store.getSlotCommittee_subset_slotCommitteeMembers pq computed
  · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun v member =>
      none v (Std.TreeSet.mem_toList.mp (List.mem_toFinset.mp member)))]
    exact Nat.zero_le _
  have baseSized := heldSized (Store.blockState_ok_iff.mp baseOk)
  have sized : AttestingSetsSized config shuffled := by
    rcases cases with ⟨-, rfl⟩ | ⟨-, start, -, processed⟩
    · exact baseSized
    · exact baseSized.of_processSlots processed
  refine le_trans ?_ (size_slotCommitteeMembers_le_share pq sized arrOk)
  calc members.toList.toFinset.card ≤ arr.toList.toFinset.card :=
        Finset.card_le_card fun v member => List.mem_toFinset.mpr (Array.mem_toList_iff.mpr
          (sub v (Std.TreeSet.mem_toList.mp (List.mem_toFinset.mp member))))
    _ ≤ arr.toList.length := List.toFinset_card_le _
    _ = arr.size := Array.length_toList

/-- On mainnet that share is 256. -/
theorem mainnet_slotShare : (Config.mainnet.CORE_SIZE.toNat + Config.mainnet.ORBIT_SIZE.toNat +
    (Preset.mainnet.SLOTS_PER_EPOCH.toNat - 1)) / Preset.mainnet.SLOTS_PER_EPOCH.toNat = 256 := by
  decide

/-- Take a reachable store whose anchor keeps its sets within the sizes.

Its held block states do too:

each follows from the anchor by a run (`Run.attestingSetsSized`). -/
theorem Store.Reachable.attestingSetsSized_of_blockState {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Each known block other than the anchor has the state that its transition gives.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each held block state is before the start of the next consensus fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The attesting sets of the anchor state are within the sizes.
    (anchorSized : AttestingSetsSized config anchorState)
    -- The store holds the block state `state` at `root`.
    ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄ (held : store.blockStates[root]? = some state) :
    -- The attesting sets of `state` are within the sizes.
    AttestingSetsSized config state :=
  (reachable.nonempty_run_of_blockState imported early held).some.attestingSetsSized anchorSized

/-- For a store of the last fork, such as PQ, no upgrade is ever due.

So its held block states are sized whenever its anchor is.

An anchor that a run reaches from before PQ is sized (`Run.attestingSetsSized_of_lt`).

It is sized because that run's upgrade to PQ writes sized sets (`upgradeToIzar1880_sized`). -/
theorem Store.Reachable.attestingSetsSized_of_blockState_of_last {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Each known block other than the anchor has the state that its transition gives.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- No consensus fork follows this one.
    (last : config.nextConsensusFork fork = none)
    -- The attesting sets of the anchor state are within the sizes.
    (anchorSized : AttestingSetsSized config anchorState)
    -- The store holds the block state `state` at `root`.
    ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄ (held : store.blockStates[root]? = some state) :
    -- The attesting sets of `state` are within the sizes.
    AttestingSetsSized config state :=
  reachable.attestingSetsSized_of_blockState imported
    (fun next scheduled => by rw [last] at scheduled; cases scheduled) anchorSized held

end EthLib.Consensus
