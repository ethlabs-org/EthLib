module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
public import EthLib.Consensus.Proofs.ForkChoice.RingStore
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetCount
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads

/-!
# Proofs: the target count of the rule, from PQ

From PQ the committees of a slot come from its shuffling source, and only the core counts.

So the bounds here read the core, and the store is one built from its anchor.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset fork}

/-- A validator active in the pulled-up state is active in a head state at most one epoch behind.

From PQ, `not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp_of_pq` covers a head further behind.

It places the validators active in the pulled-up state directly, without the head state. -/
theorem mem_getActiveValidatorIndices_of_getPulledUpHeadState_of_le_add_one {head : Root}
    {headState state : BeaconState preset fork} {epoch : Epoch}
    -- The least seed lookahead is one epoch, the longest is longer, and the ring has three slots.
    (window : RingWindow preset)
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The store holds `headState` as the state of the head block.
    (headStateOk : store.blockState head = .ok headState)
    -- The store's current epoch is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- The store's epoch is at most one epoch after the head state's.
    (near : epoch.toNat ≤ (getCurrentEpoch headState).toNat + 1)
    {v : ValidatorIndex}
    -- The validator is active in `state` at the current epoch of `state`.
    (active : v ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    -- The validator is active in the head state at that same epoch.
    v ∈ getActiveValidatorIndices headState (getCurrentEpoch state) := by
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := window.seedRoom
    omega
  simp only [getPulledUpHeadState, headStateOk, epochOk, bind, Except.bind] at stateOk
  split at stateOk
  · rename_i behind
    obtain ⟨first, firstOk, processed⟩ := bind_ok_iff.mp stateOk
    have firstOk := mapError_ok_iff.mp firstOk
    have processed := mapError_ok_iff.mp processed
    have kept := runKept_processSlots processed
    have le : (getCurrentEpoch state).toNat ≤ epoch.toNat := by
      have value := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
      rw [getCurrentEpoch_toNat, (processSlots_slot processed).2, value]
      rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
      · rw [zero, Nat.div_zero]
        exact Nat.zero_le _
      · rw [Nat.mul_div_cancel _ positive]
    rw [← (kept.activeIndices (le_activityFixedEpoch maxLookahead (by omega))
      fun _ => RingApart.of_window window.1 window.2 (by omega) (by omega)).1]
    exact active
  · cases Except.ok.inj stateOk
    exact active

/-- Each validator active in a reference state is in exactly one of two adjacent reads.

Each shuffling source of the epoch must keep the committees of the reference state. -/
private theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_sources
    -- From PQ the rule reads each slot in its shuffling source.
    (pq : .pq ≤ fork)
    {head : Root} {reference : BeaconState preset fork}
    {slot epochStart lastSlot epochEnd : Slot} {earlier later : Std.TreeSet ValidatorIndex}
    -- The attesting sets of the reference state hold distinct indices of its registry.
    (nodup : AttestingSetsNodup reference) (inRange : AttestingSetsInRange reference)
    -- Its registry is within the limit.
    (within : reference.RegistryWithinLimit)
    -- The committee products of that registry fit in 64 bits.
    (committeeRoom : reference.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch of `slot` starts at `epochStart`.
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The epoch ends at `epochEnd`.
    (endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The members of the committees before `slot` are `earlier`.
    (earlierOk : store.getCommitteesBetweenSlots config head epochStart lastSlot = .ok earlier)
    -- The members of the committees from `slot` on are `later`.
    (laterOk : store.getCommitteesBetweenSlots config head slot epochEnd = .ok later)
    -- Each shuffling source of the epoch has the committees of the reference state.
    (kept : ∀ s shuffled, computeEpochAtSlot preset s = computeEpochAtSlot preset slot →
      store.SlotShufflingSource config head s shuffled →
      CommitteesKept (computeEpochAtSlot preset slot) reference shuffled ∧
        getCommitteeCountPerSlot shuffled (computeEpochAtSlot preset slot) =
          getCommitteeCountPerSlot reference (computeEpochAtSlot preset slot))
    {v : ValidatorIndex}
    -- The validator is active in the reference state.
    (active : v ∈ getActiveValidatorIndices reference (computeEpochAtSlot preset slot)) :
    -- It is outside the earlier committees exactly when it is in the later ones.
    v ∉ earlier ↔ v ∈ later := by
  have lastNat := subChecked_ok_iff.mp lastOk
  simp only [UInt64.toNat_one] at lastNat
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have positive := slotsPerEpoch_pos_of_add_one_eq startOk endNat
  have endEpoch := computeEpochAtSlot_of_add_one_eq startOk endNat
  have startEpoch := computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  have startLe := (computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr positive) startOk).1
  constructor
  · intro outside
    obtain ⟨after, afterOk, -⟩ := bind_ok_iff.mp laterOk
    obtain ⟨whole, wholeOk⟩ := Store.getCommitteesBetweenSlots_ok_of_slots (first := epochStart)
      (mapError_ok_iff.mp afterOk) fun s atLeast atMost => by
        by_cases inside : s ≤ lastSlot
        · exact Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots earlierOk atLeast inside
        · have past := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp inside)
          exact Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots laterOk
            (UInt64.le_iff_toNat_le.mpr (by omega)) atMost
    obtain ⟨s, atLeast, atMost, committee, committeeOk, inCommittee⟩ :=
      (Store.mem_getCommitteesBetweenSlots_iff wholeOk v).mp
        (Store.mem_getCommitteesBetweenSlots_of_active_of_sources pq positive wholeOk
          startNat.le (by rw [Nat.succ_mul]; omega) kept active)
    by_cases inside : s ≤ lastSlot
    · exact absurd ((Store.mem_getCommitteesBetweenSlots_iff earlierOk v).mpr
        ⟨s, atLeast, inside, committee, committeeOk, inCommittee⟩) outside
    · have past := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp inside)
      exact (Store.mem_getCommitteesBetweenSlots_iff laterOk v).mpr
        ⟨s, UInt64.le_iff_toNat_le.mpr (by omega), atMost, committee, committeeOk, inCommittee⟩
  · intro inLater inEarlier
    obtain ⟨one, oneLow, oneHigh, oneMembers, oneOk, inOne⟩ :=
      (Store.mem_getCommitteesBetweenSlots_iff earlierOk v).mp inEarlier
    obtain ⟨two, twoLow, twoHigh, twoMembers, twoOk, inTwo⟩ :=
      (Store.mem_getCommitteesBetweenSlots_iff laterOk v).mp inLater
    have order : one.toNat < two.toNat := by
      have := UInt64.le_iff_toNat_le.mp oneHigh
      have := UInt64.le_iff_toNat_le.mp twoLow
      omega
    have ends : computeEpochAtSlot preset epochEnd = computeEpochAtSlot preset epochStart :=
      endEpoch.trans startEpoch.symm
    have oneEpoch : computeEpochAtSlot preset one = computeEpochAtSlot preset slot :=
      (epoch_eq_of_between oneLow (UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.le_iff_toNat_le.mp twoHigh
        omega)) ends).trans startEpoch
    have twoEpoch : computeEpochAtSlot preset two = computeEpochAtSlot preset slot :=
      (epoch_eq_of_between (UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.le_iff_toNat_le.mp oneLow
        omega)) twoHigh ends).trans startEpoch
    -- Each member of a slot's read has a seat in the reference state.
    have seat : ∀ (s : Slot) (members : Std.TreeSet ValidatorIndex),
        computeEpochAtSlot preset s = computeEpochAtSlot preset slot →
        store.getSlotCommittee config head s = .ok members → v ∈ members →
        ∃ index committee,
          index < getCommitteeCountPerSlot reference (computeEpochAtSlot preset s) ∧
          getBeaconCommittee reference s index = .ok committee ∧ v ∈ committee := by
      intro s members inEpoch read member
      obtain ⟨shuffled, sourceOk, -⟩ :=
        Store.exists_slotShufflingSource_of_getSlotCommittee pq read
      obtain ⟨keeps, count⟩ := kept s shuffled inEpoch sourceOk
      rw [Store.getSlotCommittee_eq_of_source pq sourceOk] at read
      obtain ⟨perSlot, perSlotOk, folded⟩ := bind_ok_iff.mp read
      obtain rfl := getCommitteeCountPerSlotChecked_ok (mapError_ok_iff.mp perSlotOk)
      rcases (mem_foldlM_add_iff (fun _ _ => mem_array_foldl_insert) folded).mp member with
        empty | ⟨item, inside, committee, committeeOk, inCommittee⟩
      · simp at empty
      · refine ⟨item.toUInt64, committee, ?_, ?_, inCommittee⟩
        · have below := toUInt64_lt_of_lt (List.mem_range.mp inside)
          rw [inEpoch, count] at below
          rw [inEpoch]
          exact below
        · rw [← keeps s item.toUInt64 inEpoch]
          exact mapError_ok_iff.mp committeeOk
    obtain ⟨i, a, iLt, aOk, inA⟩ := seat one oneMembers oneEpoch oneOk inOne
    obtain ⟨j, b, jLt, bOk, inB⟩ := seat two twoMembers twoEpoch twoOk inTwo
    have same := (eq_of_mem_getBeaconCommittee within nodup (oneEpoch.trans twoEpoch.symm) iLt jLt
      (committeeCount_fits _ nodup inRange committeeRoom).2 aOk bOk inA inB).1
    rw [same] at order
    exact Nat.lt_irrefl _ order

section

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {head : Root} {headState : BeaconState preset fork}
  {slot epochStart lastSlot epochEnd : Slot} {earlier later : Std.TreeSet ValidatorIndex}

/-- From PQ each validator active in the head state is in exactly one of two adjacent reads.

The two reads cover an entire epoch, and the store is one built from its anchor. -/
theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_active_of_pq
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store comes from its anchor by handlers with the real signature checks.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The least seed lookahead is one epoch, the longest is longer, and the ring has three slots.
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The anchor state holds the attesting sets of its previous, current and next epochs.
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    -- Those sets are well formed.
    (anchorSets : AttestingSetsWellFormed anchorState)
    -- The store holds `headState` as the state of the head block, with a registry in its limit.
    (headStateOk : store.blockState head = .ok headState) (within : headState.RegistryWithinLimit)
    -- The committee products of that registry fit in 64 bits.
    (committeeRoom : headState.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch of `slot` starts at `epochStart`.
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The epoch ends at `epochEnd`.
    (endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The members of the committees before `slot` are `earlier`.
    (earlierOk : store.getCommitteesBetweenSlots config head epochStart lastSlot = .ok earlier)
    -- The members of the committees from `slot` on are `later`.
    (laterOk : store.getCommitteesBetweenSlots config head slot epochEnd = .ok later)
    {v : ValidatorIndex}
    -- The validator is active in the head state in that epoch.
    (active : v ∈ getActiveValidatorIndices headState (computeEpochAtSlot preset slot)) :
    -- It is outside the earlier committees exactly when it is in the later ones.
    v ∉ earlier ↔ v ∈ later := by
  have found := Store.blockState_ok_iff.mp headStateOk
  have sets := reached.reachable.attestingSetsWellFormed_of_blockState window.seedRoom anchorSets
    found
  have holds := reached.reachable.ringHolds_of_blockState window anchorRing found
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := window.seedRoom
    omega
  -- A head state with an active validator of the epoch holds the set of that epoch.
  have inside : inWindow (getCurrentEpoch headState).toNat (computeEpochAtSlot preset slot) := by
    unfold getActiveValidatorIndices at active
    simp only [pq, ↓reduceDIte] at active
    cases read : getAttestingSet headState pq (computeEpochAtSlot preset slot) with
    | error _ => simp [read] at active
    | ok set => exact (holds pq _).mp ⟨set, read⟩
  refine not_mem_iff_mem_getCommitteesBetweenSlots_of_sources pq sets.nodup sets.inRange within
    committeeRoom startOk lastOk endNat earlierOk laterOk
    (fun s shuffled inEpoch source => ?_) active
  have agree := reached.headCommittees_of_shufflingSource anchorSlot window maxLookahead ring
    headStateOk (slot := s) (by rw [inEpoch]; exact inside.2) (by rw [inEpoch]; exact inside.1)
    source
  rwa [inEpoch] at agree

/-- Each slot of the store's epoch reads the committees of the pulled-up state. -/
private theorem pulledUpCommittees_of_shufflingSource
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store comes from its anchor by handlers with the real signature checks.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The least seed lookahead is one epoch, the longest is longer, and the ring has three slots.
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {s : Slot} {pulled shuffled : BeaconState preset fork}
    -- The store's current slot is `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- The pulled-up state of the head is `pulled`.
    (pulledOk : store.getPulledUpHeadState config head = .ok pulled)
    -- The slot `s` is in the store's epoch.
    (inEpoch : computeEpochAtSlot preset s = computeEpochAtSlot preset slot)
    -- The shuffling source of `s` is `shuffled`.
    (sourceOk : store.SlotShufflingSource config head s shuffled) :
    -- The pulled-up state has the same committees and the same count.
    CommitteesKept (computeEpochAtSlot preset s) pulled shuffled ∧
      getCommitteeCountPerSlot shuffled (computeEpochAtSlot preset s) =
        getCommitteeCountPerSlot pulled (computeEpochAtSlot preset s) := by
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := window.seedRoom
    omega
  unfold Store.getPulledUpHeadState at pulledOk
  simp only [bind_ok_iff] at pulledOk
  obtain ⟨headState, headOk, storeEpoch, epochOk, rest⟩ := pulledOk
  rw [Store.getCurrentStoreEpoch_eq slotOk epochOk, ← inEpoch] at rest
  have headFound := Store.blockState_ok_iff.mp headOk
  split at rest
  · rename_i behind
    obtain ⟨start, startOk, processed⟩ := bind_ok_iff.mp rest
    have startOk := mapError_ok_iff.mp startOk
    have processed := mapError_ok_iff.mp processed
    obtain ⟨headBlock, headBlockFound⟩ := reached.reachable.known_of_blockState headFound
    have blockLe := UInt64.le_iff_toNat_le.mp
      (reached.reachable.slot_le_of_blockState anchorSlot headBlockFound headFound)
    have low : headBlock.slot ≤ s := by
      refine UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun lt => ?_)
      have up := epoch_le_of_slot_le (preset := preset) s headState.slot (by omega)
      have down := UInt64.lt_iff_toNat_lt.mp behind
      simp only [getCurrentEpoch] at down
      omega
    obtain ⟨ancestor, source, ancestorOk, stateOk, cases⟩ := sourceOk
    rw [Store.getAncestor_of_le (node := ⟨head, .pending⟩) headBlockFound low,
      Except.ok.injEq] at ancestorOk
    subst ancestorOk
    change store.blockState head = .ok source at stateOk
    rw [headOk, Except.ok.injEq] at stateOk
    subst stateOk
    rcases cases with ⟨notBehind, -⟩ | ⟨-, start', startOk', processed'⟩
    · exact absurd behind notBehind
    · rw [startOk, Except.ok.injEq] at startOk'
      subst startOk'
      rw [processed, Except.ok.injEq] at processed'
      subst processed'
      exact ⟨CommitteesKept.refl _ _, rfl⟩
  · rename_i notBehind
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    have le : (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset s).toNat := by
      rw [inEpoch]
      exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp
        (reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound slotOk))
    have ge := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notBehind)
    exact reached.headCommittees_of_shufflingSource anchorSlot window maxLookahead ring headOk
      (by omega) (by omega) sourceOk

/-- From PQ each validator active in the pulled-up state is in exactly one of two adjacent reads.

The two reads cover the store's epoch, and the head may be any number of epochs behind. -/
theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp_of_pq
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store comes from its anchor by handlers with the real signature checks.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The least seed lookahead is one epoch, the longest is longer, and the ring has three slots.
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The attesting sets of the anchor state are well formed.
    (anchorSets : AttestingSetsWellFormed anchorState)
    {state : BeaconState preset fork}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The store's current slot is `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- The registry of the pulled-up state is within its limit.
    (within : state.RegistryWithinLimit)
    -- The committee products of that registry fit in 64 bits.
    (committeeRoom : state.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch of `slot` starts at `epochStart`.
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The epoch ends at `epochEnd`.
    (endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The members of the committees before `slot` are `earlier`.
    (earlierOk : store.getCommitteesBetweenSlots config head epochStart lastSlot = .ok earlier)
    -- The members of the committees from `slot` on are `later`.
    (laterOk : store.getCommitteesBetweenSlots config head slot epochEnd = .ok later)
    -- The validator is active in the pulled-up state.
    {v : ValidatorIndex} (active : v ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    -- It is outside the earlier committees exactly when it is in the later ones.
    v ∉ earlier ↔ v ∈ later := by
  have sets := reached.reachable.attestingSetsWellFormed_of_getPulledUpHeadState window.seedRoom
    anchorSets stateOk
  rw [reached.getCurrentEpoch_getPulledUpHeadState slotOk stateOk] at active
  refine not_mem_iff_mem_getCommitteesBetweenSlots_of_sources pq sets.nodup sets.inRange within
    committeeRoom startOk lastOk endNat earlierOk laterOk
    (fun s shuffled inEpoch source => ?_) active
  have agree := pulledUpCommittees_of_shufflingSource anchorSlot reached window ring slotOk stateOk
    inEpoch source
  rwa [inEpoch] at agree

/-- From PQ a stake bound outside the earlier committees is the same bound on the later ones.

Both sides count the core and the orbit, so neither gives the core's bound for the target count.

Neither bound is proved: both adapt Assumption 2 of [arXiv 2405.00549v4, §3.2][fcr] to the run.

[fcr]: https://arxiv.org/pdf/2405.00549v4#page=8
-/
theorem remaining_stake_bound_iff_committees_to_come_of_pq
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store comes from its anchor by handlers with the real signature checks.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The least seed lookahead is one epoch, the longest is longer, and the ring has three slots.
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The attesting sets of the anchor state are well formed.
    (anchorSets : AttestingSetsWellFormed anchorState)
    {state : BeaconState preset fork}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The store's current slot is `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- The registry of the pulled-up state is within its limit.
    (within : state.RegistryWithinLimit)
    -- The committee products of that registry fit in 64 bits.
    (committeeRoom : state.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch of `slot` starts at `epochStart`.
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The epoch ends at `epochEnd`.
    (endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The members of the committees before `slot` are `earlier`.
    (earlierOk : store.getCommitteesBetweenSlots config head epochStart lastSlot = .ok earlier)
    -- The members of the committees from `slot` on are `later`.
    (laterOk : store.getCommitteesBetweenSlots config head slot epochEnd = .ok later)
    -- The honest validators, the total balance that the bounds read, and their margin.
    {J : Set ValidatorIndex} [DecidablePred (· ∈ J)] (total : Gwei) (margin : ℕ) :
    -- The set `active` holds the validators active in the current epoch of the pulled-up state.
    let active := (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset
    -- The set `unslashed` holds the validators of that state that are active and not slashed.
    let unslashed := ((unslashedActiveList state).map (·.1)).toFinset
    -- Each validator weighs its effective balance in that state.
    let weight := fun v : ValidatorIndex => balanceAt state v.toNat
    -- The excess is the part of `total` beyond the stake of the active validators.
    let excess := total.toNat - stake weight active
    -- The honest share is 100 less the Byzantine threshold.
    let share := 100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat
    -- Outside the earlier committees, honest stake covers the share of the rest plus `margin / 3`.
    3 * share * (stake weight {v ∈ active | v ∉ earlier} + excess) + 100 * margin ≤
        300 * stake weight {v ∈ unslashed | v ∉ earlier ∧ v ∈ J} ↔
      -- That holds exactly when the same bound holds over the later committees.
      3 * share * (stake weight {v ∈ active | v ∈ later} + excess) + 100 * margin ≤
        300 * stake weight {v ∈ unslashed | v ∈ later ∧ v ∈ J} := by
  have same : ∀ v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset,
      v ∉ earlier ↔ v ∈ later := fun v member =>
    not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp_of_pq pq anchorSlot reached window ring
      anchorSets stateOk slotOk within committeeRoom startOk lastOk endNat earlierOk
      laterOk (List.mem_toFinset.mp member)
  have honest : ∀ v ∈ ((unslashedActiveList state).map (·.1)).toFinset,
      (v ∉ earlier ∧ v ∈ J ↔ v ∈ later ∧ v ∈ J) := fun v listed =>
    and_congr (same v (List.mem_toFinset.mpr
      (mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances
        (List.mem_toFinset.mp listed)))) Iff.rfl
  dsimp only
  rw [Finset.filter_congr same, Finset.filter_congr honest]

end

end Store

namespace Models.Network

variable {config : Config} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- From PQ a count's second bound follows from one on the core outside the committees so far. -/
theorem TargetCountBounds.of_remaining_core [DecidablePred (· ∈ J)] {margin : ℕ}
    {u : ValidatorIndex} {n : ℕ} {head : Root}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- Assume two bounds on the caller's reads of the head at event `n`.
    (bounds : ∀ (state : BeaconState preset fork) (total soFar : Gwei)
      (slot epochStart lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the core.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      -- The total core balance of the state is `total`.
      getTotalCoreBalance state pq = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The slot before the current one is `lastSlot`.
      subChecked slot 1 = .ok lastSlot →
      -- The committees of the epoch so far weigh `soFar`.
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config head state epochStart
        lastSlot = .ok soFar →
      -- The members of those committees are `participants`.
      ((e.world n).state u).getCommitteesBetweenSlots config head epochStart lastSlot =
        .ok participants →
      -- The Byzantine validators hold at most the threshold share of the core members so far.
      ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
        (Store.ffgPastMembers state participants) J
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
      -- The list `counted` holds the unslashed core.
      ∀ counted, (justificationVoters state (getCurrentEpoch state)).filterM
          (fun i => return !(← validatorAt state i).slashed) =
            (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) →
        -- Its honest members outside the committees so far hold the honest share.
        3 * (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) *
            -- That share is of the core stake outside the committees so far.
            (stake (fun v => balanceAt state v.toNat)
                {v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset |
                  v ∉ participants} +
              -- It adds the total's excess over the core stake.
              (total.toNat - stake (fun v => balanceAt state v.toNat)
                (justificationVoters state (getCurrentEpoch state)).toFinset)) +
            -- They hold a third of the margin on top of it.
            100 * margin ≤
          -- Only honest unslashed core stake counts.
          300 * stake (fun v => balanceAt state v.toNat)
            {v ∈ counted.toFinset | v ∉ participants ∧ v ∈ J}) :
    -- The bounds of the count hold for the caller's reads of the head at event `n`.
    TargetCountBounds (e := e) margin u n head := by
  intro state total soFar slot epochStart participants stateOk totalOk slotOk startOk
    participantsOk ⟨last, lastOk, weightOk⟩
  simp only [pq, ↓reduceDIte] at totalOk
  have read : ((e.world n).state u).getCommitteesBetweenSlots config head epochStart last =
      .ok participants := by
    have lastEq := (subChecked_ok_iff.mp lastOk).2
    by_cases early : epochStart < slot
    · have same : last = slot - 1 := UInt64.toNat_inj.mp (by
        rw [lastEq, UInt64.toNat_sub_of_le _ _ (subChecked_ok_iff.mp lastOk).1])
      simpa [pastFfgParticipants, pq, early, same] using participantsOk
    · have empty : last < epochStart := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at early
        have one : (1 : Slot).toNat = 1 := rfl
        have positive := UInt64.le_iff_toNat_le.mp (subChecked_ok_iff.mp lastOk).1
        omega)
      have none : participants = ∅ := by
        simpa [pastFfgParticipants, pq, early, pure, Except.pure] using participantsOk.symm
      rw [none]
      exact Store.getCommitteesBetweenSlots_of_gt empty
  obtain ⟨byzantine, honest⟩ := bounds state total soFar slot epochStart last participants stateOk
    totalOk slotOk startOk lastOk weightOk read
  refine ⟨byzantine, fun counted countedOk => ?_⟩
  refine honestCount_le_of_sub_le _ ?_ (honest counted countedOk)
  -- The weight so far covers the core members of the committees so far.
  unfold getTotalCoreBalance at totalOk
  obtain ⟨set, setOk, totalOk⟩ := bind_ok_iff.mp totalOk
  have voters : justificationVoters state (getCurrentEpoch state) = set.core.data.toList := by
    simp [justificationVoters, pq, setOk]
  have registered := (getTotalBalance_ok_iff.mp totalOk).1
  have cover := Store.stake_le_computeCommitteeWeightBetweenSlots_of_reads
    (W := {v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset | v ∈ participants})
    weightOk fun v member => by
      obtain ⟨core, inside⟩ := Finset.mem_filter.mp member
      rw [voters, List.mem_toFinset] at core
      refine ⟨fun other otherOk => ?_, _, Array.getElem?_eq_getElem (registered v core),
        fun before => absurd pq (Nat.not_le_of_lt before), fun pq' indices indicesOk => ?_⟩
      · obtain rfl := Except.ok.inj (otherOk.symm.trans read)
        exact inside
      · rw [Store.forkChoiceIndices_of_core pq' setOk, Except.ok.injEq] at indicesOk
        exact indicesOk ▸ core
  have split := Finset.sum_filter_add_sum_filter_not
    (justificationVoters state (getCurrentEpoch state)).toFinset
    (· ∈ participants) (fun v => balanceAt state v.toNat)
  simp only [stake] at cover split ⊢
  omega

/-- From PQ a count's second bound follows from one on the core in the committees to come.

The head may be any number of epochs behind the store. -/
theorem TargetCountBounds.of_committees_to_come_core [DecidablePred (· ∈ J)]
    {anchor : Store preset fork} {margin : ℕ} {u : ValidatorIndex} {n : ℕ} {head : Root}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store, and the caller `u` is honest.
    (start : ∀ w ∈ J, e.start w = anchor) (caller : u ∈ J)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The least seed lookahead is one epoch, the longest is longer, and the ring has three slots.
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The attesting sets of the anchor state are well formed.
    (anchorSets : AttestingSetsWellFormed anchorState)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- The registry of the pulled-up state is within its limit.
    (registries : ∀ state, ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      state.RegistryWithinLimit)
    -- The latest slot of a 64-bit time, plus an epoch, fits in 64 bits.
    (slots : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat + preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64)
    -- The first bound of the count, on the committees so far, is a premise.
    (soFar : ∀ (state : BeaconState preset fork) (slot epochStart lastSlot : Slot)
      (participants : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The slot before the current one is `lastSlot`.
      subChecked slot 1 = .ok lastSlot →
      -- The members of the committees of the epoch so far are `participants`.
      ((e.world n).state u).getCommitteesBetweenSlots config head epochStart lastSlot =
        .ok participants →
      -- The Byzantine validators hold at most the threshold share of the core members so far.
      ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
        (Store.ffgPastMembers state participants) J
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100)
    -- Assume a bound on the core in the committees to come.
    (toCome : ∀ (state : BeaconState preset fork) (total : Gwei)
      (slot epochStart epochEnd : Slot) (later : Std.TreeSet ValidatorIndex) counted,
      -- The state is the pulled-up state of the head, which gives the balances and the core.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      -- The total core balance of the state is `total`.
      getTotalCoreBalance state pq = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The current epoch ends at slot `epochEnd`.
      epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat →
      -- The members of the committees from the current slot to `epochEnd` are `later`.
      ((e.world n).state u).getCommitteesBetweenSlots config head slot epochEnd = .ok later →
      -- The list `counted` holds the unslashed core.
      (justificationVoters state (getCurrentEpoch state)).filterM
          (fun i => return !(← validatorAt state i).slashed) =
            (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) →
      -- Its honest members in the committees still to come hold the honest share.
      3 * (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) *
          -- That share is of the core stake in those committees.
          (stake (fun v => balanceAt state v.toNat)
              {v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset | v ∈ later} +
            -- It adds the total's excess over the core stake.
            (total.toNat - stake (fun v => balanceAt state v.toNat)
              (justificationVoters state (getCurrentEpoch state)).toFinset)) +
          -- They hold a third of the margin on top of it.
          100 * margin ≤
        -- Only honest unslashed core stake in those committees counts.
        300 * stake (fun v => balanceAt state v.toNat)
          {v ∈ counted.toFinset | v ∈ later ∧ v ∈ J}) :
    -- The bounds of the count hold for the caller's reads of the head at event `n`.
    TargetCountBounds (e := e) margin u n head := by
  have reached := e.forwardReachableWith
    (fun w member => (start w member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have positive := fit.positive
  refine TargetCountBounds.of_remaining_core pq ?_
  intro state total weight slot epochStart lastSlot participants stateOk totalOk slotOk startOk
    lastOk weightOk participantsOk
  refine ⟨soFar state slot epochStart lastSlot participants stateOk slotOk startOk lastOk
    participantsOk, fun counted countedOk => ?_⟩
  have within := registries state stateOk
  have sets := reached.reachable.attestingSetsWellFormed_of_getPulledUpHeadState window.seedRoom
    anchorSets stateOk
  have stateEpoch := reached.getCurrentEpoch_getPulledUpHeadState slotOk stateOk
  have slotNat := computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  have roomNat := slot_add_window_lt_of_le_slotAtTime (mapError_ok_iff.mp slotOk) slotNat.1 slots
  let epochEnd : Slot := UInt64.ofNat (epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat - 1)
  have endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    simp only [epochEnd, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have endEpoch := computeEpochAtSlot_of_add_one_eq startOk endNat
  have committeeRoom : state.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ within)) fit.committees
  -- The core read of the total holds the set of the epoch.
  unfold getTotalCoreBalance at totalOk
  obtain ⟨set, setOk, totalRest⟩ := bind_ok_iff.mp totalOk
  have held : AttestingSetHeld state (computeEpochAtSlot preset slot) := fun _ =>
    ⟨set, stateEpoch ▸ setOk⟩
  have seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp slotOk)
    have epochLe : (computeEpochAtSlot preset slot).toNat ≤
        (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
      rw [computeEpochAtSlot, UInt64.toNat_div, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right currentLe
    have := fit.seeds
    omega
  -- Each slot still to come reads its committees in the pulled-up state itself.
  have source : ∀ s : Slot, slot ≤ s →
      computeEpochAtSlot preset s = computeEpochAtSlot preset slot →
      ((e.world n).state u).SlotShufflingSource config head s state := by
    intro s from_ inEpoch
    have parsed := stateOk
    unfold Store.getPulledUpHeadState at parsed
    simp only [bind_ok_iff] at parsed
    obtain ⟨headState, headOk, storeEpoch, epochOk, rest⟩ := parsed
    rw [Store.getCurrentStoreEpoch_eq slotOk epochOk, ← inEpoch] at rest
    have headFound := Store.blockState_ok_iff.mp headOk
    obtain ⟨headBlock, headBlockFound⟩ := reached.reachable.known_of_blockState headFound
    have low : headBlock.slot ≤ s :=
      UInt64.le_trans (reached.reachable.slot_le_of_blockState anchorSlot headBlockFound headFound)
        (UInt64.le_trans (reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot
          headFound slotOk) from_)
    refine ⟨⟨head, .pending⟩, headState,
      Store.getAncestor_of_le (node := ⟨head, .pending⟩) headBlockFound low, headOk, ?_⟩
    split at rest
    · rename_i behind
      obtain ⟨first, firstOk, processed⟩ := bind_ok_iff.mp rest
      exact .inr ⟨behind, first, mapError_ok_iff.mp firstOk, mapError_ok_iff.mp processed⟩
    · rename_i notBehind
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      exact .inl ⟨notBehind, rest.symm⟩
  obtain ⟨later, laterOk⟩ := Store.getCommitteesBetweenSlots_ok_of_slots
    (store := (e.world n).state u) (config := config) (head := head) (first := slot)
    (last := epochEnd) (addChecked_of_lt (by
      simp only [UInt64.toNat_one]
      omega)) fun s low high => by
        have inEpoch : computeEpochAtSlot preset s = computeEpochAtSlot preset slot :=
          epoch_eq_of_between low high endEpoch
        exact Store.getSlotCommittee_exists_of_source pq fit (source s low inEpoch)
          (inEpoch ▸ held) sets within (inEpoch ▸ seedRoom)
  have same : ∀ v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset,
      v ∉ participants ↔ v ∈ later := fun v member =>
    Store.not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp_of_pq pq anchorSlot reached window
      ring anchorSets stateOk slotOk within committeeRoom startOk lastOk endNat participantsOk
      laterOk (by
        have core := List.mem_toFinset.mp member
        simp only [justificationVoters, pq, ↓reduceDIte, setOk] at core
        simp only [getActiveValidatorIndices, pq, ↓reduceDIte, setOk, AttestingSet.members]
        exact Base.mem_mergeSort.mpr (List.mem_append.mpr (.inl core)))
  have honest : ∀ v ∈ counted.toFinset,
      (v ∉ participants ∧ v ∈ J ↔ v ∈ later ∧ v ∈ J) := fun v member =>
    and_congr (same v (List.mem_toFinset.mpr
      (mem_of_filterM_ok countedOk (List.mem_toFinset.mp member)))) Iff.rfl
  rw [Finset.filter_congr same, Finset.filter_congr honest]
  exact toCome state total slot epochStart epochEnd later counted stateOk totalOk slotOk startOk
    endNat laterOk countedOk

end Models.Network

end EthLib.Consensus
