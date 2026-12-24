module

public import EthLib.Consensus.Proofs.ForkChoice.RingStore
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Basic

/-!
# Proofs: from PQ the fast confirmation rule reads its committee windows

From PQ the rule reads the committees of a slot in its shuffling source:

the state of the head's ancestor at the slot (`SlotShufflingSource`).

That state is processed to the start of the slot's epoch when it is behind that epoch.

The read succeeds when that source meets three conditions (`getSlotCommittee_exists_of_source`).

It holds the attesting set of the slot's epoch, its sets are well formed, and its registry fits.

In a reachable store each block state holds the ring window of its epoch and well formed sets.

RingStore and AttestingSetsHold give these.

Processing to an epoch start keeps both.

So every window of a known head reads, once each behind source advances.

That is `ShufflingSourcesAdvance`, an input of the readers of a window.

From PQ `HeldHeadAdvanceInputs.shufflingSourcesAdvance` supplies it.

That theorem takes `forkWindow`, PQ, an honest member and a time up to the limit.

It also needs the epoch of the window's last slot within the horizon.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {store : Store preset fork}

/-- From PQ the rule reads the committees of a slot in its shuffling source. -/
theorem getSlotCommittee_eq_of_source {head : Root} {slot : Slot}
    {shuffled : BeaconState preset fork} (pq : .pq ≤ fork)
    (sourceOk : store.SlotShufflingSource config head slot shuffled) :
    store.getSlotCommittee config head slot = (do
      let count ← (getCommitteeCountPerSlotChecked shuffled
        (computeEpochAtSlot preset slot)).mapError .accessor
      (List.range count.toNat).foldlM (init := ∅) fun participants index => do
        let committee ← (getBeaconCommittee shuffled slot index.toUInt64).mapError .accessor
        return committee.foldl (·.insert ·) participants) := by
  obtain ⟨ancestor, source, ancestorOk, stateOk, cases⟩ := sourceOk
  rcases cases with ⟨notBehind, rfl⟩ | ⟨behind, start, startOk, processed⟩
  · simp only [getSlotCommittee, pq, ↓reduceIte, ancestorOk, stateOk, notBehind, bind,
      Except.bind, pure, Except.pure]
  · simp only [getSlotCommittee, pq, ↓reduceIte, ancestorOk, stateOk, behind, startOk,
      processed, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- **From PQ a slot's committees read in a shuffling source that holds the slot epoch's set.**

The source's sets must be well formed, and its registry within the limit.

The seed of the epoch must fit. -/
theorem getSlotCommittee_exists_of_source (pq : .pq ≤ fork)
    (fit : config.CommitteeWindowsFit preset) {head : Root} {slot : Slot}
    {shuffled : BeaconState preset fork}
    (sourceOk : store.SlotShufflingSource config head slot shuffled)
    (held : AttestingSetHeld shuffled (computeEpochAtSlot preset slot))
    (sets : AttestingSetsWellFormed shuffled) (within : shuffled.RegistryWithinLimit)
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) :
    ∃ members, store.getSlotCommittee config head slot = .ok members := by
  rw [getSlotCommittee_eq_of_source pq sourceOk]
  have registryLe : shuffled.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat := within
  have few := Nat.le_trans registryLe fit.registry
  have committeeRoom : shuffled.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ registryLe)) fit.committees
  rw [getCommitteeCountPerSlotChecked_of_within within sets.nodup sets.inRange held]
  simp only [Except.mapError, ok_bind]
  apply foldlM_exists_ok_of_invariant (P := fun _ => True)
  · intro acc index inside _
    -- Each index of the fold is below the count of committees of the slot.
    have below : index.toUInt64 <
        getCommitteeCountPerSlot shuffled (computeEpochAtSlot preset slot) :=
      Base.Uint64.toUInt64_lt_of_lt (List.mem_range.mp inside)
    obtain ⟨committee, committeeOk⟩ :=
      getBeaconCommittee_exists seedRoom fit.lookahead few fit.rounds
      committeeRoom fit.positive held sets.nodup sets.inRange below
    exact ⟨committee.foldl (·.insert ·) acc,
      by simp only [committeeOk, ok_bind, pure, Except.pure], trivial⟩
  · trivial

/-- Take each slot of a window whose shuffling ancestor's state is behind the slot's epoch.

From PQ, processing that state to the epoch's start succeeds.

From PQ its registry also stays within the limit.

`HeldHeadAdvanceInputs.shufflingSourcesAdvance` proves it from PQ, given `forkWindow`.

It covers an honest store held at a time up to the limit, on a window within the horizon.

That proof is conditional on the open fields of `HeldHeadAdvanceInputs`.

They are `floor`, `draws`, `anchorChain`, `depositBudget`, `charged` and `epochsOpen`.

It also rests on `conditions`, proved only on mainnet for one choice of the chain's parameters. -/
def ShufflingSourcesAdvance (store : Store preset fork) (config : Config) (head : Root)
    (first last : Slot) : Prop :=
  ∀ slot, first ≤ slot → slot ≤ last → ∀ (ancestor : ForkChoiceNode) source start,
    store.getAncestor ⟨head, .pending⟩ slot = .ok ancestor →
    store.blockState ancestor.root = .ok source →
    getCurrentEpoch source < computeEpochAtSlot preset slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start →
    ∃ shuffled, processSlots config .bls source start = .ok shuffled ∧ shuffled.RegistryWithinLimit

/-- **From PQ a reachable store reads the committees of a slot at or after the anchor's.**

The head must be known, and a behind source must advance.

The anchor block is at its state's slot.

The anchor state holds the ring window of its epoch and well formed sets. -/
theorem Reachable.getSlotCommittee_exists_of_pq (pq : .pq ≤ fork) (window : RingWindow preset)
    (fit : config.CommitteeWindowsFit preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorSets : AttestingSetsWellFormed anchorState)
    (lower : store.ParentsBelow) (registries : HeldRegistriesWithinLimit store)
    {head : Root} {headBlock : BeaconBlock preset fork}
    (headKnown : store.blocks[head]? = some headBlock)
    {slot : Slot} (anchorLe : anchorBlock.slot ≤ slot)
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (advance : ∀ (ancestor : ForkChoiceNode) source start,
      store.getAncestor ⟨head, .pending⟩ slot = .ok ancestor →
      store.blockState ancestor.root = .ok source →
      getCurrentEpoch source < computeEpochAtSlot preset slot →
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start →
      ∃ shuffled, processSlots config .bls source start = .ok shuffled ∧
        shuffled.RegistryWithinLimit) :
    ∃ members, store.getSlotCommittee config head slot = .ok members := by
  -- The walk back to the slot succeeds: the only block with an unknown parent is the anchor block.
  obtain ⟨ancestor, ancestorOk⟩ := getAncestor_ok_of_orphans_le lower (slot := slot)
    (fun root block found parentNone => by
      obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
      by_cases anchor : block = anchorBlock
      · subst anchor
        exact anchorLe
      · obtain ⟨parentState, _, _, _, -, -, parentFound, -⟩ := notAnchor anchor
        obtain ⟨parent, parentKnown⟩ := reachable.known_of_blockState parentFound
        rw [parentNone] at parentKnown
        cases parentKnown)
    (node := ⟨head, .pending⟩) headKnown
  -- The ancestor's state is at its block's slot, at or before the slot.
  obtain ⟨ancestorBlock, ancestorFound, ancestorLe⟩ := Store.getAncestor_le ancestorOk
  obtain ⟨source, sourceFound, -, -⟩ := reachable.blockStatesFromParents ancestorFound
  have sourceSlot := reachable.blockState_slot_eq anchorSlot ancestorFound sourceFound
  have ring := reachable.ringHolds_of_blockState window anchorRing sourceFound
  have sets :=
    reachable.attestingSetsWellFormed_of_blockState window.seedRoom anchorSets sourceFound
  have epochLe : (getCurrentEpoch source).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    rw [getCurrentEpoch_toNat, sourceSlot]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp ancestorLe)
  have stateOk := Store.blockState_ok_iff.mpr sourceFound
  by_cases behind : getCurrentEpoch source < computeEpochAtSlot preset slot
  -- A source behind the epoch is processed to its start, where it holds the epoch's set.
  · have startOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot
    obtain ⟨shuffled, processed, within⟩ := advance ancestor source _ ancestorOk stateOk behind
      startOk
    have shuffledEpoch : getCurrentEpoch shuffled = computeEpochAtSlot preset slot := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, (processSlots_slot processed).2]
      have value := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
      simp only [computeEpochAtSlot, UInt64.toNat_div] at value ⊢
      rw [value, Nat.mul_div_cancel _ fit.positive]
    have ringShuffled := RingHolds.of_processSlots window processed ring
    exact getSlotCommittee_exists_of_source pq fit
      ⟨ancestor, source, ancestorOk, stateOk, .inr ⟨behind, _, startOk, processed⟩⟩
      (shuffledEpoch ▸ ringShuffled.held_current) (sets.of_processSlots window.seedRoom processed)
      within seedRoom
  -- A source in the epoch holds its set as the set of its own epoch.
  · have same : getCurrentEpoch source = computeEpochAtSlot preset slot :=
      UInt64.toNat_inj.mp (Nat.le_antisymm epochLe
        (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp behind)))
    exact getSlotCommittee_exists_of_source pq fit
      ⟨ancestor, source, ancestorOk, stateOk, .inl ⟨behind, rfl⟩⟩
      (same ▸ ring.held_current) sets (registries _ _ sourceFound) seedRoom

/-- **From PQ a reachable store reads each window of a known head ending before a current slot**.

It reads them from the anchor's slot on, once each behind source advances.

The current slot may be another store's: it only bounds the epochs of the window. -/
theorem Reachable.getCommitteesBetweenSlots_exists_of_pq (pq : .pq ≤ fork)
    (window : RingWindow preset)
    (fit : config.CommitteeWindowsFit preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorSets : AttestingSetsWellFormed anchorState)
    (lower : store.ParentsBelow) (registries : HeldRegistriesWithinLimit store)
    {head : Root} {headBlock : BeaconBlock preset fork}
    (headKnown : store.blocks[head]? = some headBlock)
    {first last current : Slot} (anchorLe : anchorBlock.slot ≤ first)
    -- The window ends before the current slot of some store, which bounds its seeds.
    {clock : Store preset fork} (currentOk : clock.getCurrentSlot config = .ok current)
    (ended : last < current)
    (advance : store.ShufflingSourcesAdvance config head first last) :
    ∃ members, store.getCommitteesBetweenSlots config head first last = .ok members := by
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have lastLt := UInt64.lt_iff_toNat_lt.mp ended
  refine getCommitteesBetweenSlots_ok_of_slots (Uint64.addChecked_of_lt (by
    have := current.toNat_lt
    simp only [UInt64.toNat_one]
    omega)) fun slot low high => reachable.getSlotCommittee_exists_of_pq pq window fit
      anchorSlot anchorRing anchorSets lower registries headKnown (UInt64.le_trans anchorLe low)
      ?_ (advance slot low high)
  -- The epoch of the slot is at most that of the current slot, so its seed fits.
  have slotLe := UInt64.le_iff_toNat_le.mp high
  have epochLe : (computeEpochAtSlot preset slot).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [computeEpochAtSlot, UInt64.toNat_div, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (by omega)
  have := fit.seeds
  omega

end Store

end EthLib.Consensus
