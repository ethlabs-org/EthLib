module

public import EthLib.Consensus.Proofs.Transition.AttesterRecords
public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.MixesKept
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: a run of slots and blocks within one fork keeps the committees of nearby epochs

A run keeps the committees of each epoch up to its start plus `MIN_SEED_LOOKAHEAD`.

From PQ it keeps who attests at the epoch instead, while the end of the run is at most two epochs
after it, and the attester records of the start are unique and follow activation.

The run must end within the ring of mixes.

The run stays within one fork, as the states of a store do.

Two runs from one state agree on the committees of a nearby epoch and on their count.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- From PQ, the attester records of a state are unique and follow activation, and each position
of its registry fits a 64-bit index. -/
def RecordsHeld (state : BeaconState preset fork) (pq : .pq ≤ fork) : Prop :=
  RecordsKept state pq ∧ state.RegistryIndexable

/-- A state that keeps the invariant of the transition holds its records. -/
theorem RecordsHeld.of_invariant (holds : Invariant state) (pq : .pq ≤ fork) :
    RecordsHeld state pq :=
  ⟨holds.records pq, holds.registryIndexable⟩

/-- A slot keeps a registry that fits 64-bit indices. -/
private theorem registryIndexable_advanceSlot (holds : state.RegistryIndexable)
    (computed : advanceSlot config checks state = .ok after) : after.RegistryIndexable := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  have cachedHolds : run.cached.RegistryIndexable := by
    rw [cached]
    exact holds
  change run.epoched.RegistryIndexable
  rcases epochIfLast_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
  · exact processEpoch_registryIndexable cachedHolds crossed
  · rw [same]
    exact cachedHolds

/-- A slot keeps the records held. -/
theorem RecordsHeld.advanceSlot {pq : .pq ≤ fork} (held : RecordsHeld state pq)
    (computed : advanceSlot config checks state = .ok after) : RecordsHeld after pq :=
  ⟨RecordsKept.of_advanceSlot pq held.1 held.2 computed,
    registryIndexable_advanceSlot held.2 computed⟩

/-- A block keeps the records held. -/
theorem RecordsHeld.processBlock {block : BeaconBlock preset fork} {pq : .pq ≤ fork}
    (held : RecordsHeld state pq)
    (computed : processBlock config checks engine state block = .ok after) :
    RecordsHeld after pq :=
  ⟨held.1.of_processBlock computed, (frame_processBlock computed).registryIndexable held.2⟩

/-- From PQ, two states with unique records and the same attesting set at an epoch have the same
active indices at it, by plain and by checked read. -/
theorem getActiveValidatorIndices_eq_of_attesting {other : BeaconState preset fork}
    (pq : .pq ≤ fork) (unique : state.AttesterRecordsUnique)
    (uniqueOther : other.AttesterRecordsUnique) {epoch : Epoch}
    (same : ∀ index, isAttestingValidator other pq index epoch =
      isAttestingValidator state pq index epoch) :
    getActiveValidatorIndices other epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked other epoch =
        getActiveValidatorIndicesChecked state epoch := by
  have eq : getActiveValidatorIndices other epoch = getActiveValidatorIndices state epoch := by
    have one := getActiveValidatorIndices_sorted_pq pq uniqueOther epoch
    have two := getActiveValidatorIndices_sorted_pq pq unique epoch
    refine List.Perm.eq_of_pairwise (le := fun a b : UInt64 => a ≤ b)
      (fun _ _ _ _ ab ba => UInt64.le_antisymm ab ba) (one.imp UInt64.le_of_lt)
      (two.imp UInt64.le_of_lt) ?_
    refine (List.perm_ext_iff_of_nodup (one.imp UInt64.ne_of_lt) (two.imp UInt64.ne_of_lt)).mpr
      fun index => ?_
    rw [mem_getActiveValidatorIndices_pq pq, mem_getActiveValidatorIndices_pq pq, same]
  refine ⟨eq, ?_⟩
  unfold getActiveValidatorIndicesChecked
  simp only [pq, ↓reduceIte, eq]

/-- From PQ, a validator attests at an epoch in two states alike when it has the same first record
in both, and the same activity at the epoch. -/
theorem isAttestingValidator_congr {other : BeaconState preset fork} (pq : .pq ≤ fork)
    {index : ValidatorIndex} {epoch : Epoch}
    (record : getAttesterRecord? other pq index = getAttesterRecord? state pq index)
    (active : isActiveAt other epoch index.toNat = isActiveAt state epoch index.toNat) :
    isAttestingValidator other pq index epoch = isAttestingValidator state pq index epoch := by
  unfold isAttestingValidator
  rw [record]
  cases getAttesterRecord? state pq index with
  | none => simp
  | some r =>
    simp only [isActiveAt] at active
    cases hOther : other.validators.data[index.toNat]? <;>
      cases hState : state.validators.data[index.toNat]? <;>
      simp_all

/-- A block keeps who attests at each epoch up to the fixed epoch of activity of its start. -/
theorem attesting_processBlock {block : BeaconBlock preset fork} (pq : .pq ≤ fork)
    (computed : processBlock config checks engine state block = .ok after) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch state) (index : ValidatorIndex) :
    isAttestingValidator after pq index epoch = isAttestingValidator state pq index epoch := by
  refine isAttestingValidator_congr pq ?_ ?_
  · unfold getAttesterRecord?
    rw [attesterRecords_processBlock computed]
  · have := forkActiveKept_processBlock computed epoch fixed index.toNat
    simpa [isActiveAtFork, isActiveAt] using this

/-- From PQ, a slot keeps who attests at each epoch up to the fixed epoch of activity of its start,
when it ends at most two epochs after that epoch.

The records of its start must be unique and follow activation. -/
theorem attesting_advanceSlot (pq : .pq ≤ fork) (kept : RecordsKept state pq)
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch state)
    (recent : (getCurrentEpoch after).toNat ≤ epoch.toNat + 2) (index : ValidatorIndex) :
    isAttestingValidator after pq index epoch = isAttestingValidator state pq index epoch := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  -- The caching of the slot and the new slot write neither records nor validators.
  change isAttestingValidator run.epoched pq index epoch = _
  have same : isAttestingValidator run.cached pq index epoch =
      isAttestingValidator state pq index epoch := by
    rw [cached]
    rfl
  rw [← same]
  obtain ⟨boundary, crossed⟩ | ⟨_, unchanged⟩ := epochIfLast_cases run.epochedOk
  · -- At a boundary the epoch ends, at most one epoch after the given one.
    have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    have slot : run.cached.slot = state.slot := by rw [cached]
    have low : (getCurrentEpoch run.cached).toNat ≤ epoch.toNat + 1 := by
      rw [getCurrentEpoch_toNat, slot]
      rw [getCurrentEpoch_toNat] at recent
      change run.next.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ _ at recent
      omega
    have fixed' : epoch ≤ activityFixedEpoch run.cached := by
      rw [show activityFixedEpoch run.cached = activityFixedEpoch state by
        unfold activityFixedEpoch getCurrentEpoch; rw [slot]]
      exact fixed
    have keptCached : RecordsKept run.cached pq := by rw [cached]; exact kept
    exact processEpoch_attesting pq crossed keptCached.1 keptCached.2 low fixed' index
  · rw [unchanged]

/-- Two states of one fork, of which the second can follow the first by slots and blocks.

The current epoch never moves back, and the registry never shrinks.

Each RANDAO mix is kept at a position that no epoch between the two current epochs takes.

Before PQ it keeps activity up to the fixed epoch.

From PQ it keeps the records held: unique, following activation, on a registry of 64-bit indices.
With such records at the start, it keeps who attests at each epoch up to the fixed epoch, as
long as the end is at most two epochs after it: a state prunes the records that no longer attest
at its previous epoch. -/
structure RunKept (state after : BeaconState preset fork) : Prop where
  later : getCurrentEpoch state ≤ getCurrentEpoch after
  grows : state.validators.data.size ≤ after.validators.data.size
  mixes : ∀ epoch : Epoch, (∀ written : Epoch, getCurrentEpoch state ≤ written →
      written ≤ getCurrentEpoch after →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          epoch % preset.EPOCHS_PER_HISTORICAL_VECTOR) →
    readCircular after.randaoMixes.elements epoch = readCircular state.randaoMixes.elements epoch
  active : fork < .pq → ∀ epoch ≤ activityFixedEpoch state, ForkActiveAt epoch state after
  records : ∀ pq : .pq ≤ fork, RecordsHeld state pq → RecordsHeld after pq
  attesting : ∀ pq : .pq ≤ fork, RecordsHeld state pq → ∀ epoch ≤ activityFixedEpoch state,
    (getCurrentEpoch after).toNat ≤ epoch.toNat + 2 →
    ∀ index, isAttestingValidator after pq index epoch = isAttestingValidator state pq index epoch
  sameEpoch : getCurrentEpoch after = getCurrentEpoch state →
    after.attesterRecords = state.attesterRecords ∧
      ForkActiveKept (activityFixedEpoch state) state after

theorem RunKept.refl (state : BeaconState preset fork) : RunKept state state :=
  ⟨UInt64.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ kept => kept,
    fun _ _ _ _ _ _ => rfl, fun _ => ⟨rfl, ForkActiveKept.refl _ _⟩⟩

theorem RunKept.trans {first second third : BeaconState preset fork}
    (one : RunKept first second) (two : RunKept second third) : RunKept first third where
  later := UInt64.le_trans one.later two.later
  grows := Nat.le_trans one.grows two.grows
  mixes epoch apart := by
    rw [two.mixes epoch fun written low high =>
        apart written (UInt64.le_trans one.later low) high,
      one.mixes epoch fun written low high =>
        apart written low (UInt64.le_trans high two.later)]
  active early epoch fixed i :=
    (two.active early epoch (UInt64.le_trans fixed (activityFixedEpoch_mono one.later)) i).trans
      (one.active early epoch fixed i)
  records pq kept := two.records pq (one.records pq kept)
  attesting pq kept epoch fixed recent index := by
    have middle := UInt64.le_iff_toNat_le.mp two.later
    exact (two.attesting pq (one.records pq kept) epoch
      (UInt64.le_trans fixed (activityFixedEpoch_mono one.later)) recent index).trans
        (one.attesting pq kept epoch fixed (by omega) index)
  sameEpoch same := by
    -- The middle state is in the same epoch, between the two ends.
    have middle : getCurrentEpoch second = getCurrentEpoch first :=
      UInt64.le_antisymm (same ▸ two.later) one.later
    obtain ⟨recordsOne, activeOne⟩ := one.sameEpoch middle
    obtain ⟨recordsTwo, activeTwo⟩ := two.sameEpoch (same.trans middle.symm)
    have fixedEq : activityFixedEpoch second = activityFixedEpoch first := by
      unfold activityFixedEpoch
      rw [middle]
    exact ⟨recordsTwo.trans recordsOne, activeOne.trans (fixedEq ▸ activeTwo)⟩

/-- One slot is a run step.

A slot writes at most the RANDAO mix of an epoch between the current epochs of the run. -/
theorem runKept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    RunKept state after := by
  have later : getCurrentEpoch state ≤ getCurrentEpoch after := by
    rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      advanceSlot_slot computed]
    exact Nat.div_le_div_right (Nat.le_succ _)
  exact ⟨later, advanceSlot_registryGrows computed,
    fun epoch apart => mixesKeptBut_advanceSlot computed epoch fun same =>
      apart _ later (UInt64.le_refl _) same.symm,
    fun early => (activeKept_advanceSlot_of_beforePq early computed).toForkActiveKept early early,
    fun _ kept => kept.advanceSlot computed,
    fun pq kept _ fixed recent => attesting_advanceSlot pq kept.1 computed fixed recent,
    fun same => by
      obtain ⟨run, rfl⟩ := advanceSlot_steps computed
      obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
      obtain ⟨boundary, -⟩ | ⟨_, unchanged⟩ := epochIfLast_cases run.epochedOk
      · -- A slot that ends an epoch moves to the next epoch.
        have step := nextSlot_epoch_of_boundary run.next_toNat boundary
        have sameNat := congrArg UInt64.toNat same
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at sameNat
        change run.next.toNat / preset.SLOTS_PER_EPOCH.toNat = _ at sameNat
        omega
      · -- Otherwise the slot writes neither records nor validators.
        refine ⟨?_, fun _ _ _ => ?_⟩
        · change run.epoched.attesterRecords = _
          rw [unchanged, cached]
        · change isActiveAtFork run.epoched _ _ = _
          rw [unchanged, cached]
          rfl⟩

/-- A block is a run step.

A block writes at most the RANDAO mix of an epoch between the current epochs of the run. -/
theorem runKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RunKept state after := by
  have frame := frame_processBlock computed
  have same : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  exact ⟨same ▸ UInt64.le_refl _, frame.registryGrows,
    fun epoch apart => mixesKeptBut_processBlock computed epoch fun eq =>
      apart _ (UInt64.le_refl _) (same ▸ UInt64.le_refl _) eq.symm,
    fun _ => forkActiveKept_processBlock computed, fun _ kept => kept.processBlock computed,
    fun pq _ _ fixed _ => attesting_processBlock pq computed fixed,
    fun _ => ⟨attesterRecords_processBlock computed, forkActiveKept_processBlock computed⟩⟩

/-- Some count of slots is a run step. -/
private theorem runKept_advanceSlots :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after → RunKept state after
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ RunKept.refl state
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact (runKept_advanceSlot nextOk).trans (runKept_advanceSlots rest)

/-- Advancing to a later slot is a run step. -/
theorem runKept_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) : RunKept state after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact runKept_advanceSlots advanced

/-- The state transition of a block is a run step. -/
theorem runKept_stateTransition {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    RunKept state after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (runKept_processSlots run.advancedOk).trans (runKept_processBlock run.processedOk)

/-- Advancing by a sum of slot counts advances by the first count, then by the second. -/
private theorem advanceSlots_add :
    ∀ (first : Nat) {second : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks (first + second) state = .ok after →
        ∃ mid, advanceSlots config checks first state = .ok mid ∧
          advanceSlots config checks second mid = .ok after
  | 0, _, state, _, computed => ⟨state, rfl, by simpa using computed⟩
  | first + 1, second, state, after, computed => by
    rw [Nat.add_right_comm] at computed
    simp only [advanceSlots, bind_ok_iff] at computed ⊢
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨mid, midOk, restOk⟩ := advanceSlots_add first rest
    exact ⟨mid, ⟨next, nextOk, midOk⟩, restOk⟩

/-- Slots processed to a later slot pass through each slot between.

Both parts run with the same setting of the signature checks. -/
theorem processSlots_split {middle slot : Slot} (low : state.slot < middle)
    (high : middle < slot) (computed : processSlots config checks state slot = .ok after) :
    ∃ mid, processSlots config checks state middle = .ok mid ∧
      processSlots config checks mid slot = .ok after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed ⊢
  obtain ⟨-, -, advanced⟩ := computed
  have lowNat := UInt64.lt_iff_toNat_lt.mp low
  have highNat := UInt64.lt_iff_toNat_lt.mp high
  rw [show slot.toNat - state.slot.toNat =
      (middle.toNat - state.slot.toNat) + (slot.toNat - middle.toNat) by omega] at advanced
  obtain ⟨mid, midOk, restOk⟩ := advanceSlots_add _ advanced
  have midSlot : mid.slot = middle := UInt64.toNat_inj.mp (by
    rw [advanceSlots_slot _ midOk]
    omega)
  exact ⟨mid, ⟨(), low, midOk⟩, (), midSlot ▸ high, midSlot ▸ restOk⟩

/-- Compose a relation from an actual intermediate slot through the remaining slots and block. -/
theorem relation_of_processSlots_of_stateTransition
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slots : ∀ {s t : BeaconState preset fork} {slot : Slot},
      processSlots config checks s slot = .ok t → R s t)
    (block : ∀ {s t : BeaconState preset fork} {b : BeaconBlock preset fork},
      processBlock config checks engine s b = .ok t → R s t)
    {middle : Slot}
    {mid : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (midOk : processSlots config checks state middle = .ok mid)
    (atOrAfter : middle ≤ signed.message.slot)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    R mid after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have slotsOk := run.advancedOk
  have blockOk := run.processedOk
  rcases UInt64.lt_or_eq_of_le atOrAfter with before | same
  · obtain ⟨mid', midOk', restOk⟩ :=
      processSlots_split (processSlots_slot midOk).1 before slotsOk
    rw [midOk'.symm.trans midOk |> Except.ok.inj] at restOk
    exact trans (slots restOk) (block blockOk)
  · rw [← same] at slotsOk
    rw [Except.ok.inj (slotsOk.symm.trans midOk)] at blockOk
    exact block blockOk

/-- Take the state before a block, with its slots processed to a slot at or before the block.

That state runs on to the state after the block.

The state at that slot and the block use the same setting of the signature checks. -/
theorem runKept_of_processSlots_of_stateTransition {middle : Slot}
    {mid : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (midOk : processSlots config checks state middle = .ok mid)
    (atOrAfter : middle ≤ signed.message.slot)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    RunKept mid after :=
  relation_of_processSlots_of_stateTransition RunKept (fun one two => one.trans two)
    (fun ok => runKept_processSlots ok) (fun ok => runKept_processBlock ok)
    midOk atOrAfter computed

/-- A run keeps the active indices of each epoch up to the fixed epoch of its start, by plain and by
checked read.

From PQ the records of the start must be unique and follow activation, and the run must end at most
two epochs after the epoch. -/
theorem RunKept.activeIndices (run : RunKept state after) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch state)
    (recent : (∀ pq : .pq ≤ fork,
      RecordsHeld state pq ∧ (getCurrentEpoch after).toNat ≤ epoch.toNat + 2)) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch =
        getActiveValidatorIndicesChecked state epoch := by
  by_cases pq : .pq ≤ fork
  · obtain ⟨kept, near⟩ := recent pq
    exact getActiveValidatorIndices_eq_of_attesting pq kept.1.1 (run.records pq kept).1.1
      (run.attesting pq kept epoch fixed near)
  · have early := Nat.lt_of_not_le pq
    -- Before PQ there are no attester records to agree on.
    exact ⟨(run.active early epoch fixed).getActiveValidatorIndices_eq
        (records := fun pq => absurd pq (Nat.not_le_of_lt early)),
      (run.active early epoch fixed).getActiveValidatorIndicesChecked_eq
        (records := fun pq => absurd pq (Nat.not_le_of_lt early))⟩

/-- A run within one epoch keeps the active indices of each epoch up to the fixed epoch of its
start, by plain and by checked read.

It writes no attester record, so it needs no condition on them. -/
theorem RunKept.activeIndices_of_sameEpoch (run : RunKept state after)
    (same : getCurrentEpoch after = getCurrentEpoch state) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch state) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch =
        getActiveValidatorIndicesChecked state epoch := by
  obtain ⟨records, active⟩ := run.sameEpoch same
  by_cases pq : .pq ≤ fork
  · have attesting : ∀ index, isAttestingValidator after pq index epoch =
        isAttestingValidator state pq index epoch := fun index =>
      isAttestingValidator_congr pq (by unfold getAttesterRecord?; rw [records])
        (by simpa [isActiveAtFork, isActiveAt] using active epoch fixed index.toNat)
    have eq : getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch := by
      simp only [getActiveValidatorIndices, pq, ↓reduceDIte, getAttesterIndices, records,
        attesting]
    refine ⟨eq, ?_⟩
    unfold getActiveValidatorIndicesChecked
    simp only [pq, ↓reduceIte, eq]
  · exact ⟨(active epoch fixed).getActiveValidatorIndices_eq
        (records := fun _ _ => congrFun records _),
      (active epoch fixed).getActiveValidatorIndicesChecked_eq
        (records := fun _ _ => congrFun records _)⟩

/-- A run that keeps the active indices of an early enough epoch also keeps its attester seed.

The epoch is at most the start's current epoch plus `MIN_SEED_LOOKAHEAD`.

The run must end before the mix that the seed of the epoch reads is written again. -/
private theorem RunKept.seedKept (run : RunKept state after)
    {epoch : Epoch}
    -- The seed of an epoch reads the mix `MIN_SEED_LOOKAHEAD + 1` epochs before it.
    --
    -- That mix is final if the epoch is at most `MIN_SEED_LOOKAHEAD` after the epoch of the start.
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The run keeps the active indices of the epoch.
    (indices : getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch = getActiveValidatorIndicesChecked state epoch)
    -- A run keeps that mix while it stays within the ring of mixes.
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch = getActiveValidatorIndicesChecked state epoch ∧
      getSeed after epoch DOMAIN_BEACON_ATTESTER = getSeed state epoch DOMAIN_BEACON_ATTESTER := by
  obtain ⟨active, checked⟩ := indices
  refine ⟨active, checked,
    getSeed_eq_of_mix _ fun shifted reads => run.mixes shifted fun written low high same => ?_⟩
  have lowLe := UInt64.le_iff_toNat_le.mp low
  have highLe := UInt64.le_iff_toNat_le.mp high
  have same := congrArg UInt64.toNat same
  rw [UInt64.toNat_mod, UInt64.toNat_mod] at same
  exact Nat.mod_ne_of_sub_lt (low := written.toNat) (high := shifted.toNat)
    (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) same.symm

/-- A run keeps the committees of each epoch up to its start plus `MIN_SEED_LOOKAHEAD`.

The epoch must also be at most the fixed epoch of activity of the start.

The first bound implies it when `MIN_SEED_LOOKAHEAD` is at most `MAX_SEED_LOOKAHEAD`.

The run must end before the mix that the seed of the epoch reads is written again. -/
theorem RunKept.committeesKept (run : RunKept state after)
    {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    (∀ pq : .pq ≤ fork,
      RecordsHeld state pq ∧ (getCurrentEpoch after).toNat ≤ epoch.toNat + 2) →
    CommitteesKept epoch state after := fun recent =>
  let ⟨active, checked, seed⟩ := run.seedKept final (run.activeIndices fixed recent) inRing
  CommitteesKept.of_seed active checked seed

/-- A run keeps the attesters of each attestation of an early enough epoch.

The bounds on the epoch are those of the committees. -/
theorem RunKept.getAttestingIndices_eq (run : RunKept state after)
    {attestation : Attestation preset fork}
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    (∀ pq : .pq ≤ fork, RecordsHeld state pq ∧ (getCurrentEpoch after).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat + 2) →
    getAttestingIndices after attestation = getAttestingIndices state attestation := fun recent =>
  let ⟨active, checked, seed⟩ := run.seedKept final (run.activeIndices fixed recent) inRing
  getAttestingIndices_eq_of_seed active checked seed

/-- A run through the next epoch keeps the attesters of a pending attestation of its start.

The attestation's epoch is at most the start's, and the run ends at most one epoch after it.

From PQ the records of the start must be unique and follow activation. -/
theorem RunKept.getPendingAttestingIndices_eq (run : RunKept state after)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {pending : PendingAttestation preset}
    (starts : computeEpochAtSlot preset pending.data.slot ≤ getCurrentEpoch state)
    (ends : (getCurrentEpoch after).toNat ≤
      (computeEpochAtSlot preset pending.data.slot).toNat + 1)
    (records : ∀ pq : .pq ≤ fork, RecordsHeld state pq) :
    getPendingAttestingIndices after pending = getPendingAttestingIndices state pending := by
  have startsNat := UInt64.le_iff_toNat_le.mp starts
  have committees : CommitteesKept (computeEpochAtSlot preset pending.data.slot) state after :=
    run.committeesKept (by omega)
      (UInt64.le_trans starts (getCurrentEpoch_le_activityFixedEpoch state)) (by omega)
      (fun pq => ⟨records pq, by omega⟩)
  unfold getPendingAttestingIndices
  rw [committees pending.data.slot pending.data.index rfl]

/-- A run keeps the committees of an epoch, and their count per slot.

The count needs no bound beyond those the committees need. -/
theorem RunKept.committees_count (run : RunKept state after) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    (∀ pq : .pq ≤ fork,
      RecordsHeld state pq ∧ (getCurrentEpoch after).toNat ≤ epoch.toNat + 2) →
    CommitteesKept epoch state after ∧
      getCommitteeCountPerSlot after epoch = getCommitteeCountPerSlot state epoch := by
  intro recent
  refine ⟨run.committeesKept final fixed inRing recent, ?_⟩
  unfold getCommitteeCountPerSlot
  rw [(run.activeIndices fixed recent).1]

/-- A run within one epoch keeps the committees of an epoch, and their count per slot.

It needs no condition on the attester records, since it writes none. -/
theorem RunKept.committees_count_of_sameEpoch (run : RunKept state after)
    (same : getCurrentEpoch after = getCurrentEpoch state) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    CommitteesKept epoch state after ∧
      getCommitteeCountPerSlot after epoch = getCommitteeCountPerSlot state epoch := by
  have indices := run.activeIndices_of_sameEpoch same fixed
  obtain ⟨active, checked, seed⟩ := run.seedKept final indices inRing
  refine ⟨CommitteesKept.of_seed active checked seed, ?_⟩
  unfold getCommitteeCountPerSlot
  rw [indices.1]

/-- Two runs from one state agree on the committees of an epoch, and on their count per slot.

The epoch must be at most the current epoch of the common state plus `MIN_SEED_LOOKAHEAD`.

It must also be at most the fixed epoch of activity of the common state.

Both runs must end before the mix that the seed of the epoch reads is written again. -/
theorem RunKept.committees_agree {common other : BeaconState preset fork}
    -- Both runs use one setting of the signature checks.
    (one : RunKept common state) (two : RunKept common other) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch common)
    (inRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    (∀ pq : .pq ≤ fork, RecordsHeld common pq ∧ (getCurrentEpoch state).toNat ≤ epoch.toNat + 2 ∧
      (getCurrentEpoch other).toNat ≤ epoch.toNat + 2) →
    CommitteesKept epoch state other ∧
      getCommitteeCountPerSlot other epoch = getCommitteeCountPerSlot state epoch := by
  intro recent
  obtain ⟨keptOne, countOne⟩ := one.committees_count final fixed inRing fun pq =>
    ⟨(recent pq).1, (recent pq).2.1⟩
  obtain ⟨keptTwo, countTwo⟩ := two.committees_count final fixed otherInRing fun pq =>
    ⟨(recent pq).1, (recent pq).2.2⟩
  exact ⟨fun slot index inside => (keptTwo slot index inside).trans
    (keptOne slot index inside).symm, countTwo.trans countOne.symm⟩

end EthLib.Consensus
