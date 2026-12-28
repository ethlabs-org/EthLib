module

public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.MixesKept
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: a run of slots and blocks within one fork keeps the committees of nearby epochs

A run keeps the committees of each epoch up to its start plus `MIN_SEED_LOOKAHEAD`.

Take an epoch whose ring slot no epoch transition of the run writes (`RingApart`).

From PQ the run keeps the attesting set of that epoch instead.

The run must end within the ring of mixes.

The run stays within one fork, as the states of a store do.

Two runs from one state agree on the committees of a nearby epoch and on their count.

Two chains from one state agree on the count when neither crosses into Izar.

From PQ, neither may write over the attesting set of the epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- From PQ, no epoch transition between two states writes the ring slot of `epoch`.

The transition at current epoch `c` writes the update epoch `c + MIN_SEED_LOOKAHEAD + 1`.

It writes into the slot of that epoch modulo `ATTESTING_SET_EPOCHS`. -/
def RingApart {endFork : Base.Fork} (state : BeaconState preset fork)
    (after : BeaconState preset endFork) (epoch : Epoch) : Prop :=
  ∀ c : Epoch, getCurrentEpoch state ≤ c → c < getCurrentEpoch after →
    epoch.toNat % preset.ATTESTING_SET_EPOCHS.toNat ≠
      (c.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) % preset.ATTESTING_SET_EPOCHS.toNat

/-- Let `MIN_SEED_LOOKAHEAD = 1` and the ring have three slots.

Take an epoch at most one after the start of a run that ends at most one epoch after it.

Then the run keeps the slot of that epoch. -/
theorem RingApart.of_window {endFork : Base.Fork} {other : BeaconState preset endFork}
    {epoch : Epoch}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (slots : preset.ATTESTING_SET_EPOCHS = 3)
    (high : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
    (ends : (getCurrentEpoch other).toNat ≤ epoch.toNat + 1) : RingApart state other epoch := by
  intro c low top
  have lowNat := UInt64.le_iff_toNat_le.mp low
  have topNat := UInt64.lt_iff_toNat_lt.mp top
  rw [lookahead, slots]
  simp only [UInt64.reduceToNat]
  omega

/-- Let the slot of an epoch be apart from the transitions of a whole run.

Then it is apart from those of the first part, and `RingApart.right` gives the second part. -/
theorem RingApart.left {middle : BeaconState preset fork} {epoch : Epoch}
    (later : getCurrentEpoch middle ≤ getCurrentEpoch after)
    (apart : RingApart state after epoch) : RingApart state middle epoch :=
  fun c low high => apart c low (UInt64.lt_of_lt_of_le high later)

theorem RingApart.right {middle : BeaconState preset fork} {epoch : Epoch}
    (earlier : getCurrentEpoch state ≤ getCurrentEpoch middle)
    (apart : RingApart state after epoch) : RingApart middle after epoch :=
  fun c low high => apart c (UInt64.le_trans earlier low) high

/-- Take two states with the same read of the attesting set at an epoch.

From PQ they have the same active indices at it, by plain and by checked read. -/
theorem getActiveValidatorIndices_eq_of_getAttestingSet {other : BeaconState preset fork}
    (pq : .pq ≤ fork) {epoch : Epoch}
    (same : getAttestingSet other pq epoch = getAttestingSet state pq epoch) :
    getActiveValidatorIndices other epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked other epoch =
        getActiveValidatorIndicesChecked state epoch := by
  unfold getActiveValidatorIndices getActiveValidatorIndicesChecked
  simp [pq, same]

/-- A block keeps every read of the attesting sets. -/
theorem getAttestingSet_processBlock {block : BeaconBlock preset fork} (pq : .pq ≤ fork)
    (computed : processBlock config checks engine state block = .ok after) (epoch : Epoch) :
    getAttestingSet after pq epoch = getAttestingSet state pq epoch :=
  (setsKept_processBlock computed).getAttestingSet_eq pq epoch

/-- Take an epoch whose ring slot the slot's epoch transition, if any, does not write.

From PQ the slot keeps the read of that epoch. -/
theorem getAttestingSet_advanceSlot (pq : .pq ≤ fork)
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (apart : RingApart state after epoch) :
    getAttestingSet after pq epoch = getAttestingSet state pq epoch := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  -- The caching of the slot writes neither the fork versions nor the ring.
  have same : getAttestingSet run.cached pq epoch = getAttestingSet state pq epoch := by
    rw [cached]
    rfl
  change getAttestingSet run.epoched pq epoch = _
  rw [← same]
  obtain ⟨boundary, crossed⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
  · -- At a boundary the transition runs at the current epoch of the start.
    have slot : run.cached.slot = state.slot := by rw [cached]
    have current : getCurrentEpoch run.cached = getCurrentEpoch state := by
      simp only [getCurrentEpoch, slot]
    have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    refine processEpoch_getAttestingSet pq crossed ?_
    rw [current]
    refine apart _ (UInt64.le_refl _) ?_
    rw [UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    change _ < run.next.toNat / preset.SLOTS_PER_EPOCH.toNat
    omega
  · rw [unchanged]

/-- Two states of one fork, of which the second can follow the first by slots and blocks.

The current epoch never moves back, and the registry never shrinks.

Each RANDAO mix is kept at a position that no epoch between the two current epochs takes.

Before PQ it keeps activity up to the fixed epoch.

Take each epoch whose ring slot no epoch transition of the run writes (`RingApart`).

From PQ it keeps the read of the attesting set of that epoch. -/
structure RunKept (state after : BeaconState preset fork) : Prop where
  later : getCurrentEpoch state ≤ getCurrentEpoch after
  grows : state.validators.data.size ≤ after.validators.data.size
  mixes : ∀ epoch : Epoch, (∀ written : Epoch, getCurrentEpoch state ≤ written →
      written ≤ getCurrentEpoch after →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          epoch % preset.EPOCHS_PER_HISTORICAL_VECTOR) →
    readCircular after.randaoMixes.elements epoch = readCircular state.randaoMixes.elements epoch
  active : fork < .pq → ∀ epoch ≤ activityFixedEpoch state, ForkActiveAt epoch state after
  attesting : ∀ (pq : .pq ≤ fork) (epoch : Epoch), RingApart state after epoch →
    getAttestingSet after pq epoch = getAttestingSet state pq epoch
  sameEpoch : getCurrentEpoch after = getCurrentEpoch state →
    SetsKept state after ∧ ForkActiveKept (activityFixedEpoch state) state after

theorem RunKept.refl (state : BeaconState preset fork) : RunKept state state :=
  ⟨UInt64.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ => ⟨SetsKept.refl _, ForkActiveKept.refl _ _⟩⟩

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
  attesting pq epoch apart :=
    (two.attesting pq epoch (apart.right one.later)).trans
      (one.attesting pq epoch (apart.left two.later))
  sameEpoch same := by
    -- The middle state is in the same epoch, between the two ends.
    have middle : getCurrentEpoch second = getCurrentEpoch first :=
      UInt64.le_antisymm (same ▸ two.later) one.later
    obtain ⟨setsOne, activeOne⟩ := one.sameEpoch middle
    obtain ⟨setsTwo, activeTwo⟩ := two.sameEpoch (same.trans middle.symm)
    have fixedEq : activityFixedEpoch second = activityFixedEpoch first := by
      unfold activityFixedEpoch
      rw [middle]
    exact ⟨setsOne.trans setsTwo, activeOne.trans (fixedEq ▸ activeTwo)⟩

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
    fun early => (activeKept_advanceSlot computed).toForkActiveKept early early,
    fun pq _ apart => getAttestingSet_advanceSlot pq computed apart,
    fun same => by
      obtain ⟨run, rfl⟩ := advanceSlot_steps computed
      obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
      obtain ⟨boundary, -⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
      · -- A slot that ends an epoch moves to the next epoch.
        have step := nextSlot_epoch_of_boundary run.next_toNat boundary
        have sameNat := congrArg UInt64.toNat same
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at sameNat
        change run.next.toNat / preset.SLOTS_PER_EPOCH.toNat = _ at sameNat
        omega
      · -- Otherwise the slot writes neither the sets nor validators.
        refine ⟨?_, fun _ _ _ => ?_⟩
        · change SetsKept _ run.epoched
          rw [unchanged, cached]
          exact SetsKept.of_eq
        · change isActiveAtFork run.epoched _ _ = _
          rw [unchanged, cached]
          rfl⟩

/-- A frame within one slot is a run step when it keeps activity and writes at most one mix.

That mix is the one of its current epoch.

The frame also keeps the attesting sets. -/
theorem RunKept.of_frame (frame : Frame state after) (sets : SetsKept state after)
    (active : ForkActiveKept (activityFixedEpoch state) state after)
    (mixes : MixesKeptBut (getCurrentEpoch state) state after) : RunKept state after := by
  have same : getCurrentEpoch after = getCurrentEpoch state := frame.epochs.1
  exact ⟨same ▸ UInt64.le_refl _, frame.registryGrows,
    fun epoch apart => mixes epoch fun eq =>
      apart _ (UInt64.le_refl _) (same ▸ UInt64.le_refl _) eq.symm,
    fun _ => active, fun pq epoch _ => sets.getAttestingSet_eq pq epoch,
    fun _ => ⟨sets, active⟩⟩

/-- A block is a run step.

A block writes at most the RANDAO mix of an epoch between the current epochs of the run. -/
theorem runKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RunKept state after :=
  .of_frame (frame_processBlock computed) (setsKept_processBlock computed)
    (forkActiveKept_processBlock computed) (mixesKeptBut_processBlock computed)

/-- No upgrade starts at Izar or later, so a chain from there keeps its fork. -/
theorem fork_eq_of_chainSteps_of_izar {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (izar : .izar ≤ first.fork) : last.fork = first.fork := by
  have none : ∀ f : Fork, .izar ≤ f → config.nextConsensusFork f = none := fun f late => by
    cases f <;> first | rfl | exact absurd late (by decide)
  induction steps with
  | refl => rfl
  | tail _ step ih =>
    cases step with
    | block => exact ih
    | slot ok =>
      obtain ⟨advanced, -, upgrades⟩ := bind_ok_iff.mp ok
      refine processUpgrades_induction (forked := ⟨_, advanced⟩)
        (property := fun reached => reached.fork = first.fork)
        (fun {pre _} held upgraded => ?_) ih upgrades
      have next := upgradeNext_fork upgraded
      rw [none pre.fork (held ▸ izar)] at next
      cases next

/-- A chain between two states of one fork keeps what `RunKept` lists. -/
theorem runKept_of_chainSteps {s t : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, s⟩ ⟨fork, t⟩) :
    RunKept s t := by
  generalize last : (⟨fork, t⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing t with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at last
    subst last
    exact .refl _
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · exact (ih rfl).trans (runKept_advanceSlot slot)
    · exact (ih rfl).trans (runKept_processBlock block)

/-- Advancing to a later slot is a run step. -/
theorem runKept_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) : RunKept state after :=
  relation_of_processSlots RunKept RunKept.refl (fun one two => one.trans two)
    (fun ok => runKept_advanceSlot ok) computed

/-- The state transition of a block is a run step. -/
theorem runKept_stateTransition {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    RunKept state after :=
  relation_of_stateTransition RunKept RunKept.refl (fun one two => one.trans two)
    (fun ok => runKept_advanceSlot ok) (fun ok => runKept_processBlock ok) computed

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
  obtain ⟨-, advanced⟩ := processSlots_ok_iff.mp computed
  have lowNat := UInt64.lt_iff_toNat_lt.mp low
  have highNat := UInt64.lt_iff_toNat_lt.mp high
  rw [show slot.toNat - state.slot.toNat =
      (middle.toNat - state.slot.toNat) + (slot.toNat - middle.toNat) by omega] at advanced
  obtain ⟨mid, midOk, restOk⟩ := advanceSlots_add _ advanced
  have midSlot : mid.slot = middle := UInt64.toNat_inj.mp (by
    rw [advanceSlots_slot _ midOk]
    omega)
  exact ⟨mid, processSlots_ok_iff.mpr ⟨low, midOk⟩,
    processSlots_ok_iff.mpr ⟨midSlot ▸ high, midSlot ▸ restOk⟩⟩

/-- Compose a relation from an actual intermediate slot through the remaining slots and block. -/
theorem relation_of_processSlots_of_stateTransition
    -- A relation between two states of the fork.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across the processing of slots up to any slot.
    (slots : ∀ {s t : BeaconState preset fork} {slot : Slot},
      processSlots config checks s slot = .ok t → R s t)
    -- It holds across the processing of any block.
    (block : ∀ {s t : BeaconState preset fork} {b : BeaconBlock preset fork},
      processBlock config checks engine s b = .ok t → R s t)
    -- An intermediate slot `middle`, its state `mid`, a signed block, and whether to validate.
    {middle : Slot}
    {mid : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    -- The slots up to `middle` take `state` to `mid`.
    (midOk : processSlots config checks state middle = .ok mid)
    -- The slot `middle` is at or before the slot of the block.
    (atOrAfter : middle ≤ signed.message.slot)
    -- The state transition takes `state` to `after`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    -- The relation holds from `mid` to `after`.
    R mid after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have slotsOk := run.advancedOk
  have blockOk := run.block.processedOk
  rcases UInt64.lt_or_eq_of_le atOrAfter with before | same
  · obtain ⟨mid', midOk', restOk⟩ :=
      processSlots_split (processSlots_slot midOk).1 before slotsOk
    rw [midOk'.symm.trans midOk |> Except.ok.inj] at restOk
    exact trans (slots restOk) (block blockOk)
  · rw [← same] at slotsOk
    -- Rewrite the left side only: the run's type names the state at the slot.
    conv at blockOk => lhs; rw [Except.ok.inj (slotsOk.symm.trans midOk)]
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

/-- The seed of an epoch is kept when each mix outside the positions of a span of epochs is kept.

The epoch is at most `MIN_SEED_LOOKAHEAD` after the start of the span.

The span ends before the mix that the seed of the epoch reads is written again. -/
theorem getSeed_eq_of_mixes_apart {post : Base.Fork} {other : BeaconState preset post}
    {first last epoch : Epoch}
    -- Each mix at a position that no epoch of the span takes is the same in both states.
    (mixes : ∀ read : Epoch, (∀ written : Epoch, first ≤ written → written ≤ last →
        written % preset.EPOCHS_PER_HISTORICAL_VECTOR ≠
          read % preset.EPOCHS_PER_HISTORICAL_VECTOR) →
      readCircular other.randaoMixes.elements read = readCircular state.randaoMixes.elements read)
    -- The epoch is at most the start of the span plus `MIN_SEED_LOOKAHEAD`.
    (final : epoch.toNat ≤ first.toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The span ends before the mix that the seed of the epoch reads is written again.
    (inRing : last.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Any seed domain type.
    (domainType : DomainType) :
    -- The seed of the epoch is the same in both states.
    getSeed other epoch domainType = getSeed state epoch domainType := by
  -- The seed reads the mix `MIN_SEED_LOOKAHEAD + 1` epochs back, which no epoch of the span takes.
  refine getSeed_eq_of_mix domainType fun shifted reads =>
    mixes shifted fun written low high same => ?_
  have lowLe := UInt64.le_iff_toNat_le.mp low
  have highLe := UInt64.le_iff_toNat_le.mp high
  have same := congrArg UInt64.toNat same
  rw [UInt64.toNat_mod, UInt64.toNat_mod] at same
  exact Nat.mod_ne_of_sub_lt (low := written.toNat) (high := shifted.toNat)
    (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) same.symm

/-- Take each epoch up to the fixed epoch of a run's start.

The run keeps the active indices of that epoch, by plain and by checked read.

From PQ no epoch transition of the run may write the ring slot of the epoch. -/
theorem RunKept.activeIndices (run : RunKept state after) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch state)
    (recent : (.pq ≤ fork → RingApart state after epoch)) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch =
        getActiveValidatorIndicesChecked state epoch := by
  by_cases pq : .pq ≤ fork
  · exact getActiveValidatorIndices_eq_of_getAttestingSet pq (run.attesting pq epoch (recent pq))
  · have early := Nat.lt_of_not_le pq
    -- Before PQ there are no attesting sets to agree on.
    exact ⟨(run.active early epoch fixed).getActiveValidatorIndices_eq
        (sets := fun pq => absurd pq (Nat.not_le_of_lt early)),
      (run.active early epoch fixed).getActiveValidatorIndicesChecked_eq
        (sets := fun pq => absurd pq (Nat.not_le_of_lt early))⟩

/-- Take a run within one epoch, and each epoch up to the fixed epoch of its start.

The run keeps the active indices of that epoch, by plain and by checked read.

It writes no attesting set, so it needs no condition on them. -/
theorem RunKept.activeIndices_of_sameEpoch (run : RunKept state after)
    (same : getCurrentEpoch after = getCurrentEpoch state) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch state) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch =
        getActiveValidatorIndicesChecked state epoch := by
  obtain ⟨sets, active⟩ := run.sameEpoch same
  by_cases pq : .pq ≤ fork
  · exact getActiveValidatorIndices_eq_of_getAttestingSet pq (sets.getAttestingSet_eq pq epoch)
  · exact ⟨(active epoch fixed).getActiveValidatorIndices_eq
        (sets := fun pq _ => sets.getAttestingSet_eq pq epoch),
      (active epoch fixed).getActiveValidatorIndicesChecked_eq
        (sets := fun pq _ => sets.getAttestingSet_eq pq epoch)⟩

/-- A run that keeps the active indices of an early enough epoch also keeps its attester seed. -/
private theorem RunKept.seedKept
    -- The state `after` follows `state` by a run of slots and blocks within one fork.
    (run : RunKept state after)
    {epoch : Epoch}
    -- The epoch is at most the current epoch of `state` plus `MIN_SEED_LOOKAHEAD`.
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The run keeps the active indices of the epoch.
    (indices : getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      getActiveValidatorIndicesChecked after epoch = getActiveValidatorIndicesChecked state epoch)
    -- The run ends before the mix that the seed of the epoch reads is written again.
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The active indices of the epoch are the same in both states.
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch ∧
      -- The checked active indices of the epoch are the same in both states.
      getActiveValidatorIndicesChecked after epoch = getActiveValidatorIndicesChecked state epoch ∧
      -- The attester seed of the epoch is the same in both states.
      getSeed after epoch DOMAIN_BEACON_ATTESTER = getSeed state epoch DOMAIN_BEACON_ATTESTER := by
  obtain ⟨active, checked⟩ := indices
  -- The seed reads the mix `MIN_SEED_LOOKAHEAD + 1` epochs before the epoch, final by the bound.
  exact ⟨active, checked,
    getSeed_eq_of_mixes_apart run.mixes final inRing _⟩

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
    (.pq ≤ fork → RingApart state after epoch) →
    CommitteesKept epoch state after := fun recent =>
  let ⟨_, checked, seed⟩ := run.seedKept final (run.activeIndices fixed recent) inRing
  CommitteesKept.of_seed checked seed

/-- A run keeps the attesters of each attestation of an early enough epoch. -/
theorem RunKept.getAttestingIndices_eq
    -- The run moves no epoch back, never shrinks the registry, and keeps mixes and activity.
    (run : RunKept state after)
    -- An attestation.
    {attestation : Attestation preset fork}
    -- The attestation epoch is at most the current epoch of `state` plus `MIN_SEED_LOOKAHEAD`.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The attestation epoch is at most the epoch up to which the activity of `state` is fixed.
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch state)
    -- The current epoch of `after` + lookahead + 1 is below the attestation epoch + mix length.
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- From PQ, no epoch transition of the run writes the ring slot of the attestation epoch.
    (.pq ≤ fork →
      RingApart state after (computeEpochAtSlot preset attestation.data.slot)) →
    -- The attesters of the attestation are the same in both states.
    getAttestingIndices after attestation = getAttestingIndices state attestation := fun recent =>
  let ⟨_, checked, seed⟩ := run.seedKept final (run.activeIndices fixed recent) inRing
  getAttestingIndices_eq_of_seed checked seed

/-- A run through the next epoch keeps the attesters of a pending attestation of its start.

The attestation's epoch is at most the start's, and the run ends at most one epoch after it.

From PQ no epoch transition of the run may write the ring slot of the attestation's epoch. -/
theorem RunKept.getPendingAttestingIndices_eq (run : RunKept state after)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {pending : PendingAttestation preset}
    (starts : computeEpochAtSlot preset pending.data.slot ≤ getCurrentEpoch state)
    (ends : (getCurrentEpoch after).toNat ≤
      (computeEpochAtSlot preset pending.data.slot).toNat + 1)
    (apart : .pq ≤ fork →
      RingApart state after (computeEpochAtSlot preset pending.data.slot)) :
    getPendingAttestingIndices after pending = getPendingAttestingIndices state pending := by
  have startsNat := UInt64.le_iff_toNat_le.mp starts
  have committees : CommitteesKept (computeEpochAtSlot preset pending.data.slot) state after :=
    run.committeesKept (by omega)
      (UInt64.le_trans starts (getCurrentEpoch_le_activityFixedEpoch state)) (by omega)
      apart
  unfold getPendingAttestingIndices
  rw [committees pending.data.slot pending.data.index rfl]

/-- A run keeps the committees of an epoch, and their count per slot.

The count needs no bound beyond those the committees need. -/
theorem RunKept.committees_count (run : RunKept state after) {epoch : Epoch}
    (final : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fixed : epoch ≤ activityFixedEpoch state)
    (inRing : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    (.pq ≤ fork → RingApart state after epoch) →
    CommitteesKept epoch state after ∧
      getCommitteeCountPerSlot after epoch = getCommitteeCountPerSlot state epoch := by
  intro recent
  refine ⟨run.committeesKept final fixed inRing recent, ?_⟩
  unfold getCommitteeCountPerSlot
  rw [(run.activeIndices fixed recent).1]

/-- A run within one epoch keeps the committees of an epoch, and their count per slot.

It needs no condition on the attesting sets, since it writes none. -/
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
  refine ⟨CommitteesKept.of_seed checked seed, ?_⟩
  unfold getCommitteeCountPerSlot
  rw [indices.1]

/-- Two runs from one state agree on the committees of an epoch, and on their count per slot. -/
theorem RunKept.committees_agree {common other : BeaconState preset fork}
    -- The state `state` follows the common state by a run of slots and blocks within one fork.
    (one : RunKept common state)
    -- The state `other` follows the common state by a run of slots and blocks within one fork.
    (two : RunKept common other) {epoch : Epoch}
    -- The epoch is at most the current epoch of the common state plus `MIN_SEED_LOOKAHEAD`.
    (final : epoch.toNat ≤ (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The epoch is at most the epoch up to which the activity of the common state is fixed.
    (fixed : epoch ≤ activityFixedEpoch common)
    -- The run to `state` ends before the mix that the seed of the epoch reads is written again.
    (inRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `other` ends before that mix is written again.
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- From PQ, no epoch transition of either run writes the ring slot of the epoch.
    (.pq ≤ fork → RingApart common state epoch ∧ RingApart common other epoch) →
    -- The committees of the epoch are the same in `state` and `other`.
    CommitteesKept epoch state other ∧
      -- The number of committees per slot of the epoch is the same.
      getCommitteeCountPerSlot other epoch = getCommitteeCountPerSlot state epoch := by
  intro recent
  obtain ⟨keptOne, countOne⟩ := one.committees_count final fixed inRing fun pq => (recent pq).1
  obtain ⟨keptTwo, countTwo⟩ := two.committees_count final fixed otherInRing fun pq =>
    (recent pq).2
  exact ⟨fun slot index inside => (keptTwo slot index inside).trans
    (keptOne slot index inside).symm, countTwo.trans countOne.symm⟩

/-- A chain that does not cross into Izar keeps the active validators of an epoch.

Before PQ the epoch must be fixed, and from PQ the chain must not write over its attesting set. -/
private theorem getActiveValidatorIndices_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (uncrossed : IzarUncrossed first.fork last.fork) {epoch : Epoch}
    (fixed : first.fork < .pq → epoch ≤ activityFixedEpoch first.state)
    (ring : .pq ≤ first.fork → RingApart first.state last.state epoch) :
    getActiveValidatorIndices last.state epoch = getActiveValidatorIndices first.state epoch := by
  rcases uncrossed with early | izar
  · have lastPq : last.fork < .pq := Nat.lt_trans early (by decide)
    have firstPq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps steps) lastPq
    exact (activeKept_of_chainSteps_of_beforePq steps early).getActiveValidatorIndices_eq
      (fixed firstPq) firstPq lastPq
  · -- From Izar the chain stays within one fork.
    have same := fork_eq_of_chainSteps_of_izar steps izar
    obtain ⟨_, first⟩ := first
    obtain ⟨_, last⟩ := last
    dsimp only at same fixed ring
    subst same
    have run := runKept_of_chainSteps steps
    rcases Nat.lt_or_ge _ _ with before | pq
    · exact (run.activeIndices (fixed before) ring).1
    · have sets := run.attesting pq epoch (ring pq)
      exact (getActiveValidatorIndices_eq_of_getAttestingSet pq sets).1

/-- Two runs of chain steps from one shared state list the same active validators.

Before PQ that holds in each epoch up to the fixed epoch of the shared state.

That epoch is its current epoch plus `MAX_SEED_LOOKAHEAD`, capped at `2^64 - 1`.

From PQ it holds while neither run writes over the attesting set of the epoch.

Neither run may cross into Izar, whose upgrade exits validators and draws new attesting sets. -/
theorem getActiveValidatorIndices_eq_of_chainSteps {shared left right : ForkedBeaconState preset}
    -- Chain steps reach `left` and `right` from `shared`.
    (toLeft : Relation.ReflTransGen (ChainStep config checks) shared left)
    (toRight : Relation.ReflTransGen (ChainStep config checks) shared right)
    -- Each run ends before Izar or starts from Izar.
    (leftUncrossed : IzarUncrossed shared.fork left.fork)
    (rightUncrossed : IzarUncrossed shared.fork right.fork) {epoch : Epoch}
    -- Before PQ, the activity of the epoch is fixed at `shared`.
    (fixed : shared.fork < .pq → epoch ≤ activityFixedEpoch shared.state)
    -- From PQ, no epoch transition of either run writes over the attesting set of the epoch.
    (ring : .pq ≤ shared.fork →
      RingApart shared.state left.state epoch ∧ RingApart shared.state right.state epoch) :
    -- Both states list the same active validators.
    getActiveValidatorIndices left.state epoch = getActiveValidatorIndices right.state epoch :=
  (getActiveValidatorIndices_of_chainSteps toLeft leftUncrossed fixed fun pq => (ring pq).1).trans
    (getActiveValidatorIndices_of_chainSteps toRight rightUncrossed fixed fun pq =>
      (ring pq).2).symm

/-- Two states that chain steps reach from one state have the same count of committees per slot.

The premises are those of `getActiveValidatorIndices_eq_of_chainSteps`. -/
theorem getCommitteeCountPerSlot_eq_of_chainSteps {base duty last : ForkedBeaconState preset}
    -- Before PQ, the activity of the epoch is fixed at `base`.
    {epoch : Epoch} (fixed : base.fork < .pq → epoch ≤ activityFixedEpoch base.state)
    -- Chain steps reach `duty` and `last` from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    -- Each run ends before Izar or starts from Izar.
    (dutyUncrossed : IzarUncrossed base.fork duty.fork)
    (lastUncrossed : IzarUncrossed base.fork last.fork)
    -- From PQ, no epoch transition of either run writes over the attesting set of the epoch.
    (ring : .pq ≤ base.fork →
      RingApart base.state duty.state epoch ∧ RingApart base.state last.state epoch) :
    -- Both states give the same count.
    getCommitteeCountPerSlot last.state epoch = getCommitteeCountPerSlot duty.state epoch := by
  rw [getCommitteeCountPerSlot, getCommitteeCountPerSlot,
    getActiveValidatorIndices_eq_of_chainSteps toDuty toLast dutyUncrossed lastUncrossed fixed ring]

end EthLib.Consensus
