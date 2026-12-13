module

public import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# Proofs: each state of a run holds the attesting sets of a window of epochs

The port of R3's `RingHolds` (`review/pq-ring/PqRing/WellFormed.lean`) to the library.

From PQ, a read succeeds exactly in the window of the current epoch.

That window runs from one epoch before to one after.

The upgrade fills the window of its epoch.

Since spec 48c8fb1c7 it writes an empty set for the epoch before.

The attesting set update at epoch `E` writes `E + 2` over the slot of `E - 1`.

That moves the window to `E + 1`, and the slot that ends the epoch moves the current epoch there.

Every other step keeps every read.

So the sets of the current and of the previous epoch are held at every state of a run.

The window needs `MIN_SEED_LOOKAHEAD = 1` and `ATTESTING_SET_EPOCHS = 3`, as in both presets.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- `e` is in the window `c - 1 .. c + 1` of epoch `c`. -/
def inWindow (c : Nat) (e : Epoch) : Prop :=
  c ≤ e.toNat + 1 ∧ e.toNat ≤ c + 1

/-- From PQ, at each epoch, a read succeeds exactly in the window of `c`.

Since spec 48c8fb1c7 a read does not look at the fork epoch, so neither does the window. -/
def RingHolds (state : BeaconState preset fork) (c : Nat) : Prop :=
  ∀ (pq : .pq ≤ fork) (e : Epoch),
    ((∃ attestingSet, getAttestingSet state pq e = .ok attestingSet) ↔ inWindow c e)

/-- A step that keeps every set read keeps the window. -/
theorem RingHolds.of_setsKept {state after : BeaconState preset fork} {c : Nat}
    (hold : RingHolds state c) (kept : SetsKept state after) : RingHolds after c := by
  intro pq e
  rw [kept.getAttestingSet_eq]
  exact hold pq e

/-- A window given by an equal epoch is the same window. -/
theorem RingHolds.window_eq {state : BeaconState preset fork} {c c' : Nat} (same : c = c')
    (hold : RingHolds state c) : RingHolds state c' :=
  same ▸ hold

/-- Before PQ every state holds every window, since no set is read. -/
theorem RingHolds.of_lt (before : fork < .pq) (state : BeaconState preset fork) (c : Nat) :
    RingHolds state c :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- The window of the current epoch holds its set and that of the epoch before. -/
theorem RingHolds.held {state : BeaconState preset fork} {c : Nat} (hold : RingHolds state c)
    {e : Epoch} (window : inWindow c e) : AttestingSetHeld state e := by
  intro pq
  exact (hold pq e).mpr window

/-- A state that holds the window of its current epoch holds the set of that epoch. -/
theorem RingHolds.held_current {state : BeaconState preset fork}
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    AttestingSetHeld state (getCurrentEpoch state) :=
  hold.held ⟨by omega, by omega⟩

/-- A state that holds the window of its current epoch holds the set of the epoch before. -/
theorem RingHolds.held_previous {state : BeaconState preset fork}
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    AttestingSetHeld state (getPreviousEpoch state) := by
  have previous : (getPreviousEpoch state).toNat = (getCurrentEpoch state).toNat - 1 := by
    rw [getPreviousEpoch, Uint64.toNat_saturatingSub, UInt64.toNat_one]
  exact hold.held ⟨by omega, by omega⟩

/-! ## Reads of the ring -/

/-- A read succeeds exactly when the ring slot holds that epoch. -/
theorem exists_getAttestingSet_iff {state : BeaconState preset fork} {pq : .pq ≤ fork}
    {e : Epoch} :
    (∃ attestingSet, getAttestingSet state pq e = .ok attestingSet) ↔
      ∃ attestingSet, readCircular (state.attestingSets pq) e = .ok attestingSet ∧
        attestingSet.epoch = e := by
  unfold getAttestingSet
  dsimp only
  cases readCircular (state.attestingSets pq) e with
  | error => simp [bind, Except.bind]
  | ok attestingSet =>
    by_cases same : attestingSet.epoch = e
    · simp [same, bind, Except.bind, pure, Except.pure]
    · simp [same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- After one write, the slot of the written epoch holds the written set.

Every slot of another residue holds what it held. -/
theorem exists_readCircular_writeCircular_iff {ring written : Vector (AttestingSet preset)
      preset.ATTESTING_SET_EPOCHS.toNat} {w e : Epoch} {set : AttestingSet preset}
    (computed : writeCircular ring w set = .ok written) (setEpoch : set.epoch = w) :
    (∃ attestingSet, readCircular written e = .ok attestingSet ∧ attestingSet.epoch = e) ↔
      (w % preset.ATTESTING_SET_EPOCHS = e % preset.ATTESTING_SET_EPOCHS ∧ w = e) ∨
        (w % preset.ATTESTING_SET_EPOCHS ≠ e % preset.ATTESTING_SET_EPOCHS ∧
          ∃ attestingSet, readCircular ring e = .ok attestingSet ∧ attestingSet.epoch = e) := by
  by_cases same : w % preset.ATTESTING_SET_EPOCHS = e % preset.ATTESTING_SET_EPOCHS
  · have read : readCircular written e = .ok set := by
      rw [← readCircular_writeCircular computed]
      unfold readCircular
      split
      · rfl
      · simp only [Except.ok.injEq]
        congr 2
        exact same.symm
    simp only [read, same, Except.ok.injEq, exists_eq_left', setEpoch, true_and, ne_eq,
      not_true_eq_false, false_and, or_false]
  · rw [readCircular_writeCircular_of_ne computed same]
    simp [same]

/-- With three slots, two epochs share a slot exactly when their values do modulo 3. -/
theorem mod_eq_iff_of_three (three : preset.ATTESTING_SET_EPOCHS = 3) {w e : Epoch} :
    w % preset.ATTESTING_SET_EPOCHS = e % preset.ATTESTING_SET_EPOCHS ↔
      w.toNat % 3 = e.toNat % 3 := by
  rw [three, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_mod]
  rfl

/-! ## The writes of the window -/

/-- The update at epoch `E` turns the window `E - 1 .. E + 1` into `E .. E + 2`.

It writes the set of `E + 2` over the slot of `E - 1`, and keeps the slot. -/
theorem RingHolds.of_processAttestingSetUpdate
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after)
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    after.slot = state.slot ∧ RingHolds after ((getCurrentEpoch state).toNat + 1) := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  -- The epoch written is the current one plus two.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  refine ⟨rfl, fun late e => ?_⟩
  have old := hold late e
  rw [exists_getAttestingSet_iff (state := state)] at old
  rw [exists_getAttestingSet_iff]
  change (∃ attestingSet, readCircular ring e = .ok attestingSet ∧ attestingSet.epoch = e) ↔ _
  rw [exists_readCircular_writeCircular_iff ringOk writtenEpoch]
  change _ ∨ _ ∧ (∃ attestingSet, readCircular (state.attestingSets late) e = .ok attestingSet ∧
    attestingSet.epoch = e) ↔ _
  rw [old]
  simp only [ne_eq, mod_eq_iff_of_three three, ← UInt64.toNat_inj, inWindow]
  omega

/-- The upgrade writes the sets of `F - 1`, `F` and `F + 1` over a ring of empty sets.

So does `upgrade_to_pq` at spec 48c8fb1c7.

At `GENESIS_EPOCH` there is no epoch before, and the empty slot holds epoch 0, which is written.

So it fills the window of its epoch.

It keeps the fork versions and the slot. -/
theorem RingHolds.of_upgradeAttestingSets (three : preset.ATTESTING_SET_EPOCHS = 3)
    {p q : BeaconState preset .pq} (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default) :
    q.forkVersions = p.forkVersions ∧ q.slot = p.slot ∧ RingHolds q (getCurrentEpoch p).toNat := by
  rw [upgradeAttestingSets_eq (upgradeAttestingSets_next ok)] at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp ok
  have nextEq := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
  -- The ring before the writes holds the empty set of epoch 0 in every slot.
  have initial : ∀ e : Epoch, (∃ attestingSet, readCircular (p.attestingSets (Nat.le_refl _)) e =
      .ok attestingSet ∧ attestingSet.epoch = e) ↔ e = 0 := by
    intro e
    rw [empty]
    unfold readCircular
    have nonzero : preset.ATTESTING_SET_EPOCHS ≠ 0 := by rw [three]; decide
    simp only [nonzero, ↓reduceDIte, Vector.getElem_replicate, Except.ok.injEq, exists_eq_left']
    show (AttestingSet.empty 0 : AttestingSet preset).epoch = e ↔ e = 0
    simp only [AttestingSet.empty]
    exact eq_comm
  -- The empty set of the epoch before the upgrade, written first.
  have before : middle.forkVersions = p.forkVersions ∧ middle.slot = p.slot ∧
      ∀ e : Epoch, (∃ attestingSet, readCircular (middle.attestingSets (Nat.le_refl _)) e =
          .ok attestingSet ∧ attestingSet.epoch = e) ↔
        (0 < (getCurrentEpoch p).toNat ∧ e.toNat + 1 = (getCurrentEpoch p).toNat) ∨
          (e.toNat = 0 ∧ ¬ (0 < (getCurrentEpoch p).toNat ∧
            e.toNat % 3 = ((getCurrentEpoch p).toNat - 1) % 3)) := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · rename_i positive
      obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
      simp only [pure, Except.pure, Except.ok.injEq] at middleOk
      subst middleOk
      refine ⟨rfl, rfl, fun e => ?_⟩
      change (∃ attestingSet, readCircular ring e = .ok attestingSet ∧ attestingSet.epoch = e) ↔ _
      rw [exists_readCircular_writeCircular_iff ringOk rfl, initial]
      have pos : 0 < (getCurrentEpoch p).toNat := by
        have := UInt64.lt_iff_toNat_lt.mp positive
        simpa [GENESIS_EPOCH] using this
      have one : (1 : UInt64) ≤ getCurrentEpoch p :=
        UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega)
      simp only [ne_eq, mod_eq_iff_of_three three, ← UInt64.toNat_inj,
        UInt64.toNat_sub_of_le _ _ one, UInt64.toNat_one, UInt64.toNat_zero]
      omega
    · rename_i genesis
      cases middleOk
      refine ⟨rfl, rfl, fun e => ?_⟩
      rw [initial]
      have zero : (getCurrentEpoch p).toNat = 0 := by
        have := mt UInt64.lt_iff_toNat_lt.mpr genesis
        simp only [GENESIS_EPOCH, UInt64.toNat_zero] at this
        omega
      simp only [← UInt64.toNat_inj, UInt64.toNat_zero]
      omega
  simp only [List.foldlM_cons, List.foldlM_nil] at folded
  obtain ⟨first, firstOk, folded⟩ := bind_ok_iff.mp folded
  obtain ⟨second, secondOk, folded⟩ := bind_ok_iff.mp folded
  simp only [pure, Except.pure, Except.ok.injEq] at folded
  subst folded
  unfold writeUpgradeAttestingSet at firstOk secondOk
  obtain ⟨set₁, set₁Ok, firstOk⟩ := bind_ok_iff.mp firstOk
  obtain ⟨ring₁, ring₁Ok, firstOk⟩ := bind_ok_iff.mp firstOk
  simp only [pure, Except.pure, Except.ok.injEq] at firstOk
  subst firstOk
  obtain ⟨set₂, set₂Ok, secondOk⟩ := bind_ok_iff.mp secondOk
  obtain ⟨ring₂, ring₂Ok, secondOk⟩ := bind_ok_iff.mp secondOk
  simp only [pure, Except.pure, Except.ok.injEq] at secondOk
  subst secondOk
  have epoch₁ := (computeUpgradeAttestingSet_spec set₁Ok).1
  have epoch₂ := (computeUpgradeAttestingSet_spec set₂Ok).1
  refine ⟨before.1, before.2.1, fun late e => ?_⟩
  rw [exists_getAttestingSet_iff]
  change (∃ attestingSet, readCircular ring₂ e = .ok attestingSet ∧ attestingSet.epoch = e) ↔ _
  rw [exists_readCircular_writeCircular_iff ring₂Ok epoch₂]
  change _ ∨ _ ∧ (∃ attestingSet, readCircular ring₁ e = .ok attestingSet ∧
    attestingSet.epoch = e) ↔ _
  rw [exists_readCircular_writeCircular_iff ring₁Ok epoch₁]
  change _ ∨ _ ∧ (_ ∨ _ ∧ (∃ attestingSet, readCircular (middle.attestingSets (Nat.le_refl _))
    e = .ok attestingSet ∧ attestingSet.epoch = e)) ↔ _
  rw [before.2.2]
  simp only [ne_eq, mod_eq_iff_of_three three, ← UInt64.toNat_inj, inWindow]
  omega

/-- The upgrade to PQ fills the window of its epoch. -/
theorem RingHolds.of_upgradeToPq (three : preset.ATTESTING_SET_EPOCHS = 3)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) :
    RingHolds post (getCurrentEpoch post).toNat := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, merged, -, upgraded⟩ := ok
  replace upgraded := upgradeToPqMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToPqMergedLookahead at upgraded
  obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  rename_i sets setsOk
  split at upgraded
  · cases upgraded
  simp only [Except.ok.injEq] at upgraded
  subst upgraded
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The lookahead and the queues keep the slot and every set read.
  obtain ⟨-, slot, hold⟩ := RingHolds.of_upgradeAttestingSets three setsOk (fun _ => rfl)
  refine RingHolds.window_eq ?_ (hold.of_setsKept .of_eq)
  simp only [getCurrentEpoch, slot]

/-! ## The window along a run -/

/-- From PQ, an epoch moves the window on by one.

The update writes the next epoch, and the other stages keep every set read. -/
theorem RingHolds.of_processEpoch
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    RingHolds after ((getCurrentEpoch state).toNat + 1) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have slot := (stepKeeps_epochTrace altair head).2.1
  have atUpdate : RingHolds before (getCurrentEpoch before).toNat := by
    refine RingHolds.window_eq ?_ (hold.of_setsKept headSets)
    simp only [getCurrentEpoch, slot]
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have written := (RingHolds.of_processAttestingSetUpdate lookahead three edge atUpdate).2
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  refine RingHolds.window_eq ?_ (written.of_setsKept tailSets)
  simp only [getCurrentEpoch, slot]

/-- From PQ, a slot keeps the window of its current epoch. -/
theorem RingHolds.of_advanceSlot
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    RingHolds after (getCurrentEpoch after).toNat := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedSlot : run.cached.slot = state.slot := by rw [cachedEq]
  have cached : RingHolds run.cached (getCurrentEpoch state).toNat :=
    hold.of_setsKept (by rw [cachedEq]; exact .of_eq)
  have next := run.next_toNat
  -- The result has the slot after; its epoch moves on exactly when the epoch ran.
  have resultEpoch : (getCurrentEpoch run.result).toNat = run.next.toNat /
      preset.SLOTS_PER_EPOCH.toNat := getCurrentEpoch_toNat _
  have stateEpoch := getCurrentEpoch_toNat state
  obtain ⟨last, epochedOk⟩ | ⟨notLast, same⟩ := epochIfLast_cases run.epochedOk
  · have moved := RingHolds.of_processEpoch lookahead three pq epochedOk
      (RingHolds.window_eq (by simp only [getCurrentEpoch, cachedSlot]) cached)
    refine RingHolds.window_eq ?_ (moved.of_setsKept (after := run.result) .of_eq)
    have divides : preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat := by
      have := congrArg UInt64.toNat last
      rw [UInt64.toNat_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    rw [resultEpoch, next, Nat.succ_div, getCurrentEpoch_toNat, cachedSlot]
    simp only [next ▸ divides, ↓reduceIte]
  · refine RingHolds.window_eq ?_ (cached.of_setsKept (after := run.result)
      (SetsKept.of_eq (by show run.epoched.forkVersions = _; rw [same])
        (by show run.epoched.attestingSets = _; rw [same])))
    have notDivides : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat := by
      intro divides
      apply notLast
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod]
      exact Nat.mod_eq_zero_of_dvd divides
    rw [resultEpoch, next, Nat.succ_div, stateEpoch]
    simp only [next ▸ notDivides, ↓reduceIte, Nat.add_zero]

/-- One step of a run keeps the window of the current epoch.

Before PQ it holds as no set is read, and the upgrade to PQ fills it. -/
theorem Step.ringHolds
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (hold : RingHolds x.state (getCurrentEpoch x.state).toNat) :
    RingHolds y.state (getCurrentEpoch y.state).toNat := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _ _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact RingHolds.of_advanceSlot lookahead three early advancedOk hold
    | block engine signed due computed =>
      -- A block keeps the slot and every set read.
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      have frame := frame_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets frame
      refine RingHolds.window_eq ?_ (hold.of_setsKept sets)
      simp only [getCurrentEpoch, frame.slot]
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ RingHolds u.state (getCurrentEpoch u.state).toNat)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (RingHolds.of_upgradeToPq three ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | held
      · exact absurd late (Nat.not_le_of_lt before)
      · exact held
    | block => exact absurd late early

/-- The ring window of a preset: `MIN_SEED_LOOKAHEAD = 1` and three attesting-set slots.

Take an epoch at most one after the start of a run that ends at most one epoch after it.

From PQ the run then keeps the set of that epoch (`RingApart`).

The longest seed lookahead also exceeds the least one.

So from PQ the slots and blocks of a run keep the attesting sets well formed.

`AttestingSetsWellFormed.of_advanceSlot` shows that.

The first two fields keep the projections `.1` and `.2`. -/
structure RingWindow (preset : Preset) : Prop where
  /-- The least seed lookahead is one epoch. -/
  lookahead : preset.MIN_SEED_LOOKAHEAD = 1
  /-- The ring has three slots. -/
  three : preset.ATTESTING_SET_EPOCHS = 3
  /-- The longest seed lookahead exceeds the least one. -/
  seedRoom : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat

theorem RingWindow.mainnet : RingWindow Preset.mainnet := ⟨rfl, rfl, by decide⟩

theorem RingWindow.minimal : RingWindow Preset.minimal := ⟨rfl, rfl, by decide⟩

/-- Each state of a run holds the window of its current epoch.

It needs `MIN_SEED_LOOKAHEAD = 1` and `ATTESTING_SET_EPOCHS = 3`, as in both presets.

A run that starts before PQ meets `start` at once. -/
theorem Run.ringHolds
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (start : RingHolds first.state (getCurrentEpoch first.state).toNat) :
    RingHolds last.state (getCurrentEpoch last.state).toNat := by
  induction run with
  | nil => exact start
  | snoc _ step hold => exact step.ringHolds lookahead three hold

/-- Each state of a run holds the attesting set of its current epoch. -/
theorem Run.attestingSetHeld_current
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (start : RingHolds first.state (getCurrentEpoch first.state).toNat) :
    AttestingSetHeld last.state (getCurrentEpoch last.state) :=
  (run.ringHolds lookahead three start).held_current

/-- Each state of a run holds the attesting set of the epoch before its current one. -/
theorem Run.attestingSetHeld_previous
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (start : RingHolds first.state (getCurrentEpoch first.state).toNat) :
    AttestingSetHeld last.state (getPreviousEpoch last.state) :=
  (run.ringHolds lookahead three start).held_previous

end EthLib.Consensus
