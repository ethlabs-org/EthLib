module

public import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# Proofs: each state of a run holds the attesting sets of a window of epochs

The port of R3's `RingHolds` (`review/pq-ring/PqRing/WellFormed.lean`) to the library.

From the fork epoch on, a read of an epoch succeeds exactly when that epoch is in the window of
the current epoch, one before to one after.

The upgrade fills the window of its epoch.

The attesting set update at epoch `E` writes `E + 2` over the slot of `E - 1`, which moves the
window to `E + 1`, and the slot that ends the epoch moves the current epoch there.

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

/-- From PQ, at each epoch from the fork epoch on, a read succeeds exactly in the window of `c`.
-/
def RingHolds (state : BeaconState preset fork) (c : Nat) : Prop :=
  ∀ (pq : .pq ≤ fork) (e : Epoch), state.forkVersions.epoch ≤ e →
    ((∃ attestingSet, getAttestingSet state pq e = .ok attestingSet) ↔ inWindow c e)

/-- A step that keeps every set read keeps the window. -/
theorem RingHolds.of_setsKept {state after : BeaconState preset fork} {c : Nat}
    (hold : RingHolds state c) (kept : SetsKept state after) : RingHolds after c := by
  intro pq e le
  rw [kept.getAttestingSet_eq]
  exact hold pq e (kept.1 ▸ le)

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
  by_cases before : e < state.forkVersions.epoch
  · exact ⟨.empty e, by simp [getAttestingSet, before, pure, Except.pure]⟩
  · exact (hold pq e (UInt64.not_lt.mp before)).mpr window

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

/-- From the fork epoch on, a read succeeds exactly when the ring slot holds that epoch. -/
theorem exists_getAttestingSet_iff {state : BeaconState preset fork} {pq : .pq ≤ fork}
    {e : Epoch} (le : state.forkVersions.epoch ≤ e) :
    (∃ attestingSet, getAttestingSet state pq e = .ok attestingSet) ↔
      ∃ attestingSet, readCircular (state.attestingSets pq) e = .ok attestingSet ∧
        attestingSet.epoch = e := by
  unfold getAttestingSet
  simp only [UInt64.not_lt.mpr le, ↓reduceIte]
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
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := updateCore_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  -- The epoch written is the current one plus two.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  refine ⟨rfl, fun late e le => ?_⟩
  have old := hold late e le
  rw [exists_getAttestingSet_iff (state := state) le] at old
  rw [exists_getAttestingSet_iff le]
  change (∃ attestingSet, readCircular ring e = .ok attestingSet ∧ attestingSet.epoch = e) ↔ _
  rw [exists_readCircular_writeCircular_iff ringOk writtenEpoch]
  change _ ∨ _ ∧ (∃ attestingSet, readCircular (state.attestingSets late) e = .ok attestingSet ∧
    attestingSet.epoch = e) ↔ _
  rw [old]
  simp only [ne_eq, mod_eq_iff_of_three three, ← UInt64.toNat_inj, inWindow]
  omega

/-- The upgrade writes the sets of its epoch and the next over a ring of empty sets.

So it fills the window of its epoch, from its fork epoch on, and keeps the fork versions and the
slot. -/
theorem RingHolds.of_upgradeAttestingSets (three : preset.ATTESTING_SET_EPOCHS = 3)
    {p q : BeaconState preset .pq} (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default)
    (fork : p.forkVersions.epoch = getCurrentEpoch p) :
    q.forkVersions = p.forkVersions ∧ q.slot = p.slot ∧ RingHolds q (getCurrentEpoch p).toNat := by
  unfold upgradeAttestingSets at ok
  obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp ok
  have nextEq := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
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
  refine ⟨rfl, rfl, fun late e le => ?_⟩
  rw [exists_getAttestingSet_iff le]
  change (∃ attestingSet, readCircular ring₂ e = .ok attestingSet ∧ attestingSet.epoch = e) ↔ _
  rw [exists_readCircular_writeCircular_iff ring₂Ok epoch₂]
  change _ ∨ _ ∧ (∃ attestingSet, readCircular ring₁ e = .ok attestingSet ∧
    attestingSet.epoch = e) ↔ _
  rw [exists_readCircular_writeCircular_iff ring₁Ok epoch₁]
  -- The ring before the writes holds the empty set of epoch 0 in every slot.
  have initial : (∃ attestingSet, readCircular (p.attestingSets (Nat.le_refl _)) e =
      .ok attestingSet ∧ attestingSet.epoch = e) ↔ e = 0 := by
    rw [empty]
    unfold readCircular
    have nonzero : preset.ATTESTING_SET_EPOCHS ≠ 0 := by rw [three]; decide
    simp only [nonzero, ↓reduceDIte, Vector.getElem_replicate, Except.ok.injEq, exists_eq_left']
    show (AttestingSet.empty 0 : AttestingSet preset).epoch = e ↔ e = 0
    simp only [AttestingSet.empty]
    exact eq_comm
  change _ ∨ _ ∧ (_ ∨ _ ∧ (∃ attestingSet, readCircular (p.attestingSets (Nat.le_refl _)) e =
    .ok attestingSet ∧ attestingSet.epoch = e)) ↔ _
  rw [initial]
  have le' := UInt64.le_iff_toNat_le.mp le
  change p.forkVersions.epoch.toNat ≤ e.toNat at le'
  rw [fork] at le'
  simp only [ne_eq, mod_eq_iff_of_three three, ← UInt64.toNat_inj, inWindow, UInt64.toNat_zero]
  omega

/-- The upgrade to PQ fills the window of its epoch. -/
theorem RingHolds.of_upgradeToPq (three : preset.ATTESTING_SET_EPOCHS = 3)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) :
    RingHolds post (getCurrentEpoch post).toNat := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, -, mid, upgraded, restarted⟩ := ok
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨_, -, _, -, _, -, rfl⟩ := restarted
  unfold upgradeToPqMerged at upgraded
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
  -- The upgrade sets the fork epoch to its current epoch, and the lookahead and the queues keep
  -- the slot and every set read.
  obtain ⟨versions, slot, hold⟩ := RingHolds.of_upgradeAttestingSets three setsOk (fun _ => rfl) rfl
  refine RingHolds.window_eq ?_ (hold.of_setsKept .of_eq)
  simp only [getCurrentEpoch, slot]

end EthLib.Consensus
