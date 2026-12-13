import PqRing.Model
import EthLib.Base.Proofs.Uint64
import EthLib.Base.Proofs.MapM

/-!
# Each ring slot holds its epoch (lane R3)

The ring of attesting sets in `PqRing.Model` keeps the right epoch in each slot.

A read returns the set of the epoch it asks for, or fails.

## Results

- **Window.** `RingHolds s c` says that the slot of `e` holds `e` exactly when `e` is in a window.
  The window is `c - 1 .. c + 1` (three slots, by `epoch % 3`).
  - `upgradeAttestingSets` establishes it at the upgrade epoch (`ringHolds_upgradeAttestingSets`):
    it writes an empty set for the epoch before, when the upgrade is past genesis, then the sets
    of the upgrade epoch and the next. At genesis the third slot keeps the default of epoch 0.
  - `processAttestingSetUpdate` at epoch `E` moves it from `E` to `E + 1`
    (`ringHolds_processAttestingSetUpdate`). Inside `process_epoch`, after the update, the slots
    hold `E .. E + 2`; after the slot step into `E + 1`, that is `c - 1 .. c + 1` again.
  - Every state of a run (`Reachable`) satisfies it at its current epoch (`Reachable.ringHolds`).
  - `initialRingState` alone holds epoch 0 in every slot, so it answers no read of a nonzero
    epoch (`getAttestingSet_initialRingState`).
- **Reads.** Inside the window, `getAttestingSet` returns the set of that epoch.
  That is `getAttestingSet_of_inWindow`.
  Outside the window, before the fork too, it fails with `staleAttestingSet`.
  That is `getAttestingSet_of_not_inWindow`.
  No slot answers for another epoch.
  The same holds for `getActiveValidatorIndices`, which reads only through `getAttestingSet`.

  The same holds for the previous-epoch read of `scaleOrbitDeltas`.

  So does the previous-epoch read of `getEligibleValidatorIndices`.

  The same holds for the previous-core read of `updateCore` (`updateCore_read`).

## Hypotheses

- `preset.MIN_SEED_LOOKAHEAD = 1`, as in both presets.
  The update writes epoch `current + MIN_SEED_LOOKAHEAD + 1`.
  With a lookahead of 2 that is `current + 3`, whose slot is that of the current epoch.
  So the window would break.
- Inside `process_epoch`, the previous-epoch reads must run before the update.
  Those reads are the rewards and the eligibility.
  Past genesis, after the update, the slot of `current - 1` holds `current + 2`.
  That is `getAttestingSet_previousEpoch_after_update`.
- A run starts at an upgrade whose fork epoch is its current epoch, as `upgrade_to_pq` sets it.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

/-! ## Definitions -/

/-- `e` is in the window `c - 1 .. c + 1` of epoch `c`. -/
def inWindow (c : Nat) (e : Epoch) : Prop :=
  c ≤ e.toNat + 1 ∧ e.toNat ≤ c + 1

/-- The ring at window `c`: the slot of `e` holds `e` exactly when `e` is in the window.

Between transitions `c` is the current epoch.

Inside `process_epoch`, after the update, it is the current epoch plus one. -/
def RingHolds (s : RingState preset) (c : Nat) : Prop :=
  ∀ e : Epoch, (s.setAt e).epoch = e ↔ inWindow c e

/-- The states of a run, as far as the ring sees them.

- `upgrade`: the state `upgrade_to_pq` leaves, with the fork epoch at the current epoch.
- `within`: a step inside an epoch.
  It is a block, a slot, or a part of `process_epoch` other than the update.
  It keeps the ring, the fork epoch and the current epoch.
- `epoch`: `processAttestingSetUpdate`, then the rest of `process_epoch`.
  After them comes the slot step into the next epoch.
  They keep the ring that the update wrote and the fork epoch. -/
inductive Reachable (config : Config) (rc : RingConfig) : RingState preset → Prop
  | upgrade {post : BeaconState preset .pq} {s : RingState preset} :
      post.forkVersions.epoch = getCurrentEpoch post →
      upgradeAttestingSets rc post = .ok s → Reachable config rc s
  | within {s t : RingState preset} : Reachable config rc s →
      t.attestingSets = s.attestingSets →
      t.beacon.forkVersions.epoch = s.beacon.forkVersions.epoch →
      getCurrentEpoch t.beacon = getCurrentEpoch s.beacon → Reachable config rc t
  | epoch {s u t : RingState preset} : Reachable config rc s →
      processAttestingSetUpdate config rc s = .ok u →
      t.attestingSets = u.attestingSets →
      t.beacon.forkVersions.epoch = s.beacon.forkVersions.epoch →
      (getCurrentEpoch t.beacon).toNat = (getCurrentEpoch s.beacon).toNat + 1 →
      Reachable config rc t

/-! ## Writes -/

/-- A bind succeeds exactly when its first step does and the rest succeeds on its value. -/
private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {b : β} :
    x >>= g = .ok b ↔ ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- A write lands in the slot of every epoch with the same residue, and only there. -/
theorem setAt_withSet (s : RingState preset) (e e' : Epoch) (set : AttestingSet) :
    (s.withSet e set).setAt e' =
      if e.toNat % 3 = e'.toNat % 3 then set else s.setAt e' := by
  simp only [RingState.setAt, RingState.withSet, ringPosition, ATTESTING_SET_EPOCHS]
  exact Vector.getElem_set ..

/-- `initialRingState` holds the SSZ default, of epoch 0, in every slot. -/
theorem setAt_initialRingState (post : BeaconState preset .pq) (e : Epoch) :
    (initialRingState post).setAt e = .empty 0 := by
  simp [RingState.setAt, initialRingState, Fin.getElem_fin]

/-- `computeAttestingSet` tags the set with the epoch it computes. -/
theorem computeAttestingSet_epoch {s : RingState preset} {e : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet}
    (h : computeAttestingSet rc s e core candidates = .ok set) : set.epoch = e := by
  unfold computeAttestingSet at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  repeat' (split at h <;> simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
    pure, Except.pure])
  cases h
  rfl

/-- `upgradeAttestingSets` writes an empty set for the epoch before the upgrade, when there is one.

Then it writes the sets of the upgrade epoch and the next.

It tags each with its epoch, over `initialRingState`. -/
theorem upgradeAttestingSets_eq {post : BeaconState preset .pq} {s : RingState preset}
    (h : upgradeAttestingSets rc post = .ok s) :
    ∃ (next : Epoch) (set₁ set₂ : AttestingSet),
      next.toNat = (getCurrentEpoch post).toNat + 1 ∧
      set₁.epoch = getCurrentEpoch post ∧ set₂.epoch = next ∧
      s = ((if GENESIS_EPOCH < getCurrentEpoch post then
          (initialRingState post).withSet (getCurrentEpoch post - 1)
            (.empty (getCurrentEpoch post - 1))
        else initialRingState post).withSet (getCurrentEpoch post) set₁).withSet next set₂ := by
  unfold upgradeAttestingSets at h
  obtain ⟨next, hnext, h⟩ := bind_eq_ok.mp h
  obtain ⟨-, hnext⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp hnext)
  simp only [List.foldlM_cons, List.foldlM_nil] at h
  obtain ⟨s₁, h₁, h⟩ := bind_eq_ok.mp h
  obtain ⟨set₁, c₁, h₁⟩ := bind_eq_ok.mp h₁
  obtain ⟨s₂, h₂, h⟩ := bind_eq_ok.mp h
  obtain ⟨set₂, c₂, h₂⟩ := bind_eq_ok.mp h₂
  cases h₁; cases h₂; cases h
  unfold computeUpgradeAttestingSet at c₁ c₂
  refine ⟨next, set₁, set₂, by simpa using hnext, computeAttestingSet_epoch c₁,
    computeAttestingSet_epoch c₂, rfl⟩

/-- `updateCore` changes only the entry balance. -/
theorem updateCore_state {s s' : RingState preset} {e : Epoch}
    {candidates core : List ValidatorIndex}
    (h : updateCore config rc s e candidates = .ok (s', core)) :
    s'.beacon = s.beacon ∧ s'.attestingSets = s.attestingSets := by
  unfold updateCore at h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
  obtain ⟨leak, -, h⟩ := bind_eq_ok.mp h
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok.mp h
    cases h
    exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    cases h
    exact ⟨rfl, rfl⟩

/-- `processAttestingSetUpdate` writes one set, tagged with its epoch.

It writes it into the slot of epoch `current + MIN_SEED_LOOKAHEAD + 1`.

It changes no other slot of the ring, and nothing of the beacon state. -/
theorem processAttestingSetUpdate_eq {s t : RingState preset}
    (h : processAttestingSetUpdate config rc s = .ok t) :
    ∃ (e : Epoch) (set : AttestingSet) (s₁ : RingState preset),
      e.toNat = (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      set.epoch = e ∧ s₁.beacon = s.beacon ∧ s₁.attestingSets = s.attestingSets ∧
      t = s₁.withSet e set := by
  unfold processAttestingSetUpdate at h
  obtain ⟨e, he, h⟩ := bind_eq_ok.mp h
  obtain ⟨⟨s₁, core⟩, hcore, h⟩ := bind_eq_ok.mp h
  obtain ⟨set, hset, h⟩ := bind_eq_ok.mp h
  obtain ⟨beacon, sets⟩ := updateCore_state hcore
  refine ⟨e, set, s₁, ?_, computeAttestingSet_epoch hset, beacon, sets, (Except.ok.inj h).symm⟩
  obtain ⟨mid, first, second⟩ := bind_eq_ok.mp (mapError_ok_iff.mp he)
  obtain ⟨-, hmid⟩ := addChecked_ok_iff.mp first
  obtain ⟨-, he⟩ := addChecked_ok_iff.mp second
  simp only [UInt64.toNat_one] at he
  omega

/-! ## The window -/

/-- The window of the ring slots carries to any state with the same slots. -/
theorem RingHolds.frame {s t : RingState preset} {c : Nat} (hold : RingHolds s c)
    (sets : t.attestingSets = s.attestingSets) : RingHolds t c := by
  intro e
  have : t.setAt e = s.setAt e := by simp [RingState.setAt, sets]
  rw [this]
  exact hold e

/-- The upgrade fills the window of its epoch.

The slots of the epoch before (when there is one), the upgrade epoch and the next hold them. -/
theorem ringHolds_upgradeAttestingSets {post : BeaconState preset .pq} {s : RingState preset}
    (h : upgradeAttestingSets rc post = .ok s) :
    s.beacon = post ∧ s.coreEntryBalance = 0 ∧ RingHolds s (getCurrentEpoch post).toNat := by
  obtain ⟨next, set₁, set₂, hnext, epoch₁, epoch₂, rfl⟩ := upgradeAttestingSets_eq h
  refine ⟨by split <;> rfl, by split <;> rfl, ?_⟩
  intro e
  rw [setAt_withSet, setAt_withSet]
  simp only [inWindow, ← UInt64.toNat_inj]
  by_cases second : next.toNat % 3 = e.toNat % 3
  · simp only [second, ↓reduceIte]; rw [epoch₂]; omega
  simp only [second, ↓reduceIte]
  by_cases first : (getCurrentEpoch post).toNat % 3 = e.toNat % 3
  · simp only [first, ↓reduceIte]; rw [epoch₁]; omega
  simp only [first, ↓reduceIte]
  split
  · -- Past genesis the three slots hold the epoch before, the upgrade epoch and the next.
    rename_i past
    have past : 0 < (getCurrentEpoch post).toNat := by
      simpa [GENESIS_EPOCH, UInt64.lt_iff_toNat_lt] using past
    have back : (getCurrentEpoch post - 1).toNat = (getCurrentEpoch post).toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp
    rw [setAt_withSet]
    split
    · simp only [AttestingSet.empty, back]; omega
    · omega
  · -- At genesis the third slot keeps the default of epoch 0, which no epoch of its slot has.
    rename_i genesis
    have genesis : (getCurrentEpoch post).toNat = 0 := by
      simpa [GENESIS_EPOCH, UInt64.lt_iff_toNat_lt] using genesis
    rw [setAt_initialRingState]
    simp only [AttestingSet.empty, UInt64.toNat_zero]
    omega

/-- The update at epoch `E` turns the window `E - 1 .. E + 1` into `E .. E + 2`.

Past genesis, it overwrites the slot of `E - 1` with `E + 2`.

At `E = 0` it writes slot 2, and the previous epoch, 0, still reads slot 0. -/
theorem ringHolds_processAttestingSetUpdate {s t : RingState preset}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (h : processAttestingSetUpdate config rc s = .ok t) :
    t.beacon = s.beacon ∧ RingHolds t ((getCurrentEpoch s.beacon).toNat + 1) := by
  obtain ⟨w, set, s₁, written, epoch, beacon, sets, rfl⟩ := processAttestingSetUpdate_eq h
  rw [lookahead, UInt64.toNat_one] at written
  refine ⟨beacon, ?_⟩
  have hold₁ := hold.frame sets
  intro e
  rw [setAt_withSet]
  have old := hold₁ e
  simp only [inWindow, ← UInt64.toNat_inj] at old ⊢
  by_cases slot : w.toNat % 3 = e.toNat % 3
  · simp only [slot, ↓reduceIte]; rw [epoch]; omega
  · simp only [slot, ↓reduceIte]
    constructor
    · intro same; have := old.mp same; omega
    · intro window; exact old.mpr (by omega)

/-- Every state of a run is past its fork and holds the window of its current epoch. -/
theorem Reachable.ringHolds {s : RingState preset} (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (h : Reachable config rc s) :
    s.beacon.forkVersions.epoch ≤ getCurrentEpoch s.beacon ∧
      RingHolds s (getCurrentEpoch s.beacon).toNat := by
  induction h with
  | upgrade fork h =>
    obtain ⟨beacon, -, hold⟩ := ringHolds_upgradeAttestingSets h
    subst beacon
    exact ⟨UInt64.le_of_eq fork, hold⟩
  | within _ sets fork current ih =>
    rw [current, fork]
    exact ⟨ih.1, ih.2.frame sets⟩
  | epoch _ update sets fork current ih =>
    obtain ⟨beacon, hold⟩ := ringHolds_processAttestingSetUpdate lookahead ih.2 update
    refine ⟨?_, ?_⟩
    · rw [fork, UInt64.le_iff_toNat_le, current]
      have := UInt64.le_iff_toNat_le.mp ih.1
      omega
    · rw [current]
      exact hold.frame sets

/-! ## Reads -/

/-- Inside the window, a read returns the set of its epoch, which the slot holds. -/
theorem getAttestingSet_of_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (window : inWindow c e) :
    getAttestingSet s e = .ok (s.setAt e) ∧ (s.setAt e).epoch = e := by
  have same := (hold e).mpr window
  refine ⟨?_, same⟩
  unfold getAttestingSet
  simp [same, pure, Except.pure]

/-- Outside the window, a read fails: the slot holds another epoch. -/
theorem getAttestingSet_of_not_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (outside : ¬ inWindow c e) :
    getAttestingSet s e = .error (.staleAttestingSet e (s.setAt e).epoch) := by
  have stale : (s.setAt e).epoch ≠ e := fun same => outside ((hold e).mp same)
  unfold getAttestingSet
  simp [stale]
  rfl

/-- `initialRingState` alone answers no read of a nonzero epoch. -/
theorem getAttestingSet_initialRingState {post : BeaconState preset .pq} {e : Epoch}
    (nonzero : e ≠ 0) :
    getAttestingSet (initialRingState post) e = .error (.staleAttestingSet e 0) := by
  unfold getAttestingSet
  simp [setAt_initialRingState, AttestingSet.empty, Ne.symm nonzero]
  rfl

/-- Inside the window, the active indices are the sorted core and orbit of that epoch. -/
theorem getActiveValidatorIndices_of_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (window : inWindow c e) :
    getActiveValidatorIndices s e =
      .ok (((s.setAt e).core ++ (s.setAt e).orbit).mergeSort (· ≤ ·)) := by
  obtain ⟨read, -⟩ := getAttestingSet_of_inWindow hold window
  unfold getActiveValidatorIndices
  rw [read]
  rfl

/-- Outside the window, the active indices fail with `staleAttestingSet`:
`getActiveValidatorIndices` reads only through `getAttestingSet`. -/
theorem getActiveValidatorIndices_of_not_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (outside : ¬ inWindow c e) :
    getActiveValidatorIndices s e = .error (.staleAttestingSet e (s.setAt e).epoch) := by
  unfold getActiveValidatorIndices
  rw [getAttestingSet_of_not_inWindow hold outside]
  rfl

/-- The previous epoch's set, which `scaleOrbitDeltas` and `getEligibleValidatorIndices` read.

It is in the window between transitions, and inside `process_epoch` before the update. -/
theorem getAttestingSet_previousEpoch {s : RingState preset}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat) :
    getAttestingSet s (getPreviousEpoch s.beacon) = .ok (s.setAt (getPreviousEpoch s.beacon)) ∧
      (s.setAt (getPreviousEpoch s.beacon)).epoch = getPreviousEpoch s.beacon := by
  have previous : (getPreviousEpoch s.beacon).toNat = (getCurrentEpoch s.beacon).toNat - 1 := by
    rw [getPreviousEpoch, toNat_saturatingSub, UInt64.toNat_one]
  exact getAttestingSet_of_inWindow hold (by unfold inWindow; omega)

/-- Take a current epoch past genesis.

After the update, inside `process_epoch`, the previous epoch's read fails.

Its slot now holds `current + 2`.

So the reward and eligibility reads must come before the update, as `process_epoch` orders them. -/
theorem getAttestingSet_previousEpoch_after_update {s : RingState preset}
    (hold : RingHolds s ((getCurrentEpoch s.beacon).toNat + 1))
    (started : 1 ≤ (getCurrentEpoch s.beacon).toNat) :
    getAttestingSet s (getPreviousEpoch s.beacon) =
      .error (.staleAttestingSet (getPreviousEpoch s.beacon)
        (s.setAt (getPreviousEpoch s.beacon)).epoch) := by
  have previous : (getPreviousEpoch s.beacon).toNat = (getCurrentEpoch s.beacon).toNat - 1 := by
    rw [getPreviousEpoch, toNat_saturatingSub, UInt64.toNat_one]
  exact getAttestingSet_of_not_inWindow hold (by unfold inWindow; omega)

/-- `updateCore` is run by the update at epoch `E`.

It reads the previous core through `getAttestingSet` at `E + 1`.

That read succeeds and returns the set of `E + 1`. -/
theorem updateCore_read {s : RingState preset} {e : Epoch}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (next : e.toNat = (getCurrentEpoch s.beacon).toNat + 1) :
    getAttestingSet s e = .ok (s.setAt e) :=
  (getAttestingSet_of_inWindow hold (by unfold inWindow; omega)).1

end EthLib.Consensus.Ring
