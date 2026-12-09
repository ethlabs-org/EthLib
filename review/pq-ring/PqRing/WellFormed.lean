import PqRing.Model
import EthLib.Base.Proofs.Uint64
import EthLib.Base.Proofs.MapM

/-!
# Each ring slot holds its epoch (lane R3)

The ring of attesting sets in `PqRing.Model` keeps the right epoch in each slot, and a read
returns the set of the epoch it asks for or fails.

## Results

- **Window.** `RingHolds s c` says that, from the fork epoch on, the slot of `e` holds `e`
  exactly when `e` is in the window `c - 1 .. c + 1` (three slots, by `epoch % 3`).
  - `upgradeAttestingSets` establishes it at the upgrade epoch (`ringHolds_upgradeAttestingSets`).
  - `processAttestingSetUpdate` at epoch `E` moves it from `E` to `E + 1`
    (`ringHolds_processAttestingSetUpdate`). Inside `process_epoch`, after the update, the slots
    hold `E .. E + 2`; after the slot step into `E + 1`, that is `c - 1 .. c + 1` again.
  - Every state of a run (`Reachable`) satisfies it at its current epoch (`Reachable.ringHolds`).
  - `initialRingState` alone holds epoch 0 in every slot, so from the fork on it answers no read
    of a nonzero epoch (`getAttestingSet_initialRingState`).
- **Reads.** Inside the window, `getAttestingSet` returns the set of that epoch
  (`getAttestingSet_of_inWindow`). From the fork on, outside the window, it fails with
  `staleAttestingSet` (`getAttestingSet_of_not_inWindow`): no slot answers for another epoch.
  The same holds for `getActiveValidatorIndices`, which reads only through `getAttestingSet`,
  for the previous-epoch read of `scaleOrbitDeltas` and `getEligibleValidatorIndices`, and for
  the previous-core read of `updateCore` (`updateCore_read`).

## Hypotheses

- `preset.MIN_SEED_LOOKAHEAD = 1`, as in both presets. The update writes epoch
  `current + MIN_SEED_LOOKAHEAD + 1`; with a lookahead of 2 that is `current + 3`, whose slot is
  that of the current epoch, so the window would break.
- Inside `process_epoch`, the previous-epoch reads (rewards, eligibility) must run before the
  update: after it, the slot of `current - 1` holds `current + 2`
  (`getAttestingSet_previousEpoch_after_update`).
- A run starts at an upgrade whose fork epoch is its current epoch, as `upgrade_to_pq` sets it.
- Before the fork epoch, `getAttestingSet` returns an empty set for any epoch, inside the window
  or not. "Outside the window fails" is stated from the fork epoch on.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

/-! ## Definitions -/

/-- `e` is in the window `c - 1 .. c + 1` of epoch `c`. -/
def inWindow (c : Nat) (e : Epoch) : Prop :=
  c ≤ e.toNat + 1 ∧ e.toNat ≤ c + 1

/-- The ring at window `c`: from the fork epoch on, the slot of `e` holds `e` exactly when `e` is
in the window. Between transitions `c` is the current epoch. Inside `process_epoch`, after the
update, it is the current epoch plus one. -/
def RingHolds (s : RingState preset) (c : Nat) : Prop :=
  ∀ e : Epoch, s.beacon.forkVersions.epoch ≤ e → ((s.setAt e).epoch = e ↔ inWindow c e)

/-- The states of a run, as far as the ring sees them.

- `upgrade`: the state `upgrade_to_pq` leaves, with the fork epoch at the current epoch.
- `within`: a step inside an epoch (a block, a slot, the parts of `process_epoch` other than the
  update). It keeps the ring, the fork epoch and the current epoch.
- `epoch`: `processAttestingSetUpdate`, then the rest of `process_epoch` and the slot step into
  the next epoch. They keep the ring that the update wrote and the fork epoch. -/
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

/-- `upgradeAttestingSets` writes the sets of the upgrade epoch and the next, each tagged with
its epoch, over `initialRingState`. -/
theorem upgradeAttestingSets_eq {post : BeaconState preset .pq} {s : RingState preset}
    (h : upgradeAttestingSets rc post = .ok s) :
    ∃ (next : Epoch) (set₁ set₂ : AttestingSet),
      next.toNat = (getCurrentEpoch post).toNat + 1 ∧
      set₁.epoch = getCurrentEpoch post ∧ set₂.epoch = next ∧
      s = ((initialRingState post).withSet (getCurrentEpoch post) set₁).withSet next set₂ := by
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

/-- `processAttestingSetUpdate` writes one set, tagged with its epoch, into the slot of epoch
`current + MIN_SEED_LOOKAHEAD + 1`. It changes nothing else of the ring or the beacon state. -/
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

/-- A property of the ring slots and the fork epoch carries to any state with the same. -/
theorem RingHolds.frame {s t : RingState preset} {c : Nat} (hold : RingHolds s c)
    (sets : t.attestingSets = s.attestingSets)
    (fork : t.beacon.forkVersions.epoch = s.beacon.forkVersions.epoch) : RingHolds t c := by
  intro e le
  have : t.setAt e = s.setAt e := by simp [RingState.setAt, sets]
  rw [this]
  exact hold e (fork ▸ le)

/-- The upgrade fills the window of its epoch: the slots of the upgrade epoch and the next hold
them, and those of the two epochs before are before the fork. -/
theorem ringHolds_upgradeAttestingSets {post : BeaconState preset .pq} {s : RingState preset}
    (fork : getCurrentEpoch post ≤ post.forkVersions.epoch)
    (h : upgradeAttestingSets rc post = .ok s) :
    s.beacon = post ∧ s.coreEntryBalance = 0 ∧ RingHolds s (getCurrentEpoch post).toNat := by
  obtain ⟨next, set₁, set₂, hnext, epoch₁, epoch₂, rfl⟩ := upgradeAttestingSets_eq h
  refine ⟨rfl, rfl, ?_⟩
  intro e le
  have le' : (getCurrentEpoch post).toNat ≤ e.toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans fork le)
  rw [setAt_withSet, setAt_withSet, setAt_initialRingState]
  simp only [inWindow, ← UInt64.toNat_inj]
  by_cases second : next.toNat % 3 = e.toNat % 3
  · simp only [second, ↓reduceIte]; rw [epoch₂]; omega
  · simp only [second, ↓reduceIte]
    by_cases first : (getCurrentEpoch post).toNat % 3 = e.toNat % 3
    · simp only [first, ↓reduceIte]; rw [epoch₁]; omega
    · simp only [first, ↓reduceIte]; simp only [AttestingSet.empty, UInt64.toNat_zero]; omega

/-- The update at epoch `E` turns the window `E - 1 .. E + 1` into `E .. E + 2`: it
overwrites the slot of `E - 1` with `E + 2`. -/
theorem ringHolds_processAttestingSetUpdate {s t : RingState preset}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (h : processAttestingSetUpdate config rc s = .ok t) :
    t.beacon = s.beacon ∧ RingHolds t ((getCurrentEpoch s.beacon).toNat + 1) := by
  obtain ⟨w, set, s₁, written, epoch, beacon, sets, rfl⟩ := processAttestingSetUpdate_eq h
  rw [lookahead, UInt64.toNat_one] at written
  refine ⟨beacon, ?_⟩
  have hold₁ := hold.frame sets (by rw [beacon])
  intro e le
  rw [setAt_withSet]
  have old := hold₁ e le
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
    obtain ⟨beacon, -, hold⟩ := ringHolds_upgradeAttestingSets (UInt64.le_of_eq fork.symm) h
    subst beacon
    exact ⟨UInt64.le_of_eq fork, hold⟩
  | within _ sets fork current ih =>
    rw [current, fork]
    exact ⟨ih.1, ih.2.frame sets fork⟩
  | epoch _ update sets fork current ih =>
    obtain ⟨beacon, hold⟩ := ringHolds_processAttestingSetUpdate lookahead ih.2 update
    refine ⟨?_, ?_⟩
    · rw [fork, UInt64.le_iff_toNat_le, current]
      have := UInt64.le_iff_toNat_le.mp ih.1
      omega
    · rw [current]
      exact hold.frame sets (by rw [fork, beacon])

/-! ## Reads -/

/-- Inside the window, a read returns the set of its epoch: the stored one from the fork on, the
empty one before. -/
theorem getAttestingSet_of_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (window : inWindow c e) :
    getAttestingSet s e =
      .ok (if e < s.beacon.forkVersions.epoch then .empty e else s.setAt e) ∧
      (s.beacon.forkVersions.epoch ≤ e → (s.setAt e).epoch = e) := by
  refine ⟨?_, fun le => (hold e le).mpr window⟩
  unfold getAttestingSet
  by_cases before : e < s.beacon.forkVersions.epoch
  · simp [before, pure, Except.pure]
  · have same := (hold e (UInt64.not_lt.mp before)).mpr window
    simp [before, same, pure, Except.pure]

/-- From the fork on, outside the window, a read fails: the slot holds another epoch. -/
theorem getAttestingSet_of_not_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (fork : s.beacon.forkVersions.epoch ≤ e) (outside : ¬ inWindow c e) :
    getAttestingSet s e = .error (.staleAttestingSet e (s.setAt e).epoch) := by
  have stale : (s.setAt e).epoch ≠ e := fun same => outside ((hold e fork).mp same)
  unfold getAttestingSet
  simp [UInt64.not_lt.mpr fork, stale]
  rfl

/-- `initialRingState` alone answers no read of a nonzero epoch from the fork on. -/
theorem getAttestingSet_initialRingState {post : BeaconState preset .pq} {e : Epoch}
    (fork : post.forkVersions.epoch ≤ e) (nonzero : e ≠ 0) :
    getAttestingSet (initialRingState post) e = .error (.staleAttestingSet e 0) := by
  unfold getAttestingSet
  have : ¬ e < (initialRingState post).beacon.forkVersions.epoch := UInt64.not_lt.mpr fork
  simp [this, setAt_initialRingState, AttestingSet.empty, Ne.symm nonzero]
  rfl

/-- Inside the window, the active indices are the sorted core and orbit of that epoch, and
none before the fork. -/
theorem getActiveValidatorIndices_of_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (window : inWindow c e) :
    getActiveValidatorIndices s e =
      .ok (if e < s.beacon.forkVersions.epoch then []
        else ((s.setAt e).core ++ (s.setAt e).orbit).mergeSort (· ≤ ·)) := by
  obtain ⟨read, -⟩ := getAttestingSet_of_inWindow hold window
  unfold getActiveValidatorIndices
  rw [read]
  by_cases before : e < s.beacon.forkVersions.epoch <;>
    simp [before, AttestingSet.empty, bind, Except.bind, pure, Except.pure]

/-- From the fork on, outside the window, the active indices fail with `staleAttestingSet`:
`getActiveValidatorIndices` reads only through `getAttestingSet`. -/
theorem getActiveValidatorIndices_of_not_inWindow {s : RingState preset} {c : Nat} {e : Epoch}
    (hold : RingHolds s c) (fork : s.beacon.forkVersions.epoch ≤ e) (outside : ¬ inWindow c e) :
    getActiveValidatorIndices s e = .error (.staleAttestingSet e (s.setAt e).epoch) := by
  unfold getActiveValidatorIndices
  rw [getAttestingSet_of_not_inWindow hold fork outside]
  rfl

/-- The previous epoch's set, which `scaleOrbitDeltas` and `getEligibleValidatorIndices` read,
is in the window between transitions and inside `process_epoch` before the update. -/
theorem getAttestingSet_previousEpoch {s : RingState preset}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat) :
    ∃ set, getAttestingSet s (getPreviousEpoch s.beacon) = .ok set ∧
      set.epoch = getPreviousEpoch s.beacon ∧
      (s.beacon.forkVersions.epoch ≤ getPreviousEpoch s.beacon →
        set = s.setAt (getPreviousEpoch s.beacon)) := by
  have previous : (getPreviousEpoch s.beacon).toNat = (getCurrentEpoch s.beacon).toNat - 1 := by
    rw [getPreviousEpoch, toNat_saturatingSub, UInt64.toNat_one]
  have window : inWindow (getCurrentEpoch s.beacon).toNat (getPreviousEpoch s.beacon) := by
    unfold inWindow; omega
  obtain ⟨read, tagged⟩ := getAttestingSet_of_inWindow hold window
  refine ⟨_, read, ?_, fun le => by simp [UInt64.not_lt.mpr le]⟩
  split
  · rfl
  · exact tagged (UInt64.not_lt.mp ‹_›)

/-- After the update, inside `process_epoch` at a current epoch past genesis, the previous
epoch's read fails from the fork on: its slot now holds `current + 2`. So the reward and
eligibility reads must come before the update, as `process_epoch` orders them. -/
theorem getAttestingSet_previousEpoch_after_update {s : RingState preset}
    (hold : RingHolds s ((getCurrentEpoch s.beacon).toNat + 1))
    (started : 1 ≤ (getCurrentEpoch s.beacon).toNat)
    (fork : s.beacon.forkVersions.epoch ≤ getPreviousEpoch s.beacon) :
    getAttestingSet s (getPreviousEpoch s.beacon) =
      .error (.staleAttestingSet (getPreviousEpoch s.beacon)
        (s.setAt (getPreviousEpoch s.beacon)).epoch) := by
  have previous : (getPreviousEpoch s.beacon).toNat = (getCurrentEpoch s.beacon).toNat - 1 := by
    rw [getPreviousEpoch, toNat_saturatingSub, UInt64.toNat_one]
  exact getAttestingSet_of_not_inWindow hold fork (by unfold inWindow; omega)

/-- `updateCore`, run by the update at epoch `E`, reads the previous core through
`getAttestingSet` at `E + 1`. That read succeeds and returns the set of `E + 1`. -/
theorem updateCore_read {s : RingState preset} {e : Epoch}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (next : e.toNat = (getCurrentEpoch s.beacon).toNat + 1) :
    getAttestingSet s e =
      .ok (if e < s.beacon.forkVersions.epoch then .empty e else s.setAt e) :=
  (getAttestingSet_of_inWindow hold (by unfold inWindow; omega)).1

end EthLib.Consensus.Ring
