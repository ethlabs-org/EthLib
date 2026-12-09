import PqRing.Model
import PqRing.WellFormed
import EthLib.Base.Proofs.Uint64

/-!
# The window of `get_active_validator_indices` on the ring (lane D: W0, W1, W3, FC1, FC2)

These are the window rows of `review/pq-ring/statements.md` (lane D, #13 r564 to r572).

They are stated against the sketch `PqRing.Model`, which takes fix (a).

Under fix (a) each attesting set carries its epoch, and `getAttestingSet` checks it.

The design is pq-cl `orbit-structure.md` at [a28d10b], :69–78 and :118–125.

The rows read the epoch assert of `getActiveValidatorIndices`.

R3 owns the slot rows in `PqRing.WellFormed`: `RingHolds`, in-window reads, stale failures.

The aliasing control builds on them.

- W0: before the fork the read is empty.
  From the fork, with no overflow, it succeeds exactly in the window, if `getAttestingSet` does.
  It fails with `epochOutsideRing` exactly outside the window.
- W1: four consecutive epochs take the four slots of the ring.
  Epochs four apart share a slot.
- W3: a read below or above the window fails with `epochOutsideRing`.
- The aliasing control: the assert admits `current - 2` and `current + 2`, which share a slot.
  Without fix (a) the two reads agree, so one of them returns another epoch's set.
  With fix (a) and R3's `RingHolds`, the read at `current + 2` fails with `staleAttestingSet`.
- FC1: from the state's current epoch `c`, every epoch from `c - 2` to `c` passes the assert.
  A pulled-up head state has the store's epoch (`Store.ForwardReachable.pulledUpHeadState_epoch`).
  The current epoch's slots before the current slot have that epoch (`epochAtSlot_of_currentRange`).
- FC2, the ring-model control: a slot before `current - 2` fails the assert.
  So the ring branch reads a slot's committees from the head's ancestor there (#13 r572).

[a28d10b]: https://github.com/ethlabs-org/pq-cl/blob/a28d10b/investigations/uniform-dynasties/orbit-structure.md
-/

namespace EthLib.Consensus.Ring.ActiveWindow

open Base Uint64

variable {preset : Preset}

/-- The window that the assert of `get_active_validator_indices` admits, from the current epoch.

It is `current_epoch <= epoch + 2 and epoch <= current_epoch + MIN_SEED_LOOKAHEAD + 1`. -/
def InAssertWindow (preset : Preset) (current epoch : Epoch) : Prop :=
  current.toNat ≤ epoch.toNat + 2 ∧
    epoch.toNat ≤ current.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1

instance (preset : Preset) (current epoch : Epoch) :
    Decidable (InAssertWindow preset current epoch) := by
  unfold InAssertWindow
  infer_instance

/-- From the fork, with no overflow, the read is the assert, then `getAttestingSet`.

The upper sum is read only when the first comparison passes, as Python's `and` short-circuits. -/
theorem getActiveValidatorIndices_eq {s : RingState preset} {epoch : Epoch}
    (fork : ¬ epoch < s.beacon.forkVersions.epoch) (low : epoch.toNat + 2 < 2 ^ 64)
    (high : (getCurrentEpoch s.beacon).toNat ≤ epoch.toNat + 2 →
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64) :
    getActiveValidatorIndices s epoch =
      if InAssertWindow preset (getCurrentEpoch s.beacon) epoch then do
        let set ← getAttestingSet s epoch
        return (set.core ++ set.orbit).mergeSort (· ≤ ·)
      else .error (.epochOutsideRing epoch (getCurrentEpoch s.beacon)) := by
  have two : (2 : UInt64).toNat = 2 := rfl
  have one : (1 : UInt64).toNat = 1 := rfl
  have sumLow : (epoch + 2).toNat = epoch.toNat + 2 := by
    rw [UInt64.toNat_add, two, Nat.mod_eq_of_lt low]
  have lowOk : addChecked epoch 2 = .ok (epoch + 2) := addChecked_of_lt (by rw [two]; exact low)
  by_cases first : (getCurrentEpoch s.beacon).toNat ≤ epoch.toNat + 2
  case neg =>
    -- The first comparison fails, so the upper sum is never read.
    have fails : ¬ getCurrentEpoch s.beacon ≤ epoch + 2 := by
      rw [UInt64.le_iff_toNat_le, sumLow]
      exact first
    have outside : ¬ InAssertWindow preset (getCurrentEpoch s.beacon) epoch :=
      fun window => first window.1
    simp [getActiveValidatorIndices, fork, arith, lowOk, fails, outside, bind, Except.bind,
      Except.mapError, throw, throwThe, MonadExceptOf.throw]
  have high := high first
  have sumMid : (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD).toNat =
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have sumHigh : (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    rw [UInt64.toNat_add, sumMid, one, Nat.mod_eq_of_lt high]
  have midOk : addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD =
      .ok (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD) := addChecked_of_lt (by omega)
  have highOk : addChecked (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD) 1 =
      .ok (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1) :=
    addChecked_of_lt (by rw [sumMid, one]; exact high)
  simp only [getActiveValidatorIndices, fork, ↓reduceIte, arith, lowOk, midOk, highOk, bind,
    pure, Except.bind, Except.pure, Except.mapError, throw, throwThe, MonadExceptOf.throw,
    UInt64.le_iff_toNat_le, sumLow, sumHigh]
  by_cases second : epoch.toNat ≤
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <;>
    simp [InAssertWindow, first, second]

/-- `getAttestingSet` fails only on a stale slot. -/
theorem getAttestingSet_error {s : RingState preset} {epoch : Epoch} {error : RingError}
    (failed : getAttestingSet s epoch = .error error) :
    error = .staleAttestingSet epoch (s.setAt epoch).epoch := by
  unfold getAttestingSet at failed
  by_cases early : epoch < s.beacon.forkVersions.epoch
  · simp [early, pure, Except.pure] at failed
  by_cases same : (s.setAt epoch).epoch = epoch
  · simp [early, same, pure, Except.pure] at failed
  · simp [early, same, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at failed
    exact failed.symm

/-! ## W0: the read, by the window -/

/-- W0: before the fork the read is empty, at every epoch. -/
theorem getActiveValidatorIndices_beforeFork {s : RingState preset} {epoch : Epoch}
    (before : epoch < s.beacon.forkVersions.epoch) :
    getActiveValidatorIndices s epoch = .ok [] := by
  simp [getActiveValidatorIndices, before, pure, Except.pure]

/-- W0: from the fork, with no overflow, the read succeeds exactly in the window.

Its result is the sorted core and orbit of the set that `getAttestingSet` returns. -/
theorem getActiveValidatorIndices_ok_iff {s : RingState preset} {epoch : Epoch}
    (fork : ¬ epoch < s.beacon.forkVersions.epoch) (low : epoch.toNat + 2 < 2 ^ 64)
    (high : (getCurrentEpoch s.beacon).toNat ≤ epoch.toNat + 2 →
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64)
    {indices : List ValidatorIndex} :
    getActiveValidatorIndices s epoch = .ok indices ↔
      InAssertWindow preset (getCurrentEpoch s.beacon) epoch ∧
        ∃ set, getAttestingSet s epoch = .ok set ∧
          indices = (set.core ++ set.orbit).mergeSort (· ≤ ·) := by
  rw [getActiveValidatorIndices_eq fork low high]
  by_cases window : InAssertWindow preset (getCurrentEpoch s.beacon) epoch
  · cases read : getAttestingSet s epoch <;>
      simp [window, bind, Except.bind, pure, Except.pure, eq_comm]
  · simp [window]

/-- W0: from the fork, with no overflow, the read fails the assert exactly outside the window. -/
theorem getActiveValidatorIndices_outside_iff {s : RingState preset} {epoch : Epoch}
    (fork : ¬ epoch < s.beacon.forkVersions.epoch) (low : epoch.toNat + 2 < 2 ^ 64)
    (high : (getCurrentEpoch s.beacon).toNat ≤ epoch.toNat + 2 →
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64) :
    getActiveValidatorIndices s epoch =
        .error (.epochOutsideRing epoch (getCurrentEpoch s.beacon)) ↔
      ¬ InAssertWindow preset (getCurrentEpoch s.beacon) epoch := by
  rw [getActiveValidatorIndices_eq fork low high]
  by_cases window : InAssertWindow preset (getCurrentEpoch s.beacon) epoch
  · simp only [window, ↓reduceIte, not_true_eq_false, iff_false]
    -- Inside the window only `getAttestingSet` can fail, and it fails only on a stale slot.
    cases read : getAttestingSet s epoch with
    | error error =>
      rw [getAttestingSet_error read]
      simp [bind, Except.bind]
    | ok set => simp [bind, Except.bind, pure, Except.pure]
  · simp [window]

/-- W0, stale: from the fork, an in-window read of a slot holding another epoch fails as stale.

This is fix (a): the read fails with `staleAttestingSet`, with no overflow. -/
theorem getActiveValidatorIndices_stale {s : RingState preset} {epoch : Epoch}
    (fork : ¬ epoch < s.beacon.forkVersions.epoch) (low : epoch.toNat + 2 < 2 ^ 64)
    (high : (getCurrentEpoch s.beacon).toNat ≤ epoch.toNat + 2 →
      (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64)
    (window : InAssertWindow preset (getCurrentEpoch s.beacon) epoch)
    (stale : (s.setAt epoch).epoch ≠ epoch) :
    getActiveValidatorIndices s epoch =
      .error (.staleAttestingSet epoch (s.setAt epoch).epoch) := by
  have read :
      getAttestingSet s epoch = .error (.staleAttestingSet epoch (s.setAt epoch).epoch) := by
    unfold getAttestingSet
    simp [fork, stale]
    rfl
  rw [getActiveValidatorIndices_eq fork low high]
  simp [window, read, bind, Except.bind]

/-! ## W1: four epochs, four slots -/

/-- W1: two epochs of the four from `current - 2` to `current + 1` with the same slot are equal. -/
theorem ringPosition_injOn {current epoch epoch' : Epoch}
    (low : current.toNat ≤ epoch.toNat + 2) (high : epoch.toNat ≤ current.toNat + 1)
    (low' : current.toNat ≤ epoch'.toNat + 2) (high' : epoch'.toNat ≤ current.toNat + 1)
    (same : ringPosition epoch = ringPosition epoch') : epoch = epoch' := by
  have mod := congrArg Fin.val same
  simp only [ringPosition, ATTESTING_SET_EPOCHS] at mod
  exact UInt64.toNat_inj.mp (by omega)

/-- W1: epochs four apart share a slot. -/
theorem ringPosition_add_four {epoch epoch' : Epoch} (apart : epoch'.toNat = epoch.toNat + 4) :
    ringPosition epoch' = ringPosition epoch := by
  apply Fin.ext
  simp only [ringPosition, ATTESTING_SET_EPOCHS, apart]
  omega

/-! ## W3: a read outside the window fails the epoch assert -/

/-- W3: from the fork, a read more than two epochs before the current one fails the assert. -/
theorem epochOutsideRing_below {s : RingState preset} {epoch : Epoch}
    (fork : ¬ epoch < s.beacon.forkVersions.epoch)
    (below : epoch.toNat + 2 < (getCurrentEpoch s.beacon).toNat) :
    getActiveValidatorIndices s epoch =
      .error (.epochOutsideRing epoch (getCurrentEpoch s.beacon)) := by
  have two : (2 : UInt64).toNat = 2 := rfl
  have bounded := (getCurrentEpoch s.beacon).toNat_lt
  have lowOk : addChecked epoch 2 = .ok (epoch + 2) := addChecked_of_lt (by rw [two]; omega)
  have sumLow : (epoch + 2).toNat = epoch.toNat + 2 := by
    rw [UInt64.toNat_add, two, Nat.mod_eq_of_lt (by omega)]
  have fails : ¬ getCurrentEpoch s.beacon ≤ epoch + 2 := by
    rw [UInt64.le_iff_toNat_le, sumLow]
    omega
  simp [getActiveValidatorIndices, fork, arith, lowOk, fails, bind, Except.bind,
    Except.mapError, throw, throwThe, MonadExceptOf.throw]

/-- W3: from the fork, a read after `current + MIN_SEED_LOOKAHEAD + 1` fails the assert.

`epoch + 2` must fit in 64 bits.

The model raises an arithmetic error there, which Python's unbounded integers do not. -/
theorem epochOutsideRing_above {s : RingState preset} {epoch : Epoch}
    (fork : ¬ epoch < s.beacon.forkVersions.epoch) (low : epoch.toNat + 2 < 2 ^ 64)
    (above : (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat) :
    getActiveValidatorIndices s epoch =
      .error (.epochOutsideRing epoch (getCurrentEpoch s.beacon)) := by
  -- `above` puts `current + MIN_SEED_LOOKAHEAD + 1` below an epoch, so it fits in 64 bits.
  have high := epoch.toNat_lt
  exact (getActiveValidatorIndices_outside_iff fork low (fun _ => by omega)).mpr
    (fun window => by unfold InAssertWindow at window; omega)

/-! ## The aliasing control: the fifth epoch of the assert -/

/-- The read of the sketch's text without fix (a): the slot of the epoch, with no epoch check. -/
def unfixedGetActiveValidatorIndices (s : RingState preset) (epoch : Epoch) :
    Except RingError (List ValidatorIndex) := do
  if epoch < s.beacon.forkVersions.epoch then return []
  let current := getCurrentEpoch s.beacon
  unless current ≤ (← arith (addChecked epoch 2)) do throw (.epochOutsideRing epoch current)
  let upper ← arith (do addChecked (← addChecked current preset.MIN_SEED_LOOKAHEAD) 1)
  unless epoch ≤ upper do throw (.epochOutsideRing epoch current)
  let set := s.setAt epoch
  return (set.core ++ set.orbit).mergeSort (· ≤ ·)

/-- The assert admits `current - 2` and `current + 2` once `MIN_SEED_LOOKAHEAD ≥ 1`. -/
theorem inAssertWindow_ends {current low high : Epoch}
    (lookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (lowAt : low.toNat + 2 = current.toNat) (highAt : high.toNat = current.toNat + 2) :
    InAssertWindow preset current low ∧ InAssertWindow preset current high := by
  unfold InAssertWindow
  omega

/-- Control, without fix (a): the reads at `current - 2` and `current + 2` share one slot.

So they return the same list, and one of the two epochs gets the other's set. -/
theorem unfixed_alias {s : RingState preset} {low high : Epoch}
    (fork : ¬ low < s.beacon.forkVersions.epoch) (lookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (lowAt : low.toNat + 2 = (getCurrentEpoch s.beacon).toNat)
    (highAt : high.toNat = (getCurrentEpoch s.beacon).toNat + 2)
    (fits : (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64)
    (room : (getCurrentEpoch s.beacon).toNat + 4 < 2 ^ 64) :
    unfixedGetActiveValidatorIndices s high = unfixedGetActiveValidatorIndices s low ∧
      unfixedGetActiveValidatorIndices s low =
        .ok (((s.setAt low).core ++ (s.setAt low).orbit).mergeSort (· ≤ ·)) := by
  have ends := inAssertWindow_ends (preset := preset) lookahead lowAt highAt
  have slot : s.setAt high = s.setAt low := by
    simp only [RingState.setAt, ringPosition_add_four (by omega : high.toNat = low.toNat + 4)]
  have forkHigh : ¬ high < s.beacon.forkVersions.epoch := by
    intro early
    exact fork (UInt64.lt_iff_toNat_lt.mpr
      (by have := UInt64.lt_iff_toNat_lt.mp early; omega))
  -- The unfixed read is the assert, then the slot, as for `getActiveValidatorIndices_eq`.
  have read : ∀ epoch : Epoch, ¬ epoch < s.beacon.forkVersions.epoch →
      InAssertWindow preset (getCurrentEpoch s.beacon) epoch → epoch.toNat + 2 < 2 ^ 64 →
      unfixedGetActiveValidatorIndices s epoch =
        .ok (((s.setAt epoch).core ++ (s.setAt epoch).orbit).mergeSort (· ≤ ·)) := by
    intro epoch early window low
    have two : (2 : UInt64).toNat = 2 := rfl
    have one : (1 : UInt64).toNat = 1 := rfl
    have sumMid : (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD).toNat =
        (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have lowOk : addChecked epoch 2 = .ok (epoch + 2) := addChecked_of_lt (by rw [two]; exact low)
    have midOk : addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD =
        .ok (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD) := addChecked_of_lt (by omega)
    have highOk : addChecked (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD) 1 =
        .ok (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1) :=
      addChecked_of_lt (by rw [sumMid, one]; exact fits)
    have first : getCurrentEpoch s.beacon ≤ epoch + 2 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, two, Nat.mod_eq_of_lt low]
      exact window.1
    have second : epoch ≤ getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, sumMid, one, Nat.mod_eq_of_lt fits]
      exact window.2
    simp [unfixedGetActiveValidatorIndices, early, arith, lowOk, midOk, highOk, first, second,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have lowRead := read low fork ends.1 (by have := (getCurrentEpoch s.beacon).toNat_lt; omega)
  have highRead := read high forkHigh ends.2 (by omega)
  exact ⟨by rw [highRead, lowRead, slot], lowRead⟩

/-- Control, with fix (a): under R3's `RingHolds`, the read at `current + 2` fails as stale.

The assert admits that epoch.

Its slot holds the set of `current - 2`, so fix (a) closes the fifth epoch of the assert. -/
theorem fixed_rejects_alias {s : RingState preset} {low high : Epoch}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (fork : s.beacon.forkVersions.epoch ≤ low)
    (lowAt : low.toNat + 2 = (getCurrentEpoch s.beacon).toNat)
    (highAt : high.toNat = (getCurrentEpoch s.beacon).toNat + 2) :
    getAttestingSet s high = .error (.staleAttestingSet high low) := by
  have forkHigh : s.beacon.forkVersions.epoch ≤ high :=
    UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp fork; omega)
  have outside : ¬ inWindow (getCurrentEpoch s.beacon).toNat high := by
    unfold inWindow
    omega
  have inside : inWindow (getCurrentEpoch s.beacon).toNat low := by
    unfold inWindow
    omega
  have slot : s.setAt high = s.setAt low := by
    simp only [RingState.setAt, ringPosition_add_four (by omega : high.toNat = low.toNat + 4)]
  rw [getAttestingSet_of_not_inWindow hold forkHigh outside, slot, (hold low fork).mpr inside]

/-- Control, with fix (a): under R3's `RingHolds`, the active indices at `current + 2` are stale.

That read passes the assert.

Its slot holds the set of `current - 2`. -/
theorem getActiveValidatorIndices_rejects_alias {s : RingState preset} {low high : Epoch}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (fork : s.beacon.forkVersions.epoch ≤ low) (lookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (lowAt : low.toNat + 2 = (getCurrentEpoch s.beacon).toNat)
    (highAt : high.toNat = (getCurrentEpoch s.beacon).toNat + 2)
    (fits : (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64)
    (room : (getCurrentEpoch s.beacon).toNat + 4 < 2 ^ 64) :
    getActiveValidatorIndices s high = .error (.staleAttestingSet high low) := by
  have window := (inAssertWindow_ends (preset := preset) lookahead lowAt highAt).2
  have forkHigh : ¬ high < s.beacon.forkVersions.epoch := by
    intro early
    have := UInt64.lt_iff_toNat_lt.mp early
    have := UInt64.le_iff_toNat_le.mp fork
    omega
  rw [getActiveValidatorIndices_eq forkHigh (by omega) (fun _ => fits),
    fixed_rejects_alias hold fork lowAt highAt]
  simp [window, bind, Except.bind]

/-! ## FC1: fast confirmation reads inside the window -/

/-- FC1: from the current epoch `c`, each epoch from `c - 2` to `c` passes the assert.

It proves the range arithmetic, not a pulled-up call.

The epoch bridge is `Store.ForwardReachable.pulledUpHeadState_epoch` (CheckpointBlocks:1443–1450).

A pulled-up head state has the store's epoch, so reads from `c - 2` to `c` are inside the window.
-/
theorem fastConfirmation_inAssertWindow {current epoch : Epoch}
    (low : current.toNat ≤ epoch.toNat + 2) (high : epoch.toNat ≤ current.toNat) :
    InAssertWindow preset current epoch := by
  unfold InAssertWindow
  omega

/-- FC1: the current epoch's slots before the current slot have the current epoch.

These are the slots of the current target's score and of its honest FFG support. -/
theorem epochAtSlot_of_currentRange {current slot : Slot} {start : Slot}
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset current) = .ok start)
    (fromStart : start ≤ slot) (beforeCurrent : slot < current) :
    computeEpochAtSlot preset slot = computeEpochAtSlot preset current := by
  simp only [computeStartSlotAtEpoch, Uint64.mulChecked_ok_iff] at startOk
  obtain ⟨fits, startEq⟩ := startOk
  simp only [computeEpochAtSlot] at startEq ⊢
  apply UInt64.toNat_inj.mp
  have fromNat := UInt64.le_iff_toNat_le.mp fromStart
  have beforeNat := UInt64.lt_iff_toNat_lt.mp beforeCurrent
  rw [UInt64.toNat_div, UInt64.toNat_div]
  rw [UInt64.toNat_div] at startEq
  by_cases zero : preset.SLOTS_PER_EPOCH.toNat = 0
  · simp [zero]
  apply Nat.le_antisymm
  · exact Nat.div_le_div_right (Nat.le_of_lt beforeNat)
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)]
    omega

/-! ## FC2, the ring-model control: an older slot fails the epoch assert -/

/-- FC2, the ring-model control: from the fork, a slot before `current - 2` is outside the ring.

Its read fails with `epochOutsideRing`.

Fast confirmation's empty-slot discount reads the committees after a block's parent.

That read has no whole-epoch shortcut.

A parent older than `current - 2` puts it outside the ring, even in the pulled-up head state.

So the ring branch reads a slot's committees from the head's ancestor there (#13 r572). -/
theorem fastConfirmation_olderSlot {s : RingState preset} {slot : Slot}
    (fork : ¬ computeEpochAtSlot preset slot < s.beacon.forkVersions.epoch)
    (older : (computeEpochAtSlot preset slot).toNat + 2 < (getCurrentEpoch s.beacon).toNat) :
    getActiveValidatorIndices s (computeEpochAtSlot preset slot) =
      .error (.epochOutsideRing (computeEpochAtSlot preset slot) (getCurrentEpoch s.beacon)) :=
  epochOutsideRing_below fork older

end EthLib.Consensus.Ring.ActiveWindow
