module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
public import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: from PQ, the epoch transition keeps who attests outside the slot it writes

From PQ a validator attests at an epoch when it is in the attesting set of that epoch, read with
`getAttestingSet`. The epoch transition at current epoch `c` writes one attesting set, that of the
update epoch `w = c + MIN_SEED_LOOKAHEAD + 1`, into ring slot `w mod ATTESTING_SET_EPOCHS`. Every
other stage keeps the ring and the fork epoch (`setsKept_epochStage`).

So the transition keeps every read of an epoch in another slot (`processEpoch_getAttestingSet`), and
who attests there (`processEpoch_attesting`). With `MIN_SEED_LOOKAHEAD = 1` and three slots, these
are the epochs `c` and `c + 1` of the window `c - 1 .. c + 1`.

**The read of `c - 1` is not kept** (ring, spec 0272625d3): `w = c + 2` shares the slot of
`c - 1`, so after the transition that read fails the tag check, where before it returned the set.
The records form of this file claimed it kept; PQ-FORK records the counterexample. A reader of the
previous epoch reads it before the update, as `process_rewards_and_penalties` does.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {state after : BeaconState preset fork}

/-- The exact reads after the update. Let `w = current + MIN_SEED_LOOKAHEAD + 1` be the update
epoch and `N = ATTESTING_SET_EPOCHS`.

- Before the fork epoch, or outside the slot of `w`, the read is unchanged: before the fork it
  bypasses the ring.
- From the fork epoch on, in the slot of `w`: `w` reads the set written, of epoch `w`; any other
  epoch fails with `attestingSetNotHeld e w`. -/
theorem processAttestingSetUpdate_getAttestingSet_exact {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) :
    ∃ (w : Epoch) (written : AttestingSet preset),
      w.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      written.epoch = w ∧ ∀ e : Epoch,
        ((e < state.forkVersions.epoch ∨ e % preset.ATTESTING_SET_EPOCHS ≠
            w % preset.ATTESTING_SET_EPOCHS) →
          getAttestingSet after pq e = getAttestingSet state pq e) ∧
        (¬ e < state.forkVersions.epoch →
          e % preset.ATTESTING_SET_EPOCHS = w % preset.ATTESTING_SET_EPOCHS →
          getAttestingSet after pq e =
            if e = w then .ok written else .error (.attestingSetNotHeld e w)) := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := updateCore_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  have epochNat : epoch.toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    obtain ⟨mid, first, second⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
    have := (addChecked_ok_iff.mp first).2
    have := (addChecked_ok_iff.mp second).2
    simp only [UInt64.toNat_one] at *
    omega
  refine ⟨epoch, written, epochNat, writtenEpoch, fun e => ⟨fun outside => ?_, fun late same => ?_⟩⟩
  · unfold getAttestingSet
    dsimp only
    rcases outside with early | slot
    · simp [early]
    · rw [readCircular_writeCircular_of_ne ringOk (Ne.symm slot)]
  · unfold getAttestingSet
    dsimp only
    rw [show readCircular ring e = .ok written by
      rw [← readCircular_writeCircular ringOk]
      unfold readCircular
      split
      · rfl
      · simp only [Except.ok.injEq]
        congr 2]
    simp only [late, ↓reduceIte, writtenEpoch, bind, Except.bind]
    by_cases eq : e = epoch
    · subst eq; simp [pure, Except.pure]
    · have ne : (epoch == e) = false := by simpa using Ne.symm eq
      simp [ne, eq, throw, throwThe, MonadExceptOf.throw]

/-- The update keeps every read of an epoch outside the slot of the update epoch, which is
`current + MIN_SEED_LOOKAHEAD + 1`. -/
theorem processAttestingSetUpdate_getAttestingSet_of_ne {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) {read : Epoch}
    (other : read.toNat % preset.ATTESTING_SET_EPOCHS.toNat ≠
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) %
        preset.ATTESTING_SET_EPOCHS.toNat) :
    getAttestingSet after pq read = getAttestingSet state pq read := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := updateCore_spec coreOk
  -- The update epoch as a number.
  have epochNat : epoch.toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    obtain ⟨mid, first, second⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
    have := (addChecked_ok_iff.mp first).2
    have := (addChecked_ok_iff.mp second).2
    simp only [UInt64.toNat_one] at *
    omega
  have slot : epoch % preset.ATTESTING_SET_EPOCHS ≠ read % preset.ATTESTING_SET_EPOCHS := by
    intro same
    apply other
    have := congrArg UInt64.toNat same
    simp only [UInt64.toNat_mod] at this
    rw [← epochNat]
    exact this.symm
  unfold getAttestingSet
  dsimp only
  rw [readCircular_writeCircular_of_ne ringOk slot]

/-- From PQ, the epoch transition keeps every read of an epoch outside the slot of its update
epoch `current + MIN_SEED_LOOKAHEAD + 1`. -/
theorem processEpoch_getAttestingSet (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after) {read : Epoch}
    (other : read.toNat % preset.ATTESTING_SET_EPOCHS.toNat ≠
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) %
        preset.ATTESTING_SET_EPOCHS.toNat) :
    getAttestingSet after pq read = getAttestingSet state pq read := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have headKeeps := stepKeeps_epochTrace altair head
  have epoch : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headKeeps.2.1]
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  rw [tailSets.getAttestingSet_eq, processAttestingSetUpdate_getAttestingSet_of_ne edge
    (by rw [epoch]; exact other), headSets.getAttestingSet_eq]

/-- From PQ, the exact reads after the epoch transition, with `w = c + MIN_SEED_LOOKAHEAD + 1`:
unchanged before the fork epoch or outside the slot of `w`; in that slot from the fork on, the
set written at `w` and `attestingSetNotHeld e w` at every other epoch. -/
theorem processEpoch_getAttestingSet_exact (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after) :
    ∃ (w : Epoch) (written : AttestingSet preset),
      w.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      written.epoch = w ∧ ∀ e : Epoch,
        ((e < state.forkVersions.epoch ∨ e % preset.ATTESTING_SET_EPOCHS ≠
            w % preset.ATTESTING_SET_EPOCHS) →
          getAttestingSet after pq e = getAttestingSet state pq e) ∧
        (¬ e < state.forkVersions.epoch →
          e % preset.ATTESTING_SET_EPOCHS = w % preset.ATTESTING_SET_EPOCHS →
          getAttestingSet after pq e =
            if e = w then .ok written else .error (.attestingSetNotHeld e w)) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have headKeeps := stepKeeps_epochTrace altair head
  have epoch : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headKeeps.2.1]
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨w, written, wNat, wEpoch, reads⟩ := processAttestingSetUpdate_getAttestingSet_exact edge
  refine ⟨w, written, by rw [wNat, epoch], wEpoch, fun e => ⟨fun outside => ?_, fun late same => ?_⟩⟩
  · rw [tailSets.getAttestingSet_eq, (reads e).1 (by rw [headSets.1]; exact outside),
      headSets.getAttestingSet_eq]
  · rw [tailSets.getAttestingSet_eq]
    exact (reads e).2 (by rw [headSets.1]; exact late) same

/-- From PQ, the epoch transition keeps who attests at an epoch outside the slot of its update
epoch. With `MIN_SEED_LOOKAHEAD = 1` and three slots, those are the epochs `c` and `c + 1`. -/
theorem processEpoch_attesting (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after) {read : Epoch}
    (other : read.toNat % preset.ATTESTING_SET_EPOCHS.toNat ≠
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) %
        preset.ATTESTING_SET_EPOCHS.toNat) (index : ValidatorIndex) :
    isAttestingValidator after index read = isAttestingValidator state index read := by
  unfold isAttestingValidator getActiveValidatorIndicesChecked
  simp only [pq, ↓reduceDIte, processEpoch_getAttestingSet pq computed other]

/-- With `MIN_SEED_LOOKAHEAD = 1` and three slots, the current epoch and the next are outside the
slot of the update epoch `c + 2`. -/
theorem processEpoch_attesting_window (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (slots : preset.ATTESTING_SET_EPOCHS = 3)
    {read : Epoch} (low : (getCurrentEpoch state).toNat ≤ read.toNat)
    (high : read.toNat ≤ (getCurrentEpoch state).toNat + 1) (index : ValidatorIndex) :
    isAttestingValidator after index read = isAttestingValidator state index read :=
  processEpoch_attesting pq computed (by rw [lookahead, slots]; simp; omega) index

end EthLib.Consensus
