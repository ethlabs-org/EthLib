import PqRing.Model
import PqRing.WellFormed

/-!
# The reads of the ring by epoch tag (lane D: W0–W2, FC1, FC2, Ordering)

These are lane D's rows of `review/pq-ring/statements.md` (#13 r564, r588, r599).

They are stated against `PqRing.Model` at consensus-specs fa80959a1.

There `get_active_validator_indices` is `get_attesting_set` and a sort, with no window assert.

`getAttestingSet` checks the epoch tag of the slot it reads.

- W0: before the fork the read is empty.
  From the fork, `getAttestingSet` returns the slot's set exactly when its tag is the epoch.
  A read that succeeds carries the tag of its epoch, and a read that fails is stale.
- W1: four consecutive epochs take the four slots of the ring.
  Epochs four apart share a slot.
- W2, the aliasing control: epochs four apart read one slot, so a tag-free read aliases them.
  With the tag, at most one of the two reads succeeds.
- W3 is R3's row: from the fork, a read outside the window fails with `staleAttestingSet`.
  It is `getAttestingSet_of_not_inWindow` and `getActiveValidatorIndices_of_not_inWindow`.
- FC1: a source state at the slot's epoch reads the slot's own set (`SourceEpoch`).
- FC2: a source more than two epochs past the slot fails, and equal reads give equal committees.
- Ordering: the set of `current + 2` is readable after `processAttestingSetUpdate`, not before.

The design is pq-cl `orbit-structure.md` at [a28d10b], :69–78 and :118–125.

[a28d10b]: https://github.com/ethlabs-org/pq-cl/blob/a28d10b/investigations/uniform-dynasties/orbit-structure.md
-/

namespace EthLib.Consensus.Ring.ActiveWindow

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

/-- The sorted core and orbit of a set, as `get_active_validator_indices` returns them. -/
def sortedMembers (set : AttestingSet) : List ValidatorIndex :=
  (set.core ++ set.orbit).mergeSort (· ≤ ·)

/-! ## W0: a read by the epoch tag -/

/-- W0: before the fork the active indices are empty, at every epoch. -/
theorem getActiveValidatorIndices_beforeFork {s : RingState preset} {epoch : Epoch}
    (before : epoch < s.beacon.forkVersions.epoch) :
    getActiveValidatorIndices s epoch = .ok [] := by
  simp [getActiveValidatorIndices, getAttestingSet, before, AttestingSet.empty, bind,
    Except.bind, pure, Except.pure]

/-- W0: from the fork, a read returns the slot's set exactly when its tag is the epoch. -/
theorem getAttestingSet_eq {s : RingState preset} {epoch : Epoch}
    (fork : s.beacon.forkVersions.epoch ≤ epoch) :
    getAttestingSet s epoch = if (s.setAt epoch).epoch = epoch then .ok (s.setAt epoch)
      else .error (.staleAttestingSet epoch (s.setAt epoch).epoch) := by
  unfold getAttestingSet
  by_cases same : (s.setAt epoch).epoch = epoch <;>
    simp [UInt64.not_lt.mpr fork, same, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- W0: a read that succeeds carries its epoch's tag, so it returns no other epoch's set. -/
theorem getAttestingSet_tag {s : RingState preset} {epoch : Epoch} {set : AttestingSet}
    (read : getAttestingSet s epoch = .ok set) : set.epoch = epoch := by
  by_cases before : epoch < s.beacon.forkVersions.epoch
  · simp [getAttestingSet, before, pure, Except.pure] at read
    rw [← read]
    rfl
  · rw [getAttestingSet_eq (UInt64.not_lt.mp before)] at read
    split at read
    · rename_i same
      cases read
      exact same
    · cases read

/-- W0: the active indices are the sorted members of the set that `getAttestingSet` returns. -/
theorem getActiveValidatorIndices_ok_iff {s : RingState preset} {epoch : Epoch}
    {indices : List ValidatorIndex} :
    getActiveValidatorIndices s epoch = .ok indices ↔
      ∃ set, getAttestingSet s epoch = .ok set ∧ indices = sortedMembers set := by
  unfold getActiveValidatorIndices sortedMembers
  cases read : getAttestingSet s epoch <;>
    simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- W0: a read of the active indices fails only on a stale slot. -/
theorem getActiveValidatorIndices_error {s : RingState preset} {epoch : Epoch}
    {error : RingError} (failed : getActiveValidatorIndices s epoch = .error error) :
    error = .staleAttestingSet epoch (s.setAt epoch).epoch := by
  unfold getActiveValidatorIndices at failed
  by_cases before : epoch < s.beacon.forkVersions.epoch
  · simp [getAttestingSet, before, bind, Except.bind, pure, Except.pure] at failed
  rw [getAttestingSet_eq (UInt64.not_lt.mp before)] at failed
  split at failed
  · simp [bind, Except.bind, pure, Except.pure] at failed
  · simp only [bind, Except.bind, Except.error.injEq] at failed
    exact failed.symm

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

/-! ## W2: the aliasing control, the reason for the tag -/

/-- W2: epochs four apart read one slot, so a read without the tag returns the same set for both.
-/
theorem unfixed_alias {s : RingState preset} {epoch epoch' : Epoch}
    (apart : epoch'.toNat = epoch.toNat + 4) : s.setAt epoch' = s.setAt epoch := by
  simp only [RingState.setAt, ringPosition_add_four apart]

/-- W2: from the fork, with the tag, at most one of two reads four epochs apart succeeds.

Before the fork every read succeeds whatever the tags say, so the row needs the fork. -/
theorem tag_excludes_alias {s : RingState preset} {epoch epoch' : Epoch}
    (apart : epoch'.toNat = epoch.toNat + 4) (fork : s.beacon.forkVersions.epoch ≤ epoch) :
    ¬ ((∃ a, getAttestingSet s epoch = .ok a) ∧ ∃ b, getAttestingSet s epoch' = .ok b) := by
  rintro ⟨⟨a, first⟩, b, second⟩
  have forkLater : s.beacon.forkVersions.epoch ≤ epoch' :=
    UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp fork; omega)
  rw [getAttestingSet_eq fork] at first
  rw [getAttestingSet_eq forkLater, unfixed_alias apart] at second
  split at first
  · split at second
    · rename_i one two
      have := congrArg UInt64.toNat (one.symm.trans two)
      omega
    · cases second
  · cases first

/-! ## FC1 and FC2: the committees of a slot over a source state -/

/-- The source condition of `getSlotCommitteeOf`, a named hypothesis: it is at the slot's epoch.

It is epoch equality, not ancestor provenance: a state of another branch at that epoch passes.

The spec reads the head's ancestor at the slot, processed to the start of the slot's epoch.

R5 derives this hypothesis for that fork-choice source (fork-choice.md:351–356). -/
def SourceEpoch (source : RingState preset) (slot : Slot) : Prop :=
  getCurrentEpoch source.beacon = computeEpochAtSlot preset slot

/-- FC1: a source at the slot's epoch that holds its window reads the slot's own set.

Caveat: it proves the read of the active list, not that the committee read succeeds.

The seed and the committee cut are those of `getBeaconCommittee` over that list. -/
theorem slotCommittee_reads_own_set {source : RingState preset} {slot : Slot}
    (hold : RingHolds source (getCurrentEpoch source.beacon).toNat)
    (src : SourceEpoch source slot)
    (fork : source.beacon.forkVersions.epoch ≤ computeEpochAtSlot preset slot) :
    getActiveValidatorIndices source (computeEpochAtSlot preset slot) =
        .ok (sortedMembers (source.setAt (computeEpochAtSlot preset slot))) ∧
      (source.setAt (computeEpochAtSlot preset slot)).epoch = computeEpochAtSlot preset slot := by
  have window :
      inWindow (getCurrentEpoch source.beacon).toNat (computeEpochAtSlot preset slot) := by
    unfold SourceEpoch at src
    unfold inWindow
    rw [src]
    omega
  refine ⟨?_, (hold _ fork).mpr window⟩
  rw [getActiveValidatorIndices_of_inWindow hold window]
  simp [UInt64.not_lt.mpr fork, sortedMembers]

/-- FC2, the control: from the fork, a source more than two epochs past the slot fails.

Its read of the slot's set is stale, which is why the spec reads from the slot's epoch.

Caveat: it holds for any source that holds its window, so it says nothing of the store. -/
theorem slotCommittee_olderSlot {source : RingState preset} {slot : Slot}
    (hold : RingHolds source (getCurrentEpoch source.beacon).toNat)
    (fork : source.beacon.forkVersions.epoch ≤ computeEpochAtSlot preset slot)
    (older : (computeEpochAtSlot preset slot).toNat + 2 < (getCurrentEpoch source.beacon).toNat) :
    getSlotCommitteeOf source slot = .error (.staleAttestingSet (computeEpochAtSlot preset slot)
      (source.setAt (computeEpochAtSlot preset slot)).epoch) := by
  have outside :
      ¬ inWindow (getCurrentEpoch source.beacon).toNat (computeEpochAtSlot preset slot) := by
    unfold inWindow
    omega
  simp [getSlotCommitteeOf, getCommitteeCountPerSlot,
    getActiveValidatorIndices_of_not_inWindow hold fork outside, bind, Except.bind]

/-- FC2, agreement: sources agreeing on the slot epoch's active list and seed agree on committees.

Caveat: the agreement can be of two equal errors, and it says nothing of a store's states. -/
theorem slotCommittee_agree {first second : RingState preset} {slot : Slot}
    (active : getActiveValidatorIndices first (computeEpochAtSlot preset slot) =
      getActiveValidatorIndices second (computeEpochAtSlot preset slot))
    (seed : getSeed first.beacon (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER =
      getSeed second.beacon (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER) :
    getSlotCommitteeOf first slot = getSlotCommitteeOf second slot := by
  simp only [getSlotCommitteeOf, getBeaconCommittee, getCommitteeCountPerSlot, active, seed]

/-! ## Ordering: the PTC of `current + 2` reads after the update -/

/-- Ordering: after `processAttestingSetUpdate`, the set of `current + 2` is readable.

It is the ring read under the PTC of `current + 2`, not proof that `process_ptc_window` succeeds.

The spec's `process_epoch` runs the update after `process_proposer_lookahead`.

It runs it before `process_ptc_window`; the model has no epoch schedule yet. -/
theorem ptcEpoch_reads_after_update {s t : RingState preset} {target : Epoch}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (ok : processAttestingSetUpdate config rc s = .ok t)
    (targetAt : target.toNat = (getCurrentEpoch s.beacon).toNat + 2)
    (fork : s.beacon.forkVersions.epoch ≤ target) :
    getActiveValidatorIndices t target = .ok (sortedMembers (t.setAt target)) ∧
      (t.setAt target).epoch = target := by
  -- The update writes one set, tagged with its epoch `current + 2`, into that epoch's slot.
  obtain ⟨e, set, s₁, eAt, tag, beacon, -, rfl⟩ := processAttestingSetUpdate_eq ok
  rw [lookahead, UInt64.toNat_one] at eAt
  obtain rfl : e = target := UInt64.toNat_inj.mp (by omega)
  have written : (s₁.withSet e set).setAt e = set := by
    rw [setAt_withSet]
    simp
  have forkAfter : (s₁.withSet e set).beacon.forkVersions.epoch ≤ e := by
    simp only [RingState.withSet, beacon]
    exact fork
  refine ⟨?_, by rw [written]; exact tag⟩
  rw [getActiveValidatorIndices_ok_iff]
  refine ⟨set, ?_, by rw [written]⟩
  rw [getAttestingSet_eq forkAfter, written]
  simp [tag]

/-- Ordering: before `processAttestingSetUpdate`, the read of `current + 2` is stale. -/
theorem ptcEpoch_stale_before_update {s : RingState preset} {target : Epoch}
    (hold : RingHolds s (getCurrentEpoch s.beacon).toNat)
    (targetAt : target.toNat = (getCurrentEpoch s.beacon).toNat + 2)
    (fork : s.beacon.forkVersions.epoch ≤ target) :
    getActiveValidatorIndices s target =
      .error (.staleAttestingSet target (s.setAt target).epoch) :=
  getActiveValidatorIndices_of_not_inWindow hold fork (by unfold inWindow; omega)

end EthLib.Consensus.Ring.ActiveWindow
