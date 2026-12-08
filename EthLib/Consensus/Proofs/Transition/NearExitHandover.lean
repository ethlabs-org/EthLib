module

public import EthLib.Consensus.Proofs.Transition.EligibilityAssigned
import EthLib.Consensus.Proofs.Transition.ConsolidationMono
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.BuilderPayments
-- The block step reads `marksKept_processBlock`, a private theorem of this module.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.UInt

/-!
# Proofs: near-exit transport A2 under Q, with the handover clause

A2 says a validator active at an epoch up to the fixed epoch stays active, or had its handover.

The handover clause says a handover up to the fixed epoch was already there, so A2 composes.

Both hold at old indices where Q holds, for PQ slots, blocks and state transitions.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A2 at the old indices that meet Q.

Membership at an epoch up to the fixed epoch of the first state survives into the second.

Otherwise the validator was replaced with a handover before the current epoch of the second.

The current epoch of the second state is at most one past the fixed epoch of the first. -/
def Transported (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → AssignedEligible v →
    ∀ e : Epoch, e ≤ activityFixedEpoch s →
      (getCurrentEpoch t).toNat ≤ (activityFixedEpoch s).toNat + 1 →
      isActiveAtFork s e i = true →
      isActiveAtFork t e i = true ∨
        (PqDeposits.replaced v = true ∧ v.activationEligibilityEpoch < getCurrentEpoch t)

/-- The handover clause at the old indices that meet Q.

A replaced validator of the second state may have a handover up to the fixed epoch of the first.

Then it had the same handover in the first. -/
def HandoverKept (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v w : Validator), s.validators.data[i]? = some v →
    t.validators.data[i]? = some w → AssignedEligible v → PqDeposits.replaced w = true →
    w.activationEligibilityEpoch ≤ activityFixedEpoch s →
    PqDeposits.replaced v = true ∧ w.activationEligibilityEpoch = v.activationEligibilityEpoch

/-- A2 under Q, with the handover clause, between two states of one PQ run.

The current epoch, the registry and the end of the consolidation queue never move back.

Once that end is below `FAR_FUTURE_EPOCH`, Q, A2 and the handover clause hold at old indices. -/
def NearExitKept (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  getCurrentEpoch s ≤ getCurrentEpoch t ∧
    s.validators.data.size ≤ t.validators.data.size ∧ EarliestLe electra s t ∧
    (t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH →
      EligibleKept s t ∧ Transported s t ∧ HandoverKept s t)

/-- A queue end at most a later one that is below `FAR_FUTURE_EPOCH` is below it too. -/
private theorem below_of_earliestLe {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (le : EarliestLe electra s t)
    (below : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH) :
    s.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH := by
  intro far
  unfold EarliestLe at le
  rw [far] at le
  exact below (UInt64.le_antisymm (by
    have := (t.earliestConsolidationEpoch electra).toNat_lt
    rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) le)

namespace NearExitKept

theorem refl {electra : .pectra ≤ fork} (s : BeaconState preset fork) : NearExitKept electra s s :=
  ⟨UInt64.le_refl _, Nat.le_refl _, UInt64.le_refl _, fun _ =>
    ⟨.refl _, fun _ _ _ _ _ _ _ active => .inl active,
      fun _ v w read read' _ old _ => by
        rw [read] at read'
        cases read'
        exact ⟨old, rfl⟩⟩⟩

theorem trans {electra : .pectra ≤ fork} {a m b : BeaconState preset fork}
    (one : NearExitKept electra a m) (two : NearExitKept electra m b) :
    NearExitKept electra a b := by
  obtain ⟨curOne, sizeOne, earlyOne, restOne⟩ := one
  obtain ⟨curTwo, sizeTwo, earlyTwo, restTwo⟩ := two
  refine ⟨UInt64.le_trans curOne curTwo, Nat.le_trans sizeOne sizeTwo,
    UInt64.le_trans earlyOne earlyTwo, fun below => ?_⟩
  obtain ⟨keptOne, transOne, handOne⟩ := restOne (below_of_earliestLe earlyTwo below)
  obtain ⟨keptTwo, transTwo, handTwo⟩ := restTwo below
  have fixedLe : activityFixedEpoch a ≤ activityFixedEpoch m := activityFixedEpoch_mono curOne
  have fixedNat := UInt64.le_iff_toNat_le.mp fixedLe
  have curNat := UInt64.le_iff_toNat_le.mp curTwo
  refine ⟨keptOne.trans keptTwo, ?_, ?_⟩
  · intro i v read held e le guard active
    obtain ⟨w, mid, good⟩ := keptOne i v read held
    rcases transOne i v read held e le (by omega) active with activeMid | ⟨old, early⟩
    · rcases transTwo i w mid good e (UInt64.le_trans le fixedLe) (by omega) activeMid with
        activeLast | ⟨replacedMid, earlyMid⟩
      · exact .inl activeLast
      · -- The handover at the middle state is up to the fixed epoch of the first, so it was there.
        have low : w.activationEligibilityEpoch ≤ activityFixedEpoch a := by
          rw [UInt64.le_iff_toNat_le]
          have := UInt64.lt_iff_toNat_lt.mp earlyMid
          omega
        obtain ⟨old, same⟩ := handOne i v w read mid held replacedMid low
        exact .inr ⟨old, same ▸ earlyMid⟩
    · exact .inr ⟨old, UInt64.lt_of_lt_of_le early curTwo⟩
  · intro i v x read last held replacedLast low
    obtain ⟨w, mid, good⟩ := keptOne i v read held
    obtain ⟨replacedMid, sameTwo⟩ :=
      handTwo i w x mid last good replacedLast (UInt64.le_trans low fixedLe)
    obtain ⟨old, sameOne⟩ := handOne i v w read mid held replacedMid (sameTwo ▸ low)
    exact ⟨old, sameTwo.trans sameOne⟩

/-- A step that keeps the registry and moves neither the epoch nor the queue end back is related.
-/
theorem of_data {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data)
    (later : getCurrentEpoch s ≤ getCurrentEpoch t) (earliest : EarliestLe electra s t) :
    NearExitKept electra s t := by
  refine ⟨later, Nat.le_of_eq (congrArg Array.size same).symm, earliest, fun _ =>
    ⟨.of_data same, fun i _ _ _ e _ _ active => .inl ?_, fun i v w read read' _ old _ => ?_⟩⟩
  · simpa only [isActiveAtFork, same] using active
  · rw [same, read] at read'
    cases read'
    exact ⟨old, rfl⟩

/-- A step that keeps the registry, the slot and the queue end is in the relation. -/
theorem of_validators {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) (slot : t.slot = s.slot)
    (earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch) :
    NearExitKept electra s t :=
  of_data same (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _)
    (by unfold EarliestLe; rw [earliest]; exact UInt64.le_refl _)

end NearExitKept

/-- A write of one validator that keeps Q, A2 and the handover clause at its index. -/
def WriteKept (s : BeaconState preset fork) (old w : Validator) : Prop :=
  AssignedEligible old → AssignedEligible w ∧
    (∀ e ≤ activityFixedEpoch s, isActiveValidatorAtFork fork old e = true →
      isActiveValidatorAtFork fork w e = true ∨
        (PqDeposits.replaced old = true ∧
          old.activationEligibilityEpoch < getCurrentEpoch s)) ∧
    (PqDeposits.replaced w = true → w.activationEligibilityEpoch ≤ activityFixedEpoch s →
      PqDeposits.replaced old = true ∧
        w.activationEligibilityEpoch = old.activationEligibilityEpoch)

/-- A step within one slot that writes at most one position is related, if that write is kept.
-/
theorem NearExitKept.point {electra : .pectra ≤ fork} {s t : BeaconState preset fork} {p : Nat}
    {old w : Validator} (slot : t.slot = s.slot)
    (size : s.validators.data.size ≤ t.validators.data.size)
    (earliest : EarliestLe electra s t)
    (others : ∀ j, j ≠ p → t.validators.data[j]? = s.validators.data[j]?)
    (found : s.validators.data[p]? = some old) (written : t.validators.data[p]? = some w)
    (kept : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH → WriteKept s old w) :
    NearExitKept electra s t := by
  have curEq : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  refine ⟨curEq ▸ UInt64.le_refl _, size, earliest, fun below => ?_⟩
  have k := kept below
  refine ⟨fun i v read held => ?_, fun i v read held e le _ active => ?_,
    fun i v x read read' held replacedLast low => ?_⟩
  · by_cases same : i = p
    · subst same
      rw [found] at read
      cases read
      exact ⟨w, written, (k held).1⟩
    · exact ⟨v, (others i same).trans read, held⟩
  · by_cases same : i = p
    · subst same
      rw [found] at read
      cases read
      simp only [isActiveAtFork, found, written, Option.map_some, Option.getD_some] at active ⊢
      rw [curEq]
      exact (k held).2.1 e le active
    · left
      simpa only [isActiveAtFork, others i same] using active
  · by_cases same : i = p
    · subst same
      rw [found] at read
      rw [written] at read'
      cases read
      cases read'
      exact (k held).2.2 replacedLast low
    · rw [others i same, read] at read'
      cases read'
      exact ⟨replacedLast, rfl⟩

/-- A validator with no activation epoch is active at no epoch. -/
theorem isActiveValidatorAtFork_of_far {v : Validator} {e : Epoch}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) : isActiveValidatorAtFork fork v e = false := by
  have inactive : isActiveValidator v e = false := by
    have := v.exitEpoch.toNat_lt
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, farNat]
    omega
  unfold isActiveValidatorAtFork
  split <;> simp [inactive]

/-- A write that keeps both handover epochs and plain activity up to the fixed epoch is kept. -/
theorem writeKept_of_marks {s : BeaconState preset fork} {old w : Validator}
    (activation : w.activationEpoch = old.activationEpoch)
    (eligibility : w.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (active : ∀ e ≤ activityFixedEpoch s, isActiveValidator w e = isActiveValidator old e) :
    WriteKept s old w := fun held => by
  refine ⟨assignedEligible_of_marks activation eligibility held, fun e le was => .inl ?_,
    fun old low => ?_⟩
  · unfold isActiveValidatorAtFork at was ⊢
    rw [activation, eligibility, active e le]
    exact was
  · unfold PqDeposits.replaced at old ⊢
    rw [activation, eligibility] at old
    exact ⟨old, eligibility⟩

/-- A write that leaves a validator with no activation epoch keeps Q, A2 and the handover clause.
-/
theorem writeKept_of_unassigned {s : BeaconState preset fork} {old w : Validator}
    (before : old.activationEpoch = FAR_FUTURE_EPOCH)
    (after : w.activationEpoch = FAR_FUTURE_EPOCH) : WriteKept s old w := fun _ => by
  refine ⟨fun assigned => absurd after assigned, fun e _ was => ?_, fun replacedLast _ => ?_⟩
  · rw [isActiveValidatorAtFork_of_far before] at was
    cases was
  · simp only [PqDeposits.replaced, after, decide_eq_true_eq] at replacedLast
    have := w.activationEligibilityEpoch.toNat_lt
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    rw [UInt64.lt_iff_toNat_lt, far] at replacedLast
    omega

/-- A write of one position at the same slot is related, if that write is kept. -/
theorem NearExitKept.setValidatorAt {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {p : Nat} {old w : Validator} (found : s.validators.data[p]? = some old)
    (set : s.setValidatorAt p w = .ok t)
    (kept : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH → WriteKept s old w) :
    NearExitKept electra s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact .point rfl (by simp [BeaconState.putValidator]) (UInt64.le_refl _)
    (fun j other => by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm other])
    found (by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set])
    kept

/-! ## The writes of a PQ epoch -/

/-- An exit is in the relation: it lands after the fixed epoch, and keeps both handover epochs. -/
theorem nearExitKept_initiateValidatorExit {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (step : initiateValidatorExit config s index = .ok t) : NearExitKept electra s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact .refl _
  have later := exitQueue_lt_removed queue
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have first : NearExitKept electra s queued := by
    rw [queuedEq]
    exact .of_validators rfl rfl rfl
  have fixedEq : activityFixedEpoch queued = activityFixedEpoch s :=
    activityFixedEpoch_eq_of_slot (by rw [queuedEq])
  have read : queued.validators.data[index.toNat]? = some v := by
    rw [queuedEq]; exact getValidator_eq_ok_iff.mp found
  rw [setValidator_eq_setValidatorAt] at set
  refine first.trans (.setValidatorAt read set fun _ => writeKept_of_marks rfl rfl ?_)
  intro e le
  rw [fixedEq] at le
  exact isActiveValidator_eq_of_exit rfl far (activityFixedEpoch_lt_of_toNat_lt later) le

/-- The validator a booking writes: the booked activation, and the marker if it was replaced. -/
def bookedValidator (before : Validator) (epoch forkEpoch : Epoch) : Validator :=
  { before with
    activationEpoch := epoch
    activationEligibilityEpoch :=
      if PqDeposits.replaced before then forkEpoch else before.activationEligibilityEpoch }

/-- The parts of a booking: one position changes, to the booked activation and the marker. -/
private theorem moveToActiveValidator_parts {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) :
    ∃ before, s.validators.data[index.toNat]? = some before ∧ t.slot = s.slot ∧
      t.validators.data.size = s.validators.data.size ∧
      (∀ j, j ≠ index.toNat → t.validators.data[j]? = s.validators.data[j]?) ∧
      t.validators.data[index.toNat]? = some (bookedValidator before epoch forkEpoch) ∧
      t.earliestConsolidationEpoch electra = epoch ∧ EarliestLe electra s t ∧
      (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < epoch.toNat := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, before, found, _, set, rfl, rfl⟩ := moved
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have spent := (churnQueue_spend queued).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at spent
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨before, getValidator_eq_ok_iff.mp found, rfl, by simp [BeaconState.putValidator],
    fun j other => by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other],
    by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      bookedValidator], rfl, ?_, ?_⟩
  · change s.earliestConsolidationEpoch electra ≤ atEpoch
    rw [UInt64.le_iff_toNat_le]
    omega
  change _ < atEpoch.toNat
  omega

/-- A refill candidate booked after the fixed epoch keeps Q, A2 and the handover clause.

A replaced candidate had its handover before the current epoch; another was never activated. -/
private theorem writeKept_booking {forkEpoch epoch : Epoch} {s : BeaconState preset fork}
    {before : Validator} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (candidate : PqDeposits.refillCandidate forkEpoch s before = true)
    (late : (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < epoch.toNat) :
    WriteKept s before (bookedValidator before epoch forkEpoch) := fun _ => by
  have fixedNat := activityFixedEpoch_toNat s
  refine ⟨fun _ => ?_, fun e _ was => ?_, fun replacedLast low => ?_⟩
  · simp only [bookedValidator]
    split
    · exact live
    · rename_i kept
      rw [candidate_eligibility candidate (by simpa using kept)]
      exact live
  · unfold PqDeposits.refillCandidate at candidate
    split at candidate
    · rename_i old
      simp only [Bool.and_eq_true, decide_eq_true_eq] at candidate
      exact .inr ⟨old, candidate.2⟩
    · simp only [isRefillCandidate, isEligibleForActivation, bne_iff_ne, ne_eq] at candidate
      split at candidate
      · cases candidate
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
        rw [isActiveValidatorAtFork_of_far candidate.1.2] at was
        cases was
  · -- The booking is after the fixed epoch, so a handover up to the fixed epoch would precede it.
    simp only [PqDeposits.replaced, bookedValidator, decide_eq_true_eq] at replacedLast low
    have := UInt64.lt_iff_toNat_lt.mp replacedLast
    have := UInt64.le_iff_toNat_le.mp low
    omega

/-- A refill booking of a candidate is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_moveToActiveValidator {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (candidate : ∀ v, s.validators.data[index.toNat]? = some v →
      PqDeposits.refillCandidate forkEpoch s v = true)
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) : NearExitKept electra s t := by
  obtain ⟨before, found, slot, size, others, written, _, earliest, late⟩ :=
    moveToActiveValidator_parts moved
  exact .point slot (Nat.le_of_eq size.symm) earliest others found written
    fun _ => writeKept_booking live (candidate before found) late

/-- Scheduling an entrant is in the relation, and leaves the other positions and the slot.

A reserve entrant must be a refill candidate, and a new entrant must have no activation epoch.

The booking is after the fixed epoch, and becomes the end of the consolidation queue. -/
theorem nearExitKept_schedule {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {epoch : Epoch} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (entrant : ∀ v, s.validators.data[index.toNat]? = some v →
      (path = .fromReserve → PqDeposits.refillCandidate forkEpoch s v = true) ∧
      (path = .newValidator → v.activationEpoch = FAR_FUTURE_EPOCH))
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch =
      .ok (t, epoch)) :
    NearExitKept electra s t ∧ t.slot = s.slot ∧
      (∀ j, j ≠ index.toNat → t.validators.data[j]? = s.validators.data[j]?) ∧
      (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < epoch.toNat ∧
      t.earliestConsolidationEpoch electra = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  obtain ⟨before, found, slot, size, others, written, atEarliest, earliest, late⟩ :=
    moveToActiveValidator_parts moved
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨.point slot (Nat.le_of_eq size.symm) earliest others found written
      fun _ => writeKept_booking live ((entrant before found).1 rfl) late,
      slot, others, late, atEarliest⟩
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at rest
    obtain ⟨v, read, next, added, _, set, rfl, rfl⟩ := rest
    rw [getValidator_eq_ok_iff, written] at read
    obtain rfl := Option.some.inj read
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have fresh := (entrant before found).2 rfl
    have nextNat := (addChecked_ok_iff.mp added).2
    have fixedNat := activityFixedEpoch_toNat s
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have bound := a.toNat_lt
    simp only [UInt64.toNat_one] at nextNat
    refine ⟨.point
      (w := { bookedValidator before a forkEpoch with activationEligibilityEpoch := next }) slot
      (by simp [BeaconState.putValidator, size]) earliest
      (fun j other => by
        simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Ne.symm other, others j other]) found
      (by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set])
      fun _ _ => ⟨fun activated far => ?_, fun e _ was => ?_, fun replacedLast _ => ?_⟩,
      slot, fun j other => by
        simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Ne.symm other, others j other], late, atEarliest⟩
    · -- The next epoch is FAR only when the booking is FAR too.
      change a ≠ FAR_FUTURE_EPOCH at activated
      change next = FAR_FUTURE_EPOCH at far
      have ne : a.toNat ≠ 2 ^ 64 - 1 := fun eq => activated (UInt64.toNat_inj.mp (by
        rw [eq]; rfl))
      rw [far, farNat] at nextNat
      omega
    · rw [isActiveValidatorAtFork_of_far fresh] at was
      cases was
    · simp only [PqDeposits.replaced, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at replacedLast
      change a.toNat < next.toNat at replacedLast
      omega

/-- An appended validator, at the same slot, leaves the relation at the old indices. -/
theorem NearExitKept.push {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {x : Validator} (pushed : t.validators.data = s.validators.data.push x)
    (slot : t.slot = s.slot) (earliest : EarliestLe electra s t) : NearExitKept electra s t := by
  have old (i : Nat) (inside : i < s.validators.data.size) :
      t.validators.data[i]? = s.validators.data[i]? := by
    rw [pushed, Array.getElem?_push]
    simp [Nat.ne_of_lt inside]
  have inside {i : Nat} {v : Validator} (read : s.validators.data[i]? = some v) :
      i < s.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
  refine ⟨by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _,
    by rw [pushed]; simp, earliest, fun _ =>
    ⟨fun i v read held => ⟨v, (old i (inside read)).trans read, held⟩,
      fun i v read _ e _ _ active => .inl ?_, fun i v w read read' _ replacedLast _ => ?_⟩⟩
  · simpa only [isActiveAtFork, old i (inside read)] using active
  · rw [old i (inside read), read] at read'
    cases read'
    exact ⟨replacedLast, rfl⟩

/-- A refill candidate that was not replaced has no activation epoch. -/
private theorem activation_far_of_candidate {forkEpoch : Epoch} {s : BeaconState preset fork}
    {v : Validator} (candidate : PqDeposits.refillCandidate forkEpoch s v = true)
    (kept : PqDeposits.replaced v = false) : v.activationEpoch = FAR_FUTURE_EPOCH := by
  simp only [PqDeposits.refillCandidate, kept, Bool.false_eq_true, ↓reduceIte, isRefillCandidate,
    bne_iff_ne, ne_eq] at candidate
  split at candidate
  · cases candidate
  · simp only [Bool.and_eq_true, beq_iff_eq, isEligibleForActivation, decide_eq_true_eq]
      at candidate
    exact candidate.1.2

/-- A replacement is in the relation, given a marker below FAR.

The outgoing validator's new handover is the booking, after the fixed epoch.

So it stays active up to that epoch, and Q at it needs the booking, the queue end, below FAR. -/
theorem nearExitKept_replaceSmallest {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (entrant : ∀ v, s.validators.data[index.toNat]? = some v →
      (path = .fromReserve → PqDeposits.refillCandidate forkEpoch s v = true) ∧
      (path = .newValidator → v.activationEpoch = FAR_FUTURE_EPOCH))
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) : NearExitKept electra s t := by
  cases won
  · unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .refl _
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .refl _
  obtain ⟨old, i, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨atOld, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  obtain ⟨first, slot, others, late, earliest⟩ := nearExitKept_schedule live entrant scheduled
  simp only [PqDeposits.replaceable, PqDeposits.active, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at eligible
  have assigned := Internal.assigned_of_active eligible.1.1.2
  have unreplaced : PqDeposits.replaced old = false := eligible.2
  -- The outgoing validator is activated and not replaced, so it is not the entrant.
  have distinct : i ≠ index.toNat := by
    intro same
    rw [same] at atOld
    obtain ⟨reserve, fresh⟩ := entrant old atOld
    cases path with
    | fromReserve => exact assigned (activation_far_of_candidate (reserve rfl) unreplaced)
    | newValidator => exact assigned (fresh rfl)
  have midRead : mid.validators.data[i]? = some old := (others i distinct).trans atOld
  have fixedEq : activityFixedEpoch mid = activityFixedEpoch s := activityFixedEpoch_eq_of_slot slot
  have fixedNat := activityFixedEpoch_toNat s
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine first.trans (.setValidatorAt midRead set fun below _ => ⟨fun _ => ?_, ?_, ?_⟩)
  · -- The booking is the end of the queue, which is below FAR.
    rw [← earliest]
    exact below
  · intro e le was
    left
    rw [fixedEq] at le
    have eNat := UInt64.le_iff_toNat_le.mp le
    unfold isActiveValidatorAtFork at was ⊢
    split
    · rename_i pq
      simp only [pq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at was
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      refine ⟨.inr ?_, by simpa only [isActiveValidator] using was.2⟩
      rw [UInt64.le_iff_toNat_le]
      omega
    · rename_i early
      simpa only [early, ↓reduceIte, isActiveValidator] using was
  · intro _ low
    rw [fixedEq] at low
    have := UInt64.le_iff_toNat_le.mp low
    change activation.toNat ≤ _ at this
    omega

/-- A top-up is in the relation, given a marker below FAR. -/
theorem nearExitKept_applyTopUp {churn : BeaconState preset fork → Except AccessorError Gwei}
    {forkEpoch : Epoch} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {amount : Gwei} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : PqDeposits.applyTopUp forkEpoch churn s electra index amount = .ok t) :
    NearExitKept electra s t := by
  unfold PqDeposits.applyTopUp at ok
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp ok
  have first : NearExitKept electra s credited := by
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit
    exact .of_validators rfl rfl rfl
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i candidate
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, ⟨scheduled, won⟩, replaced, rfl⟩ := rest
    refine first.trans (nearExitKept_replaceSmallest (path := .fromReserve) live
      (fun w read => ⟨fun _ => ?_, nofun⟩) replaced)
    rw [getValidator_eq_ok_iff.mp found] at read
    cases read
    simpa using candidate
  · cases rest
    exact first

/-- A PQ pending deposit is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_applyPendingDepositPq {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH)
    (run : applyPendingDepositPq config checks s pq d = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact nearExitKept_applyTopUp live top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest; exact .refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
  have size := (getIndexForNewValidator_ok_iff.mp indexOk).2
  have pushed := addValidatorToRegistry_validators_eq_push add
  have first : NearExitKept (Nat.le_trans (by decide) pq) s added :=
    .push pushed (addValidatorToRegistry_slot add) (earliestLe_addValidator add)
  have read := getValidator_eq_ok_iff.mp found
  have atNew := read
  rw [pushed, size, Array.getElem?_push_size] at read
  obtain rfl := Option.some.inj read
  have fresh : (getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials
      d.amount).activationEpoch = FAR_FUTURE_EPOCH := rfl
  -- The exit of the new validator leaves it with no activation epoch.
  have exitKept {u : BeaconState preset fork} (exit : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
          exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      NearExitKept (Nat.le_trans (by decide) pq) s u := by
    simp only [bind_ok_iff, liftAccessor_ok] at exit
    obtain ⟨_, _, set⟩ := exit
    rw [setValidator_eq_setValidatorAt] at set
    exact first.trans (.setValidatorAt atNew set fun _ => writeKept_of_unassigned fresh fresh)
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
    cases won
    · exact exitKept finish
    · cases finish
      refine first.trans ((nearExitKept_replaceSmallest (path := .newValidator) live
        (fun w read => ⟨nofun, fun _ => ?_⟩) replaced).trans (.of_validators rfl rfl rfl))
      rw [atNew] at read
      cases read
      exact fresh
  · exact exitKept branch

/-- At PQ, a visit of the registry pass is in the relation.

Under Q the queue write reaches only a validator with no activation epoch. -/
theorem nearExitKept_updateRegistryEntryElectra (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {position : Nat}
    (step : updateRegistryEntryElectra config 0 s position = .ok t) :
    NearExitKept electra s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, step⟩ := step
  split at step
  · rename_i queue
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨_, _, set⟩ := step
    refine .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) set fun _ held => ?_
    have far : v.activationEpoch = FAR_FUTURE_EPOCH :=
      Classical.byContradiction fun assigned => held assigned queue.1
    exact writeKept_of_unassigned far far held
  split at step
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp step
    exact nearExitKept_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact .refl _

/-- At PQ, the registry stage is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_processRegistryUpdates (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processRegistryUpdates config s = .ok t) : NearExitKept electra s t := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq computed
  have first : NearExitKept electra s updated :=
    foldlM_ok_invariant (NearExitKept electra s)
      (fun _ _ _ held step => held.trans (nearExitKept_updateRegistryEntryElectra pq step))
      (.refl _) pass
  refine first.trans ?_
  unfold PqDeposits.refill at refill
  split at refill
  · cases refill
    exact .refl _
  apply foldlM_ok_invariant_of_visits (NearExitKept electra updated) _ (.refl _) refill
  intro u entry next visit held step
  obtain ⟨w, i⟩ := entry
  obtain ⟨atI, candidate⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨index, converted, ⟨_, _⟩, moved, rfl⟩ := step
  have indexNat : index.toNat = i := (ofNatChecked_ok_iff.mp converted).2
  refine held.trans (nearExitKept_moveToActiveValidator live (fun v read => ?_) moved)
  rw [indexNat, atI] at read
  cases read
  exact candidate

/-- From PQ, the deposit stage is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_processPendingDeposits (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : NearExitKept (Nat.le_trans (by decide) pq) s t := by
  simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (NearExitKept _) NearExitKept.refl
    (fun one two => one.trans two) (fun ok => nearExitKept_applyPendingDepositPq live ok)
    (fun _ _ _ => .of_validators rfl rfl rfl) computed

/-- From PQ, each stage of an epoch is in the relation, given a PQ fork epoch below FAR. -/
private theorem nearExitKept_stage (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have laws := (earliestLeLaws (preset := preset) (Nat.le_trans (by decide) pq)).toEpochStepLaws
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact nearExitKept_processPendingDeposits pq live edge
  have earliest : EarliestLe (Nat.le_trans (by decide) pq) s t := by
    by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
    · exact laws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
    cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
    case justification =>
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
      · exact UInt64.le_refl _
      · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
        apply earliestLe_eq
        rw [← rest]
    case payments => exact earliestLe_eq (by rw [processBuilderPendingPayments_eq edge])
    case participation => exact earliestLe_eq (by rw [← edge]; rfl)
    all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary
  -- A stage that keeps the registry and the slot is in the relation.
  have same {u : BeaconState preset fork} (validators : t.validators.data = s.validators.data)
      (slot : t.slot = s.slot) : NearExitKept (Nat.le_trans (by decide) pq) s t :=
    .of_data validators (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _) earliest
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact same (u := s)
      (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
      (processJustificationAndFinalization_slot edge)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .of_validators rfl rfl rfl
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .of_validators rfl rfl rfl
  case reserveRewards =>
    apply processReserveRewards_rel (NearExitKept _) NearExitKept.refl
      (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact .of_validators rfl rfl rfl
  case registry => exact nearExitKept_processRegistryUpdates pq live edge
  case slashings => rw [processSlashings_frame edge]; exact .of_validators rfl rfl rfl
  case pendingDeposits => exact absurd rfl deposits
  case pendingConsolidations =>
    exact same (u := s) (congrArg (·.data) (processPendingConsolidations_kept edge).1)
      (frame_processPendingConsolidations edge).slot
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_validators rfl rfl rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (NearExitKept _ s) _ (.refl _) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    exact prior.trans (.setValidatorAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) set fun _ => writeKept_of_marks rfl rfl fun _ _ => rfl)
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact .of_validators rfl rfl rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact .of_validators rfl rfl rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact .of_validators rfl rfl rfl
  case proposerLookahead | ptcWindow =>
    first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge; exact .of_validators rfl rfl rfl
  all_goals subst t; exact .of_validators rfl rfl rfl

/-- From PQ, an epoch is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_processEpoch (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t :=
  (processEpoch_trace computed).transport (NearExitKept _) NearExitKept.refl
    (fun one two => one.trans two) fun _ _ _ _ action => nearExitKept_stage pq live action

/-- From PQ, a slot is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : NearExitKept (Nat.le_trans (by decide) pq) s run.cached := by
    rw [cached]; exact .of_validators rfl rfl rfl
  have second : NearExitKept (Nat.le_trans (by decide) pq) run.cached run.epoched ∧
      run.epoched.slot = s.slot := by
    have cachedSlot : run.cached.slot = s.slot := by rw [cached]
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · obtain ⟨_, justifiedOk, later⟩ := processEpoch_frame crossed
      refine ⟨nearExitKept_processEpoch pq live crossed, ?_⟩
      rw [later.toFrame.slot, processJustificationAndFinalization_slot justifiedOk, cachedSlot]
    · rw [same]
      exact ⟨.refl _, cachedSlot⟩
  refine first.trans (second.1.trans (.of_data rfl ?_ (UInt64.le_refl _)))
  rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  exact Nat.div_le_div_right (by
    change run.epoched.slot.toNat ≤ run.next.toNat
    have := run.next_toNat
    rw [second.2]
    omega)

/-- A block is in the relation once it keeps the end of the consolidation queue or moves it on.

A block keeps activity up to the fixed epoch, and both handover epochs of every validator.

At PQ, `earliestLe_processBlock` gives the premise; see `nearExitKept_processBlock_pq`. -/
theorem nearExitKept_processBlock {electra : .pectra ≤ fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (earliest : EarliestLe electra s t)
    (computed : processBlock config checks engine s block = .ok t) :
    NearExitKept electra s t := by
  have frame := frame_processBlock computed
  have active := forkActiveKept_processBlock computed
  refine ⟨by simp only [getCurrentEpoch, frame.slot]; exact UInt64.le_refl _,
    frame.registryGrows, earliest, fun _ =>
    ⟨eligibleKept_processBlock computed, fun i _ _ _ e le _ was => .inl ?_,
      fun i v w read read' _ replacedLast _ => ?_⟩⟩
  · rw [active e le i]
    exact was
  · obtain ⟨x, later, activation, eligibility⟩ := marksKept_processBlock computed i v read
    rw [later] at read'
    cases read'
    unfold PqDeposits.replaced at replacedLast ⊢
    rw [activation, eligibility] at replacedLast
    exact ⟨replacedLast, eligibility⟩

/-- From PQ, some count of slots is in the relation, given a PQ fork epoch below FAR. -/
private theorem nearExitKept_advanceSlots (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) :
    ∀ {count : Nat} {s t : BeaconState preset fork},
      advanceSlots config checks count s = .ok t →
        NearExitKept (Nat.le_trans (by decide) pq) s t
  | 0, s, t, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl s
  | count + 1, s, t, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact (nearExitKept_advanceSlot pq live nextOk).trans (nearExitKept_advanceSlots pq live rest)

/-- From PQ, advancing to a later slot is in the relation, given a PQ fork epoch below FAR. -/
theorem nearExitKept_processSlots (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {slot : Slot}
    {s t : BeaconState preset fork} (computed : processSlots config checks s slot = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact nearExitKept_advanceSlots pq live advanced

/-- From PQ, the state transition of a block is in the relation.

It needs a PQ fork epoch below FAR, and blocks that never move the queue end back. -/
theorem nearExitKept_stateTransition (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {engine : ExecutionEngine preset fork}
    (blockEarliest : ∀ {s t : BeaconState preset fork} {block : BeaconBlock preset fork},
      processBlock config checks engine s block = .ok t →
        EarliestLe (Nat.le_trans (by decide) pq) s t)
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {s t : BeaconState preset fork}
    (computed : stateTransition config checks engine s signed validateResult = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (nearExitKept_processSlots pq live run.advancedOk).trans
    (nearExitKept_processBlock (blockEarliest run.processedOk) run.processedOk)

/-- From PQ, a block is in the relation, with no premise. -/
theorem nearExitKept_processBlock_pq (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t :=
  nearExitKept_processBlock (earliestLe_processBlock pq computed) computed

/-- From PQ, the state transition of a block is in the relation, given a PQ fork epoch below FAR.
-/
theorem nearExitKept_stateTransition_pq (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {s t : BeaconState preset fork}
    (computed : stateTransition config checks engine s signed validateResult = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t :=
  nearExitKept_stateTransition pq live (fun ok => earliestLe_processBlock pq ok) computed

/-! ## A2 under Q, with the handover clause -/

/-- A2 under Q, at an old index whose validator meets Q in the first state.

The states are related, and the end of the consolidation queue in the second is below FAR. -/
theorem NearExitKept.transport {electra : .pectra ≤ fork} {a b : BeaconState preset fork}
    (kept : NearExitKept electra a b)
    (below : b.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH)
    {i : Nat} {v : Validator} (read : a.validators.data[i]? = some v)
    (held : AssignedEligible v) {e : Epoch} (le : e ≤ activityFixedEpoch a)
    (guard : (getCurrentEpoch b).toNat ≤ (activityFixedEpoch a).toNat + 1)
    (active : isActiveAtFork a e i = true) :
    isActiveAtFork b e i = true ∨
      (PqDeposits.replaced v = true ∧ v.activationEligibilityEpoch < getCurrentEpoch b) :=
  (kept.2.2.2 below).2.1 i v read held e le guard active

/-- The handover clause under Q: a handover up to the fixed epoch of the first state was there. -/
theorem NearExitKept.handover {electra : .pectra ≤ fork} {a b : BeaconState preset fork}
    (kept : NearExitKept electra a b)
    (below : b.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH)
    {i : Nat} {v w : Validator} (read : a.validators.data[i]? = some v)
    (later : b.validators.data[i]? = some w) (held : AssignedEligible v)
    (replacedLast : PqDeposits.replaced w = true)
    (low : w.activationEligibilityEpoch ≤ activityFixedEpoch a) :
    PqDeposits.replaced v = true ∧ w.activationEligibilityEpoch = v.activationEligibilityEpoch :=
  (kept.2.2.2 below).2.2 i v w read later held replacedLast low

end EthLib.Consensus
