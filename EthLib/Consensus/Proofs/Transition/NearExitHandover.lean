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
-- The steps read `StepKeeps` lemmas and `processEpoch_registryGrows`.
--
-- Those are private theorems of this module.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Invariants
import Batteries.Data.UInt

/-!
# Proofs: near-exit transport A2 under Q

A2 says a validator active at an epoch up to the fixed epoch stays active.

The active test is plain activity at every fork, and a PQ validator carries no handover.

So A2 holds with no handover exception.

It holds at old indices where Q holds, for PQ slots, blocks and state transitions.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A2 at the old indices that meet Q.

Membership at an epoch up to the fixed epoch of the first state survives into the second.

The current epoch of the second state is at most one past the fixed epoch of the first. -/
def Transported (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → AssignedEligible v →
    ∀ e : Epoch, e ≤ activityFixedEpoch s →
      (getCurrentEpoch t).toNat ≤ (activityFixedEpoch s).toNat + 1 →
      isActiveAtFork s e i = true → isActiveAtFork t e i = true

/-- A2 under Q between two states of one PQ run.

The current epoch, the registry and the end of the consolidation queue never move back.

Once that end is below `FAR_FUTURE_EPOCH`, Q and A2 hold at old indices. -/
def NearExitKept (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  getCurrentEpoch s ≤ getCurrentEpoch t ∧
    s.validators.data.size ≤ t.validators.data.size ∧ EarliestLe electra s t ∧
    (t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH →
      EligibleKept s t ∧ Transported s t)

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

/-- The active test of a fork is plain activity. -/
private theorem isActiveAtFork_eq_isActiveAt {s : BeaconState preset fork} {e : Epoch}
    {i : Nat} : isActiveAtFork s e i = isActiveAt s e i := by
  simp only [isActiveAtFork, isActiveAt, isActiveValidatorAtFork]

namespace NearExitKept

theorem refl {electra : .pectra ≤ fork} (s : BeaconState preset fork) : NearExitKept electra s s :=
  ⟨UInt64.le_refl _, Nat.le_refl _, UInt64.le_refl _, fun _ =>
    ⟨.refl _, fun _ _ _ _ _ _ _ active => active⟩⟩

theorem trans {electra : .pectra ≤ fork} {a m b : BeaconState preset fork}
    (one : NearExitKept electra a m) (two : NearExitKept electra m b) :
    NearExitKept electra a b := by
  obtain ⟨curOne, sizeOne, earlyOne, restOne⟩ := one
  obtain ⟨curTwo, sizeTwo, earlyTwo, restTwo⟩ := two
  refine ⟨UInt64.le_trans curOne curTwo, Nat.le_trans sizeOne sizeTwo,
    UInt64.le_trans earlyOne earlyTwo, fun below => ?_⟩
  obtain ⟨keptOne, transOne⟩ := restOne (below_of_earliestLe earlyTwo below)
  obtain ⟨keptTwo, transTwo⟩ := restTwo below
  have fixedLe : activityFixedEpoch a ≤ activityFixedEpoch m := activityFixedEpoch_mono curOne
  have fixedNat := UInt64.le_iff_toNat_le.mp fixedLe
  have curNat := UInt64.le_iff_toNat_le.mp curTwo
  refine ⟨keptOne.trans keptTwo, fun i v read held e le guard active => ?_⟩
  obtain ⟨w, mid, good⟩ := keptOne i v read held
  exact transTwo i w mid good e (UInt64.le_trans le fixedLe) (by omega)
    (transOne i v read held e le (by omega) active)

/-- A step that keeps the registry and moves neither the epoch nor the queue end back is related.
-/
theorem of_data {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data)
    (later : getCurrentEpoch s ≤ getCurrentEpoch t) (earliest : EarliestLe electra s t) :
    NearExitKept electra s t :=
  ⟨later, Nat.le_of_eq (congrArg Array.size same).symm, earliest, fun _ =>
    ⟨.of_data same, fun i _ _ _ e _ _ active => by
      simpa only [isActiveAtFork, same] using active⟩⟩

/-- A step that keeps the registry, the slot and the queue end is in the relation. -/
theorem of_validators {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) (slot : t.slot = s.slot)
    (earliest : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch) :
    NearExitKept electra s t :=
  of_data same (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _)
    (by unfold EarliestLe; rw [earliest]; exact UInt64.le_refl _)

/-- A step that keeps activity up to the fixed epoch is related, once it keeps Q below FAR. -/
theorem of_active {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (later : getCurrentEpoch s ≤ getCurrentEpoch t)
    (size : s.validators.data.size ≤ t.validators.data.size) (earliest : EarliestLe electra s t)
    (kept : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH → EligibleKept s t)
    (active : ActiveKept (activityFixedEpoch s) s t) : NearExitKept electra s t :=
  ⟨later, size, earliest, fun below => ⟨kept below, fun i _ _ _ e le _ was => by
    rw [isActiveAtFork_eq_isActiveAt] at was ⊢
    rw [active e le i]
    exact was⟩⟩

/-- A step of `StepKeeps` is related, once it keeps the queue end and Q below FAR. -/
private theorem of_stepKeeps {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (step : StepKeeps s t) (earliest : EarliestLe electra s t)
    (kept : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH → EligibleKept s t) :
    NearExitKept electra s t :=
  of_active (by simp only [getCurrentEpoch, step.2.1]; exact UInt64.le_refl _) step.1 earliest
    kept step.2.2

end NearExitKept

/-- A write of one validator that keeps Q and A2 at its index. -/
def WriteKept (s : BeaconState preset fork) (old w : Validator) : Prop :=
  AssignedEligible old → AssignedEligible w ∧
    ∀ e ≤ activityFixedEpoch s, isActiveValidatorAtFork fork old e = true →
      isActiveValidatorAtFork fork w e = true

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
  refine ⟨fun i v read held => ?_, fun i v read held e le _ active => ?_⟩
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
      exact (k held).2 e le active
    · simpa only [isActiveAtFork, others i same] using active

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
  exact inactive

/-- A write that keeps both marks and plain activity up to the fixed epoch is kept. -/
theorem writeKept_of_marks {s : BeaconState preset fork} {old w : Validator}
    (activation : w.activationEpoch = old.activationEpoch)
    (eligibility : w.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (active : ∀ e ≤ activityFixedEpoch s, isActiveValidator w e = isActiveValidator old e) :
    WriteKept s old w := fun held =>
  ⟨assignedEligible_of_marks activation eligibility held, fun e le was => by
    unfold isActiveValidatorAtFork at was ⊢
    rw [active e le]
    exact was⟩

/-- A write that leaves a validator with no activation epoch keeps Q and A2. -/
theorem writeKept_of_unassigned {s : BeaconState preset fork} {old w : Validator}
    (before : old.activationEpoch = FAR_FUTURE_EPOCH)
    (after : w.activationEpoch = FAR_FUTURE_EPOCH) : WriteKept s old w := fun _ =>
  ⟨fun assigned => absurd after assigned, fun e _ was => by
    rw [isActiveValidatorAtFork_of_far before] at was
    cases was⟩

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
      fun i v read _ e _ _ active => ?_⟩⟩
  simpa only [isActiveAtFork, old i (inside read)] using active

/-! ## The writes of a PQ epoch -/

/-- An exit is in the relation: it lands after the fixed epoch, and keeps both marks. -/
theorem nearExitKept_initiateValidatorExit {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (step : initiateValidatorExit config s index = .ok t) : NearExitKept electra s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact .refl _
  have later := exitEpochAndUpdateChurnAtFork_lt queue
  obtain ⟨_, _, queuedEq⟩ := exitEpochAndUpdateChurnAtFork_eq queue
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

/-- A pending deposit is in the relation, with no premise. -/
theorem nearExitKept_applyPendingDeposit {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {d : PendingDeposit}
    (run : applyPendingDeposit config checks s d = .ok t) : NearExitKept electra s t :=
  .of_stepKeeps (stepKeeps_applyPendingDeposit run)
    ((earliestLeLaws _).applyPendingDeposit run) fun _ => eligibleKept_applyPendingDeposit run

-- `pq` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- At PQ, a visit of the registry pass is in the relation, given a finalized epoch below FAR.

Under Q the queue write reaches only a validator with no activation epoch.

The activation write reaches an inactive validator whose eligibility epoch is finalized.

At a finalized epoch of FAR, `review/pq-ring-registry-q` breaks Q at this write. -/
theorem nearExitKept_updateRegistryEntryElectra (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {position : Nat}
    (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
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
    simp only [Bool.and_eq_true, decide_eq_true_eq, isEligibleForActivation, beq_iff_eq]
      at eligible
    refine .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) (liftAccessor_ok.mp step)
      fun _ _ => ⟨fun _ far => finalized ?_, fun e _ was => ?_⟩
    · -- Its eligibility epoch is at most the finalized epoch.
      have low := eligible.1
      change v.activationEligibilityEpoch = _ at far
      rw [far] at low
      exact UInt64.le_antisymm (by
        have := s.finalizedCheckpoint.epoch.toNat_lt
        rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) low
    · -- It was active at no epoch.
      rw [isActiveValidatorAtFork_of_far eligible.2] at was
      cases was
  · cases step
    exact .refl _

/-- At PQ, the registry stage is in the relation, given a finalized epoch below FAR.

It sets eligibility epochs, ejects, and activates. -/
theorem nearExitKept_processRegistryUpdates (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processRegistryUpdates config s = .ok t) : NearExitKept electra s t :=
  .of_stepKeeps (stepKeeps_processRegistryUpdates computed)
    ((earliestLeLaws electra).processRegistryUpdates computed)
    fun _ => eligibleKept_processRegistryUpdates pq finalized computed

/-- From PQ, the deposit stage is in the relation, with no premise. -/
theorem nearExitKept_processPendingDeposits (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : NearExitKept (Nat.le_trans (by decide) pq) s t := by
  rw [processPendingDepositsAtFork_of_pq _ _ _ _ pq] at computed
  exact processPendingDepositsIzar_of (NearExitKept _) NearExitKept.refl
    (fun one two => one.trans two)
    (fun added => .push (addValidatorToRegistry_validators_eq_push added)
      (addValidatorToRegistry_slot added) (by
        obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
        exact UInt64.le_refl _))
    (fun _ _ _ => .of_validators rfl rfl rfl) computed

/-- From PQ, an epoch is in the relation, given a PQ fork epoch and old checkpoints below FAR. -/
theorem nearExitKept_processEpoch (pq : .pq ≤ fork)
    (live : config.IZAR_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  have booked := bookedKept_processEpoch pq live checkpoints computed
  obtain ⟨_, justifiedOk, later⟩ := processEpoch_frame computed
  have slot : t.slot = s.slot := by
    rw [later.toFrame.slot, processJustificationAndFinalization_slot justifiedOk]
  exact .of_active (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _)
    (processEpoch_registryGrows computed) booked.1 booked.2 (activeKept_processEpoch computed)

/-- From PQ, a slot is in the relation, given a PQ fork epoch and old checkpoints below FAR. -/
theorem nearExitKept_advanceSlot (pq : .pq ≤ fork)
    (live : config.IZAR_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  have booked := bookedKept_advanceSlot pq live checkpoints computed
  have grows := advanceSlot_registryGrows computed
  have active := activeKept_advanceSlot computed
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  refine .of_active ?_ grows booked.1 booked.2 active
  rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  exact Nat.div_le_div_right (by
    change s.slot.toNat ≤ run.next.toNat
    have := run.next_toNat
    omega)

/-- A block is in the relation once it keeps the end of the consolidation queue or moves it on.

A block keeps activity up to the fixed epoch, and both marks of every validator.

At PQ, `earliestLe_processBlock` gives the premise; see `nearExitKept_processBlock_pq`. -/
theorem nearExitKept_processBlock {electra : .pectra ≤ fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (earliest : EarliestLe electra s t)
    (computed : processBlock config checks engine s block = .ok t) :
    NearExitKept electra s t := by
  have frame := frame_processBlock computed
  exact .of_active (by simp only [getCurrentEpoch, frame.slot]; exact UInt64.le_refl _)
    frame.registryGrows earliest (fun _ => eligibleKept_processBlock computed)
    (activeKept_processBlock computed)

/-- Assume that the live PQ fork epoch is not FAR, and that the old checkpoints are below FAR.

Then from PQ, a successful run of slots is in the relation, for every count.

Each slot keeps the old checkpoints below FAR. -/
private theorem nearExitKept_advanceSlots (pq : .pq ≤ fork)
    (live : config.IZAR_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) :
    ∀ {count : Nat} {s t : BeaconState preset fork},
      (s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
        s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
        s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH) →
      advanceSlots config checks count s = .ok t →
        NearExitKept (Nat.le_trans (by decide) pq) s t
  | 0, s, t, _, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl s
  | count + 1, s, t, checkpoints, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact (nearExitKept_advanceSlot pq live checkpoints nextOk).trans
      (nearExitKept_advanceSlots pq live (checkpoints_advanceSlot checkpoints nextOk) rest)

/-- Assume that the live PQ fork epoch is not FAR, and that the old checkpoints are below FAR.

Then from PQ, advancing to a later slot is in the relation. -/
theorem nearExitKept_processSlots (pq : .pq ≤ fork)
    (live : config.IZAR_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {slot : Slot}
    {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processSlots config checks s slot = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact nearExitKept_advanceSlots pq live checkpoints advanced

/-- From PQ, the state transition of a block is in the relation.

It needs the live PQ fork epoch not to be FAR, and the old checkpoints to be below FAR.

It also needs blocks that never move the queue end back. -/
theorem nearExitKept_stateTransition (pq : .pq ≤ fork)
    (live : config.IZAR_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {engine : ExecutionEngine preset fork}
    (blockEarliest : ∀ {s t : BeaconState preset fork} {block : BeaconBlock preset fork},
      processBlock config checks engine s block = .ok t →
        EarliestLe (Nat.le_trans (by decide) pq) s t)
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : stateTransition config checks engine s signed validateResult = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (nearExitKept_processSlots pq live checkpoints run.advancedOk).trans
    (nearExitKept_processBlock (blockEarliest run.block.processedOk) run.block.processedOk)

/-- From PQ, a block is in the relation, with no premise. -/
theorem nearExitKept_processBlock_pq (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t :=
  nearExitKept_processBlock (earliestLe_processBlock pq computed) computed

/-- Assume that the live PQ fork epoch is not FAR, and that the old checkpoints are below FAR.

Then from PQ, the state transition of a block is in the relation. -/
theorem nearExitKept_stateTransition_pq (pq : .pq ≤ fork)
    (live : config.IZAR_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : stateTransition config checks engine s signed validateResult = .ok t) :
    NearExitKept (Nat.le_trans (by decide) pq) s t :=
  nearExitKept_stateTransition pq live (fun ok => earliestLe_processBlock pq ok) checkpoints
    computed

/-! ## A2 under Q -/

/-- A2 under Q, at an old index whose validator meets Q in the first state.

The states are related, and the end of the consolidation queue in the second is below FAR. -/
theorem NearExitKept.transport {electra : .pectra ≤ fork} {a b : BeaconState preset fork}
    (kept : NearExitKept electra a b)
    (below : b.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH)
    {i : Nat} {v : Validator} (read : a.validators.data[i]? = some v)
    (held : AssignedEligible v) {e : Epoch} (le : e ≤ activityFixedEpoch a)
    (guard : (getCurrentEpoch b).toNat ≤ (activityFixedEpoch a).toNat + 1)
    (active : isActiveAtFork a e i = true) : isActiveAtFork b e i = true :=
  (kept.2.2.2 below).2 i v read held e le guard active

end EthLib.Consensus
