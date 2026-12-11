module

public import EthLib.Consensus.Proofs.Transition.ReplaceAttestingValidator
public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Mutators
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the PQ seats of the attesting set

A seat writes the attester records, the consolidation churn and one validator.

It keeps the size of the registry, the PQ registrations and the pending deposits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {state after : BeaconState preset fork}

/-- A step that keeps the size of the registry, the registrations and the pending deposits. -/
def SeatKept (state after : BeaconState preset fork) : Prop :=
  after.validators.data.size = state.validators.data.size ∧
    after.validatorPqRegistrations = state.validatorPqRegistrations ∧
    after.pendingDeposits = state.pendingDeposits

theorem SeatKept.refl (state : BeaconState preset fork) : SeatKept state state :=
  ⟨rfl, rfl, rfl⟩

theorem SeatKept.trans {middle : BeaconState preset fork} (one : SeatKept state middle)
    (two : SeatKept middle after) : SeatKept state after :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- A step that keeps the registry, the registrations and the pending deposits. -/
theorem SeatKept.of_validators (validators : after.validators = state.validators := by rfl)
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (pending : after.pendingDeposits = state.pendingDeposits := by rfl) : SeatKept state after :=
  ⟨by rw [validators], registrations, pending⟩

theorem seatKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : SeatKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  exact ⟨(sameSizes_putValidator _ inside _).1, rfl, rfl⟩

theorem seatKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : SeatKept state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_validators

/-! ## `getSeatEffectiveBalance` -/

/-- The seat balance of a validator is at least its effective balance. -/
theorem effectiveBalance_le_getSeatEffectiveBalance {index : ValidatorIndex} {seat : Gwei}
    (computed : getSeatEffectiveBalance state index = .ok seat) :
    ∃ v, getValidator state index = .ok v ∧ v.effectiveBalance ≤ seat := by
  simp only [getSeatEffectiveBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨v, found, _, _, rfl⟩ := computed
  exact ⟨v, found, Std.left_le_max⟩

/-! ## `moveToAttestingSet` -/

/-- A validator that joins the attesting set gets one more record at the end, which holds a seat
from the epoch of the churn.

The step keeps the registry size, the registrations and the pending deposits. -/
theorem moveToAttestingSet_writes {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config state pq index effectiveBalance = .ok (after, epoch)) :
    SeatKept state after ∧
      (after.attesterRecords pq).data =
        (state.attesterRecords pq).data.push ⟨index, epoch, FAR_FUTURE_EPOCH⟩ := by
  unfold moveToAttestingSet at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨⟨churned, booked⟩, churnOk, computed⟩ := computed
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, computed⟩ := computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, set, rfl, rfl⟩ := computed
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact ⟨⟨(sameSizes_putValidator _ inside _).1, rfl, rfl⟩, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨.of_validators, rfl⟩

/-! ## `replaceAttestingValidator` -/

/-- A replacement moves the entering validator to the attesting set, then ends a record of the
replaced one, so the count of records grows by one. -/
theorem replaceAttestingValidator_writes {pq : .pq ≤ fork} {replaced index : ValidatorIndex}
    {effectiveBalance : Gwei}
    (computed : replaceAttestingValidator config state pq replaced index effectiveBalance =
      .ok after) :
    SeatKept state after ∧
      (after.attesterRecords pq).data.size = (state.attesterRecords pq).data.size + 1 := by
  rw [replaceAttestingValidator_eq] at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨⟨moved, _⟩, movedOk, computed⟩ := computed
  obtain ⟨kept, records⟩ := moveToAttestingSet_writes movedOk
  dsimp only at computed
  repeat' split at computed
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at computed; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at computed
       subst computed
       exact ⟨kept.trans .of_validators, by simp [records]⟩)

/-! ## `increaseFrozenEffectiveBalance` -/

/-- The frozen effective balance rises at one validator, and nothing else changes. -/
theorem increaseFrozenEffectiveBalance_writes {pq : .pq ≤ fork} {index : ValidatorIndex}
    {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance state pq index amount = .ok after) :
    SeatKept state after ∧ after.attesterRecords = state.attesterRecords := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ⟨.refl _, rfl⟩
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ⟨.refl _, rfl⟩
  obtain ⟨_, _, set⟩ := bind_ok_iff.mp computed
  refine ⟨seatKept_setValidator set, ?_⟩
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-! ## The PQ registry updates -/

/-- The pruning of the attester records writes only the records. -/
theorem pruneAttesterRecords_eq {pq : .pq ≤ fork}
    (computed : pruneAttesterRecords state pq = .ok after) :
    ∃ records, after = { state with attesterRecords := records } := by
  unfold pruneAttesterRecords at computed
  obtain ⟨_, _, done⟩ := bind_ok_iff.mp computed
  cases done
  exact ⟨_, rfl⟩

/-- A relation holds across the seat updates when it holds across each move to the attesting
set and each replacement. -/
theorem processSeatUpdates_of (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    (move : ∀ {s t : BeaconState preset fork} {pq : .pq ≤ fork} {index : ValidatorIndex}
      {effectiveBalance : Gwei} {epoch : Epoch},
      moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch) → R s t)
    (replace : ∀ {s t : BeaconState preset fork} {pq : .pq ≤ fork}
      {replaced index : ValidatorIndex} {effectiveBalance : Gwei},
      replaceAttestingValidator config s pq replaced index effectiveBalance = .ok t → R s t)
    {pq : .pq ≤ fork} (computed : processSeatUpdates config state pq = .ok after) :
    R state after := by
  unfold processSeatUpdates at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact refl _
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  refine trans (foldlM_ok_rel R refl trans (fun s _ t step => ?_) seatedOk)
    (foldlM_ok_rel R refl trans (fun s _ t step => ?_) replacedOk)
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨⟨moved, _⟩, movedOk, done⟩ := bind_ok_iff.mp step
    cases done
    exact move movedOk
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    exact replace step

/-- A relation holds across the exits of the unseated entrants when it holds across each.

Each sets the exit and withdrawable epochs of a validator with no exit and no activation.

The exit epoch is the current epoch of the state before the step. -/
theorem exitUnseatedEntrants_of (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    (exit : ∀ {s t : BeaconState preset fork} {position : Nat} {v : Validator}
      {withdrawable : Epoch},
      getValidatorAt s position = .ok v → v.exitEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch = FAR_FUTURE_EPOCH →
      addChecked (getCurrentEpoch state) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok withdrawable →
      s.setValidatorAt position
          { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := withdrawable } =
        .ok t → R s t)
    {pq : .pq ≤ fork} (computed : exitUnseatedEntrants config state pq = .ok after) :
    R state after := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_rel R refl trans (fun s _ t step => ?_) computed
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  simp only [bind, Except.bind, pure, Except.pure] at step
  -- A validator already exiting is kept; an entrant exits only with its activation `FAR`.
  repeat' split at step
  all_goals first
    | (cases step; exact refl _)
    | (cases step; done)
    | skip
  · exact exit found (by simpa using ‹¬(v.exitEpoch != FAR_FUTURE_EPOCH) = true›)
      (beq_iff_eq.mp ‹(v.activationEpoch == FAR_FUTURE_EPOCH) = true›)
      (by simpa [liftArith, mapError_ok_iff] using ‹liftArith _ = Except.ok _›) step
  · have chosen := ‹(false || isEligibleForActivation s v) = true›
    simp only [Bool.false_or, isEligibleForActivation, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at chosen
    exact absurd (beq_iff_eq.mpr chosen.2) ‹¬(v.activationEpoch == FAR_FUTURE_EPOCH) = true›

end EthLib.Consensus
