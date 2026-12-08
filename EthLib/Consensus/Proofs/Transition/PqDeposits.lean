module

public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Mutators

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
  unfold replaceAttestingValidator at computed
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

/-! ## `replaceSmallestAttestingValidator` -/

/-- The smallest replacement keeps the state, or replaces one validator by the entering one. -/
theorem replaceSmallestAttestingValidator_cases {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei} {won : Bool}
    (computed : replaceSmallestAttestingValidator config state pq index effectiveBalance =
      .ok (after, won)) :
    (won = false ∧ after = state) ∨
      (won = true ∧ ∃ replaced,
        replaceAttestingValidator config state pq replaced index effectiveBalance = .ok after) := by
  unfold replaceSmallestAttestingValidator at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  -- Every branch but the last keeps the state.
  have kept : ∀ {pair : BeaconState preset fork × Bool},
      (pure (state, false) : Except AccessorError _) = .ok pair → pair = (after, won) →
        won = false ∧ after = state := by
    rintro _ ok rfl
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ⟨ok.2.symm, ok.1.symm⟩
  split at computed
  · exact .inl (kept computed rfl)
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · split at computed
    · exact .inl (kept computed rfl)
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨_, replacedOk, rfl, rfl⟩ := computed
      exact .inr ⟨rfl, _, replacedOk⟩
  · exact .inl (kept computed rfl)

/-- The smallest replacement keeps the registry size, the registrations and the deposits. -/
theorem seatKept_replaceSmallestAttestingValidator {pq : .pq ≤ fork} {index : ValidatorIndex}
    {effectiveBalance : Gwei} {won : Bool}
    (computed : replaceSmallestAttestingValidator config state pq index effectiveBalance =
      .ok (after, won)) : SeatKept state after := by
  rcases replaceSmallestAttestingValidator_cases computed with ⟨-, rfl⟩ | ⟨-, _, replaced⟩
  · exact .refl _
  · exact (replaceAttestingValidator_writes replaced).1

/-! ## `applyTopUp` and `increaseFrozenEffectiveBalance` -/

/-- A top-up credits the balance, then may give the validator a seat in place of another. -/
theorem seatKept_applyTopUp {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    (computed : applyTopUp config state pq index amount = .ok after) : SeatKept state after := by
  unfold applyTopUp at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨credited, creditOk, computed⟩ := computed
  have first := seatKept_increaseBalance creditOk
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, ⟨_, _⟩, replaceOk, rfl⟩ := computed
    exact first.trans (seatKept_replaceSmallestAttestingValidator replaceOk)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ first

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

end EthLib.Consensus
