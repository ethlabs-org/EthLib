module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.PqReserveExit

/-!
# Proofs: a block keeps the reserve of its epoch

A block keeps, at each old index, membership in the reserve of its epoch and the effective balance.

So a run inside one epoch keeps the reserve total and the base reward total.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The exit shape of one validator -/

/-- What a step of a block does to one validator, read at the epoch `E` of the block. -/
private structure ExitShape (E : Epoch) (v w : Validator) : Prop where
  -- The activation and eligibility epochs stay.
  activation : w.activationEpoch = v.activationEpoch
  eligibility : w.activationEligibilityEpoch = v.activationEligibilityEpoch
  -- An activated validator keeps whether its exit is after `E`.
  activated : v.activationEpoch ≤ E → (E < w.exitEpoch ↔ E < v.exitEpoch)
  -- A pending validator keeps both epochs, or a reserve exit sets both to one epoch after `E`.
  pending : E < v.activationEpoch →
    (w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch) ∨
      (v.activationEpoch = FAR_FUTURE_EPOCH ∧ E < v.exitEpoch ∧
        v.exitEpoch = v.withdrawableEpoch ∧ E < w.exitEpoch ∧ w.exitEpoch = w.withdrawableEpoch)

private theorem ExitShape.refl (E : Epoch) (v : Validator) : ExitShape E v v :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => .inl ⟨rfl, rfl⟩⟩

private theorem ExitShape.trans {E : Epoch} {a b c : Validator} (one : ExitShape E a b)
    (two : ExitShape E b c) : ExitShape E a c where
  activation := two.activation.trans one.activation
  eligibility := two.eligibility.trans one.eligibility
  activated le := (two.activated (one.activation ▸ le)).trans (one.activated le)
  pending lt := by
    have lt' : E < b.activationEpoch := one.activation ▸ lt
    rcases one.pending lt with ⟨exit, withdrawable⟩ | ⟨far, before, same, after, same'⟩ <;>
      rcases two.pending lt' with ⟨exit', withdrawable'⟩ | ⟨far', before', _, after', same''⟩
    · exact .inl ⟨exit'.trans exit, withdrawable'.trans withdrawable⟩
    · exact .inr ⟨one.activation ▸ far', exit ▸ before', by rwa [← exit, ← withdrawable],
        after', same''⟩
    · exact .inr ⟨far, before, same, exit' ▸ after, by rw [exit', withdrawable']; exact same'⟩
    · exact .inr ⟨far, before, same, after', same''⟩

/-- The exit shape keeps membership in the reserve at the epoch, for any fork epoch. -/
private theorem ExitShape.reserve {E forkEpoch : Epoch} {v w : Validator}
    (shape : ExitShape E v w) :
    isReserveValidator forkEpoch w E = isReserveValidator forkEpoch v E := by
  unfold isReserveValidator hasSeatValidator
  rw [shape.activation, shape.eligibility]
  by_cases replaced : v.activationEpoch < v.activationEligibilityEpoch
  · -- A replaced validator reads its exit only against the epoch, after its activation.
    simp only [replaced, ↓reduceIte]
    by_cases handed : v.activationEligibilityEpoch ≤ E
    · have le : v.activationEpoch ≤ E := UInt64.le_trans (UInt64.le_of_lt replaced) handed
      simp only [handed, decide_true, Bool.true_and, shape.activated le]
    · simp only [handed, decide_false, Bool.false_and]
  simp only [replaced, ↓reduceIte]
  by_cases started : v.activationEpoch ≤ E
  · simp only [started, ↓reduceIte]
  simp only [started, ↓reduceIte]
  rcases shape.pending (UInt64.not_le.mp started) with ⟨exit, withdrawable⟩ |
    ⟨far, before, same, later, same'⟩
  · rw [exit, withdrawable]
  · -- A reserve exit keeps the validator in the reserve: it has no seat and exits later.
    rw [← same, ← same']
    simp only [far, bne_self_eq_false, ite_self, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, decide_eq_true before,
      decide_eq_true later]

/-! ## Steps of a block -/

/-- A step of a block keeps the slot, grows the registry and keeps the exit shape at its epoch. -/
private structure ReserveStep (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  size : state.validators.data.size ≤ after.validators.data.size
  /-- From PQ no step appends a validator: only deposits do, which end at Hegota. -/
  kept : .pq ≤ fork → after.validators.data.size = state.validators.data.size
  shape : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ ExitShape (getCurrentEpoch state) v w

private theorem ReserveStep.refl (state : BeaconState preset fork) : ReserveStep state state :=
  ⟨rfl, Nat.le_refl _, fun _ => rfl, fun _ v found => ⟨v, found, ExitShape.refl _ v⟩⟩

private theorem ReserveStep.trans {first second third : BeaconState preset fork}
    (one : ReserveStep first second) (two : ReserveStep second third) :
    ReserveStep first third where
  slot := two.slot.trans one.slot
  size := Nat.le_trans one.size two.size
  kept pq := (two.kept pq).trans (one.kept pq)
  shape i v found := by
    obtain ⟨m, middle, shape⟩ := one.shape i v found
    obtain ⟨w, read, shape'⟩ := two.shape i m middle
    have epoch : getCurrentEpoch second = getCurrentEpoch first := by
      simp only [getCurrentEpoch, one.slot]
    rw [epoch] at shape'
    exact ⟨w, read, shape.trans shape'⟩

private theorem ReserveStep.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → ReserveStep s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : ReserveStep state after :=
  foldlM_ok_invariant (ReserveStep state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (ReserveStep.refl state) computed

private theorem ReserveStep.of_data (same : after.validators.data = state.validators.data)
    (slot : after.slot = state.slot) : ReserveStep state after :=
  ⟨slot, by rw [same], fun _ => by rw [same],
    fun _ v found => ⟨v, by rw [same]; exact found, ExitShape.refl _ v⟩⟩

/-- A step that appends one validator before PQ keeps every old one. -/
private theorem ReserveStep.push {validator : Validator} (early : ¬ .pq ≤ fork)
    (added : after.validators.data = state.validators.data.push validator)
    (slot : after.slot = state.slot) : ReserveStep state after := by
  refine ⟨slot, by rw [added, Array.size_push]; omega, fun pq => absurd pq early,
    fun i v found => ⟨v, ?_, ExitShape.refl _ v⟩⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact found

/-- A write of one validator with its exit shape. -/
private theorem ReserveStep.setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (shape : ExitShape (getCurrentEpoch state) old validator) : ReserveStep state after := by
  have read : state.validators.data[index.toNat]? = some old := getValidator_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨rfl, by simp [BeaconState.putValidator], fun _ => by simp [BeaconState.putValidator],
    fun i v found' => ?_⟩
  by_cases same : i = index.toNat
  · subst same
    rw [read, Option.some.injEq] at found'
    subst found'
    exact ⟨validator, by simp [BeaconState.putValidator], shape⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Ne.symm same] using found',
      ExitShape.refl _ v⟩

/-- An exit or a later withdrawable epoch of an activated validator, after the epoch. -/
private theorem ExitShape.activatedWrite {E : Epoch} {old validator : Validator}
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (started : old.activationEpoch ≤ E)
    (later : E < validator.exitEpoch ↔ E < old.exitEpoch) : ExitShape E old validator :=
  ⟨activation, eligibility, fun _ => later,
    fun lt => absurd started (UInt64.not_le.mpr lt)⟩

/-- An epoch below another one is below the far future, the largest epoch. -/
private theorem lt_far_of_lt {a b : Epoch} (lt : a < b) : a < FAR_FUTURE_EPOCH := by
  have bound := b.toNat_lt
  have farNat : (FAR_FUTURE_EPOCH : Epoch).toNat = 2 ^ 64 - 1 := rfl
  have less := UInt64.lt_iff_toNat_lt.mp lt
  exact UInt64.lt_iff_toNat_lt.mpr (by rw [farNat]; change b.toNat < 2 ^ 64 at bound; omega)

/-- The exit of an activated validator. -/
private theorem reserveStep_initiateValidatorExit {index : ValidatorIndex}
    (active : ∀ v, getValidator state index = .ok v → v.activationEpoch ≤ getCurrentEpoch state)
    (computed : initiateValidatorExit config state index = .ok after) :
    ReserveStep state after := by
  obtain ⟨old, read, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ReserveStep.refl _
  have same := (exitQueue_validators_removed queue).1
  have slot := (frame_exitQueue queue).slot
  have epoch : getCurrentEpoch queued = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have late := exitQueue_lt_removed queue
  have lt : getCurrentEpoch state < exitEpoch := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine (ReserveStep.of_data (state := state)
    (after := removeValidatorPqRegistration state index) rfl rfl).trans <|
    (ReserveStep.of_data (after := queued) (by rw [same]) slot).trans (ReserveStep.setValidator
      ((getValidator_of_validators_eq same index).trans read) set ?_)
  rw [epoch]
  refine ExitShape.activatedWrite rfl rfl (active old read) ⟨fun _ => ?_, fun _ => lt⟩
  rw [far]
  exact lt_far_of_lt lt

/-- Slashing an activated validator starts its exit and moves its withdrawable epoch. -/
private theorem reserveStep_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (active : ∀ v, getValidator state slashedIndex = .ok v →
      v.activationEpoch ≤ getCurrentEpoch state)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have exited := reserveStep_initiateValidatorExit active run.exitedOk
  have epoch : getCurrentEpoch run.exited = getCurrentEpoch state := by
    simp only [getCurrentEpoch, exited.slot]
  -- The validator after its exit is the one before, with the same activation.
  have started : run.validator.activationEpoch ≤ getCurrentEpoch run.exited := by
    obtain ⟨old, found⟩ : ∃ old, getValidator state slashedIndex = .ok old := by
      cases h : getValidator state slashedIndex with
      | ok old => exact ⟨old, rfl⟩
      | error e =>
        exfalso
        obtain ⟨v, found, -⟩ := initiateValidatorExit_ok run.exitedOk
        rw [h] at found
        cases found
    have read := getValidator_eq_ok_iff.mp found
    obtain ⟨w, later, shape⟩ := exited.shape _ old read
    rw [getValidator_eq_ok_iff.mp run.validatorOk, Option.some.injEq] at later
    subst later
    rw [epoch, shape.activation]
    exact active old found
  refine exited.trans <| (ReserveStep.setValidator run.validatorOk run.markedOk
    (ExitShape.activatedWrite rfl rfl started Iff.rfl)).trans <|
    (ReserveStep.of_data (state := run.marked)
      (after := { run.marked with slashings := run.slashings }) rfl rfl).trans ?_
  have lowered := run.loweredOk
  have raised := run.raisedOk
  have last := run.lastOk
  refine (ReserveStep.of_data (congrArg (·.data) (decreaseBalance_validators lowered))
    (frame_decreaseBalance lowered).slot).trans <|
    (ReserveStep.of_data (congrArg (·.data) (increaseBalance_validators raised))
      (frame_increaseBalance raised).slot).trans <|
    (ReserveStep.of_data (congrArg (·.data) (increaseBalance_validators last))
      (frame_increaseBalance last).slot).trans ?_
  rw [done, run.result_writes]
  exact ReserveStep.of_data rfl rfl

/-- From PQ, a reserve exit of a validator with no activation epoch, at the next epoch. -/
private theorem reserveStep_initiateReserveExit {forkEpoch : Epoch} {index : ValidatorIndex}
    {exited : Bool}
    (computed : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, exited)) :
    ReserveStep state after := by
  unfold PqDeposits.initiateReserveExit at computed
  obtain ⟨old, found, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · rename_i guard
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨next, nextOk, _, set, rfl, _⟩ := computed
    have nextNat : next.toNat = (getCurrentEpoch state).toNat + 1 := by
      simpa using (Uint64.addChecked_ok_iff.mp nextOk).2
    -- A reserve validator with no seat that was not replaced has no activation epoch.
    simp only [PqDeposits.reserve, isReserveValidator, PqDeposits.hasSeatValidator,
      hasSeatValidator, PqDeposits.replaced, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at guard
    obtain ⟨⟨reserve, seat⟩, notReplaced⟩ := guard
    simp only [notReplaced, ↓reduceIte] at reserve seat
    have shape : old.activationEpoch = FAR_FUTURE_EPOCH ∧
        getCurrentEpoch state < old.exitEpoch ∧ old.exitEpoch = old.withdrawableEpoch ∧
        getCurrentEpoch state < old.activationEpoch := by
      split at seat <;> simp_all
      simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at *
      omega
    obtain ⟨far, before, same, pending⟩ := shape
    have later : getCurrentEpoch state < next := UInt64.lt_iff_toNat_lt.mpr (by omega)
    exact ReserveStep.setValidator found set ⟨rfl, rfl,
      fun le => absurd le (UInt64.not_le.mpr pending),
      fun _ => .inr ⟨far, before, same, later, rfl⟩⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, -⟩ := computed
    exact ReserveStep.refl _

/-- A partial withdrawal writes the churn and the queue, and keeps the registry. -/
private theorem reserveStep_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    ReserveStep state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact ReserveStep.of_data (by simp only [validators])
      (frame_computeExitEpochAndUpdateChurn churned).slot
  · cases computed
    exact ReserveStep.refl _

/-- A validator that may make a request was activated by the current epoch. -/
private theorem started_of_canRequest {validator : Validator}
    (allowed : canRequest config state validator = .ok true) :
    validator.activationEpoch ≤ getCurrentEpoch state := by
  unfold canRequest at allowed
  simp only [bind, Except.bind, pure, Except.pure] at allowed
  split at allowed
  · cases allowed
  · split at allowed
    · cases allowed
    · rename_i eligible checked
      have sum := addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))
      have le := UInt64.le_iff_toNat_le.mp (by simpa using allowed)
      exact UInt64.le_iff_toNat_le.mpr (by omega)

private theorem reserveStep_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ReserveStep state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨-, _, -, reserve⟩ |
    ⟨_, _, accepted, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact ReserveStep.refl _
  · exact reserveStep_initiateReserveExit reserve
  · refine reserveStep_initiateValidatorExit (fun v read => ?_) exited
    rw [getValidator_eq_ok_iff.mpr accepted.found] at read
    obtain rfl := Except.ok.inj read
    exact started_of_canRequest accepted.allowed
  · exact reserveStep_requestPartialWithdrawal withdrawn

private theorem reserveStep_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  refine (ReserveStep.setValidator run.validatorOk run.switchedOk
    ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => .inl ⟨rfl, rfl⟩⟩).trans ?_
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  show ReserveStep run.switched run.queued
  rw [queued]
  exact ReserveStep.of_data rfl rfl

private theorem reserveStep_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (active : isActiveValidator source (getCurrentEpoch state) = true)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have first := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
  have lt : getCurrentEpoch state < run.churn.epoch := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine (ReserveStep.of_data (state := state) (after := run.churn.result.1) rfl rfl).trans <|
    (ReserveStep.setValidator (state := run.churn.result.1) (old := source)
      (by exact getValidator_eq_ok_iff.mpr found) run.writtenOk ?_).trans
      (ReserveStep.of_data rfl rfl)
  exact ExitShape.activatedWrite rfl rfl (activationLe_of_active active)
    ⟨fun _ => by rw [far]; exact lt_far_of_lt lt, fun _ => lt⟩

private theorem reserveStep_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ReserveStep state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact ReserveStep.refl _
  · exact reserveStep_switchToCompoundingValidator switched
  · exact reserveStep_queueConsolidation accepted.sourceAt accepted.sourceStays
      accepted.sourceActive queued

private theorem reserveStep_addValidatorToRegistry (early : ¬ .pq ≤ fork)
    {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    ReserveStep state after :=
  ReserveStep.push early (addValidatorToRegistry_validators_eq_push computed)
    (addValidatorToRegistry_slot computed)

private theorem reserveStep_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : ReserveStep state after :=
  ReserveStep.of_data (congrArg (·.data) (increaseBalance_validators computed))
    (frame_increaseBalance computed).slot

private theorem reserveStep_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : ReserveStep state after :=
  ReserveStep.of_data (congrArg (·.data) (decreaseBalance_validators computed))
    (frame_decreaseBalance computed).slot

private theorem reserveStep_applyPendingDeposit (early : ¬ .pq ≤ fork) {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ReserveStep state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ReserveStep.refl _
  · exact reserveStep_increaseBalance raised
  · exact reserveStep_addValidatorToRegistry early added

private theorem reserveStep_applyDepositElectra (early : ¬ .pq ≤ fork) {electra : .pectra ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials
      amount signature = .ok after) :
    ReserveStep state after := by
  unfold applyDepositElectra at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
      exact (reserveStep_addValidatorToRegistry early added).trans (ReserveStep.of_data rfl rfl)
    · cases computed
      exact ReserveStep.refl _
  · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact ReserveStep.of_data rfl rfl

private theorem reserveStep_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    ReserveStep state after := by
  -- Deposits from the deposit contract end at Hegota, before PQ.
  have early : ¬ .pq ≤ fork := fun pq => absurd (Nat.lt_of_le_of_lt pq before) (by decide)
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (ReserveStep.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next }) rfl rfl).trans ?_
  unfold applyDeposit at applied
  split at applied
  · exact reserveStep_applyDepositElectra early applied
  · exact reserveStep_applyPendingDeposit early applied

private theorem reserveStep_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ReserveStep state after :=
  ReserveStep.of_data (congrArg (·.data) (processDepositRequest_registry_balances computed).1)
    (frame_processDepositRequest computed).slot

/-- From PQ, an exit request keyed by a registered PQ key. -/
private theorem reserveStep_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ReserveStep state after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals try first
    | (cases computed; done)
    | (cases computed; exact ReserveStep.refl _)
  -- A reserve exit.
  · rename_i _ _ _ _ _ _ _ _ ran exited
    cases computed
    exact reserveStep_initiateReserveExit (liftAccessor_ok.mp ran)
  -- An ordinary exit of a validator that may request it.
  · rename_i _ _ _ _ v read _ _ _ _ _ _ canOk allowed _ _ _ _
    subst allowed
    refine reserveStep_initiateValidatorExit (fun w found => ?_) (liftAccessor_ok.mp computed)
    rw [liftAccessor_ok.mp read] at found
    cases found
    exact started_of_canRequest canOk

private theorem reserveStep_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    ReserveStep state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := computed
  exact (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processDepositRequest ok)
    deposits).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processWithdrawalRequest ok)
      withdrawals).trans
      (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processConsolidationRequest ok)
        consolidations)

private theorem reserveStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact ReserveStep.setValidator run.validatorOk run.nextOk
    ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => .inl ⟨rfl, rfl⟩⟩

private theorem reserveStep_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps computed
  refine reserveStep_slashValidator (fun v found => ?_)
    (slashValidator_of_processProposerSlashing computed)
  rw [run.proposerOk] at found
  cases found
  exact activationLe_of_slashable run.slashable

private theorem reserveStep_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    ReserveStep step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (ReserveStep.refl _) fun _ slashable slashed =>
    reserveStep_slashValidator (fun v found => by
      rw [run.validatorOk] at found
      cases found
      exact activationLe_of_slashable slashable) slashed

private theorem reserveStep_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ReserveStep state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_ok_invariant (fun step => ReserveStep state step.1)
    (fun _ _ _ before ok => before.trans (reserveStep_slashIfSlashable ok))
    (show ReserveStep state (state, false).1 from ReserveStep.refl state) folded

private theorem reserveStep_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    ReserveStep state after := by
  unfold processVoluntaryExit at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at computed
  obtain ⟨v, found, _, active, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := computed
  refine reserveStep_initiateValidatorExit (fun w read => ?_) exited
  rw [found] at read
  cases read
  exact activationLe_of_active active

/-- The steps of a block before its operations keep the slot and the exit shape of each validator.
-/
private theorem reserveStep_operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    ReserveStep state input := by
  have keep {a b : BeaconState preset fork} (frame : BlockFrame a b)
      (same : b.validators = a.validators) : ReserveStep a b :=
    ReserveStep.of_data (congrArg (·.data) same) frame.slot
  exact OperationsInput.step_of ReserveStep ReserveStep.refl (fun one two => one.trans two)
      (fun _ paid => processParentExecutionPayload_step_of ReserveStep ReserveStep.refl
        (fun one two => one.trans two) keep reserveStep_processWithdrawalRequest
        reserveStep_processConsolidationRequest reserveStep_processVoluntaryExitRequest paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact ReserveStep.of_data rfl rfl)
      (fun _ executed => ReserveStep.of_data
        (congrArg (·.data) (processBlockExecution_validators executed))
        (frame_processBlockExecution executed).slot)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact ReserveStep.of_data rfl rfl)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        exact ReserveStep.of_data (by rw [← rest]) (by rw [← rest]))
      started

/-- A block keeps the slot and gives each old validator its exit shape at the epoch of the block.
-/
private theorem reserveStep_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ReserveStep state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have head := reserveStep_operationsInput started
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of ReserveStep ReserveStep.refl (fun one two => one.trans two)
      reserveStep_processDeposit reserveStep_processVoluntaryExit
      reserveStep_processBlsToExecutionChange reserveStep_processExecutionRequests operated
  have tail : ReserveStep last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ReserveStep.of_data rfl rfl
    · cases synced
      exact ReserveStep.refl _
  exact head.trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processProposerSlashing ok)
      proposersOk).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processAttesterSlashing ok)
      slashingsOk).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => ReserveStep.of_data
      (congrArg (·.data) (processAttestation_registry ok).1) (frame_processAttestation ok).slot)
      attestedOk).trans <| rest.trans tail

/-! ## A block keeps the reserve of its epoch -/

/-- A block keeps each old index in or out of the reserve of its epoch, at every fork.

It also keeps the effective balance of the index.

From PQ a reserve exit may write both exit epochs of a reserve validator.

It writes a later epoch, so the validator stays in the reserve of the epoch of the block. -/
theorem reserveKept_processBlock {forkEpoch : Epoch} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      ∃ w, after.validators.data[i]? = some w ∧
        isReserveValidator forkEpoch w (getCurrentEpoch state) =
          isReserveValidator forkEpoch v (getCurrentEpoch state) ∧
        w.effectiveBalance = v.effectiveBalance := by
  intro i v found
  obtain ⟨w, read, shape⟩ := (reserveStep_processBlock computed).shape i v found
  refine ⟨w, read, shape.reserve, ?_⟩
  have kept := effectiveKept_processBlock computed i (Array.getElem?_eq_some_iff.mp found).1
  simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at kept
  exact UInt64.toNat_inj.mp kept

/-! ## A run inside one epoch keeps the reserve total -/

/-- Two states of a fork with the same totals read the same base reward total, errors included.

They share the active total, and from PQ the reserve total. -/
theorem getBaseRewardTotal_eq_of_totals {other : BeaconState preset fork}
    (active : getTotalActiveBalance other = getTotalActiveBalance state)
    (reserve : .pq ≤ fork → getTotalReserveBalance config.PQ_FORK_EPOCH other =
      getTotalReserveBalance config.PQ_FORK_EPOCH state) :
    getBaseRewardTotal config other = getBaseRewardTotal config state := by
  unfold getBaseRewardTotal
  rw [active]
  split
  · rename_i pq
    rw [reserve pq]
  · rfl

/-- What the reserve total reads of one validator: its membership and its effective balance. -/
private def reserveRead (forkEpoch E : Epoch) (v : Validator) : Bool × Gwei :=
  (isReserveValidator forkEpoch v E, v.effectiveBalance)

/-- Two registries that read the same at each index give the same reserve total. -/
private theorem totalReserveBalance_congr {forkEpoch : Epoch} {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h}
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (agree : ∀ k : Nat, (t.validators.data[k]?).map (reserveRead forkEpoch (getCurrentEpoch s)) =
      (s.validators.data[k]?).map (reserveRead forkEpoch (getCurrentEpoch s))) :
    getTotalReserveBalance forkEpoch t = getTotalReserveBalance forkEpoch s := by
  have flags : t.validators.data.toList.map
      (fun v => isReserveValidator forkEpoch v (getCurrentEpoch s)) =
      s.validators.data.toList.map
        (fun v => isReserveValidator forkEpoch v (getCurrentEpoch s)) := by
    apply List.ext_getElem?
    intro k
    have := congrArg (Option.map Prod.fst) (agree k)
    simpa [Option.map_map, Function.comp_def, reserveRead] using this
  have indices : getReserveValidatorIndices forkEpoch t (getCurrentEpoch t) =
      getReserveValidatorIndices forkEpoch s (getCurrentEpoch s) := by
    have filtered {g : Fork} (u : BeaconState preset g) :
        u.validators.data.toList.zipIdx.filterMap (fun (validator, index) =>
          if isReserveValidator forkEpoch validator (getCurrentEpoch s) then some index
          else none) =
        (u.validators.data.toList.map
          (fun v => isReserveValidator forkEpoch v (getCurrentEpoch s))).zipIdx.filterMap
          (fun (b, index) => if b then some index else none) := by
      rw [List.zipIdx_map, List.filterMap_map]
      rfl
    unfold getReserveValidatorIndices
    rw [epoch, filtered t, filtered s, flags]
  unfold getTotalReserveBalance
  rw [indices]
  congr 1
  funext list
  congr 1
  funext sum index
  have := congrArg (Option.map Prod.snd) (agree index.toNat)
  simp only [Option.map_map, Function.comp_def, reserveRead] at this
  cases tk : t.validators.data[index.toNat]? <;> cases sk : s.validators.data[index.toNat]? <;>
    simp_all

/-- Two states read the same reserve at `E` at each index. -/
private def ReserveSame (forkEpoch E : Epoch) (x y : ForkedBeaconState preset) : Prop :=
  ∀ k : Nat, (y.state.validators.data[k]?).map (reserveRead forkEpoch E) =
    (x.state.validators.data[k]?).map (reserveRead forkEpoch E)

/-- From PQ a step that keeps the effective balances reads the same reserve at its epoch.

It keeps each index and appends none. -/
private theorem reserveSame_of_step {forkEpoch : Epoch} (pq : .pq ≤ fork)
    (step : ReserveStep state after) (kept : EffectiveKept state after) :
    ReserveSame forkEpoch (getCurrentEpoch state) ⟨fork, state⟩ ⟨fork, after⟩ := by
  intro k
  cases found : state.validators.data[k]? with
  | some v =>
    obtain ⟨w, read, shape⟩ := step.shape k v found
    have effective := kept k (Array.getElem?_eq_some_iff.mp found).1
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at effective
    simp only [read, Option.map_some, reserveRead, shape.reserve, UInt64.toNat_inj.mp effective]
  | none =>
    have size := step.kept pq
    have outside : state.validators.data.size ≤ k := by
      simpa [Array.getElem?_eq_none_iff] using found
    simp only [Array.getElem?_eq_none (show after.validators.data.size ≤ k by omega),
      Option.map_none]

/-- From PQ a block reads the same reserve at its epoch. -/
private theorem reserveSame_processBlock {forkEpoch : Epoch} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ReserveSame forkEpoch (getCurrentEpoch state) ⟨fork, state⟩ ⟨fork, after⟩ :=
  reserveSame_of_step pq (reserveStep_processBlock computed) (effectiveKept_processBlock computed)

/-- From PQ a block keeps the reserve total, errors included. -/
theorem getTotalReserveBalance_processBlock {forkEpoch : Epoch} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    getTotalReserveBalance forkEpoch after = getTotalReserveBalance forkEpoch state :=
  totalReserveBalance_congr
    (by simp only [getCurrentEpoch, (reserveStep_processBlock computed).slot])
    (reserveSame_processBlock pq computed)

/-- From PQ the steps of a block before its attestations keep the reserve total, errors included.

Those steps must keep the effective balances. -/
theorem getTotalReserveBalance_attestationsStart {forkEpoch : Epoch} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input proposersDone first : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input)
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    (kept : EffectiveKept state first) :
    getTotalReserveBalance forkEpoch first = getTotalReserveBalance forkEpoch state := by
  have step := (reserveStep_operationsInput started).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processProposerSlashing ok) proposers).trans
      (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processAttesterSlashing ok) slashings)
  exact totalReserveBalance_congr (by simp only [getCurrentEpoch, step.slot])
    (reserveSame_of_step pq step kept)

/-- Within one epoch, a run keeps its fork, and from PQ reads the same reserve at each index. -/
private theorem Run.reserveSame_of_same_epoch {forkEpoch : Epoch} {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.fork = x.fork ∧ (.pq ≤ x.fork → ReserveSame forkEpoch (getCurrentEpoch x.state) x y) := by
  refine Run.induction_of_same_epoch (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      z.fork = x.fork ∧ (.pq ≤ x.fork → ReserveSame forkEpoch (getCurrentEpoch x.state) x z))
    (fun _ => ⟨rfl, fun _ _ => rfl⟩) ?_ ?_ tail same same
  · intro f s t _ _ _ ok _ prior epoch
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have slot := (frame_processBlock run.processedOk).slot
    have before : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epoch]; simp only [getCurrentEpoch, slot]
    obtain ⟨fork, agree⟩ := prior before
    refine ⟨fork, fun pq k => ?_⟩
    have late : Fork.pq ≤ f := by rw [← fork] at pq; exact pq
    have block := reserveSame_processBlock (forkEpoch := forkEpoch) late run.processedOk
    rw [before] at block
    exact (block k).trans (agree pq k)
  · intro _ _ _ _ _ _ lastEq cachedOk kept prior epoch
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (kept.symm.trans epoch)

/-- From PQ, within one epoch, every state reads the same reserve total, errors included.

Only blocks change the registry within an epoch.

From PQ a block appends no validator and keeps the reserve reads of each index. -/
theorem Run.totalReserveBalance_of_same_epoch {forkEpoch : Epoch} {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (pq : .pq ≤ x.fork) :
    getTotalReserveBalance forkEpoch y.state = getTotalReserveBalance forkEpoch x.state :=
  totalReserveBalance_congr same
    ((tail.reserveSame_of_same_epoch (forkEpoch := forkEpoch) same).2 pq)

/-- Within one epoch, every state reads the same base reward total, errors included.

This holds at every fork.

Before PQ it is the total active balance; from PQ it adds the reserve total. -/
theorem Run.baseRewardTotal_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    getBaseRewardTotal config y.state = getBaseRewardTotal config x.state := by
  have active := tail.totalActive_of_same_epoch same
  have reserve := tail.totalReserveBalance_of_same_epoch (forkEpoch := config.PQ_FORK_EPOCH) same
  have fork := (tail.reserveSame_of_same_epoch (forkEpoch := config.PQ_FORK_EPOCH) same).1
  obtain ⟨f, s⟩ := x
  obtain ⟨h, t⟩ := y
  dsimp only at fork active reserve ⊢
  subst fork
  exact getBaseRewardTotal_eq_of_totals active reserve

/-! ## A step of a block keeps the reserve of its epoch -/

/-- A step inside the epoch of its start keeps each old index in or out of the reserve.

From PQ it appends no validator. -/
structure ReserveShapeKept (s t : BeaconState preset fork) : Prop where
  epoch : getCurrentEpoch t = getCurrentEpoch s
  size : s.validators.data.size ≤ t.validators.data.size
  kept : .pq ≤ fork → t.validators.data.size = s.validators.data.size
  reserve : ∀ (forkEpoch : Epoch) (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      isReserveValidator forkEpoch w (getCurrentEpoch s) =
        isReserveValidator forkEpoch v (getCurrentEpoch s)

namespace ReserveShapeKept

theorem refl (s : BeaconState preset fork) : ReserveShapeKept s s :=
  ⟨rfl, Nat.le_refl _, fun _ => rfl, fun _ _ v found => ⟨v, found, rfl⟩⟩

theorem trans {s u t : BeaconState preset fork} (one : ReserveShapeKept s u)
    (two : ReserveShapeKept u t) : ReserveShapeKept s t where
  epoch := two.epoch.trans one.epoch
  size := Nat.le_trans one.size two.size
  kept pq := (two.kept pq).trans (one.kept pq)
  reserve forkEpoch i v found := by
    obtain ⟨m, middle, first⟩ := one.reserve forkEpoch i v found
    obtain ⟨w, read, second⟩ := two.reserve forkEpoch i m middle
    rw [one.epoch] at second
    exact ⟨w, read, second.trans first⟩

/-- A step inside the epoch that keeps the validators. -/
theorem of_validators {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data)
    (epoch : getCurrentEpoch t = getCurrentEpoch s) : ReserveShapeKept s t :=
  ⟨epoch, by rw [same], fun _ => by rw [same],
    fun _ _ v found => ⟨v, by rw [same]; exact found, rfl⟩⟩

/-- A step that keeps the validators and the slot. -/
theorem of_data {s t : BeaconState preset fork} (same : t.validators.data = s.validators.data)
    (slot : t.slot = s.slot) : ReserveShapeKept s t :=
  of_validators same (by simp only [getCurrentEpoch, slot])

/-- From PQ a step that keeps the reserve and the effective balances keeps the reserve total. -/
theorem totalReserveBalance {forkEpoch : Epoch} {s t : BeaconState preset fork}
    (kept : ReserveShapeKept s t) (effective : EffectiveKept s t) (pq : .pq ≤ fork) :
    getTotalReserveBalance forkEpoch t = getTotalReserveBalance forkEpoch s := by
  refine totalReserveBalance_congr kept.epoch fun k => ?_
  cases found : s.validators.data[k]? with
  | some v =>
    obtain ⟨w, read, reserve⟩ := kept.reserve forkEpoch k v found
    have balance := effective k (Array.getElem?_eq_some_iff.mp found).1
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at balance
    simp only [read, Option.map_some, reserveRead, reserve, UInt64.toNat_inj.mp balance]
  | none =>
    have size := kept.kept pq
    have outside : s.validators.data.size ≤ k := by
      simpa [Array.getElem?_eq_none_iff] using found
    simp only [Array.getElem?_eq_none (show t.validators.data.size ≤ k by omega),
      Option.map_none]

/-- A step that keeps the reserve, the effective and the active balances keeps the reward total.

That is the base reward total, at every fork. -/
theorem baseRewardTotal {s t : BeaconState preset fork} (kept : ReserveShapeKept s t)
    (effective : EffectiveKept s t) (active : getTotalActiveBalance t = getTotalActiveBalance s) :
    getBaseRewardTotal config t = getBaseRewardTotal config s := by
  unfold getBaseRewardTotal
  rw [active]
  split
  · rename_i pq
    rw [kept.totalReserveBalance effective pq]
  · rfl

end ReserveShapeKept

private theorem ReserveStep.shapeKept {s t : BeaconState preset fork} (step : ReserveStep s t) :
    ReserveShapeKept s t :=
  ⟨by simp only [getCurrentEpoch, step.slot], step.size, step.kept, fun _ i v found => by
    obtain ⟨w, read, shape⟩ := step.shape i v found
    exact ⟨w, read, shape.reserve⟩⟩

theorem reserveShapeKept_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processProposerSlashing computed).shapeKept

theorem reserveShapeKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processAttesterSlashing computed).shapeKept

theorem reserveShapeKept_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processDeposit computed).shapeKept

theorem reserveShapeKept_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processVoluntaryExit computed).shapeKept

theorem reserveShapeKept_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processBlsToExecutionChange computed).shapeKept

theorem reserveShapeKept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processExecutionRequests computed).shapeKept

theorem reserveShapeKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ReserveShapeKept state after :=
  (processParentExecutionPayload_step_of ReserveStep ReserveStep.refl
    (fun one two => one.trans two)
    (fun frame same => ReserveStep.of_data (congrArg (·.data) same) frame.slot)
    reserveStep_processWithdrawalRequest reserveStep_processConsolidationRequest
    reserveStep_processVoluntaryExitRequest computed).shapeKept

theorem reserveShapeKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ReserveShapeKept state after :=
  (reserveStep_processBlock computed).shapeKept

end EthLib.Consensus
