module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.ForkBoundary
public import Mathlib.Logic.Relation
import EthLib.Consensus.Proofs.Transition.BuilderPayments

/-!
# Proofs: the indices that the direct upgrade to Izar reads on a run

The upgrade fails on an index outside its registry (izar/fork.md at 1880af939).

It also fails on a validator whose queued partial withdrawals sum to `2^64` or more.

Each slot, block and earlier upgrade rules both out.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- What a validator has queued in partial withdrawals, summed in natural numbers. -/
def queuedPartialSum (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) : Nat :=
  ((state.pendingPartialWithdrawals electra).data.toList.map fun entry =>
    if entry.validatorIndex = index then entry.amount.toNat else 0).sum

/-- The queues, the payments and the registrations name entries of their registries.

A payment of no amount names no builder.

The queued partial withdrawals of each validator also sum below `2^64`. -/
structure UpgradeIndicesInside (state : BeaconState preset fork) : Prop where
  partials : ∀ electra : .pectra ≤ fork,
    ∀ entry ∈ (state.pendingPartialWithdrawals electra).data,
      entry.validatorIndex.toNat < state.validators.data.size
  payments : ∀ gloas : .glamsterdam ≤ fork,
    ∀ payment ∈ (state.builderPendingPayments gloas).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (state.builders gloas).data.size
  registrations : ∀ heze : .hegota ≤ fork ∧ fork < .izar,
    ∀ registration ∈ (state.validatorPqRegistrations heze).data,
      registration.validatorIndex.toNat < state.validators.data.size ∧
        registration.targetIndex.toNat < state.validators.data.size
  consolidations : ∀ electra : .pectra ≤ fork,
    ∀ entry ∈ (state.pendingConsolidations electra).data,
      entry.sourceIndex.toNat < state.validators.data.size ∧
        entry.targetIndex.toNat < state.validators.data.size
  locked : ∀ (electra : .pectra ≤ fork) (index : ValidatorIndex),
    queuedPartialSum state electra index < 2 ^ 64

namespace UpgradeIndicesInside

/-! ## Writes -/

/-- Before Electra a state holds none of the four lists. -/
private theorem of_lt_electra (early : fork < .pectra) : UpgradeIndicesInside state :=
  have none : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt early
  ⟨fun late => absurd late none, fun late => absurd (Nat.le_trans (by decide) late) none,
    fun late => absurd (Nat.le_trans (by decide) late.1) none, fun late => absurd late none,
    fun late => absurd late none⟩

/-- A step that keeps the four lists and shrinks no registry keeps the indices inside. -/
private theorem of_kept (held : UpgradeIndicesInside state)
    (validators : state.validators.data.size ≤ after.validators.data.size := by
      exact Nat.le_refl _)
    (builders : ∀ gloas : .glamsterdam ≤ fork,
      (state.builders gloas).data.size ≤ (after.builders gloas).data.size := by
      exact fun _ => Nat.le_refl _)
    (partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (payments : after.builderPendingPayments = state.builderPendingPayments := by rfl)
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (consolidations : after.pendingConsolidations = state.pendingConsolidations := by rfl) :
    UpgradeIndicesInside after where
  partials electra entry member :=
    Nat.lt_of_lt_of_le (held.partials electra entry (by rwa [partials] at member)) validators
  payments gloas payment member nonzero :=
    Nat.lt_of_lt_of_le (held.payments gloas payment (by rwa [payments] at member) nonzero)
      (builders gloas)
  registrations heze registration member :=
    have inside := held.registrations heze registration (by rwa [registrations] at member)
    ⟨Nat.lt_of_lt_of_le inside.1 validators, Nat.lt_of_lt_of_le inside.2 validators⟩
  consolidations electra entry member :=
    have inside := held.consolidations electra entry (by rwa [consolidations] at member)
    ⟨Nat.lt_of_lt_of_le inside.1 validators, Nat.lt_of_lt_of_le inside.2 validators⟩
  locked electra index := by
    unfold queuedPartialSum
    rw [partials]
    exact held.locked electra index

/-- New payments keep the indices inside when each one with an amount names a builder. -/
private theorem of_payments (held : UpgradeIndicesInside state)
    {payments : Since .glamsterdam fork (BuilderPendingPayments preset)}
    (named : ∀ gloas : .glamsterdam ≤ fork, ∀ payment ∈ (payments gloas).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (state.builders gloas).data.size) :
    UpgradeIndicesInside { state with builderPendingPayments := payments } :=
  ⟨held.partials, named, held.registrations, held.consolidations, held.locked⟩

/-- A fold keeps the indices inside when each of its steps does. -/
private theorem foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s a t, UpgradeIndicesInside s → step s a = .ok t → UpgradeIndicesInside t)
    {items : Array α} (held : UpgradeIndicesInside state)
    (computed : items.foldlM step state = .ok after) : UpgradeIndicesInside after :=
  foldlM_ok_invariant UpgradeIndicesInside keeps held (by rwa [← Array.foldlM_toList] at computed)

private theorem setValidatorAt {position : Nat} {validator : Validator}
    (held : UpgradeIndicesInside state)
    (computed : state.setValidatorAt position validator = .ok after) :
    UpgradeIndicesInside after := by
  have sizes := (sameSizes_setValidatorAt computed).1
  obtain ⟨_, rfl⟩ := setValidatorAt_ok computed
  exact held.of_kept (Nat.le_of_eq sizes.symm)

private theorem setValidator {index : ValidatorIndex} {validator : Validator}
    (held : UpgradeIndicesInside state)
    (computed : state.setValidator index validator = .ok after) : UpgradeIndicesInside after :=
  held.setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem setBalance {index : ValidatorIndex} {balance : Gwei}
    (held : UpgradeIndicesInside state)
    (computed : state.setBalance index balance = .ok after) : UpgradeIndicesInside after := by
  obtain ⟨_, rfl⟩ := setBalance_ok computed
  exact held.of_kept

private theorem increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (held : UpgradeIndicesInside state)
    (computed : increaseBalance state index delta = .ok after) : UpgradeIndicesInside after :=
  have ⟨_, set⟩ := increaseBalance_ok computed
  held.setBalance set

private theorem decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (held : UpgradeIndicesInside state)
    (computed : decreaseBalance state index delta = .ok after) : UpgradeIndicesInside after :=
  have ⟨_, set⟩ := decreaseBalance_ok computed
  held.setBalance set

private theorem putBuilder {gloas : .glamsterdam ≤ fork} {index : Nat}
    {inside : index < (state.builders gloas).data.size} {builder : Builder}
    (held : UpgradeIndicesInside state) :
    UpgradeIndicesInside (state.putBuilder gloas index inside builder) :=
  held.of_kept (builders := fun _ => by simp [BeaconState.putBuilder])

private theorem setBuilder {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    {builder : Builder} (held : UpgradeIndicesInside state)
    (computed : state.setBuilder gloas index builder = .ok after) :
    UpgradeIndicesInside after := by
  unfold BeaconState.setBuilder at computed
  split at computed <;> cases computed
  exact held.putBuilder

private theorem initiateValidatorExit {index : ValidatorIndex}
    (held : UpgradeIndicesInside state)
    (computed : initiateValidatorExit config state index = .ok after) :
    UpgradeIndicesInside after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact held
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    exact (held.of_kept (after := { state with
      exitBalanceToConsume := _, earliestExitEpoch := _ })).setValidator set

/-- From Gloas a slashing empties the payments of its proposer, and keeps every other one. -/
private theorem slashValidator {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex} (held : UpgradeIndicesInside state)
    (computed : slashValidator config state index whistleblower = .ok after) :
    UpgradeIndicesInside after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have marked := (held.initiateValidatorExit run.exitedOk).setValidator run.markedOk
  have last := ((marked.of_kept (after := { run.marked with slashings := run.slashings
    })).decreaseBalance run.loweredOk).increaseBalance run.raisedOk |>.increaseBalance
      run.whistleblowerPaidOk
  unfold SlashValidatorRun.result
  split
  · refine last.of_payments fun gloas payment member nonzero => ?_
    simp only [Serialization.Ssz.RootedVector.elements_ofVector, Vector.toArray_map,
      Array.mem_map] at member
    obtain ⟨old, listed, rfl⟩ := member
    by_cases own : old.proposerIndex = index
    · simp [own, BuilderPendingPayment.empty] at nonzero
    · simp only [own, ↓reduceIte] at nonzero ⊢
      exact last.payments gloas old listed nonzero
  · exact last

/-! ## Requests of the execution layer -/

private theorem addPendingDeposit {electra : .pectra ≤ fork} {deposit : PendingDeposit}
    (held : UpgradeIndicesInside state)
    (computed : addPendingDeposit state electra deposit = .ok after) :
    UpgradeIndicesInside after := by
  obtain ⟨_, rfl⟩ := addPendingDeposit_eq computed
  exact held.of_kept

private theorem queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (held : UpgradeIndicesInside state)
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    UpgradeIndicesInside after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact held.of_kept

private theorem processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (held : UpgradeIndicesInside state)
    (computed : processDepositRequest state electra request = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processDepositRequest at computed
  split at computed
  · cases computed
    exact held
  refine addPendingDeposit ?_ (mapError_ok_iff.mp computed)
  unfold recordDepositRequestsStart
  repeat' split
  all_goals first | exact held | exact held.of_kept

/-- The balance that a validator has queued to withdraw is the sum of its entries. -/
private theorem getPendingBalance_toNat {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {owed : Gwei} (computed : getPendingBalanceToWithdraw state electra index = .ok owed) :
    owed.toNat = queuedPartialSum state electra index := by
  unfold getPendingBalanceToWithdraw at computed
  dsimp only at computed
  split at computed <;> cases computed
  exact (Uint64.ofNat?_eq_some_iff.mp ‹_›).symm

/-- A partial withdrawal request queues an entry for the validator that it found. -/
private theorem processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (held : UpgradeIndicesInside state)
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processWithdrawalRequest at computed
  simp only [pure, Except.pure] at computed
  split at computed
  · cases computed
    exact held
  split at computed
  · cases computed
    exact held
  split at computed
  case h_2 =>
    cases computed
    exact held
  rename_i position _
  obtain ⟨index, converted, computed⟩ := bind_ok_iff.mp computed
  have named := (Uint64.ofNatChecked_ok_iff.mp
    (mapError_ok_iff.mp (mapError_ok_iff.mp converted))).2
  split at computed
  case isFalse =>
    cases computed
    exact held
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  case isFalse =>
    cases computed
    exact held
  obtain ⟨owed, owedOk, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · split at computed
    · exact held.initiateValidatorExit (mapError_ok_iff.mp computed)
    · cases computed
      exact held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor, mapError_ok_iff, pure,
    Except.pure] at computed
  obtain ⟨balance, -, kept, keptOk, computed⟩ := computed
  split at computed
  · rename_i requested
    simp only [bind_ok_iff, mapError_ok_iff, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, -, pending, appended, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    refine ⟨fun _ entry member => ?_, held.payments, held.registrations, held.consolidations,
      fun _ other => ?_⟩
    · rw [appendWithinLimit_data appended, Array.mem_push] at member
      rcases member with old | rfl
      · exact held.partials electra entry old
      · exact named ▸ position.isLt
    · have before := held.locked electra other
      unfold queuedPartialSum at before ⊢
      simp only [appendWithinLimit_data appended, Array.toList_push, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      split
      · -- The entry takes at most the balance above what the validator has queued.
        rename_i same
        subst same
        have total := getPendingBalance_toNat (mapError_ok_iff.mp owedOk)
        have keeps := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp keptOk)).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at requested
        have above := UInt64.lt_iff_toNat_lt.mp requested.2
        have taken : (min (balance - kept) request.amount).toNat ≤ balance.toNat - kept.toNat := by
          rw [← UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt requested.2), UInt64.min_def]
          split
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›))
        have := balance.toNat_lt
        unfold queuedPartialSum at total
        change _ + (_ + 0) < _
        omega
      · simpa using before
  · cases computed
    exact held

private theorem queueConsolidation {electra : .pectra ≤ fork} {source target : ValidatorIndex}
    {validator : Validator} (held : UpgradeIndicesInside state)
    (inside : target.toNat < state.validators.data.size)
    (computed : queueConsolidation config state electra source validator target = .ok after) :
    UpgradeIndicesInside after := by
  simp only [Consensus.queueConsolidation, bind_ok_iff, liftAccessor, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨_, _⟩, churned, _, -, next, written, pending, appended, rfl⟩ := computed
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
  have after := (held.of_kept (after := { state with
    consolidationBalanceToConsume := _, earliestConsolidationEpoch := _
    })).setValidator written
  have size := (sameSizes_setValidator written).1
  obtain ⟨sender, -⟩ := setValidator_ok written
  refine ⟨after.partials, after.payments, after.registrations, fun _ entry member => ?_,
    after.locked⟩
  rw [appendWithinLimit_data appended, Array.mem_push] at member
  rcases member with old | rfl
  · exact after.consolidations electra entry old
  · exact ⟨size.symm ▸ sender, size.symm ▸ inside⟩

private theorem processConsolidationRequest (early : fork < .izar) {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (held : UpgradeIndicesInside state)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processConsolidationRequest at computed
  simp only [show ¬ Fork.izar ≤ fork from Nat.not_le_of_lt early, decide_false, Bool.false_and,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at computed
  have named : ∀ {position : Fin state.validators.data.size} {index : ValidatorIndex},
      liftAccessor (liftArith (Uint64.ofNatChecked position.val)) = .ok index →
        index.toNat < state.validators.data.size := fun {position _} converted =>
    (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp converted))).2 ▸
      position.isLt
  -- The request switches the credentials of a validator, or queues a consolidation.
  repeat' first
    | split at computed
    | (cases computed; exact held)
    | exact held.queueConsolidation (named (by assumption)) computed
    | obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps (mapError_ok_iff.mp computed)
  exact (held.setValidator run.switchedOk).queueExcessActiveBalance run.queuedOk

/-- The payment of the parent joins the withdrawals, and its place in the window empties. -/
private theorem settleParentPayment {gloas : .glamsterdam ≤ fork}
    (held : UpgradeIndicesInside state)
    (computed : settleParentPayment state gloas = .ok after) : UpgradeIndicesInside after := by
  unfold Consensus.settleParentPayment at computed
  split at computed
  · have settled := mapError_ok_iff.mp computed
    unfold settleBuilderPayment at settled
    dsimp only at settled
    split at settled <;> cases settled
    refine ⟨held.partials, fun _ payment member nonzero => ?_, held.registrations,
      held.consolidations, held.locked⟩
    simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toArray_set] at member
    rcases Array.mem_or_eq_of_mem_set member with old | rfl
    · exact held.payments gloas payment old nonzero
    · exact absurd rfl nonzero
  · dsimp only at computed
    split at computed <;> cases computed
    · exact held.of_kept
    · exact held

private theorem addBuilderToRegistry {gloas : .glamsterdam ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {version : UInt8} {address : ExecutionAddress}
    {amount : Gwei} {slot : Slot} {key : XMSSPubkey} (held : UpgradeIndicesInside state)
    (computed : addBuilderToRegistry state gloas pubkey version address amount slot key =
      .ok after) : UpgradeIndicesInside after := by
  unfold Consensus.addBuilderToRegistry at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  split at computed <;> cases computed
  · exact held.putBuilder
  · exact held.of_kept (builders := fun _ => by simp)

private theorem processBuilderDepositRequest (early : fork < .izar)
    {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (held : UpgradeIndicesInside state)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    UpgradeIndicesInside after := by
  have before : ¬ Fork.izar ≤ fork := Nat.not_le_of_lt early
  unfold Consensus.processBuilderDepositRequest applyBuilderDepositRequest at computed
  simp only [before, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true] at computed
  split at computed
  · cases computed
    exact held
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · exact held.addBuilderToRegistry computed
    · cases computed
      exact held
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed <;>
    · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact held.putBuilder

private theorem processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest} (held : UpgradeIndicesInside state)
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processBuilderExitRequest at computed
  simp only [pure, Except.pure] at computed
  repeat' first
    | split at computed
    | (cases computed; exact held)
    | obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  have exited := mapError_ok_iff.mp computed
  simp only [initiateBuilderExit, bind_ok_iff] at exited
  obtain ⟨_, -, _, -, set⟩ := exited
  exact held.setBuilder set

/-- A registration names the validator that sent it, and a target that the request found. -/
private theorem processValidatorPqRegistrationRequest {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest} (held : UpgradeIndicesInside state)
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    UpgradeIndicesInside after := by
  -- A written registration replaces one of the list or joins its end.
  have written : ∀ registration : ValidatorPQRegistration,
      registration.validatorIndex.toNat < state.validators.data.size →
      registration.targetIndex.toNat < state.validators.data.size →
      UpgradeIndicesInside (writeValidatorPqRegistration state heze registration) := by
    intro registration owner target
    refine ⟨held.partials, held.payments, fun _ r member => ?_, held.consolidations, held.locked⟩
    unfold writeValidatorPqRegistration at member
    dsimp only at member
    split at member
    · rcases Array.mem_or_eq_of_mem_set member with old | rfl
      · exact held.registrations heze r old
      · exact ⟨owner, target⟩
    · rcases Array.mem_push.mp member with old | rfl
      · exact held.registrations heze r old
      · exact ⟨owner, target⟩
  have named : ∀ {position : Fin state.validators.data.size} {index : ValidatorIndex},
      liftAccessor (liftArith (Uint64.ofNatChecked position.val)) = .ok index →
        index.toNat < state.validators.data.size := fun {position _} converted =>
    (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp converted))).2 ▸
      position.isLt
  unfold Consensus.processValidatorPqRegistrationRequest at computed
  simp only [pure, Except.pure] at computed
  split at computed
  case h_2 =>
    cases computed
    exact held
  obtain ⟨_, owner, computed⟩ := bind_ok_iff.mp computed
  repeat' first
    | split at computed
    | (cases computed; with_reducible exact held)
    -- A self-registration names the sender twice, and a consolidation names a target.
    | (rw [← Except.ok.inj computed]; exact written _ (named owner) (named owner))
    | (rw [← Except.ok.inj computed]; exact written _ (named owner) (named target))
    | obtain ⟨_, target, computed⟩ := bind_ok_iff.mp computed

private theorem processParentPqRegistrations (early : fork < .izar)
    {requests : ExecutionRequests preset fork}
    (held : UpgradeIndicesInside state)
    (computed : processParentPqRegistrations state requests = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processParentPqRegistrations at computed
  split at computed
  · obtain ⟨_, validators, builders⟩ := bind_ok_iff.mp computed
    refine (held.foldlM (fun _ _ _ h ok => h.processValidatorPqRegistrationRequest ok)
      validators).foldlM (fun _ _ _ h ok => ?_) builders
    unfold processBuilderPqRegistrationRequest at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals cases ok
    all_goals first | exact h | exact h.of_kept
  · split at computed
    · rename_i pq
      exact absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) (Nat.not_le_of_lt early)
    · cases computed
      exact held

private theorem processParentExecutionPayload (early : fork < .izar)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (held : UpgradeIndicesInside state)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processParentExecutionPayload at computed
  dsimp only at computed
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    cases computed
    exact held
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  unfold applyParentExecutionPayload at computed
  obtain ⟨_, settled, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, requested, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  simp only [processParentRequests, bind_ok_iff] at requested
  obtain ⟨_, deposits, _, withdrawals, _, consolidations, _, builders, _, exits, registered⟩ :=
    requested
  exact (held.settleParentPayment settled
    |>.foldlM (fun _ _ _ h ok => h.processDepositRequest ok) deposits
    |>.foldlM (fun _ _ _ h ok => h.processWithdrawalRequest ok) withdrawals
    |>.foldlM (fun _ _ _ h ok => h.processConsolidationRequest early ok) consolidations
    |>.foldlM (fun _ _ _ h ok => h.processBuilderDepositRequest early ok) builders
    |>.foldlM (fun _ _ _ h ok => h.processBuilderExitRequest ok) exits
    |>.processParentPqRegistrations early registered).of_kept

/-! ## Blocks -/

/-- Close a step whose every branch keeps the registries and the four lists. -/
local macro "keeps_lists " held:ident computed:ident : tactic => `(tactic|
  repeat' first
    | split at $computed:ident
    | (cases $computed:ident; done)
    | (cases $computed:ident; first | exact $held | exact of_kept $held)
    | dsimp only at $computed:ident
    | (obtain ⟨_, -, rest⟩ := bind_ok_iff.mp $computed
       clear $computed
       have $computed:ident := rest
       clear rest))

private theorem processBlockHeader {block : BeaconBlock preset fork}
    (held : UpgradeIndicesInside state)
    (computed : processBlockHeader state block = .ok after) : UpgradeIndicesInside after := by
  unfold Consensus.processBlockHeader at computed
  keeps_lists held computed

private theorem processRandao {body : BeaconBlockBody preset fork}
    (held : UpgradeIndicesInside state)
    (computed : processRandao config checks state body = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processRandao at computed
  keeps_lists held computed

private theorem processEth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (held : UpgradeIndicesInside state)
    (computed : processEth1Data before state body = .ok after) : UpgradeIndicesInside after := by
  unfold Consensus.processEth1Data at computed
  keeps_lists held computed

private theorem applyWithdrawal {withdrawal : Withdrawal} (held : UpgradeIndicesInside state)
    (computed : applyWithdrawal state withdrawal = .ok after) : UpgradeIndicesInside after := by
  unfold Consensus.applyWithdrawal at computed
  split at computed
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    exact held.setBuilder set
  · exact held.decreaseBalance computed

/-- A list of naturals sums to at least what a sublist of it does. -/
private theorem sum_le_of_sublist {short long : List Nat} (sub : short.Sublist long) :
    short.sum ≤ long.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ more => simp only [List.sum_cons]; omega
  | cons_cons _ _ more => simp only [List.sum_cons]; omega

/-- The withdrawals drop the partial withdrawals that they pay, and add none. -/
private theorem applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} (held : UpgradeIndicesInside state)
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.applyExpectedWithdrawals at computed
  obtain ⟨_, applied, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨numbered, indexed, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨recorded, recordedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨moved, sweptBuilders, swept⟩ := bind_ok_iff.mp computed
  have paid := held.foldlM (fun _ _ _ h ok => h.applyWithdrawal ok) applied
  have one : UpgradeIndicesInside numbered := by
    unfold updateNextWithdrawalIndex at indexed
    keeps_lists paid indexed
  have two : UpgradeIndicesInside recorded := by
    unfold updatePayloadExpectedWithdrawals updateBuilderPendingWithdrawals at recordedOk
    keeps_lists one recordedOk
  have three : UpgradeIndicesInside (if electra : .pectra ≤ fork then
      updatePendingPartialWithdrawals recorded electra expected.processedPartialWithdrawalsCount
      else recorded) := by
    split
    · refine ⟨fun electra entry member => two.partials electra entry ?_, two.payments,
        two.registrations, two.consolidations, fun electra index => ?_⟩
      · simp only [updatePendingPartialWithdrawals, Array.mem_def, Array.toList_extract,
          List.extract_eq_take_drop] at member ⊢
        exact List.mem_of_mem_drop (List.mem_of_mem_take member)
      · refine Nat.lt_of_le_of_lt ?_ (two.locked electra index)
        simp only [queuedPartialSum, updatePendingPartialWithdrawals, Array.toList_extract,
          List.extract_eq_take_drop]
        exact sum_le_of_sublist (((List.take_sublist _ _).trans (List.drop_sublist _ _)).map _)
    · exact two
  generalize (if electra : .pectra ≤ fork then
    updatePendingPartialWithdrawals recorded electra expected.processedPartialWithdrawalsCount
    else recorded) = dropped at three sweptBuilders
  have four : UpgradeIndicesInside moved := by
    unfold updateNextWithdrawalBuilderIndex at sweptBuilders
    keeps_lists three sweptBuilders
  unfold updateNextWithdrawalValidatorIndex at swept
  keeps_lists four swept

private theorem processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (held : UpgradeIndicesInside state)
    (computed : processWithdrawals state capella payload = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processWithdrawals at computed
  split at computed
  · split at computed
    · obtain ⟨_, -, applied⟩ := bind_ok_iff.mp computed
      exact held.applyExpectedWithdrawals (mapError_ok_iff.mp applied)
    · cases computed
      exact held
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, applied⟩ := bind_ok_iff.mp computed
    exact held.applyExpectedWithdrawals (mapError_ok_iff.mp applied)

/-- A bid with a value records a payment to a builder that the check of the bid read. -/
private theorem processExecutionPayloadBid {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadBid preset fork} (held : UpgradeIndicesInside state)
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processExecutionPayloadBid at computed
  obtain ⟨_, checked, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨paid, recorded, computed⟩ := bind_ok_iff.mp computed
  cases computed
  suffices UpgradeIndicesInside paid from this.of_kept
  unfold recordBidPayment at recorded
  split at recorded
  case isFalse =>
    cases recorded
    exact held
  rename_i valued
  obtain ⟨_, -, recorded⟩ := bind_ok_iff.mp recorded
  obtain ⟨_, -, recorded⟩ := bind_ok_iff.mp recorded
  cases recorded
  refine held.of_payments fun _ payment member nonzero => ?_
  simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toArray_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held.payments gloas payment old nonzero
  -- A self-built bid has no value, and any other bid names an active builder.
  unfold checkExecutionPayloadBid at checked
  obtain ⟨_, builder, -⟩ := bind_ok_iff.mp checked
  unfold checkBidBuilder at builder
  dsimp only at builder
  split at builder
  · rw [(ensure_ok_iff.mp builder).1] at valued
    exact absurd valued (by decide)
  obtain ⟨_, active, -⟩ := bind_ok_iff.mp builder
  obtain ⟨_, found, -⟩ := bind_ok_iff.mp (mapError_ok_iff.mp active)
  unfold getBuilder at found
  split at found
  · rename_i read
    exact (Array.getElem?_eq_some_iff.mp read).1
  · cases found

private theorem processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (held : UpgradeIndicesInside state)
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    UpgradeIndicesInside after := by
  have payload : ∀ {s t : BeaconState preset fork} {during}, UpgradeIndicesInside s →
      processExecutionPayload config engine s body during = .ok t → UpgradeIndicesInside t := by
    intro s t during h ok
    unfold processExecutionPayload at ok
    keeps_lists h ok
  unfold Consensus.processBlockExecution at computed
  split at computed
  · obtain ⟨_, withdrawn, bid⟩ := bind_ok_iff.mp computed
    exact (held.processWithdrawals withdrawn).processExecutionPayloadBid bid
  dsimp only at computed
  split at computed
  · obtain ⟨_, withdrawn, paid⟩ := bind_ok_iff.mp computed
    exact payload (held.processWithdrawals withdrawn) paid
  · split at computed
    · exact payload held computed
    · cases computed
      exact held

/-! ## Operations -/

private theorem processProposerSlashing {slashing : ProposerSlashing fork}
    (held : UpgradeIndicesInside state)
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processProposerSlashing at computed
  iterate 7 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  exact held.slashValidator (mapError_ok_iff.mp computed)

private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (held : UpgradeIndicesInside state)
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processAttesterSlashing at computed
  iterate 5 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨_, _⟩, slashed, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  refine foldlM_ok_invariant (fun step => UpgradeIndicesInside step.1) ?_ held slashed
  rintro ⟨_, _⟩ _ _ h ok
  unfold slashIfSlashable at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · obtain ⟨_, once, ok⟩ := bind_ok_iff.mp ok
    cases ok
    exact h.slashValidator (mapError_ok_iff.mp once)
  · cases ok
    exact h

/-- An attestation adds weight to a payment and keeps its builder. -/
private theorem processAttestation (altair : .altair ≤ fork) {parentSlot : Slot}
    {attestation : Attestation preset fork} (held : UpgradeIndicesInside state)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processAttestation at computed
  rw [dite_eq_left altair] at computed
  unfold processAttestationAltair at computed
  iterate 12 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨updated, _⟩, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨rewarded, raised, computed⟩ := bind_ok_iff.mp computed
  have flagged : ∀ current, UpgradeIndicesInside (setEpochParticipation state current updated) := by
    intro current
    unfold setEpochParticipation
    split <;> exact held.of_kept
  have paid := (flagged _).increaseBalance (mapError_ok_iff.mp raised)
  split at computed
  case isFalse =>
    cases computed
    exact paid
  rename_i gloas
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  case isFalse => cases computed
  rename_i inside
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  refine paid.of_payments fun _ payment member nonzero => ?_
  simp only [Serialization.Ssz.RootedVector.elements_set, Vector.toArray_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact paid.payments gloas payment old nonzero
  · have listed := Vector.getElem_mem (xs := (rewarded.builderPendingPayments gloas).elements)
      inside
    have named := paid.payments gloas _ ((Vector.mem_toArray_iff _ _).mpr listed) nonzero
    exact named

private theorem addValidatorToRegistry (altair : .altair ≤ fork)
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {key : XMSSPubkey} {root : VRFRoot} (held : UpgradeIndicesInside state)
    (computed : addValidatorToRegistry state pubkey credentials amount key root = .ok after) :
    UpgradeIndicesInside after := by
  simp only [Consensus.addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor, mapError_ok_iff, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, _, -, _, appended, _, -, _, -, _, -, _, -, rfl⟩ := computed
  refine held.of_kept (validators := ?_)
  unfold setOrAppendRooted at appended
  repeat' split at appended
  all_goals cases appended
  · simp [Serialization.Ssz.RootedForkList.data_push]
  · simp [Serialization.Ssz.RootedForkList.data_set]

private theorem applyPendingDeposit (altair : .altair ≤ fork) (early : fork < .izar)
    {deposit : PendingDeposit} (held : UpgradeIndicesInside state)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.applyPendingDeposit at computed
  simp only [show ¬ Fork.izar ≤ fork from Nat.not_le_of_lt early, ↓reduceIte] at computed
  split at computed
  · split at computed
    · cases computed
      exact held
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · exact held.addValidatorToRegistry altair computed
    · cases computed
      exact held
  · obtain ⟨_, -, raised⟩ := bind_ok_iff.mp (mapError_ok_iff.mp computed)
    exact held.increaseBalance raised

private theorem processDeposit (electra : .pectra ≤ fork) {before : fork < .hegota}
    {deposit : Deposit} (held : UpgradeIndicesInside state)
    (computed : processDeposit config checks before state deposit = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processDeposit at computed
  iterate 2 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨next, -, computed⟩ := bind_ok_iff.mp computed
  have counted : UpgradeIndicesInside { state with eth1DepositIndex := fun _ => next } :=
    held.of_kept
  unfold applyDeposit applyDepositElectra at computed
  rw [dite_eq_left electra] at computed
  dsimp only at computed
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · obtain ⟨_, added, queued⟩ := bind_ok_iff.mp computed
      exact (counted.addValidatorToRegistry (Nat.le_trans (by decide) electra)
        added).addPendingDeposit (mapError_ok_iff.mp queued)
    · cases computed
      exact counted
  · exact counted.addPendingDeposit (mapError_ok_iff.mp computed)

private theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (held : UpgradeIndicesInside state)
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processVoluntaryExit at computed
  iterate 10 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  exact held.initiateValidatorExit (mapError_ok_iff.mp computed)

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (held : UpgradeIndicesInside state)
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processBlsToExecutionChange at computed
  iterate 6 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  exact held.setValidator (mapError_ok_iff.mp computed)

private theorem processOperations (electra : .pectra ≤ fork) (early : fork < .izar)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot} (held : UpgradeIndicesInside state)
    (computed : processOperations config checks state body parentSlot = .ok after) :
    UpgradeIndicesInside after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  unfold Consensus.processOperations at computed
  split at computed
  · unfold processOperationsGloas at computed
    simp only [show ¬ Fork.pq ≤ fork from fun pq => Nat.not_le_of_lt early
      (Nat.le_trans (by decide) pq), ↓reduceIte, early, ↓reduceDIte, bind_ok_iff] at computed
    obtain ⟨_, proposers, _, attesters, _, attestations, _, exits, _, changes, votes⟩ := computed
    exact held.foldlM (fun _ _ _ h ok => h.processProposerSlashing ok) proposers
      |>.foldlM (fun _ _ _ h ok => h.processAttesterSlashing ok) attesters
      |>.foldlM (fun _ _ _ h ok => h.processAttestation altair ok) attestations
      |>.foldlM (fun _ _ _ h ok => h.processVoluntaryExit ok) exits
      |>.foldlM (fun _ _ _ h ok => h.processBlsToExecutionChange ok) changes
      |>.foldlM (fun _ _ _ h ok => by
        unfold processPayloadAttestation at ok
        keeps_lists h ok) votes
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    simp only [bind_ok_iff, processBlsToExecutionChanges, processExecutionRequests,
      show Fork.shapella ≤ fork ∧ fork < .izar from
        ⟨Nat.le_trans (by decide) electra, early⟩] at computed
    obtain ⟨_, proposers, _, attesters, _, attestations, _, deposits, _, exits, _, changes,
      _, requested, _, withdrawals, consolidations⟩ := computed
    exact held.foldlM (fun _ _ _ h ok => h.processProposerSlashing ok) proposers
      |>.foldlM (fun _ _ _ h ok => h.processAttesterSlashing ok) attesters
      |>.foldlM (fun _ _ _ h ok => h.processAttestation altair ok) attestations
      |>.foldlM (fun _ _ _ h ok => h.processDeposit electra ok) deposits
      |>.foldlM (fun _ _ _ h ok => h.processVoluntaryExit ok) exits
      |>.foldlM (fun _ _ _ h ok => h.processBlsToExecutionChange ok) changes
      |>.foldlM (fun _ _ _ h ok => h.processDepositRequest ok) requested
      |>.foldlM (fun _ _ _ h ok => h.processWithdrawalRequest ok) withdrawals
      |>.foldlM (fun _ _ _ h ok => h.processConsolidationRequest early ok) consolidations

private theorem processSyncAggregate {during : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset} (held : UpgradeIndicesInside state)
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processSyncAggregate at computed
  iterate 8 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  refine held.foldlM (fun _ _ _ h ok => ?_) computed
  unfold applySyncReward at ok
  split at ok
  · obtain ⟨_, one, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨_, -, two⟩ := bind_ok_iff.mp ok
    exact (h.increaseBalance (mapError_ok_iff.mp one)).increaseBalance (mapError_ok_iff.mp two)
  · exact h.decreaseBalance (mapError_ok_iff.mp ok)

/-- Before Izar a block keeps the indices inside. -/
theorem processBlock (early : fork < .izar) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (held : UpgradeIndicesInside state)
    (computed : processBlock config checks engine state block = .ok after) :
    UpgradeIndicesInside after := by
  by_cases electra : .pectra ≤ fork
  case neg => exact of_lt_electra (Nat.lt_of_not_le electra)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  unfold Consensus.processBlock at computed
  rw [dite_eq_left altair] at computed
  unfold processBlockAltair at computed
  obtain ⟨_, started, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, operated, synced⟩ := bind_ok_iff.mp computed
  rw [dite_eq_left early] at synced
  unfold stateBeforeOperations at started
  obtain ⟨parented, parent, started⟩ := bind_ok_iff.mp started
  obtain ⟨_, headed, started⟩ := bind_ok_iff.mp started
  obtain ⟨_, executed, started⟩ := bind_ok_iff.mp started
  obtain ⟨_, revealed, voted⟩ := bind_ok_iff.mp started
  have one : UpgradeIndicesInside parented := by
    split at parent
    · exact held.processParentExecutionPayload early parent
    · cases parent
      exact held
  rw [dite_eq_left (show Fork.bellatrix ≤ fork from Nat.le_trans (by decide) electra)] at executed
  have two := ((one.processBlockHeader headed).processBlockExecution executed).processRandao
    revealed
  refine (processOperations electra early ?_ operated).processSyncAggregate synced
  split at voted
  · exact two.processEth1Data voted
  · cases voted
    exact two

/-! ## Epochs and slots -/

private theorem weighJustificationAndFinalization {total previous current : Gwei}
    (held : UpgradeIndicesInside state)
    (computed : weighJustificationAndFinalization state total previous current = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.weighJustificationAndFinalization at computed
  iterate 9 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  exact held.of_kept

private theorem processJustificationAndFinalization (altair : .altair ≤ fork)
    (early : fork < .izar) (held : UpgradeIndicesInside state)
    (computed : processJustificationAndFinalization state = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processJustificationAndFinalization at computed
  rw [dite_eq_left altair] at computed
  unfold processJustificationAndFinalizationAltair at computed
  split at computed
  · cases computed
    exact held
  rw [dite_eq_right fun pq : .pq ≤ fork =>
    Nat.not_le_of_lt early (Nat.le_trans (by decide) pq)] at computed
  iterate 5 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  exact held.weighJustificationAndFinalization computed

private theorem processRewardsAndPenalties (altair : .altair ≤ fork) (early : fork < .izar)
    (held : UpgradeIndicesInside state)
    (computed : processRewardsAndPenalties config state = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processRewardsAndPenalties at computed
  split at computed
  · cases computed
    exact held
  simp only [↓reduceDIte, show ¬ Fork.pq ≤ fork from fun pq =>
    Nat.not_le_of_lt early (Nat.le_trans (by decide) pq)] at computed
  iterate 3 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  refine foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_) held computed
  refine foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_) h ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp (mapError_ok_iff.mp ok)
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, raised, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, lowered⟩ := bind_ok_iff.mp ok
  exact (h.increaseBalance raised).decreaseBalance lowered

private theorem processRegistryUpdates (electra : .pectra ≤ fork)
    (held : UpgradeIndicesInside state)
    (computed : processRegistryUpdates config state = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processRegistryUpdates at computed
  rw [ite_eq_left electra] at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  refine foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_) held computed
  unfold updateRegistryEntryElectra at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    exact h.setValidatorAt (mapError_ok_iff.mp ok)
  split at ok
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    exact h.initiateValidatorExit (mapError_ok_iff.mp ok)
  split at ok
  · exact h.setValidatorAt (mapError_ok_iff.mp ok)
  · cases ok
    exact h

private theorem processSlashings (electra : .pectra ≤ fork) (held : UpgradeIndicesInside state)
    (computed : processSlashings state = .ok after) : UpgradeIndicesInside after := by
  unfold Consensus.processSlashings at computed
  iterate 3 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  rw [ite_eq_left electra] at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  refine foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_) held computed
  unfold applySlashingPenaltyElectra at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
      obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
      exact h.decreaseBalance (mapError_ok_iff.mp ok)
    · cases ok
      exact h
  · cases ok
    exact h

private theorem passPendingDeposits (altair : .altair ≤ fork) (early : fork < .izar)
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    {deposits : List PendingDeposit} :
    ∀ {state : BeaconState preset fork} {processed : Gwei} {count : Nat}
      {postponed : Array PendingDeposit} {pass}, UpgradeIndicesInside state →
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass → UpgradeIndicesInside pass.1.state := by
  induction deposits with
  | nil =>
    intro _ _ _ _ _ held computed
    unfold Consensus.passPendingDeposits at computed
    cases computed
    exact held
  | cons deposit rest more =>
    intro _ _ _ _ _ held computed
    unfold Consensus.passPendingDeposits at computed
    split at computed
    · cases computed
      exact held
    obtain ⟨⟨_, _⟩, -, computed⟩ := bind_ok_iff.mp computed
    dsimp only at computed
    split at computed
    · obtain ⟨_, applied, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, passed, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact more (held.applyPendingDeposit altair early applied) passed
    split at computed
    · obtain ⟨_, passed, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact more held passed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · cases computed
      exact held
    obtain ⟨_, applied, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, passed, computed⟩ := bind_ok_iff.mp computed
    cases computed
    exact more (held.applyPendingDeposit altair early applied) passed

private theorem passPendingConsolidations {nextEpoch : Epoch}
    {consolidations : List PendingConsolidation} :
    ∀ {state : BeaconState preset fork} {pass}, UpgradeIndicesInside state →
      passPendingConsolidations nextEpoch state consolidations = .ok pass →
        UpgradeIndicesInside pass.1 ∧ pass.1.validators = state.validators := by
  induction consolidations with
  | nil =>
    intro _ _ held computed
    unfold Consensus.passPendingConsolidations at computed
    cases computed
    exact ⟨held, rfl⟩
  | cons consolidation rest more =>
    intro _ _ held computed
    unfold Consensus.passPendingConsolidations at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · obtain ⟨⟨_, _⟩, passed, computed⟩ := bind_ok_iff.mp computed
      cases computed
      have kept := more held passed
      exact kept
    split at computed
    · cases computed
      exact ⟨held, rfl⟩
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, lowered, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, raised, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨_, _⟩, passed, computed⟩ := bind_ok_iff.mp computed
    cases computed
    have kept := more ((held.decreaseBalance (mapError_ok_iff.mp lowered)).increaseBalance
      (mapError_ok_iff.mp raised)) passed
    exact ⟨kept.1, kept.2.trans ((increaseBalance_validators (mapError_ok_iff.mp raised)).trans
      (decreaseBalance_validators (mapError_ok_iff.mp lowered)))⟩

private theorem processPendingBalances (electra : .pectra ≤ fork) (early : fork < .izar)
    (held : UpgradeIndicesInside state)
    (computed : processPendingBalances config checks state = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.processPendingBalances at computed
  rw [dite_eq_left electra] at computed
  obtain ⟨middle, deposited, consolidated⟩ := bind_ok_iff.mp computed
  have notPq : ¬.pq ≤ fork := fun pq =>
    absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) (Nat.not_le_of_lt early)
  unfold processPendingDepositsAtFork at deposited
  rw [ite_eq_right notPq] at deposited
  unfold processPendingDeposits at deposited
  iterate 4 obtain ⟨_, -, deposited⟩ := bind_ok_iff.mp deposited
  obtain ⟨_, passed, deposited⟩ := bind_ok_iff.mp deposited
  have one := held.passPendingDeposits (Nat.le_trans (by decide) electra) early passed
  have two : UpgradeIndicesInside middle := by
    keeps_lists one deposited
  unfold processPendingConsolidations at consolidated
  obtain ⟨_, -, consolidated⟩ := bind_ok_iff.mp consolidated
  obtain ⟨⟨_, _⟩, passed, consolidated⟩ := bind_ok_iff.mp consolidated
  cases consolidated
  -- The queue keeps the consolidations that the pass did not read.
  have ⟨paid, validators⟩ := two.passPendingConsolidations passed
  refine ⟨paid.partials, paid.payments, paid.registrations, fun _ entry member => ?_, paid.locked⟩
  have old := two.consolidations electra entry (by
    simp only [Array.mem_def, Array.toList_extract, List.extract_eq_take_drop] at member ⊢
    exact List.mem_of_mem_drop (List.mem_of_mem_take member))
  dsimp only at validators ⊢
  rwa [validators]

/-- The payments of an epoch move down or empty. -/
private theorem processBuilderPendingPayments {gloas : .glamsterdam ≤ fork}
    (held : UpgradeIndicesInside state)
    (computed : processBuilderPendingPayments state gloas = .ok after) :
    UpgradeIndicesInside after := by
  have payments := (processBuilderPendingPayments_spec computed).choose_spec.2.2
  rw [processBuilderPendingPayments_eq computed]
  refine ⟨held.partials, fun _ payment member nonzero => ?_, held.registrations,
    held.consolidations, held.locked⟩
  change payment ∈ (after.builderPendingPayments gloas).elements.toArray at member
  rw [payments] at member
  obtain ⟨position, inside, rfl⟩ := Vector.mem_iff_getElem.mp
    ((Vector.mem_toArray_iff _ _).mp member)
  by_cases first : position < preset.SLOTS_PER_EPOCH.toNat
  · have moved := getElem_shiftPayments_early (state.builderPendingPayments gloas) first
    change (shiftPayments _).elements[position] = _ at moved
    rw [moved] at nonzero ⊢
    exact held.payments gloas _ ((Vector.mem_toArray_iff _ _).mpr (Vector.getElem_mem _)) nonzero
  · have empty := getElem_shiftPayments_late (state.builderPendingPayments gloas)
      (Nat.le_of_not_lt first) inside
    change (shiftPayments _).elements[position] = _ at empty
    rw [empty] at nonzero
    exact absurd rfl nonzero

private theorem processEffectiveBalanceUpdates (held : UpgradeIndicesInside state)
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    UpgradeIndicesInside after := by
  refine foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_) held computed
  unfold updateEffectiveBalance at ok
  iterate 3 obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  exact h.setValidatorAt (mapError_ok_iff.mp ok)

private theorem processEpoch (electra : .pectra ≤ fork) (early : fork < .izar)
    (held : UpgradeIndicesInside state)
    (computed : processEpoch config checks state = .ok after) : UpgradeIndicesInside after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have before : ¬ Fork.pq ≤ fork := fun pq =>
    Nat.not_le_of_lt early (Nat.le_trans (by decide) pq)
  unfold Consensus.processEpoch at computed
  rw [dite_eq_left altair] at computed
  unfold processEpochAltair at computed
  obtain ⟨_, justified, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨scored, scoredOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, rewarded, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, registered, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, slashed, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨voted, votedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, balanced, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨paid, paidOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, effective, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨cleared, clearedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨mixed, mixedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [capella, early, before, ↓reduceDIte] at computed
  obtain ⟨summed, summedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨synced, syncedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨looked, lookedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, same, computed⟩ := bind_ok_iff.mp computed
  cases same
  have h1 := held.processJustificationAndFinalization altair early justified
  have h2 : UpgradeIndicesInside scored := by
    unfold processInactivityUpdates at scoredOk
    keeps_lists h1 scoredOk
  have h3 := ((h2.processRewardsAndPenalties altair early rewarded).processRegistryUpdates electra
    registered).processSlashings electra slashed
  have h4 : UpgradeIndicesInside voted := by
    unfold processEth1DataReset at votedOk
    keeps_lists h3 votedOk
  have h5 := h4.processPendingBalances electra early balanced
  have h6 : UpgradeIndicesInside paid := by
    split at paidOk
    · exact h5.processBuilderPendingPayments (mapError_ok_iff.mp paidOk)
    · cases paidOk
      exact h5
  have h7 := h6.processEffectiveBalanceUpdates effective
  have h8 : UpgradeIndicesInside cleared := by
    unfold processSlashingsReset at clearedOk
    keeps_lists h7 clearedOk
  have h9 : UpgradeIndicesInside mixed := by
    unfold processRandaoMixesReset at mixedOk
    keeps_lists h8 mixedOk
  have h10 : UpgradeIndicesInside summed := by
    unfold processHistoricalSummariesUpdate at summedOk
    keeps_lists h9 summedOk
  have h11 : UpgradeIndicesInside (processParticipationFlagUpdates summed altair) := h10.of_kept
  have h12 : UpgradeIndicesInside synced := by
    unfold processSyncCommitteeUpdates at syncedOk
    keeps_lists h11 syncedOk
  have h13 : UpgradeIndicesInside looked := by
    split at lookedOk
    · have moved := mapError_ok_iff.mp lookedOk
      unfold processProposerLookahead at moved
      keeps_lists h12 moved
    · cases lookedOk
      exact h12
  split at computed
  · have moved := mapError_ok_iff.mp computed
    unfold processPtcWindow at moved
    keeps_lists h13 moved
  · cases computed
    exact h13

/-- Before Izar a slot keeps the indices inside, with the epoch transition that it may end. -/
theorem advanceSlot (early : fork < .izar) (held : UpgradeIndicesInside state)
    (computed : advanceSlot config checks state = .ok after) : UpgradeIndicesInside after := by
  by_cases electra : .pectra ≤ fork
  case neg => exact of_lt_electra (Nat.lt_of_not_le electra)
  unfold Consensus.advanceSlot at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨cached, cachedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨epoched, epochedOk, computed⟩ := bind_ok_iff.mp computed
  cases computed
  have one : UpgradeIndicesInside cached := by
    unfold processSlot processNextPayloadAvailability at cachedOk
    iterate 4 obtain ⟨_, -, cachedOk⟩ := bind_ok_iff.mp cachedOk
    dsimp only at cachedOk
    split at cachedOk
    · have cleared := mapError_ok_iff.mp cachedOk
      unfold unsetNextPayloadAvailability at cleared
      obtain ⟨_, -, cleared⟩ := bind_ok_iff.mp cleared
      obtain ⟨_, -, cleared⟩ := bind_ok_iff.mp cleared
      cases cleared
      exact held.of_kept
    · cases cachedOk
      exact held.of_kept
  suffices UpgradeIndicesInside epoched from this.of_kept
  unfold processEpochIfLastSlot at epochedOk
  split at epochedOk
  · exact one.processEpoch electra early epochedOk
  · cases epochedOk
    exact one

/-! ## Upgrades -/

/-- The upgrade to Electra starts with empty queues, and its two folds fill only the deposits. -/
private theorem upgradeToElectra {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok post) :
    UpgradeIndicesInside post := by
  unfold Consensus.upgradeToElectra at computed
  iterate 4 obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, queued, computed⟩ := bind_ok_iff.mp computed
  refine foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_)
    (foldlM_ok_invariant UpgradeIndicesInside (fun _ _ _ h ok => ?_)
      ⟨fun _ _ member => ?_, fun late => absurd late (by decide),
        fun late => absurd late.1 (by decide), fun _ _ member => ?_, fun _ _ => ?_⟩ queued) computed
  · unfold queueCompoundingExcess at ok
    repeat' split at ok
    · exact h.queueExcessActiveBalance (mapError_ok_iff.mp ok)
    all_goals
      cases ok
      exact h
  · unfold queuePreActivation at ok
    iterate 3 obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨_, emptied, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨_, written, ok⟩ := bind_ok_iff.mp ok
    cases ok
    exact ((h.setBalance (mapError_ok_iff.mp emptied)).setValidator
      (mapError_ok_iff.mp written)).of_kept
  · simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member
  · simp [carryFields, show ¬ Fork.pectra ≤ .dencun by decide] at member
  · simp [queuedPartialSum, carryFields, show ¬ Fork.pectra ≤ .dencun by decide]

/-- The upgrade to Gloas carries the two queues, and starts with payments of no bid. -/
private theorem upgradeToGloas {pre : BeaconState preset .fusaka}
    {post : BeaconState preset .glamsterdam} (held : UpgradeIndicesInside pre)
    (computed : upgradeToGloas config checks pre = .ok post) : UpgradeIndicesInside post := by
  unfold Consensus.upgradeToGloas at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨joined, _⟩, onboarded, computed⟩ := bind_ok_iff.mp computed
  cases computed
  rw [← Array.foldlM_toList] at onboarded
  suffices UpgradeIndicesInside joined from this.of_kept
  refine foldlM_ok_invariant (fun step => UpgradeIndicesInside step.1) ?_ ?_ onboarded
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ h ok
    unfold onboardDeposit at ok
    dsimp only at ok
    split at ok
    · cases ok
      exact h
    split at ok
    · obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
      obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
      cases ok
      exact h.putBuilder
    obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · obtain ⟨_, added, ok⟩ := bind_ok_iff.mp ok
      cases ok
      exact h.addBuilderToRegistry added
    split at ok
    · cases ok
      exact h
    obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    split at ok <;>
    · cases ok
      exact h
  · refine ⟨fun _ entry member => ?_, fun _ payment member nonzero => ?_,
      fun late => absurd late.1 (by decide), fun _ entry member => ?_,
      fun _ index => held.locked (by decide) index⟩
    · have inside := held.partials (by decide) entry member
      simpa [upgradeGloasFields, carryRooted] using inside
    · have empty : payment = .empty := (by simpa [upgradeGloasFields] using member : _ ∧ _).2
      rw [empty] at nonzero
      exact absurd rfl nonzero
    · have inside := held.consolidations (by decide) entry member
      simpa [upgradeGloasFields, carryRooted] using inside

/-- The upgrade to Fulu carries the registry and the two queues. -/
private theorem upgradeToFulu {pre : BeaconState preset .pectra} {post : BeaconState preset .fusaka}
    (held : UpgradeIndicesInside pre) (computed : upgradeToFulu config pre = .ok post) :
    UpgradeIndicesInside post := by
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  refine ⟨fun _ entry member => ?_, fun late => absurd late (by decide),
    fun late => absurd late.1 (by decide), fun _ entry member => ?_, fun _ index => ?_⟩
  · have inside := held.partials (by decide) entry
      (by simpa [carryFields, carryList, show Fork.pectra ≤ .pectra by decide] using member)
    simpa [carryFields, carryRooted] using inside
  · have inside := held.consolidations (by decide) entry
      (by simpa [carryFields, carryList, show Fork.pectra ≤ .pectra by decide] using member)
    simpa [carryFields, carryRooted] using inside
  · simpa [queuedPartialSum, carryFields, carryList, show Fork.pectra ≤ .pectra by decide] using
      held.locked (by decide) index

/-- The upgrade to Heze carries the lists and starts with no registration. -/
private theorem upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (held : UpgradeIndicesInside pre)
    (computed : upgradeToHeze config pre = .ok post) : UpgradeIndicesInside post := by
  cases computed
  refine ⟨fun _ entry member => ?_,
    fun _ payment member => held.payments (by decide) payment member,
    fun _ _ member => absurd member (Array.not_mem_empty _), fun _ entry member => ?_,
    fun _ index => held.locked (by decide) index⟩
  · have inside := held.partials (by decide) entry member
    simpa [upgradeHezeFields, carryRooted] using inside
  · have inside := held.consolidations (by decide) entry member
    simpa [upgradeHezeFields, carryRooted] using inside

/-- Each upgrade to a fork before Izar keeps the indices inside. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (early : post.val.fork < .izar) (held : UpgradeIndicesInside pre.state)
    (computed : upgradeNext config checks pre = .ok post) :
    UpgradeIndicesInside post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case phase0 =>
    obtain ⟨_, -, rfl⟩ := computed
    exact of_lt_electra (show Fork.altair < .pectra by decide)
  case altair =>
    subst computed
    exact of_lt_electra (show Fork.bellatrix < .pectra by decide)
  case bellatrix =>
    subst computed
    exact of_lt_electra (show Fork.shapella < .pectra by decide)
  case shapella =>
    subst computed
    exact of_lt_electra (show Fork.dencun < .pectra by decide)
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToElectra upgraded
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToFulu held upgraded
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToGloas held upgraded
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToHeze held upgraded
  case hegota =>
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (show ¬ Fork.pq < .izar by decide)

/-- The upgrades due at a slot keep the indices inside, when they end before Izar. -/
theorem processUpgrades {forked reached : ForkedBeaconState preset}
    (held : forked.fork < .izar → UpgradeIndicesInside forked.state)
    (computed : processUpgrades config checks forked = .ok reached) (early : reached.fork < .izar) :
    UpgradeIndicesInside reached.state := by
  fun_induction Consensus.processUpgrades config checks forked with
  | case1 forked _ more =>
    obtain ⟨next, upgraded, rest⟩ := bind_ok_iff.mp computed
    exact more next (fun before =>
      upgradeNext before (held (Nat.lt_trans next.property before)) upgraded) rest
  | case2 =>
    cases computed
    exact held early

/-- One slot keeps the indices inside, with its upgrades, when it ends before Izar. -/
theorem advanceSlotAcross {forked reached : ForkedBeaconState preset}
    (held : forked.fork < .izar → UpgradeIndicesInside forked.state)
    (computed : advanceSlotAcross config checks forked = .ok reached)
    (early : reached.fork < .izar) : UpgradeIndicesInside reached.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  exact processUpgrades (forked := ⟨forked.fork, advanced⟩)
    (fun before => advanceSlot before (held before) advancedOk) upgraded early

/-- Before Izar a signed block keeps the indices inside. -/
theorem applySignedBlock (early : fork < .izar) {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (held : UpgradeIndicesInside state)
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    UpgradeIndicesInside after := by
  unfold Consensus.applySignedBlock at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, processed, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  exact held.processBlock early processed

end UpgradeIndicesInside

/-! ## The state before the upgrade to Izar -/

/-- **On a chain from Phase 0, the state before the upgrade to Izar has its indices inside.**

Draft: the premises spell out the steps of a run and of the upgrades due at a slot. -/
theorem upgradeIndicesInside_of_steps {g x : ForkedBeaconState preset}
    -- A genesis state is at Phase 0.
    (phase0 : g.fork = .phase0)
    -- Each step is a slot with its upgrades, or a signed block.
    (run : Relation.ReflTransGen (fun y z : ForkedBeaconState preset =>
      Consensus.advanceSlotAcross config checks y = .ok z ∨
        ∃ (fork : Fork) (before after : BeaconState preset fork)
          (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
          (validateResult : Bool), y = ⟨fork, before⟩ ∧ z = ⟨fork, after⟩ ∧
            applySignedBlock config checks engine before signed validateResult = .ok after) g x)
    -- The next slot runs, before the upgrades due at the slot that it reaches.
    {advanced : BeaconState preset x.fork}
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    -- The upgrades due then lead to the Heze state.
    {pre : BeaconState preset .hegota}
    (passed : Relation.ReflTransGen (fun y z : ForkedBeaconState preset =>
      upgradeDue config y = true ∧ ∃ next, upgradeNext config checks y = .ok next ∧ next.val = z)
      ⟨x.fork, advanced⟩ ⟨.hegota, pre⟩) :
    UpgradeIndicesInside pre := by
  have reached : x.fork < .izar → UpgradeIndicesInside x.state := by
    clear passed advancedOk advanced
    induction run with
    | refl => exact fun _ => .of_lt_electra (by rw [phase0]; decide)
    | tail _ step more =>
      rcases step with slot | ⟨_, _, _, _, _, _, rfl, rfl, block⟩
      · exact .advanceSlotAcross more slot
      · exact fun early => (more early).applySignedBlock early block
  generalize last : (⟨.hegota, pre⟩ : ForkedBeaconState preset) = z at passed
  have upgraded : z.fork < .izar → UpgradeIndicesInside z.state := by
    clear last
    induction passed with
    | refl => exact fun early => (reached early).advanceSlot early advancedOk
    | tail _ step more =>
      obtain ⟨-, next, computed, rfl⟩ := step
      exact fun early => .upgradeNext early (more (Nat.lt_trans next.property early)) computed
  subst last
  exact upgraded (show Fork.hegota < .izar by decide)

end EthLib.Consensus
