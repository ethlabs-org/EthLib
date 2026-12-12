module

public import EthLib.Consensus.Proofs.Transition.EffectiveFall
-- Reuse the queue frames of operations that cannot append a partial withdrawal.
import all EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Requests
import Batteries.Data.UInt

/-!
# Partial withdrawals inherited within the withdrawal delay

New requests cannot add an entry due inside the short pin window.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace PinPartialQueue

private def Inherited (cutoff : Nat) {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ w ∈ (t.pendingPartialWithdrawals electra).data.toList,
    w.withdrawableEpoch.toNat ≤ cutoff → w ∈ (s.pendingPartialWithdrawals electra).data.toList

private theorem Inherited.refl (cutoff : Nat) {fork : Fork} (s : BeaconState preset fork) :
    Inherited cutoff s s := fun _ _ member _ => member

private theorem Inherited.trans {cutoff : Nat} {fork : Fork} {s t u : BeaconState preset fork}
    (one : Inherited cutoff s t) (two : Inherited cutoff t u) : Inherited cutoff s u :=
  fun e w member due => one e w (two e w member due) due

private theorem Inherited.of_same {cutoff : Nat} {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) : Inherited cutoff s t := by
  intro e w member _
  rwa [same e] at member

private def RequestsKeep {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ∀ cutoff,
    cutoff < (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
      Inherited cutoff s t

private theorem RequestsKeep.of_same {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) (slot : t.slot = s.slot) : RequestsKeep (config := config) s t :=
  ⟨slot, fun _ _ => .of_same same⟩

private theorem RequestsKeep.refl {fork : Fork} (s : BeaconState preset fork) :
    RequestsKeep (config := config) s s := .of_same (.refl _) rfl

private theorem RequestsKeep.trans {fork : Fork} {s t u : BeaconState preset fork}
    (one : RequestsKeep (config := config) s t) (two : RequestsKeep (config := config) t u) :
    RequestsKeep (config := config) s u := by
  refine ⟨two.1.trans one.1, fun cutoff short => (one.2 cutoff short).trans ?_⟩
  apply two.2 cutoff
  simpa only [getCurrentEpoch, one.1] using short

private theorem RequestsKeep.fold {fork : Fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s a t, step s a = .ok t → RequestsKeep (config := config) s t)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM step s = .ok t) : RequestsKeep (config := config) s t :=
  foldlM_ok_rel RequestsKeep RequestsKeep.refl RequestsKeep.trans keeps ok

private theorem partial_request {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    ∀ cutoff, cutoff < (getCurrentEpoch s).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → Inherited cutoff s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨balance, _, kept, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨queued, epoch⟩, called, withdrawable, delayed, pending, appended, rfl⟩ := ok
    have queue : queued.pendingPartialWithdrawals electra =
        s.pendingPartialWithdrawals electra := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    have placed := (computeExitEpochAndUpdateChurn_first called).1
    have sum := (addChecked_ok_iff.mp (mapError_ok_iff.mp delayed)).2
    intro cutoff short e w member due
    simp only [appendWithinLimit_data appended, Array.toList_push, queue,
      List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact old
    · dsimp only at sum due
      omega
  · cases ok
    exact fun cutoff _ => Inherited.refl cutoff s

private theorem withdrawal_request {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    RequestsKeep (config := config) s t := by
  refine ⟨(frame_processWithdrawalRequest ok).slot, ?_⟩
  rcases withdrawalRequest_cases ok with rfl | ⟨index, _, _, exited⟩ |
    ⟨index, v, owed, _, withdrawn⟩
  · exact fun cutoff _ => Inherited.refl cutoff _
  · exact fun _ _ => .of_same (partialsSame_initiateValidatorExit exited)
  · exact partial_request withdrawn

private theorem execution_requests {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) :
    RequestsKeep (config := config) s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := ok
  have first := RequestsKeep.fold (config := config) (fun _ _ _ called =>
    .of_same (.of_frame fun e => depositRequest_departureQueues e called)
      (frame_processDepositRequest called).slot) deposits
  have second := RequestsKeep.fold (fun _ _ _ called => withdrawal_request called) withdrawals
  have third := RequestsKeep.fold (config := config) (fun _ _ _ called =>
    .of_same (consolidationRequest_partialsSame called)
      (frame_processConsolidationRequest called).slot) consolidations
  exact first.trans (second.trans third)

private theorem operations {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : processOperations config checks s body parentSlot = .ok t) :
    RequestsKeep (config := config) s t := by
  obtain ⟨proposed, slashed, attested, proposers, slashings, attestations, rest⟩ :=
    processOperations_folds_of (RequestsKeep (config := config)) RequestsKeep.refl
      RequestsKeep.trans
      (fun called => .of_same (.of_frame fun e => deposit_departureQueues e called)
        (frame_processDeposit called).slot)
      (fun called => .of_same (partialsSame_initiateValidatorExit
        (processVoluntaryExit_initiates called)) (frame_processVoluntaryExit called).slot)
      (fun called => .of_same (.of_frame fun e => credentials_departureQueues e called)
        (frame_processBlsToExecutionChange called).slot)
      (fun called => execution_requests called) ok
  have first := RequestsKeep.fold (config := config) (fun _ _ _ called =>
    .of_same (proposerSlashing_partialsSame called)
      (frame_processProposerSlashing called).slot) proposers
  have second := RequestsKeep.fold (config := config) (fun _ _ _ called =>
    .of_same (attesterSlashing_partialsSame called)
      (frame_processAttesterSlashing called).slot) slashings
  have third := RequestsKeep.fold (config := config) (fun _ _ _ called =>
    .of_same (.of_frame fun e => attestation_departureQueues e called)
      (frame_processAttestation called).slot) attestations
  exact first.trans (second.trans (third.trans rest))

private theorem parent_requests {fork : Fork}
    {s settled deposited withdrawn consolidated builderDeposited exited : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    (settledOk : settleParentPayment s gloas = .ok settled)
    (depositsOk : requests.deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn)
    (consolidationsOk : requests.consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok consolidated)
    (buildersOk : (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) consolidated = .ok builderDeposited)
    (exitsOk : (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited) :
    ∀ cutoff, cutoff < (getCurrentEpoch s).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → Inherited cutoff s exited := by
  have settledEq := settleParentPayment_eq settledOk
  have first : RequestsKeep (config := config) s settled :=
    .of_same (fun _ => by rw [settledEq]) (by rw [settledEq])
  have deposits := RequestsKeep.fold (config := config) (fun _ _ _ called =>
    .of_same (.of_frame fun e => depositRequest_departureQueues e called)
      (frame_processDepositRequest called).slot) depositsOk
  have withdrawals := RequestsKeep.fold (fun _ _ _ called => withdrawal_request called)
    withdrawalsOk
  have consolidations := PartialsSame.foldlM
    (fun _ _ _ called => consolidationRequest_partialsSame called) consolidationsOk
  have builders : PartialsSame consolidated builderDeposited :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders called
      exact PartialsSame.refl _) buildersOk
  have exits : PartialsSame builderDeposited exited :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders called
      exact PartialsSame.refl _) exitsOk
  exact fun cutoff short => ((first.trans (deposits.trans withdrawals)).2 cutoff short).trans
    (.of_same (consolidations.trans (builders.trans exits)))

private theorem parent_payload {fork : Fork} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    RequestsKeep (config := config) s t := by
  refine ⟨(frame_processParentExecutionPayload ok).slot, ?_⟩
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, -, settled, deposited, withdrawn, consolidated, builderDeposited, exited, _, _, bits,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩ |
    ⟨-, pq, applied⟩
  · exact fun cutoff _ => Inherited.refl cutoff _
  · exact fun cutoff short =>
      (parent_requests settledOk depositsOk withdrawalsOk consolidationsOk
        buildersOk exitsOk cutoff short).trans (.of_same fun _ => rfl)
  · obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, preregistered,
      _, requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, preregisteredOk, builderPreregisteredOk, requestedOk, -, rfl⟩ :=
      applyParentExecutionPayload_ok_of_pq pq applied
    exact fun cutoff short =>
      (parent_requests settledOk depositsOk withdrawalsOk consolidationsOk
        buildersOk exitsOk cutoff short).trans (.of_same
          ((partialsSame_parentPq preregisteredOk builderPreregisteredOk requestedOk).trans
            fun _ => rfl))

private theorem block {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlock preset fork} (ok : processBlock config checks engine s body = .ok t)
    (cutoff : Nat) (short : cutoff < (getCurrentEpoch s).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) : Inherited cutoff s t := by
  obtain ⟨_, operated, started, operatedOk, -, synced⟩ := processBlock_operationsInput ok
  have slot := (frame_operationsInput started).slot
  obtain ⟨run, rfl⟩ := started.exists_run
  have parent : Inherited cutoff s run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact (parent_payload (run.parentedOk gloas)).2 cutoff short
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _ _
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.headedOk
  have head : Inherited cutoff run.parented run.headed :=
    .of_same fun _ => by rw [headedEq]
  have executed : Inherited cutoff run.headed run.executed := by
    intro e w member _
    rcases blockExecution_departureQueues e
      (run.executedOk (Nat.le_trans (by decide) electra)) with
      ⟨full, expected, expectedOk, frame⟩ | ⟨gloas, empty, frame⟩
    · have queue := congrArg (·.2.2.2.2.toList) frame
      change (run.executed.pendingPartialWithdrawals e).data.toList =
        ((updatePendingPartialWithdrawals run.headed e
          expected.processedPartialWithdrawalsCount).pendingPartialWithdrawals e).data.toList
        at queue
      rw [updatePendingPartialWithdrawals_toList] at queue
      rw [queue] at member
      exact List.mem_of_mem_drop member
    · have queue := congrArg (·.2.2.2.2.toList) frame
      change (run.executed.pendingPartialWithdrawals e).data.toList =
        (run.headed.pendingPartialWithdrawals e).data.toList at queue
      rwa [queue] at member
  have voted : PartialsSame run.executed run.result := by
    intro e
    obtain ⟨_, revealedEq⟩ := processRandao_eq run.revealedOk
    by_cases early : fork < .hegota
    · obtain ⟨-, -, votedEq⟩ := processEth1Data_eq (run.votedOk early)
      exact (congrArg (fun u => u.pendingPartialWithdrawals e) votedEq).trans
        (by rw [revealedEq])
    · rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early), revealedEq]
  have ops := (operations operatedOk).2 cutoff (by
    simpa only [getCurrentEpoch, slot] using short)
  have tail : PartialsSame operated t := by
    intro e
    split at synced
    · obtain ⟨_, eq⟩ := processSyncAggregate_eq synced
      rw [eq]
    · cases synced
      rfl
  exact parent.trans (head.trans (executed.trans
    ((Inherited.of_same voted).trans (ops.trans (.of_same tail)))))

end PinPartialQueue

/-- From PQ, an entry due within the origin's withdrawal delay was queued at the origin. -/
theorem Run.partialsDue_subset_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (cutoff : Nat)
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ w ∈ (y.state.pendingPartialWithdrawals
      (Nat.le_trans (by decide : Fork.pectra ≤ Fork.pq)
        (Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)))).data.toList,
      w.withdrawableEpoch.toNat ≤ cutoff →
        w ∈ (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList := by
  induction run with
  | nil => exact fun _ member _ => member
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have epoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have middleShort : cutoff < (getCurrentEpoch middle.state).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
    intro w member due
    apply ih w _ due
    cases step with
    | block engine signed available ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact PinPartialQueue.block (Nat.le_trans (by decide) middlePq) blockRun.processedOk
        cutoff middleShort _ w member due
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have same := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) middlePq upgraded
      subst last
      have queue := partialsSame_advanceSlot (Nat.le_trans (by decide) middlePq) advancedOk
      rwa [queue] at member

end EthLib.Consensus
