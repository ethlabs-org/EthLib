module

public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.StakeFall.Floor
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

/-- The queued amount for one validator that is withdrawable by the cutoff. -/
def dueAmount (cutoff : Nat) (v : ValidatorIndex) (entries : List PendingPartialWithdrawal) :
    Nat :=
  ((entries.filter fun w => w.validatorIndex = v ∧ w.withdrawableEpoch.toNat ≤ cutoff).map
    (·.amount.toNat)).sum

private theorem dueAmount_append (cutoff : Nat) (v : ValidatorIndex)
    (a b : List PendingPartialWithdrawal) :
    dueAmount cutoff v (a ++ b) = dueAmount cutoff v a + dueAmount cutoff v b := by
  simp [dueAmount]

private theorem read_net {fork : Fork} {s : BeaconState preset fork} {electra : .pectra ≤ fork}
    {partials : Array Withdrawal} {count : Nat}
    (computed : queueRead s electra = .ok (partials, count))
    (cutoff : Nat) (within : (getCurrentEpoch s).toNat ≤ cutoff) (v : ValidatorIndex) :
    withdrawnFrom partials v +
        dueAmount cutoff v ((s.pendingPartialWithdrawals electra).data.toList.drop count) ≤
      dueAmount cutoff v (s.pendingPartialWithdrawals electra).data.toList := by
  obtain ⟨pay, bounded, _, entries, sums⟩ := queueRead_ledger computed
  have taken : withdrawnFrom partials v ≤
      dueAmount cutoff v ((s.pendingPartialWithdrawals electra).data.toList.take count) := by
    rw [sums v, Finset.sum_filter, dueAmount, sum_filter_map_eq_sum_range]
    rw [List.length_take, Nat.min_eq_left bounded]
    apply Finset.sum_le_sum
    intro j member
    have small := Finset.mem_range.mp member
    obtain ⟨w, found, cap, due⟩ := entries j small
    rw [List.getElem?_take, ite_eq_left small, found]
    simp only [Option.map_some, Option.some.injEq, Option.filter_some]
    by_cases positive : 0 < pay j
    · have epoch := UInt64.le_iff_toNat_le.mp (due positive)
      have before : w.withdrawableEpoch.toNat ≤ cutoff := by omega
      by_cases named : w.validatorIndex = v
      · simpa [named, before] using cap
      · simp [named]
    · have zero : pay j = 0 := by omega
      simp [zero]
  have split := dueAmount_append cutoff v
    ((s.pendingPartialWithdrawals electra).data.toList.take count)
    ((s.pendingPartialWithdrawals electra).data.toList.drop count)
  rw [List.take_append_drop] at split
  omega

private def Inherited (cutoff : Nat) {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork,
    ((t.pendingPartialWithdrawals electra).data.toList.filter
      (fun w => w.withdrawableEpoch.toNat ≤ cutoff)).Sublist
        ((s.pendingPartialWithdrawals electra).data.toList.filter
          (fun w => w.withdrawableEpoch.toNat ≤ cutoff))

private theorem Inherited.refl (cutoff : Nat) {fork : Fork} (s : BeaconState preset fork) :
    Inherited cutoff s s := fun _ => List.Sublist.refl _

private theorem Inherited.trans {cutoff : Nat} {fork : Fork} {s t u : BeaconState preset fork}
    (one : Inherited cutoff s t) (two : Inherited cutoff t u) : Inherited cutoff s u :=
  fun e => (two e).trans (one e)

private theorem Inherited.of_same {cutoff : Nat} {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) : Inherited cutoff s t := by
  intro e
  rw [same e]

private theorem Inherited.amount_le {cutoff : Nat} {fork : Fork} {s t : BeaconState preset fork}
    (kept : Inherited cutoff s t) (e : .pectra ≤ fork) (v : ValidatorIndex) :
    dueAmount cutoff v (t.pendingPartialWithdrawals e).data.toList ≤
      dueAmount cutoff v (s.pendingPartialWithdrawals e).data.toList := by
  have selected := (kept e).filter (fun w => w.validatorIndex = v)
  have bounded := (selected.map (·.amount.toNat)).sum_le_sum (fun _ _ => Nat.zero_le _)
  simpa [dueAmount, List.filter_filter, Bool.and_comm] using bounded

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
    intro cutoff short e
    have late : ¬ withdrawable.toNat ≤ cutoff := by dsimp only at sum; omega
    simp [appendWithinLimit_data appended, Array.toList_push, queue, late]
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

private theorem execution_queue {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ partials count, queueRead s electra = .ok (partials, count) ∧
      (t.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList.drop count := by
  rcases blockExecution_departureQueues electra ok with
    ⟨full, expected, expectedOk, frame⟩ | ⟨gloas, empty, frame⟩
  · obtain ⟨prior, partials, start, next, partialsOk, read⟩ :=
      getExpectedWithdrawals_partials electra expectedOk
    refine ⟨partials, expected.processedPartialWithdrawalsCount.toNat, ?_, ?_⟩
    · unfold queueRead
      rcases read with ⟨early, rfl, rfl⟩ | ⟨gloas, count, builtOk⟩
      · simp only [show ¬ Fork.glamsterdam ≤ fork from Nat.not_le_of_lt early, ↓reduceDIte,
          partialsOk, bind, Except.bind, pure, Except.pure]
      · simp only [gloas, ↓reduceDIte, full gloas, ↓reduceIte, builtOk, partialsOk, bind,
          Except.bind, pure, Except.pure]
    · rw [← updatePendingPartialWithdrawals_toList s electra]
      exact congrArg (·.2.2.2.2.toList) frame
  · refine ⟨#[], 0, ?_, ?_⟩
    · simp only [queueRead, gloas, ↓reduceDIte, empty, Bool.false_eq_true, ↓reduceIte, pure,
        Except.pure]
    · rw [List.drop_zero]
      exact congrArg (·.2.2.2.2.toList) frame

private theorem block {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {engine : ExecutionEngine preset fork}
    {body : BeaconBlock preset fork} (ok : processBlock config checks engine s body = .ok t)
    (cutoff : Nat) (short : cutoff < (getCurrentEpoch s).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    Inherited cutoff s t ∧ ∀ v, (getCurrentEpoch s).toNat ≤ cutoff →
      blockQueuePaid (config := config) (checks := checks) s body v +
        dueAmount cutoff v (t.pendingPartialWithdrawals electra).data.toList ≤
          dueAmount cutoff v (s.pendingPartialWithdrawals electra).data.toList := by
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
  obtain ⟨partials, count, read, consumed⟩ := execution_queue electra
    (run.executedOk (Nat.le_trans (by decide) electra))
  have executed : Inherited cutoff run.headed run.executed := by
    intro e
    rw [consumed]
    exact List.Sublist.filter _ (List.drop_sublist _ _)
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
  have after := (Inherited.of_same voted).trans (ops.trans (Inherited.of_same tail))
  refine ⟨parent.trans (head.trans (executed.trans after)), ?_⟩
  intro v within
  have parentSlot : run.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact (frame_processParentExecutionPayload (run.parentedOk gloas)).slot
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
  have epoch : getCurrentEpoch run.headed = getCurrentEpoch s := by
    rw [headedEq]
    simp only [getCurrentEpoch, parentSlot]
  have paid : (if gloas : .glamsterdam ≤ fork then
      processParentExecutionPayload config checks s gloas body.body
    else pure s) = .ok run.parented := by
    split
    · exact run.parentedOk _
    · rename_i gloas
      rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      rfl
  have source : withdrawalState (config := config) (checks := checks) s body =
      .ok run.headed := by
    simp only [withdrawalState, paid, bind, Except.bind, run.headedOk]
  have payment : blockQueuePaid (config := config) (checks := checks) s body v =
      withdrawnFrom partials v := by
    simp only [blockQueuePaid, electra, ↓reduceDIte, source, queuePaidAt, read, Except.map,
      Except.toOption, Option.getD_some]
  have step := read_net read cutoff (by simpa only [epoch] using within) v
  have before := (parent.trans head).amount_le electra v
  have later := after.amount_le electra v
  rw [consumed] at later
  rw [payment]
  omega

/-- From PQ, a block's replay records exactly what the queue pays at its withdrawals pass.

That pass runs on the state after the parent payload and the header, which `withdrawalState` gives.

Every other pass of the block records a source that pays nothing from the queue. -/
private theorem gloasBlock_partialPaid {fork : Fork} (pq : .pq ≤ fork)
    {gloas : .glamsterdam ≤ fork} {engine : ExecutionEngine preset fork}
    {s headed : BeaconState preset fork} {block : BeaconBlock preset fork}
    {post : DirectSafety.BalanceReplay preset fork}
    (replayed : DirectSafety.gloasBlockBalanceReplay (config := config) (checks := checks) gloas
      engine s block = .ok post)
    (stateOk : withdrawalState (config := config) (checks := checks) s block = .ok headed)
    (i : ℕ) :
    (post.2.map (StakeFall.partialPaid i)).sum = queuePaidOf headed (UInt64.ofNat i) := by
  simp only [withdrawalState, gloas, ↓reduceDIte, bind_ok_iff] at stateOk
  obtain ⟨parented, parentedOk, headerOk⟩ := stateOk
  simp only [DirectSafety.gloasBlockBalanceReplay, bind_ok_iff] at replayed
  obtain ⟨paid, paidOk, headedR, headedOk, executed, executedOk, revealed, revealedOk, voted,
    votedOk, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, rest⟩ := replayed
  let S : DirectSafety.BalanceReplay preset fork → ℕ := fun r =>
    (r.2.map (StakeFall.partialPaid i)).sum
  -- The parent payload records only excess events, which the queue does not pay.
  obtain ⟨parentEvents, parentReplay⟩ :=
    DirectSafety.parentBalanceReplay_result (config := config) (checks := checks) parentedOk []
  have parentFree : (parentEvents.map (StakeFall.partialPaid i)).sum = 0 := by
    refine List.sum_eq_zero fun n mem => ?_
    obtain ⟨e, member, rfl⟩ := List.mem_map.mp mem
    rcases DirectSafety.parentBalanceReplay_sources parentReplay e member with old | excess
    · simp at old
    · simp [StakeFall.partialPaid, excess]
  have paidEq := Except.ok.inj (parentReplay.symm.trans paidOk)
  subst paidEq
  -- The header carries the events, and the withdrawals pass records one event at its input.
  simp only [DirectSafety.carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at headedOk
  obtain ⟨headed', headed'Ok, rfl⟩ := headedOk
  have headedEq := Except.ok.inj (headed'Ok.symm.trans headerOk)
  subst headedEq
  simp only [DirectSafety.recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at executedOk
  obtain ⟨_, -, _, -, executedEq⟩ := executedOk
  have executedSum : S executed = queuePaidOf headed' (UInt64.ofNat i) := by
    simp [S, ← executedEq, List.map_append, parentFree, StakeFall.partialPaid]
  -- Every later pass keeps the sum.
  have carry : ∀ {action : BeaconState preset fork →
      Except TransitionError (BeaconState preset fork)}
      {a b : DirectSafety.BalanceReplay preset fork},
      DirectSafety.carryBalance action a = .ok b → S b = S a := by
    intro action a b ok
    simp only [DirectSafety.carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    rfl
  have record : ∀ {source : DirectSafety.BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (ℕ × ℕ)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      {a b : DirectSafety.BalanceReplay preset fork}, source ≠ .withdrawals →
      DirectSafety.recordBalance source limits action a = .ok b → S b = S a := by
    intro source limits action a b other ok
    simp only [DirectSafety.recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    simp [S, List.map_append, StakeFall.partialPaid, other]
  have revealedSum := (carry revealedOk).trans executedSum
  have votedSum : S voted = queuePaidOf headed' (UInt64.ofNat i) := by
    split at votedOk
    · exact (carry votedOk).trans revealedSum
    · simp only [pure, Except.pure, Except.ok.injEq] at votedOk
      exact votedOk ▸ revealedSum
  have proposedSum : S proposed = queuePaidOf headed' (UInt64.ofNat i) :=
    foldlM_ok_invariant (fun r => S r = queuePaidOf headed' (UInt64.ofNat i))
      (fun _ _ _ prior ok => (record (by decide) ok).trans prior) votedSum proposedOk
  have slashedSum : S slashed = queuePaidOf headed' (UInt64.ofNat i) :=
    foldlM_ok_invariant (fun r => S r = queuePaidOf headed' (UInt64.ofNat i))
      (fun _ _ _ prior ok => (record (by decide) ok).trans prior) proposedSum slashedOk
  have attestedSum : S attested = queuePaidOf headed' (UInt64.ofNat i) :=
    foldlM_ok_invariant (fun r => S r = queuePaidOf headed' (UInt64.ofNat i))
      (fun _ _ _ prior ok => (record (by decide) ok).trans prior) slashedSum attestedOk
  -- From PQ the block ends with its attestations.
  split at rest
  · rename_i before
    exact absurd pq (Nat.not_le.mpr (Nat.lt_of_lt_of_le before (by decide)))
  · simp only [pure, Except.pure, Except.ok.injEq] at rest
    exact rest ▸ attestedSum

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
      have sub := (PinPartialQueue.block (Nat.le_trans (by decide) middlePq)
        blockRun.processedOk cutoff middleShort).1 (Nat.le_trans (by decide) middlePq)
      exact (List.mem_filter.mp (sub.subset (List.mem_filter.mpr
        ⟨member, by simpa using due⟩))).1
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have same := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) middlePq upgraded
      subst last
      have queue := partialsSame_advanceSlot (Nat.le_trans (by decide) middlePq) advancedOk
      rwa [queue] at member

/-- The partial withdrawals paid to a validator by the blocks of a run. -/
@[no_expose] def Run.pinPartialPaid {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (v : ValidatorIndex) : Nat := runQueuePaid run v

/-- Payments plus the remaining due queue fit the origin queue within the withdrawal delay. -/
theorem Run.pinPartialPaid_net_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (cutoff : Nat)
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff) (v : ValidatorIndex) :
    run.pinPartialPaid v + PinPartialQueue.dueAmount cutoff v
        (y.state.pendingPartialWithdrawals (Nat.le_trans (by decide : Fork.pectra ≤ Fork.pq)
          (Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)))).data.toList ≤
      PinPartialQueue.dueAmount cutoff v
        (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList := by
  unfold Run.pinPartialPaid
  induction run with
  | nil => simp only [runQueuePaid, Nat.zero_add, Nat.le_refl]
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have first := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have forward := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Relation.ReflTransGen.single step.chainStep))
    have middleEnd : (getCurrentEpoch middle.state).toNat ≤ cutoff := by omega
    have middleShort : cutoff < (getCurrentEpoch middle.state).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
    have prior := ih middleEnd
    cases step with
    | block engine signed available ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have single := (PinPartialQueue.block (Nat.le_trans (by decide) middlePq)
        blockRun.processedOk cutoff middleShort).2 v middleEnd
      simp only [runQueuePaid, stepQueuePaid]
      dsimp only [ApplySignedBlockRun.result] at *
      omega
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have same := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) middlePq upgraded
      subst last
      have queue := partialsSame_advanceSlot (Nat.le_trans (by decide) middlePq) advancedOk
      dsimp only at *
      rw [queue (Nat.le_trans (by decide) middlePq)]
      simpa only [runQueuePaid, stepQueuePaid, Nat.add_zero] using prior

/-- A PQ run pays at most the entries due in its origin queue within the withdrawal delay. -/
theorem Run.pinPartialPaid_le_due_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (cutoff : Nat)
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff) (v : ValidatorIndex) :
    run.pinPartialPaid v ≤ PinPartialQueue.dueAmount cutoff v
      (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList :=
  Nat.le_of_add_right_le (run.pinPartialPaid_net_of_pq pq cutoff short endpoint v)

/-- **From PQ, a run inside one epoch records at most `Run.pinPartialPaid` in queue payments.**

A block records what the queue pays at its withdrawals pass, which is what the run counts.

A slot inside the epoch records only fork-upgrade events, which the queue does not pay. -/
theorem Run.partialPaid_le_pinPartialPaid_of_same_epoch {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (high : ℕ)
    {events : List (DirectSafety.BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events) (i : ℕ) :
    (events.map (StakeFall.partialPaid i)).sum ≤ run.pinPartialPaid (UInt64.ofNat i) := by
  unfold Run.pinPartialPaid
  induction run generalizing events with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    simp [← replayed]
  | @snoc middle last pre step ih =>
    have midEpoch : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (same ▸ step.chainStep.currentEpoch_le)
        (currentEpoch_le_of_chainSteps pre.chainSteps)
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    -- The step records at most what the run counts for it.
    have stepBound : ∀ stepEvents, step.balanceEvents = .ok stepEvents →
        (stepEvents.map (StakeFall.partialPaid i)).sum ≤ stepQueuePaid step (UInt64.ofNat i) := by
      cases step with
      | block engine signed due ok =>
        rename_i f s t
        intro stepEvents stepOk
        have gloas : Fork.glamsterdam ≤ f := Nat.le_trans (by decide) middlePq
        have replay := Step.balanceEvents_block_gloas gloas stepOk
        obtain ⟨applied, -⟩ := applySignedBlock_steps ok
        obtain ⟨_, _, started, -, -, -⟩ := processBlock_operationsInput applied.processedOk
        obtain ⟨blockRun, -⟩ := started.exists_run
        have stateOk : withdrawalState (config := config) (checks := checks) s signed.message =
            .ok blockRun.headed := by
          simp only [withdrawalState, gloas, ↓reduceDIte, blockRun.parentedOk gloas, bind,
            Except.bind, blockRun.headedOk]
        have electra : Fork.pectra ≤ f := Nat.le_trans (by decide) middlePq
        rw [PinPartialQueue.gloasBlock_partialPaid middlePq replay stateOk i]
        simp only [stepQueuePaid, blockQueuePaid, queuePaidOf, electra, ↓reduceDIte, stateOk,
          Except.map, Except.toOption, Option.getD_some, Nat.le_refl]
      | slot ok =>
        intro stepEvents stepOk
        obtain ⟨_, _, crossings, -, -, -, crossingOk, kept | boundary⟩ :=
          Step.balanceEvents_slot_any_fork ok stepOk
        · refine Nat.le_of_eq (List.sum_eq_zero fun n mem => ?_)
          obtain ⟨e, member, rfl⟩ := List.mem_map.mp mem
          have crossed := DirectSafety.upgradeBalanceReplay_crossing crossingOk e
            (kept.2 ▸ member)
          simp [StakeFall.partialPaid, crossed]
        · -- The slot after the step is in the same epoch, so it does not start one.
          exfalso
          obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, next, sum, -, last', -⟩ := boundary
          have atNat := congrArg UInt64.toNat last'
          simp only [UInt64.toNat_mod, UInt64.toNat_zero, sum] at atNat
          have eq := congrArg UInt64.toNat (same.trans midEpoch.symm)
          simp only [getCurrentEpoch_toNat] at eq
          have succ := (advanceSlotAcross_cases ok).1
          have after := Nat.mod_add_div last.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          have before := Nat.mod_add_div middle.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          rw [eq, succ] at after
          omega
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have priorBound := ih midEpoch priorOk
    simp only [runQueuePaid]
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨stepEvents, stepOk, rfl⟩ := rest
      simp only [List.map_append, List.sum_append]
      exact Nat.add_le_add priorBound (stepBound stepEvents stepOk)
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      exact rest ▸ Nat.le_add_right_of_le priorBound

/-- The queue payments of two runs in a row add up. -/
theorem Run.pinPartialPaid_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (tail : Run config checks m y) (v : ValidatorIndex) :
    (pre.append tail).pinPartialPaid v = pre.pinPartialPaid v + tail.pinPartialPaid v := by
  unfold Run.pinPartialPaid
  induction tail with
  | nil => rfl
  | snoc tail step ih =>
    simp only [Run.append, runQueuePaid, ih, Nat.add_assoc]

/-- Each queued partial withdrawal names a validator activated by the state's epoch.

A withdrawal request is accepted only from an active validator, so its entry names one. -/
def PartialsActivated {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s

/-- **A step whose queue only drops entries keeps `PartialsActivated`.**

The registry keeps each assigned activation, or lowers it to a bound below it.

The epoch does not go back. -/
theorem PartialsActivated.of_subset {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {bound : Epoch} (held : PartialsActivated s)
    (queue : ∀ et : .pectra ≤ h, ∃ es : .pectra ≤ f,
      ∀ entry ∈ (t.pendingPartialWithdrawals et).data.toList,
        entry ∈ (s.pendingPartialWithdrawals es).data.toList)
    (life : RegistryLifecycleTo bound s t) (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    PartialsActivated t := by
  intro et entry member
  obtain ⟨es, sub⟩ := queue et
  obtain ⟨v, found, assigned, early⟩ := held es entry (sub entry member)
  obtain ⟨later, laterFound, step⟩ := life.validators _ v found
  refine ⟨later, laterFound, ?_⟩
  rcases step.activationEpoch assigned with same | ⟨below, lowered⟩
  · rw [same]
    exact ⟨assigned, UInt64.le_trans early epoch⟩
  · rw [lowered]
    have far := UInt64.lt_iff_toNat_lt.mp below
    have top : v.activationEpoch.toNat ≤ FAR_FUTURE_EPOCH.toNat := by
      have := v.activationEpoch.toNat_lt
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    refine ⟨fun eq => ?_, UInt64.le_trans (UInt64.le_of_lt below) (UInt64.le_trans early epoch)⟩
    rw [eq] at far
    omega

/-- A validator allowed to request a withdrawal is activated by the state's epoch.

It is active now, and its exit is the far future, so its activation is not. -/
theorem canRequest_activated {fork : Fork} {s : BeaconState preset fork} {v : Validator}
    (allowed : canRequest config s v = .ok true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s := by
  unfold canRequest at allowed
  simp only [bind, Except.bind, pure, Except.pure] at allowed
  split at allowed
  · cases allowed
  · rename_i guard
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false,
      Decidable.not_not] at guard
    obtain ⟨active, open_⟩ := guard
    simp only [isActiveValidatorAtFork, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at active
    have below := UInt64.lt_iff_toNat_lt.mp (open_ ▸ active.2)
    refine ⟨fun far => ?_, active.1⟩
    have := UInt64.le_iff_toNat_le.mp active.1
    rw [far] at this
    omega

/-- An empty run pays nothing from the queue. -/
theorem Run.pinPartialPaid_nil {x : ForkedBeaconState preset} (v : ValidatorIndex) :
    (Run.nil : Run config checks x x).pinPartialPaid v = 0 := by
  simp [Run.pinPartialPaid, runQueuePaid]

/-- A slot step pays nothing from the queue: only blocks run the withdrawals. -/
theorem Run.pinPartialPaid_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (v : ValidatorIndex) :
    (Run.nil.snoc (Step.slot ok)).pinPartialPaid v = 0 := by
  simp [Run.pinPartialPaid, runQueuePaid, stepQueuePaid]

end EthLib.Consensus
