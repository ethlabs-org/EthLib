module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ParentPayload
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradeIzar1880Run
import EthLib.Base.Proofs.FilterM
-- The proofs use the private `sum_le_of_sublist` and the sum that the queued balance reads.
import all EthLib.Consensus.Proofs.Transition.Totality.UpgradeIzar1880Run

/-!
# Proofs: the queued partial withdrawals and the withdrawal index along a chain

What a validator has queued in partial withdrawals fits 64 bits with the least balance to activate.

This holds at every step from Gloas.

A block moves the next withdrawal index by at most the withdrawals of one payload.

[EIP-7251] adds the queue, and [EIP-4895] the index.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251
[EIP-4895]: https://eips.ethereum.org/EIPS/eip-4895
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## Steps that keep the queue and the index -/

/-- A step that keeps the pending partial withdrawals and the next withdrawal index. -/
private structure QueuesKept (state after : BeaconState preset fork) : Prop where
  partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals
  index : after.nextWithdrawalIndex = state.nextWithdrawalIndex

namespace QueuesKept

private theorem refl (state : BeaconState preset fork) : QueuesKept state state := ⟨rfl, rfl⟩

private theorem trans {first second third : BeaconState preset fork}
    (one : QueuesKept first second) (two : QueuesKept second third) : QueuesKept first third :=
  ⟨two.partials.trans one.partials, two.index.trans one.index⟩

private theorem setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : QueuesKept state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl⟩

private theorem increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : QueuesKept state after :=
  let ⟨_, set⟩ := increaseBalance_ok computed
  setBalance set

private theorem decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : QueuesKept state after :=
  let ⟨_, set⟩ := decreaseBalance_ok computed
  setBalance set

private theorem setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : QueuesKept state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact ⟨rfl, rfl⟩

private theorem setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : QueuesKept state after := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ⟨rfl, rfl⟩

private theorem initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    QueuesKept state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact refl _
  refine QueuesKept.trans ?_ (setValidator set)
  unfold exitEpochAndUpdateChurnAtFork at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    exact ⟨rfl, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    exact refl _

private theorem addValidatorToRegistry {pubkey withdrawalCredentials amount}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) : QueuesKept state after := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  exact ⟨rfl, rfl⟩

/-- The steps of an epoch other than the payments and the rotation of the flags keep both. -/
private theorem laws : EpochFrameLaws (@QueuesKept preset fork) where
  refl := refl
  trans := trans
  setValidatorAt set _ _ _ _ _ := setValidatorAt set
  increaseBalance := increaseBalance
  decreaseBalance := decreaseBalance
  initiateValidatorExit := initiateValidatorExit
  addValidatorToRegistry computed _ := addValidatorToRegistry computed
  eth1DataVotes _ _ := ⟨rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl⟩
  pendingDeposits _ _ _ := ⟨rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl⟩
  bookConsolidation _ _ _ _ _ _ _ _ _ := ⟨rfl, rfl⟩
  coreEntryBalance _ _ := ⟨rfl, rfl⟩
  attestingSets _ _ := ⟨rfl, rfl⟩

/-- From Altair, an epoch keeps both. -/
private theorem processEpoch (altair : .altair ≤ fork)
    (computed : processEpoch config checks state = .ok after) : QueuesKept state after := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨pending, paid, rooted, pendingOk, paidOk, middle, tail⟩ :=
    laws.processEpochAltair_paymentSplit computed
  obtain ⟨justified, justifiedOk, head⟩ := laws.epochBeforePayments_split pendingOk
  have first : QueuesKept state justified := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedOk
    · exact refl _
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest]⟩
  have paidKept : QueuesKept pending paid := by
    split at paidOk
    · rw [processBuilderPendingPayments_eq (liftAccessor_ok.mp paidOk)]
      exact ⟨rfl, rfl⟩
    · cases paidOk
      exact refl _
  have rotated : QueuesKept rooted (processParticipationFlagUpdates rooted altair) := ⟨rfl, rfl⟩
  exact first.trans (head.trans (paidKept.trans (middle.trans (rotated.trans tail))))

/-- From Altair, a slot keeps both. -/
private theorem advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : QueuesKept state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : QueuesKept state run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    exact ⟨rfl, rfl⟩
  have epoched : QueuesKept run.cached run.epoched := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, ok⟩ | ⟨-, same⟩
    · exact processEpoch altair ok
    · rw [same]
      exact refl _
  exact cached.trans (epoched.trans ⟨rfl, rfl⟩)

private theorem slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    QueuesKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have marked : QueuesKept run.marked { run.marked with slashings := run.slashings } := ⟨rfl, rfl⟩
  have last : QueuesKept run.whistleblowerPaid run.result := by
    unfold SlashValidatorRun.result
    split
    · exact ⟨rfl, rfl⟩
    · exact refl _
  exact (initiateValidatorExit run.exitedOk).trans <| (setValidator run.markedOk).trans <|
    marked.trans <| (decreaseBalance run.loweredOk).trans <| (increaseBalance run.raisedOk).trans <|
    (increaseBalance run.whistleblowerPaidOk).trans last

private theorem processAttestation {parentSlot : Slot} {attestation : Attestation preset fork}
    (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    QueuesKept state after := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
  rw [written]
  have participation : ∀ current updated,
      QueuesKept state (setEpochParticipation state current updated) := by
    intro current updated
    unfold setEpochParticipation
    split <;> exact ⟨rfl, rfl⟩
  exact (participation _ _).trans ((increaseBalance raisedOk).trans ⟨rfl, rfl⟩)

private theorem processSyncAggregate {during : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    QueuesKept state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine foldlM_ok_rel QueuesKept refl trans (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (increaseBalance step.raisedOk).trans (increaseBalance step.paidOk)

/-- The PQ registration requests of a payload keep both. -/
private theorem processParentPqRegistrations {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    QueuesKept state after :=
  processParentPqRegistrations_of QueuesKept refl trans (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun run => by
      obtain ⟨_, _, _, rfl, -⟩ := run.after_eq
      exact ⟨rfl, rfl⟩) computed

/-- From Gloas, the operations of a block keep both. -/
private theorem processOperations (gloas : .glamsterdam ≤ fork) {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    QueuesKept state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨ops, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [ops.result_eq_changed]
  have fold := fun {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      {items : List α} {first last : BeaconState preset fork}
      (each : ∀ s x t, step s x = .ok t → QueuesKept s t)
      (ok : items.foldlM step first = .ok last) => foldlM_ok_rel QueuesKept refl trans each ok
  exact (fold (fun _ _ _ ok => slashValidator (slashValidator_of_processProposerSlashing ok))
      ops.proposerSlashedOk).trans <|
    (fold (fun _ _ _ ok => foldlM_slashIfSlashable_rel QueuesKept refl trans
      (fun _ _ slashed => slashValidator slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) ops.attesterSlashedOk).trans <|
    (fold (fun _ _ _ ok => processAttestation altair ok) ops.attestedOk).trans <|
    (fold (fun _ _ _ ok => initiateValidatorExit (processVoluntaryExit_initiates ok))
      ops.exitedOk).trans <|
    fold (fun _ _ _ ok => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
      exact setValidator run.nextOk) ops.changedOk

end QueuesKept

/-! ## The sums of the queue -/

/-- From Electra, what each validator has queued fits 64 bits with the least balance to activate.

A partial withdrawal checks that sum, and takes at most the balance above it. -/
def PartialSumsFit (state : BeaconState preset fork) : Prop :=
  ∀ (electra : .pectra ≤ fork) (index : ValidatorIndex),
    preset.MIN_ACTIVATION_BALANCE.toNat + queuedPartialSum state electra index < 2 ^ 64

/-- A step that keeps the queue keeps its sums. -/
private theorem PartialSumsFit.of_eq (held : PartialSumsFit state)
    (same : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals) :
    PartialSumsFit after := fun electra index => by
  unfold queuedPartialSum
  rw [same]
  exact held electra index

/-- A withdrawal request queues at most the balance above what its validator has queued. -/
private theorem PartialSumsFit.processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} (held : PartialSumsFit state)
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    PartialSumsFit after := by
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
  obtain ⟨index, -, computed⟩ := bind_ok_iff.mp computed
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
    · exact held.of_eq (QueuesKept.initiateValidatorExit (mapError_ok_iff.mp computed)).partials
    · cases computed
      exact held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor, mapError_ok_iff, pure,
    Except.pure] at computed
  obtain ⟨balance, -, kept, keptOk, computed⟩ := computed
  split at computed
  case isFalse =>
    cases computed
    exact held
  rename_i requested
  simp only [bind_ok_iff, mapError_ok_iff, Except.ok.injEq] at computed
  obtain ⟨⟨_, _⟩, churned, _, -, pending, appended, rfl⟩ := computed
  obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
  intro _ other
  have before := held electra other
  unfold queuedPartialSum at before ⊢
  simp only [appendWithinLimit_data appended, Array.toList_push, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split
  case isFalse => simpa using before
  -- The entry takes at most the balance above what the validator has queued.
  rename_i same
  subst same
  have total := UpgradeIndicesInside.getPendingBalance_toNat (mapError_ok_iff.mp owedOk)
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
  change _ + (_ + (_ + 0)) < _
  omega

/-- The parent payload keeps the sums of the queue. -/
private theorem PartialSumsFit.processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} (held : PartialSumsFit state)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    PartialSumsFit after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registeredOk, -, rfl⟩
  · exact held
  have fold := fun {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      {items : List α} {first last : BeaconState preset fork}
      (each : ∀ s x t, step s x = .ok t → PartialSumsFit s → PartialSumsFit t)
      (ok : items.foldlM step first = .ok last) (start : PartialSumsFit first) =>
    foldlM_ok_invariant PartialSumsFit (fun _ _ _ kept ok => each _ _ _ ok kept) start ok
  have paid : PartialSumsFit settled := held.of_eq (by rw [settleParentPayment_eq settledOk])
  have deposited := fold (fun _ _ _ ok kept => kept.of_eq (by
    obtain ⟨_, _, rfl⟩ := processDepositRequest_fields ok; rfl)) depositsOk paid
  have withdrawn := fold (fun _ _ _ ok kept => kept.processWithdrawalRequest ok) withdrawalsOk
    deposited
  have consolidated := fold (fun _ _ _ ok kept => kept.of_eq (by
    rcases consolidationRequest_cases ok with
      rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
    · rfl
    · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
      obtain ⟨_, excess⟩ := queueExcessActiveBalance_writes run.queuedOk
      rw [SwitchToCompoundingValidatorRun.result, excess]
      exact (QueuesKept.setValidator run.switchedOk).partials
    · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
      exact (QueuesKept.setValidator run.writtenOk).partials)) consolidationsOk withdrawn
  have funded := fold (fun _ _ _ ok kept => kept.of_eq (by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl)) buildersOk consolidated
  have exited := fold (fun _ _ _ ok kept => kept.of_eq (by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok; rfl)) exitsOk funded
  exact (exited.of_eq (QueuesKept.processParentPqRegistrations registeredOk).partials).of_eq rfl

/-! ## The withdrawals of a block -/

/-- One withdrawal keeps the queue and the index. -/
private theorem QueuesKept.applyWithdrawal {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : QueuesKept state after := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · exact ⟨rfl, rfl⟩
  · exact decreaseBalance lowered

/-- The withdrawals of a block keep the sums, since they only drop entries of the queue. -/
private theorem PartialSumsFit.processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (held : PartialSumsFit state)
    (computed : processWithdrawals state capella payload = .ok after) : PartialSumsFit after :=
  processWithdrawals_of (fun s t => PartialSumsFit s → PartialSumsFit t) id
    (fun _ applied => applyExpectedWithdrawals_of_updates
      (fun s t => PartialSumsFit s → PartialSumsFit t) (fun _ => id)
      (fun one two kept => two (one kept))
      (fun ok kept => kept.of_eq (QueuesKept.applyWithdrawal ok).partials)
      (fun _ _ kept => kept.of_eq rfl) (fun _ _ _ kept => kept.of_eq rfl)
      (fun _ _ _ _ kept => kept.of_eq rfl) (fun _ _ kept => kept.of_eq rfl)
      (fun _ _ kept => kept.of_eq rfl)
      (fun s _ _ kept electra index => by
        refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) (kept electra index)
        simp only [queuedPartialSum, updatePendingPartialWithdrawals, Array.toList_extract,
          List.extract_eq_take_drop]
        exact UpgradeIndicesInside.sum_le_of_sublist
          (((List.take_sublist _ _).trans (List.drop_sublist _ _)).map _)) applied) computed held

/-- The withdrawals of a block move the index by at most the withdrawals of one payload. -/
private theorem nextWithdrawalIndex_processWithdrawals_le {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    (after.nextWithdrawalIndex capella).toNat ≤
      (state.nextWithdrawalIndex capella).toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
  refine processWithdrawals_of (fun s t : BeaconState preset fork =>
    (t.nextWithdrawalIndex capella).toNat ≤
      (s.nextWithdrawalIndex capella).toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    (Nat.le_add_right _ _) (fun {expected} expectedOk applied => ?_) computed
  obtain ⟨size, consecutive⟩ := getExpectedWithdrawals_run expectedOk
  unfold applyExpectedWithdrawals at applied
  simp only [bind_ok_iff] at applied
  obtain ⟨lowered, loweredOk, indexed, indexedOk, recorded, recordedOk, finished, sweptOk, last⟩ :=
    applied
  have first : lowered.nextWithdrawalIndex = state.nextWithdrawalIndex := by
    unfold applyWithdrawals at loweredOk
    rw [← Array.foldlM_toList] at loweredOk
    exact (foldlM_ok_rel QueuesKept QueuesKept.refl QueuesKept.trans
      (fun _ _ _ ok => QueuesKept.applyWithdrawal ok) loweredOk).index
  -- The index moves to one past that of the last withdrawal.
  have moved : (indexed.nextWithdrawalIndex capella).toNat ≤
      (state.nextWithdrawalIndex capella).toNat + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
    unfold updateNextWithdrawalIndex at indexedOk
    split at indexedOk
    · rename_i entry found
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at indexedOk
      obtain ⟨next, nextOk, rfl⟩ := indexedOk
      have value := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
      rw [Array.back?_eq_getElem?] at found
      obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
      have numbered := consecutive _ inside
      rw [UInt64.toNat_one] at value
      change next.toNat ≤ _
      omega
    · cases indexedOk
      rw [first]
      exact Nat.le_add_right _ _
  have third : recorded.nextWithdrawalIndex = indexed.nextWithdrawalIndex := by
    split at recordedOk
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at recordedOk
      obtain ⟨_, written, rfl⟩ := recordedOk
      obtain ⟨_, rfl⟩ := updatePayloadExpectedWithdrawals_ok written
      rfl
    · cases recordedOk
      rfl
  have fourth : finished.nextWithdrawalIndex = recorded.nextWithdrawalIndex := by
    have dropped : (if electra : .pectra ≤ fork then updatePendingPartialWithdrawals recorded
        electra expected.processedPartialWithdrawalsCount else recorded).nextWithdrawalIndex =
          recorded.nextWithdrawalIndex := by split <;> rfl
    have swept : ∀ kept : BeaconState preset fork,
        (if gloas : .glamsterdam ≤ fork then
          updateNextWithdrawalBuilderIndex kept gloas expected.processedBuildersSweepCount
        else pure kept) = .ok finished →
      finished.nextWithdrawalIndex = kept.nextWithdrawalIndex := by
      intro kept ok
      split at ok
      · unfold updateNextWithdrawalBuilderIndex at ok
        dsimp only at ok
        split at ok
        · cases ok
          rfl
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
          obtain ⟨_, _, rfl⟩ := ok
          rfl
      · cases ok
        rfl
    exact (swept _ sweptOk).trans dropped
  have fifth : after.nextWithdrawalIndex = finished.nextWithdrawalIndex :=
    EpochFrameLaws.updateNextWithdrawalValidatorIndex_of
      (R := fun s t => t.nextWithdrawalIndex = s.nextWithdrawalIndex) (fun _ _ _ => rfl) last
  rw [fifth, fourth, third]
  exact moved

/-! ## Along a chain -/

/-- From Gloas, the sums of the queue fit, and the next withdrawal index is at most `most`. -/
structure QueuesWithin (most : Nat) (forked : ForkedBeaconState preset) : Prop where
  /-- The state is at Gloas or later. -/
  gloas : .glamsterdam ≤ forked.fork
  /-- The queued partial withdrawals of each validator fit with the least balance to activate. -/
  sums : PartialSumsFit forked.state
  /-- The next withdrawal index is at most the bound. -/
  index : (forked.state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat ≤ most

/-- The upgrade to Izar keeps a part of the queue, and the next withdrawal index. -/
private theorem upgradeToIzar1880_queues {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    (post.pendingPartialWithdrawals (by decide)).data.toList.Sublist
        (pre.pendingPartialWithdrawals (by decide)).data.toList ∧
      post.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide) := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, ⟨builders, payments, withdrawals⟩, -, first, firstOk, moved, movedOk,
    partials, partialsOk, _, -, _, leftoversOk, updated, updatedOk, sets, setsOk, _, -, _, -,
    rfl⟩ := ok
  -- The consolidations of the upgrade move only balances.
  have moves : moved.nextWithdrawalIndex = first.nextWithdrawalIndex := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant
      (fun s : BeaconState preset .pq => s.nextWithdrawalIndex = first.nextWithdrawalIndex)
      ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · simp only [applyConsolidation, bind_ok_iff] at step
      obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact held
    · cases step
      exact held
  have drawn := upgradeAttestingSets_frame setsOk
  have raised := processEffectiveBalanceUpdates_frame updatedOk
  have applied := (IzarUpgrade.processLegacyDeposits_frame leftoversOk).rest
  constructor
  · have queue : sets.pendingPartialWithdrawals (by decide) =
        ⟨partials, rfl⟩ := by rw [drawn, raised, applied]
    dsimp only
    rw [queue]
    rw [← Array.toArray_toList (xs := (pre.pendingPartialWithdrawals (by decide)).data),
      List.filterM_toArray] at partialsOk
    obtain ⟨kept, keptOk, rfl⟩ := map_ok_iff.mp partialsOk
    exact sublist_of_filterM_ok keptOk
  · have index : sets.nextWithdrawalIndex = moved.nextWithdrawalIndex := by
      rw [drawn, raised, applied]
    dsimp only
    rw [index, moves]
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      rfl
    · cases firstOk

/-- An upgrade from Gloas on keeps the room of the queues. -/
private theorem QueuesWithin.upgradeNext {most : Nat} {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : QueuesWithin most pre) (computed : upgradeNext config checks pre = .ok post) :
    QueuesWithin most post.val := by
  obtain ⟨fork, state⟩ := pre
  obtain ⟨gloas, sums, index⟩ := holds
  cases fork
  -- The upgrade to Heze carries the queue and the index.
  case glamsterdam =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨show Fork.glamsterdam ≤ .hegota by decide,
      fun _ owner => sums (show Fork.pectra ≤ .glamsterdam by decide) owner, index⟩
  -- The upgrade to Izar carries the index, and keeps a part of the queue.
  case hegota =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨queue, sameIndex⟩ := upgradeToIzar1880_queues upgraded
    refine ⟨show Fork.glamsterdam ≤ .pq by decide, fun _ owner => ?_, ?_⟩
    · exact Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (UpgradeIndicesInside.sum_le_of_sublist (queue.map _)) _)
        (sums (show Fork.pectra ≤ .hegota by decide) owner)
    · dsimp only
      rw [sameIndex]
      exact index
  -- No upgrade starts at Izar's own tag or after the complete Izar state.
  case izar | pq =>
    simp only [Consensus.upgradeNext] at computed
    cases computed
  all_goals exact absurd gloas (by dsimp only; decide)

/-- One slot keeps the room of the queues, with its upgrades. -/
theorem QueuesWithin.advanceSlotAcross {most : Nat} {forked next : ForkedBeaconState preset}
    (holds : QueuesWithin most forked)
    (computed : advanceSlotAcross config checks forked = .ok next) : QueuesWithin most next := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have kept := QueuesKept.advanceSlot (Nat.le_trans (by decide) holds.gloas) advancedOk
  exact processUpgrades_induction (fun held ok => held.upgradeNext ok)
    (forked := ⟨forked.fork, advanced⟩)
    ⟨holds.gloas, holds.sums.of_eq kept.partials, by rw [kept.index]; exact holds.index⟩ upgraded

/-- A block keeps the room of the queues, with the index raised by one payload of withdrawals. -/
theorem QueuesWithin.processBlock {most : Nat} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : QueuesWithin most ⟨fork, state⟩)
    (computed : processBlock config checks engine state block = .ok after) :
    QueuesWithin (most + preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) ⟨fork, after⟩ := by
  obtain ⟨gloas, sums, index⟩ := holds
  dsimp only at gloas sums index
  obtain ⟨parented, headed, withdrawn, bidded, revealed, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, revealedOk, votedOk, kept, operatedOk, synced⟩ :=
    processBlock_gloas_ok gloas computed
  have header : QueuesKept parented headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact ⟨rfl, rfl⟩
  have moved := nextWithdrawalIndex_processWithdrawals_le withdrawnOk
  -- The steps after the withdrawals keep the queue and the index.
  have bid : QueuesKept withdrawn bidded := by
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq biddedOk
    exact ⟨rfl, rfl⟩
  have randao : QueuesKept bidded revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq revealedOk
    exact ⟨rfl, rfl⟩
  have vote : QueuesKept revealed voted := by
    by_cases before : fork < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (votedOk before)
      rw [← rest]
      exact ⟨rfl, rfl⟩
    · rw [kept (Nat.le_of_not_lt before)]
      exact .refl _
  have tail : QueuesKept operated after := by
    split at synced
    · exact .processSyncAggregate synced
    · cases synced
      exact .refl _
  have rest := bid.trans (randao.trans (vote.trans
    ((QueuesKept.processOperations gloas operatedOk).trans tail)))
  refine ⟨gloas, (((sums.processParentExecutionPayload parentOk).of_eq
    header.partials).processWithdrawals withdrawnOk).of_eq rest.partials, ?_⟩
  rw [header.index, nextWithdrawalIndex_processParentExecutionPayload parentOk] at moved
  dsimp only
  rw [rest.index]
  exact moved.trans (Nat.add_le_add_right index _)

end EthLib.Consensus
