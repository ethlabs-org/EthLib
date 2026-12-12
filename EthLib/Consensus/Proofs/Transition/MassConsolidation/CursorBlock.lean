module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Frames
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.PqExitRequests
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.SyncAggregate

/-!
# The withdrawal cursor through a block, outside its withdrawal step

See `process_block` (gloas/beacon-chain.md:1795–1812 at d6491af02).

From Gloas, other steps keep the cursor: `nextWithdrawalIndex` and `payloadExpectedWithdrawals`.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Steps that keep the cursor -/

/-- Two states with one next withdrawal index and one record of the payload's withdrawals. -/
private def CursorSame (state after : BeaconState preset fork) : Prop :=
  after.nextWithdrawalIndex = state.nextWithdrawalIndex ∧
    after.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals

private theorem CursorSame.refl (state : BeaconState preset fork) : CursorSame state state :=
  ⟨rfl, rfl⟩

private theorem CursorSame.trans {first second third : BeaconState preset fork}
    (one : CursorSame first second) (two : CursorSame second third) : CursorSame first third :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

private theorem CursorSame.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (kept : ∀ s x s', step s x = .ok s' → CursorSame s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : CursorSame state after :=
  foldlM_ok_rel CursorSame CursorSame.refl CursorSame.trans kept computed

/-- The registry mutators write neither field of the cursor. -/
private theorem CursorSame.of_writes (step : WritesRegistry state after) :
    CursorSame state after :=
  step.keeps fun _ _ => ⟨rfl, rfl⟩

/-! ## The parent payload and the header -/

private theorem cursorSame_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    CursorSame state after := by
  obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders computed
  exact ⟨rfl, rfl⟩

/-- The requests of a full parent write neither field of the cursor. -/
private theorem cursorSame_processParentRequests {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    CursorSame state after := by
  simp only [processParentRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, deposits, _, withdrawals, _, consolidations, _, builders, _, exits, last⟩ :=
    computed
  refine (CursorSame.foldlM (fun _ _ _ ok => ?_) deposits).trans <|
    (CursorSame.foldlM (fun _ _ _ ok => .of_writes (writesRegistry_processWithdrawalRequest ok))
      withdrawals).trans <|
    (CursorSame.foldlM
      (fun _ _ _ ok => .of_writes (writesRegistry_processConsolidationRequest ok))
      consolidations).trans <|
    (CursorSame.foldlM (fun _ _ _ ok => ?_) builders).trans <|
    (CursorSame.foldlM (fun _ _ _ ok => cursorSame_processBuilderExitRequest ok) exits).trans ?_
  · obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
    exact ⟨rfl, rfl⟩
  -- From PQ the validator and builder preregistrations and the voluntary exit requests follow.
  split at last
  · obtain ⟨_, pre, rest⟩ := bind_ok_iff.mp last
    obtain ⟨_, builderPre, voluntary⟩ := bind_ok_iff.mp rest
    refine (CursorSame.foldlM ?_ pre).trans <|
      (CursorSame.foldlM ?_ builderPre).trans (CursorSame.foldlM ?_ voluntary)
    · intro _ _ _ ok
      unfold processValidatorPreregistrationRequest at ok
      dsimp only at ok
      repeat' split at ok
      all_goals first
        | (cases ok; exact CursorSame.refl _)
        | (obtain ⟨_, _, eq⟩ := bind_ok_iff.mp ok; cases eq; exact ⟨rfl, rfl⟩)
    · intro _ _ _ ok
      obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq ok
      exact ⟨rfl, rfl⟩
    · intro _ _ _ ok
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exit⟩
      · exact CursorSame.refl _
      · exact .of_writes (writesRegistry_initiateValidatorExit exit)
  -- Before PQ the validator and builder PQ registrations follow, which act only at Heze.
  · obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq last
    exact ⟨rfl, rfl⟩

/-- The parent payload keeps the cursor, whether the parent is empty or full. -/
private theorem cursorSame_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    CursorSame state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact CursorSame.refl _
  -- A full parent settles its payment, runs its requests, then writes the availability and hash.
  obtain ⟨_, _, _, paid, ran, -, rfl⟩ := applyParentExecutionPayload_writes applied
  rw [settleParentPayment_eq paid] at ran
  exact (cursorSame_processParentRequests ran).trans ⟨rfl, rfl⟩

private theorem cursorSame_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : CursorSame state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact ⟨rfl, rfl⟩

/-! ## The steps after the withdrawals -/

private theorem cursorSame_processExecutionPayloadBid {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    CursorSame state after := by
  obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq computed
  exact ⟨rfl, rfl⟩

private theorem cursorSame_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : CursorSame state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact ⟨rfl, rfl⟩

private theorem cursorSame_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : CursorSame state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact ⟨rfl, rfl⟩

private theorem cursorSame_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    CursorSame state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => CursorSame state step.1)
    (fun step _ _ before ok => ?_) (show CursorSame state (state, false).1 from .refl state)
    folded
  obtain ⟨current, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact before.trans (run.result_of slashedAny (CursorSame.refl _) fun _ _ slashed =>
    .of_writes (writesRegistry_slashValidator slashed))

private theorem cursorSame_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    CursorSame state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        CursorSame state (setEpochParticipation state current participation) := by
      intro current participation
      unfold setEpochParticipation
      split <;> exact ⟨rfl, rfl⟩
    refine (flags _ _).trans ((CursorSame.of_writes (writesRegistry_increaseBalance raisedOk)).trans
      ?_)
    rw [written]
    exact ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl⟩

/-- The operations of a block keep the cursor, at every fork. -/
private theorem cursorSame_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    CursorSame state after := by
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of CursorSame CursorSame.refl (fun one two => one.trans two)
      (fun ok => .of_writes (writesRegistry_processDeposit ok))
      (fun ok => .of_writes (writesRegistry_initiateValidatorExit
        (processVoluntaryExit_initiates ok)))
      (fun ok => by
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact .of_writes (writesRegistry_setValidator run.nextOk))
      (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) computed
  exact (CursorSame.foldlM (fun _ _ _ ok => .of_writes
      (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
      proposersOk).trans <|
    (CursorSame.foldlM (fun _ _ _ ok => cursorSame_processAttesterSlashing ok)
      attestersOk).trans <|
    (CursorSame.foldlM (fun _ _ _ ok => cursorSame_processAttestation ok) attestedOk).trans rest

/-- Before PQ, the sync aggregate changes only balances. -/
private theorem cursorSame_processSyncAggregate {during : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    CursorSame state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine CursorSame.foldlM (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact .of_writes (writesRegistry_decreaseBalance
      ((applySyncReward_ok_iff_of_unsigned signed).mp ok))
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (CursorSame.of_writes (writesRegistry_increaseBalance step.raisedOk)).trans
      (.of_writes (writesRegistry_increaseBalance step.paidOk))

/-! ## The block -/

/-- From Gloas, the parent payload and the header keep the cursor of the state before the block. -/
theorem processBlock_cursorHead {gloas : .glamsterdam ≤ fork} {block : BeaconBlock preset fork}
    {parented headed : BeaconState preset fork}
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    (headedOk : processBlockHeader parented block = .ok headed) :
    headed.nextWithdrawalIndex = state.nextWithdrawalIndex ∧
      headed.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals :=
  (cursorSame_processParentExecutionPayload parentOk).trans
    (cursorSame_processBlockHeader headedOk)

/-- From Gloas, the state after a block has the cursor of the state after its withdrawal step.

The parent payload, the header and the withdrawals name the states of that block. -/
theorem processBlock_cursorTail (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after)
    {parented headed withdrawn : BeaconState preset fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    (headedOk : processBlockHeader parented block = .ok headed)
    (withdrawnOk : processWithdrawals headed (Nat.le_trans (by decide) gloas) payload =
      .ok withdrawn) :
    after.nextWithdrawalIndex = withdrawn.nextWithdrawalIndex ∧
      after.payloadExpectedWithdrawals = withdrawn.payloadExpectedWithdrawals := by
  obtain ⟨parented', headed', withdrawn', bidded, revealed, voted, operated, payload', parentOk',
    headedOk', withdrawnOk', biddedOk, revealedOk, votedOk, kept, operatedOk, synced⟩ :=
    Consensus.processBlock_gloas_ok gloas computed
  -- Each step is a function of its input, so the block runs through the given states.
  cases parentOk.symm.trans parentOk'
  cases headedOk.symm.trans headedOk'
  -- From Gloas no payload reaches the withdrawals, so the two arguments agree.
  have samePayload : payload' = payload :=
    funext fun before => absurd gloas (Nat.not_le_of_lt before)
  subst samePayload
  cases withdrawnOk.symm.trans withdrawnOk'
  -- Heze drops the vote on the deposit contract (heze/beacon-chain.md:468–479).
  have votedSame : CursorSame revealed voted := by
    by_cases before : fork < .hegota
    · exact cursorSame_processEth1Data (votedOk before)
    · rw [kept (Nat.le_of_not_lt before)]
      exact CursorSame.refl _
  -- Before PQ the sync aggregate follows the operations (pq/beacon-chain.md:2112–2121).
  have syncedSame : CursorSame operated after := by
    split at synced
    · exact cursorSame_processSyncAggregate synced
    · simp only [pure, Except.pure, Except.ok.injEq] at synced
      subst synced
      exact CursorSame.refl _
  exact (cursorSame_processExecutionPayloadBid biddedOk).trans <|
    (cursorSame_processRandao revealedOk).trans <| votedSame.trans <|
    (cursorSame_processOperations operatedOk).trans syncedSame

/-- From Gloas, a block keeps the cursor up to its withdrawal step, and after that step.

The parented, headed and withdrawn states are those of `processBlock_gloas_steps`. -/
theorem processBlock_cursorBlock (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    ∃ parented headed withdrawn, ∃ payload,
      Consensus.processParentExecutionPayload config checks state gloas block.body =
        .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      headed.nextWithdrawalIndex (Nat.le_trans (by decide) gloas) =
        state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas) ∧
      (headed.payloadExpectedWithdrawals gloas).data =
        (state.payloadExpectedWithdrawals gloas).data ∧
      after.nextWithdrawalIndex (Nat.le_trans (by decide) gloas) =
        withdrawn.nextWithdrawalIndex (Nat.le_trans (by decide) gloas) ∧
      (after.payloadExpectedWithdrawals gloas).data =
        (withdrawn.payloadExpectedWithdrawals gloas).data := by
  obtain ⟨parented, headed, withdrawn, _, _, _, payload, parentOk, headedOk, withdrawnOk, -⟩ :=
    Consensus.processBlock_gloas_steps gloas computed
  obtain ⟨headIndex, headRecord⟩ := processBlock_cursorHead parentOk headedOk
  obtain ⟨tailIndex, tailRecord⟩ :=
    processBlock_cursorTail gloas computed parentOk headedOk withdrawnOk
  exact ⟨parented, headed, withdrawn, payload, parentOk, headedOk, withdrawnOk,
    by rw [headIndex], by rw [headRecord], by rw [tailIndex], by rw [tailRecord]⟩

end EthLib.Consensus.MassConsolidation.Ranked
