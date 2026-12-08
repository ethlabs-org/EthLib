module

public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochJustification

/-!
# Registered validators have an index in the registry, at every fork from Heze

Each PQ registration names a position of the registry.

Before PQ this follows from the eligibility of registered validators.

From PQ an exit keeps the registration, but a block writes no registration.

An epoch only appends the registration of a new validator, at the last position.

The registry never shrinks, so the property holds along each run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork}

/-- Each registration names a position of the registry. -/
def RegisteredValidatorsIndexed (state : BeaconState preset fork) (heze : .hegota ≤ fork) :
    Prop :=
  ∀ r ∈ (state.validatorPqRegistrations heze).data,
    r.validatorIndex.toNat < state.validators.data.size

/-- An eligible registration names a validator, so its index is a position of the registry. -/
theorem RegisteredValidatorsEligible.indexed (held : RegisteredValidatorsEligible state heze) :
    RegisteredValidatorsIndexed state heze := fun r member =>
  let ⟨_, found, _⟩ := held r member
  (Array.getElem?_eq_some_iff.mp found).1

/-! ## A block writes no registration from PQ -/

/-- The registrations of the second state are those of the first. -/
private abbrev SameRegistrations (heze : .hegota ≤ fork) (s t : BeaconState preset fork) :
    Prop :=
  t.validatorPqRegistrations heze = s.validatorPqRegistrations heze

/-- From PQ an exit keeps the registration of the validator. -/
private theorem same_initiateValidatorExit (pq : .pq ≤ fork) {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    SameRegistrations heze state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨_, rfl⟩ := setValidatorAt_ok (by rwa [← setValidator_eq_setValidatorAt])
  change (removeValidatorPqRegistration state index).validatorPqRegistrations heze = _
  simp [pq]

/-- A write of one validator keeps the registrations. -/
private theorem same_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) :
    SameRegistrations heze state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok (by rwa [← setValidator_eq_setValidatorAt])
  rfl

private theorem same_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    SameRegistrations heze state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem same_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) :
    SameRegistrations heze state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- From PQ a slashing exits the validator, then writes records and balances. -/
private theorem same_slashValidator (pq : .pq ≤ fork) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config state index whistleblower = .ok after) :
    SameRegistrations heze state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have exited : SameRegistrations heze state run.exited :=
    same_initiateValidatorExit pq run.exitedOk
  have marked : SameRegistrations heze run.exited run.marked :=
    same_setValidator run.markedOk
  have lowered :
      SameRegistrations heze { run.marked with slashings := run.slashings } run.lowered :=
    same_decreaseBalance run.loweredOk
  have raised : SameRegistrations heze run.lowered run.raised := same_increaseBalance run.raisedOk
  have last : SameRegistrations heze run.raised run.last := same_increaseBalance run.lastOk
  have chain : SameRegistrations heze state run.last :=
    last.trans (raised.trans (lowered.trans (marked.trans exited)))
  unfold SlashValidatorRun.result
  split
  · exact chain
  · exact chain

private theorem same_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) : SameRegistrations heze state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases computed
    rfl

/-- From PQ a withdrawal request writes no registration, whichever of its exits it takes. -/
private theorem same_processWithdrawalRequest (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    SameRegistrations heze state after := by
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; rfl)
    | exact same_initiateValidatorExit pq (liftAccessor_ok.mp computed)
    | exact same_requestPartialWithdrawal computed
    | cases computed
      -- A full exit of a reserve validator writes only that validator.
      have step := liftAccessor_ok.mp
        (show liftAccessor (PqDeposits.initiateReserveExit _ _ _) = .ok _ from ‹_›)
      unfold PqDeposits.initiateReserveExit at step
      obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
      dsimp only at step
      split at step
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨_, _, _, set, rfl⟩ := step
        exact same_setValidator set
      · cases step
        rfl

private theorem same_processConsolidationRequest (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    SameRegistrations heze state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · rfl
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    have switchedSame : SameRegistrations heze state run.switched :=
      same_setValidator run.switchedOk
    change (run.queued).validatorPqRegistrations heze = _
    rw [written]
    exact switchedSame
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have writtenSame := same_setValidator (heze := heze) run.writtenOk
    -- From PQ queueing a consolidation keeps the registration of the source.
    show (removeValidatorPqRegistration _ _).validatorPqRegistrations heze = _
    simp only [pq, ↓reduceIte]
    exact writtenSame

/-- From PQ a deposit request writes the preregistrations and the queue, not the registrations. -/
private theorem same_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    SameRegistrations heze state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  rfl

/-- From PQ an exit request keeps the state, exits a reserve validator, or starts an exit. -/
private theorem same_processVoluntaryExitRequest (pq : .pq ≤ fork)
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    SameRegistrations heze state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, fast⟩ | ⟨_, exit⟩
  · rfl
  · obtain ⟨_, _, _, _, set⟩ := PqDeposits.initiateReserveExit_success fast
    exact same_setValidator set
  · exact same_initiateValidatorExit pq exit

/-- From PQ a preregistration request writes only the preregistrations. -/
private theorem same_processValidatorPreregistrationRequest {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after) :
    SameRegistrations heze state after := by
  unfold processValidatorPreregistrationRequest at computed
  dsimp only at computed
  repeat' split at computed
  all_goals first
    | (cases computed; rfl)
    | obtain ⟨_, _, eq⟩ := bind_ok_iff.mp computed
      cases eq
      rfl

/-- From PQ the payload of the parent runs its requests without writing a registration. -/
private theorem same_processParentExecutionPayload (pq : .pq ≤ fork)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    SameRegistrations heze state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · rfl
  obtain ⟨settled, requested, _, settledOk, ran, _, rfl⟩ :=
    applyParentExecutionPayload_writes applied
  change requested.validatorPqRegistrations heze = _
  simp only [processParentRequests, bind_ok_iff, ← Array.foldlM_toList, pq, ↓reduceDIte] at ran
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, _, exitsOk,
    _, preregisteredOk, requestsOk⟩ := ran
  let R := SameRegistrations (preset := preset) heze
  have refl : ∀ s, R s s := fun _ => rfl
  have trans : ∀ {s t u}, R s t → R t u → R s u := fun one two => two.trans one
  have settledSame : R state settled := by
    show settled.validatorPqRegistrations heze = _
    rw [settleParentPayment_eq settledOk]
  refine (foldlM_ok_rel R refl trans (fun _ _ _ ok => same_processVoluntaryExitRequest pq ok)
    requestsOk).trans <| (foldlM_ok_rel R refl trans
      (fun _ _ _ ok => same_processValidatorPreregistrationRequest ok) preregisteredOk).trans <|
    (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok; rfl) exitsOk).trans <|
    (foldlM_ok_rel R refl trans (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok; rfl) buildersOk).trans <|
    (foldlM_ok_rel R refl trans (fun _ _ _ ok => same_processConsolidationRequest pq ok)
      consolidationsOk).trans <|
    (foldlM_ok_rel R refl trans (fun _ _ _ ok => same_processWithdrawalRequest pq ok)
      withdrawalsOk).trans <|
    (foldlM_ok_rel R refl trans (fun _ _ _ ok => same_processDepositRequest ok)
      depositsOk).trans settledSame

/-- The steps of a PQ block keep the registrations. -/
private theorem sameOperationLaws (pq : .pq ≤ fork) :
    BlockOperationLaws config checks (SameRegistrations (preset := preset) heze) where
  refl _ := rfl
  trans one two := two.trans one
  proposerSlashing ok := same_slashValidator pq (slashValidator_of_processProposerSlashing ok)
  attesterSlashing {s _ _} ok := by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
    exact foldlM_ok_invariant (fun pair => SameRegistrations heze s pair.1)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ held step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact (same_slashValidator pq slashed).trans held
        · exact held) rfl folded
  attestation ok := by
    have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    rw [processAttestation, dite_eq_left altair] at ok
    obtain ⟨_, _, _, _, raisedOk, written⟩ := processAttestationAltair_writes ok
    rw [written]
    obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
    obtain ⟨_, rfl⟩ := setBalance_ok set
    unfold setEpochParticipation
    split <;> rfl
  deposit {_ _ before} _ := absurd before (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))
  initiateValidatorExit ok := same_initiateValidatorExit pq ok
  setValidatorAt _ set _ _ := by
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    rfl
  executionRequests {_ _ _ electra} _ :=
    absurd electra.2 (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))

/-- From PQ a block keeps the registrations. -/
theorem processBlock_validatorPqRegistrations (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.validatorPqRegistrations heze = state.validatorPqRegistrations heze := by
  let R := SameRegistrations (preset := preset) (fork := fork) heze
  have refl : ∀ s, R s s := fun _ => rfl
  have trans : ∀ {s t u}, R s t → R t u → R s u := fun one two => two.trans one
  have inputLaws : BlockInputLaws config checks R :=
    { refl, trans
      parentPayload := fun ok => same_processParentExecutionPayload pq ok
      header := fun ok => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
        rfl
      execution := fun ok => processBlockExecution_of_writes R rfl trans
        (fun withdrew => processWithdrawals_of R rfl (fun _ applied =>
          applyExpectedWithdrawals_of_setters R refl trans
            (fun w => congrArg (·.validatorPqRegistrations heze) (applyWithdrawal_eq w))
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) applied) withdrew)
        (fun _ _ => rfl) ok
      randao := fun ok => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        rfl
      eth1 := fun {_ _ before} _ => absurd before (Nat.not_lt_of_ge heze) }
  exact (sameOperationLaws pq).processBlock (fun started => inputLaws.walk started)
    (fun {_ _ during} _ => absurd during.2 (Nat.not_lt_of_ge pq)) computed

/-! ## An epoch only appends the registration of a new validator -/

/-- The registry grows, and each new registration names a position of the later registry. -/
private def Grows (heze : .hegota ≤ fork) (s t : BeaconState preset fork) : Prop :=
  s.validators.data.size ≤ t.validators.data.size ∧
    ∀ r ∈ (t.validatorPqRegistrations heze).data,
      r ∈ (s.validatorPqRegistrations heze).data ∨
        r.validatorIndex.toNat < t.validators.data.size

private theorem Grows.of_same {s t : BeaconState preset fork}
    (sizes : s.validators.data.size ≤ t.validators.data.size)
    (same : SameRegistrations heze s t) : Grows heze s t :=
  ⟨sizes, fun _ member => .inl (same ▸ member)⟩

private theorem Grows.trans {s t u : BeaconState preset fork} (one : Grows heze s t)
    (two : Grows heze t u) : Grows heze s u :=
  ⟨Nat.le_trans one.1 two.1, fun r member => (two.2 r member).elim
    (fun earlier => (one.2 r earlier).imp_right fun lt => Nat.lt_of_lt_of_le lt two.1) .inr⟩

private theorem Grows.indexed {s t : BeaconState preset fork} (grows : Grows heze s t)
    (held : RegisteredValidatorsIndexed s heze) : RegisteredValidatorsIndexed t heze :=
  fun r member => (grows.2 r member).elim (fun earlier => Nat.lt_of_lt_of_le (held r earlier)
    grows.1) id

/-- From PQ the steps of an epoch keep the registrations, apart from those of new validators. -/
private theorem growsLaws (pq : .pq ≤ fork) : EpochFrameLaws (@Grows preset fork heze) where
  refl _ := .of_same (Nat.le_refl _) rfl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := by
    have size := Nat.le_of_eq (sameSizes_setValidatorAt set).1.symm
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact .of_same size rfl
  increaseBalance ok := .of_same (frame_increaseBalance ok).registryGrows (same_increaseBalance ok)
  decreaseBalance ok := .of_same (frame_decreaseBalance ok).registryGrows (same_decreaseBalance ok)
  initiateValidatorExit ok :=
    .of_same (frame_initiateValidatorExit ok).registryGrows (same_initiateValidatorExit pq ok)
  bookConsolidation _ _ _ _ _ _ _ _ _ _ := .of_same (Nat.le_refl _) rfl
  eth1DataVotes _ _ := .of_same (Nat.le_refl _) rfl
  inactivityScores _ _ := .of_same (Nat.le_refl _) rfl
  slashings _ _ := .of_same (Nat.le_refl _) rfl
  historicalRoots _ _ := .of_same (Nat.le_refl _) rfl
  historicalSummaries _ _ := .of_same (Nat.le_refl _) rfl
  participationRecords _ := .of_same (Nat.le_refl _) rfl
  pendingConsolidations _ _ := .of_same (Nat.le_refl _) rfl
  syncCommittees _ _ _ := .of_same (Nat.le_refl _) rfl
  ptcWindow _ _ := .of_same (Nat.le_refl _) rfl
  randaoMixes _ _ := .of_same (Nat.le_refl _) rfl
  proposerLookahead _ _ := .of_same (Nat.le_refl _) rfl
  preregistrationExpiry _ _ := .of_same (Nat.le_refl _) rfl
  addValidatorToRegistry added fresh := by
    have size := (frame_addValidatorToRegistry added fresh).registryGrows
    have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
      liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
    exact .of_same size rfl
  -- The new registration names the last position of the registry.
  registerDepositIdentity s _ index _ _ _ last := by
    refine ⟨Nat.le_refl _, fun r member => ?_⟩
    rcases Array.mem_push.mp member with old | rfl
    · exact .inl old
    · exact .inr (show index.toNat < s.validators.data.size by omega)
  pendingDeposits _ _ _ := .of_same (Nat.le_refl _) rfl

/-- An equation of states that keeps the registry and the registrations relates them. -/
private theorem Grows.of_eq {s t u : BeaconState preset fork} (eq : t = u)
    (sizes : u.validators = s.validators) (same : SameRegistrations heze s u) : Grows heze s t := by
  subst eq
  exact .of_same (Nat.le_of_eq (congrArg (·.data.size) sizes).symm) same

/-- From PQ an epoch keeps the registrations, apart from those of new validators. -/
private theorem grows_processEpoch (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after) : Grows heze state after := by
  have laws := growsLaws (preset := preset) (heze := heze) pq
  refine (processEpoch_trace computed).transport (Grows heze) laws.refl
    (fun one two => one.trans two) fun stage _ _ _ ok => ?_
  have edge := EpochStage.action_cases.mp ok
  cases stage
  case justification =>
    simp only [EpochStage.Edge] at edge
    exact .of_eq (processJustificationAndFinalization_eq edge) rfl rfl
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact laws.processPendingDepositsAtFork edge
    · exact edge ▸ laws.refl _
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact .of_eq (processBuilderPendingPayments_eq edge) rfl rfl
    · exact edge ▸ laws.refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact edge ▸ .of_same (Nat.le_refl _) rfl
    · exact laws.processParticipationRecordUpdates edge
  all_goals exact laws.epochEdge (by simp) ok

/-- From PQ a slot keeps the registrations, apart from those of new validators. -/
private theorem grows_advanceSlot (pq : .pq ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : Grows heze state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : Grows heze state run.cached := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    exact .of_eq written rfl rfl
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact cached.trans ((grows_processEpoch pq epoch).trans (.of_same (Nat.le_refl _) rfl))
  · exact cached.trans (same ▸ .of_same (Nat.le_refl _) rfl)

/-! ## Along a run -/

/-- The upgrade to PQ keeps the registrations, and keeps the size of the registry. -/
private theorem upgradeToPq_registeredIndexed {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (held : RegisteredValidatorsIndexed pre (Nat.le_refl _)) :
    RegisteredValidatorsIndexed post (by decide) := by
  have sizes := (computeValidators_spec (upgradeToPq_validators ok)).1
  have same : post.validatorPqRegistrations (by decide) =
      pre.validatorPqRegistrations (Nat.le_refl _) := by
    unfold upgradeToPq at ok
    rw [bind_ok_iff] at ok
    obtain ⟨_, _, ok⟩ := ok
    dsimp only at ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, -, _, -, rfl⟩ := ok
      rfl
    · simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  intro r member
  rw [same] at member
  rw [sizes]
  exact held r member

/-- Each upgrade into Heze or later gives registrations with an index. -/
private theorem upgradeNext_registeredIndexed {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y)
    (prior : ∀ heze : .hegota ≤ x.fork, RegisteredValidatorsIndexed x.state heze)
    (late : .hegota ≤ y.val.fork) : RegisteredValidatorsIndexed y.val.state late := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact (upgradeToHeze_registeredEligible upgraded).indexed
    | exact upgradeToPq_registeredIndexed upgraded (prior (Nat.le_refl _))
    | exact absurd late (by dsimp; decide)

/-- Each registration of a reachable state names a position of its registry.

From PQ an exit keeps the registration, but the registry never shrinks. -/
theorem Run.registeredIndexed {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ heze : .hegota ≤ x.fork, RegisteredValidatorsIndexed x.state heze := by
  induction run with
  | nil =>
    intro late
    rw [genesis.phase0] at late
    exact absurd late (by decide)
  | snoc pre step ih =>
    rename_i middle last
    intro late
    by_cases before : last.fork < .pq
    · exact ((Run.snoc pre step).registeredEligible genesis late before).indexed
    have pq := Nat.le_of_not_lt before
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      refine processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
        ∀ h : .hegota ≤ z.fork, RegisteredValidatorsIndexed z.state h)
        (fun {_ _} prior step h => upgradeNext_registeredIndexed step prior h)
        (fun h => ?_) upgrades late
      by_cases early : middle.fork < .pq
      · exact advanceSlot_registeredEligible early slot (pre.registeredEligible genesis h early)
          |>.indexed
      · exact (grows_advanceSlot (Nat.le_of_not_lt early) slot).indexed (ih h)
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have same := processBlock_validatorPqRegistrations (heze := late) pq blockRun.processedOk
      have sizes := (frame_processBlock blockRun.processedOk).registryGrows
      intro r member
      rw [ApplySignedBlockRun.result, same] at member
      exact Nat.lt_of_lt_of_le (ih late r member) sizes

end EthLib.Consensus
