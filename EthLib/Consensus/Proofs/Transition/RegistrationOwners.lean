module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistrationsRetained
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Registration owners are distinct, from Heze until Izar

From genesis through Heze, each validator holds at most one PQ registration.

Heze starts with none.

A registration request adds one only for a validator without one, or replaces its own.

Exits and consolidations keep the registrations.

No deposit registers before Izar.

From spec dcf80de99 the upgrade does not merge, so it does not need it.

So `Hysteresis.upgrade` no longer reads it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .izar}
  {P : Slot → Array ValidatorPQRegistration → Prop}

/-- From Heze, each validator holds at most one PQ registration. -/
def OwnersDistinct (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .izar) :
    Prop :=
  ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_ownersDistinct {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    OwnersDistinct post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  simp [OwnersDistinct, upgradeHezeFields]

/-! ## Steps on the registrations

Each step keeps a property of the slot and the registrations that each write of a request keeps. -/

/-- A property of the slot and the registrations of a Heze state. -/
def RegistrationsHold (P : Slot → Array ValidatorPQRegistration → Prop)
    (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  P state.slot (state.validatorPqRegistrations heze).data

/-- A validator PQ registration request changes nothing, or writes one entry at the state's slot. -/
theorem processValidatorPqRegistrationRequest_written {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ registration : ValidatorPQRegistration,
      after = { state with validatorPqRegistrations := fun _ =>
        ⟨writtenRegistrations (state.validatorPqRegistrations heze).data registration⟩ } ∧
      registration.slot = state.slot := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨_, rfl, rfl⟩

/-- A write of the registry keeps the registrations. -/
private theorem owners_putValidator {i : Nat} {inside : i < state.validators.data.size}
    {v : Validator} (held : RegistrationsHold P state heze) :
    RegistrationsHold P (state.putValidator i inside v) heze := held

/-- An exit leaves the registration owners unchanged. -/
theorem initiateValidatorExit_registrationsHold {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  unfold RegistrationsHold
  rw [initiateValidatorExit_validatorPqRegistrations computed,
    (frame_initiateValidatorExit computed).slot]
  exact held

/-- Queueing a consolidation keeps the source's registration. -/
theorem queueConsolidation_registrationsHold {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  unfold RegistrationsHold
  rw [queueConsolidation_validatorPqRegistrations ok, (frame_queueConsolidation found ok).slot]
  exact held

/-- A setter of one validator keeps the registrations. -/
private theorem owners_setValidatorAt {i : Nat} {w : Validator}
    (write : state.setValidatorAt i w = .ok after) (held : RegistrationsHold P state heze) :
    RegistrationsHold P after heze := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok write
  exact held

/-- Slashing initiates an exit, then writes the validator and balances. -/
theorem slashValidator_registrationsHold {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_registrationsHold run.exitedOk held
  have write := run.markedOk
  rw [setValidator_eq_setValidatorAt] at write
  have marked := owners_setValidatorAt write exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.whistleblowerPaidOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change RegistrationsHold P run.raised heze
  rw [raised]
  change RegistrationsHold P run.lowered heze
  rw [lowered]
  exact marked

private theorem owners_operations {checks : SignatureChecks} {body : BeaconBlockBody preset fork}
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegistrationsHold P s heze → RegistrationsHold P t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step => initiateValidatorExit_registrationsHold (processVoluntaryExit_initiates step))
    (fun step => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok step
      have write := run.nextOk
      rw [setValidator_eq_setValidatorAt] at write
      exact owners_setValidatorAt write)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h x =>
    slashValidator_registrationsHold (slashValidator_of_processProposerSlashing x) h) held prop
  have hs := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => RegistrationsHold P pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact slashValidator_registrationsHold slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (RegistrationsHold P · heze) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem owners_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact initiateValidatorExit_registrationsHold exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem owners_consolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, accepted, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change RegistrationsHold P run.queued heze
    rw [written]
    change RegistrationsHold P run.switched heze
    have write := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at write
    exact owners_setValidatorAt write held
  · exact queueConsolidation_registrationsHold accepted.sourceAt queue held

/-- A payload's registration requests keep a property that each write keeps. -/
private theorem owners_parentPqRegistrations {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (write : ∀ slot registrations (r : ValidatorPQRegistration), r.slot = slot →
      P slot registrations → P slot (writtenRegistrations registrations r))
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : RegistrationsHold P mid heze := foldlM_ok_invariant (RegistrationsHold P · heze)
    (fun _ _ _ old ok => by
      obtain rfl | ⟨r, rfl, same⟩ := processValidatorPqRegistrationRequest_written ok
      · exact old
      · exact write _ _ r same old) held validators
  exact foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

private theorem owners_parent {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (write : ∀ slot registrations (r : ValidatorPQRegistration), r.slot = slot →
      P slot registrations → P slot (writtenRegistrations registrations r))
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  have before : fork < .izar := heze.2
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, settled, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩
  · exact held
  have zero : RegistrationsHold P settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok_of_lt_izar before ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (RegistrationsHold P · heze)
    (fun _ _ _ h ok => owners_withdrawalRequest ok h) one withdrawals
  have three := foldlM_ok_invariant (RegistrationsHold P · heze)
    (fun _ _ _ h ok => owners_consolidationRequest ok h) two consolidations
  have four := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have preserved := owners_parentPqRegistrations registrations write five
  exact preserved

/-- A Heze block keeps a property of the registrations that each write keeps. -/
theorem processBlock_registrationsHold {engine : ExecutionEngine preset fork}
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    -- The property holds after a write at the slot of the state.
    (write : ∀ slot registrations (r : ValidatorPQRegistration), r.slot = slot →
      P slot registrations → P slot (writtenRegistrations registrations r))
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegistrationsHold P s heze → RegistrationsHold P t heze
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => owners_parent paid write)
    (fun headed => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed; exact id)
    (fun _ exec => processBlockExecution_of_writes R id (fun a b => b ∘ a)
      (fun withdrew => processWithdrawals_of R id (fun _ applied =>
        applyExpectedWithdrawals_of_setters R (fun _ => id) (fun a b => b ∘ a)
          (fun w => by rw [applyWithdrawal_eq w]; exact id) (fun _ _ => id) (fun _ _ => id)
          (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) applied) withdrew)
      (fun _ _ => id) exec)
    (fun revealed => by obtain ⟨_, rfl⟩ := processRandao_eq revealed; exact id)
    (fun early _ => (Nat.not_lt_of_ge heze.1 early).elim)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [dite_eq_left ⟨altair, heze.2⟩] at synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  have preserved := owners_operations operated (input held)
  exact preserved

/-- Registry writes keep registrations, including on ejection. -/
theorem processRegistryUpdates_registrationsHold
    (ok : processRegistryUpdates config state = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (RegistrationsHold P · heze) ?_ held ok
  intro epoch _ current i next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact owners_setValidatorAt write prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact initiateValidatorExit_registrationsHold exit prior
  split at step
  · exact owners_setValidatorAt (liftAccessor_ok.mp step) prior
  · cases step
    exact prior

/-- Before Izar a pending deposit writes no registration. -/
private theorem owners_pendingDeposit {checks : SignatureChecks} {d : PendingDeposit}
    (ok : applyPendingDeposit config checks state d = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt heze.2)
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
  exact held

private theorem owners_pendingConsolidations {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork =>
    RegistrationsHold P s heze → RegistrationsHold P t heze
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id)
    (fun _ _ => trivial) passed).2 held

private theorem owners_epoch {checks : SignatureChecks}
    (ok : processEpoch config checks state = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  have before : fork < .izar := heze.2
  let R := fun s t : BeaconState preset fork =>
    RegistrationsHold P s heze → RegistrationsHold P t heze
  apply (processEpoch_trace ok).transport R (fun _ => id) (fun a b => b ∘ a) _ held
  intro stage _ s t action h
  have edge := EpochStage.action_cases.mp action
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) heze.1
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze.1
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) heze.1
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge heze.1
  cases stage <;> simp only [EpochStage.Edge, altair, capella, electra, fulu, gloas,
    late, ↓reduceDIte] at edge
  case justification => rw [processJustificationAndFinalization_eq edge]; exact h
  case inactivity => rw [processInactivityUpdates_frame edge]; exact h
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact h
  case registry => exact processRegistryUpdates_registrationsHold edge h
  case slashings => rw [processSlashings_frame edge]; exact h
  case eth1Reset => exact edge ▸ h
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide : Fork.izar < .pq)))
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _
      (Nat.lt_trans before (by decide : Fork.izar < .pq))] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => owners_pendingDeposit step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact owners_pendingConsolidations edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (RegistrationsHold P · heze) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, _, _, _, _, write⟩ := step
    exact owners_setValidatorAt write prior
  case slashingsReset => obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact h
  case randaoReset => obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact h
  case history =>
    obtain ⟨-, -, updated⟩ := processHistoricalSummariesUpdate_eq edge
    split at updated
    · obtain ⟨_, _, _, _, _, same⟩ := updated
      rw [← same] at h
      exact h
    · exact updated ▸ h
  case participation => subst t; exact h
  case syncCommittees =>
    unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact h
  case proposerLookahead =>
    simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact h
  case ptcWindow =>
    simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact h

/-- Before Izar a slot keeps a property of the registrations that the next slot number keeps. -/
theorem advanceSlot_registrationsHold {checks : SignatureChecks}
    (ok : advanceSlot config checks state = .ok after)
    (next : ∀ registrations, P state.slot registrations → P after.slot registrations)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  -- The stages also keep the slot.
  let Q : Slot → Array ValidatorPQRegistration → Prop := fun slot registrations =>
    slot = state.slot ∧ P slot registrations
  have cached : RegistrationsHold Q run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact ⟨rfl, held⟩
  have epoched : RegistrationsHold Q run.epoched heze := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
    · exact owners_epoch epoch cached
    · exact same ▸ cached
  exact next _ (epoched.1 ▸ epoched.2)

/-- A Heze block keeps the owners distinct. -/
theorem processBlock_ownersDistinct {engine : ExecutionEngine preset fork}
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  processBlock_registrationsHold (P := fun _ registrations =>
    (registrations.toList.map fun r : ValidatorPQRegistration => r.validatorIndex).Nodup) ok
    (fun _ _ _ _ distinct => writtenRegistrations_indices_nodup distinct) held

/-- Before Izar a slot keeps the owners distinct. -/
theorem advanceSlot_ownersDistinct {checks : SignatureChecks}
    (ok : advanceSlot config checks state = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  advanceSlot_registrationsHold (P := fun _ registrations =>
    (registrations.toList.map fun r : ValidatorPQRegistration => r.validatorIndex).Nodup) ok
      (fun _ => id) held

/-- An upgrade into Heze starts with no registration, and the upgrade to Izar removes the lists. -/
theorem upgradeNext_ownersDistinct {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y)
    -- The upgrade to Izar removes the registration lists, so only Heze holds them.
    (holds : ∀ (late : .hegota ≤ x.fork) (before : x.fork < .izar),
      OwnersDistinct x.state ⟨late, before⟩)
    (late : .hegota ≤ y.val.fork) (before : y.val.fork < .izar) :
    OwnersDistinct y.val.state ⟨late, before⟩ := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_ownersDistinct upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- From Heze until PQ, each validator of a run from genesis holds at most one registration. -/
theorem Run.validatorPqOwnersDistinct {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .izar),
      OwnersDistinct x.state ⟨heze, before⟩ := by
  induction run with
  | nil =>
    intro late
    rw [genesis.phase0] at late
    exact absurd late (by decide)
  | snoc pre step ih =>
    intro late before
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le before
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
        ∀ (h : .hegota ≤ z.fork) (early : z.fork < .izar), OwnersDistinct z.state ⟨h, early⟩)
        (fun {_ post} held step h early => upgradeNext_ownersDistinct step held h early)
        (fun h _ => advanceSlot_ownersDistinct slot (ih h middle)) upgrades
        late before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_ownersDistinct blockRun.processedOk (ih late middle)

end EthLib.Consensus
