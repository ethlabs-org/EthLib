module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.Upgrade
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.History
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Registration owners are distinct, and consolidations form no loop, from Heze until PQ

From genesis through Heze, each validator holds at most one PQ registration.

Heze starts with none, a registration request adds one only for a validator without one or
replaces its own, and an exit or a consolidation removes one. No deposit registers before PQ.

The PQ upgrade reads it: each validator writes at most one registration for itself.

So the keys of the upgraded registry stay distinct (`upgradeToPq_pubkeysDistinct`).

The stored consolidation entries also form no loop (spec 50179bbb9, heze/beacon-chain.md:709–712).

A consolidation needs a self-registration of its target, so the target has no outgoing entry.

They can form chains: A names B, then B names C, and the entry of A stays.

The case `consolidation_target_registers_consolidation` of the Heze known answers pins one.

So the property is a strict ranking of the stored entries (`MassConsolidation.Ranked`), not a star.

Every step keeps a property of the registrations that `RegistrationLaws` describes.

`Run.registrationsHold` proves it once, and each property is one instance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-- From Heze, each validator holds at most one PQ registration. -/
def OwnersDistinct (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) : Prop :=
  ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup

/-- A property of the validator registrations that every step from Heze until PQ keeps.

Heze starts with none.

An exit or a queued consolidation swap-removes the entry of one validator.

A registration request writes the entry of its source.

No other step writes the validator registrations. -/
structure RegistrationLaws (preset : Preset) (P : Array ValidatorPQRegistration → Prop) :
    Prop where
  /-- Heze starts with no registration. -/
  empty : P #[]
  /-- An exit or a queued consolidation removes the entry of one validator. -/
  remove : ∀ (entries : Array ValidatorPQRegistration) (index : ValidatorIndex), P entries →
    P (swapRemoveRegistration entries (·.validatorIndex == index))
  /-- A registration request writes the entry of its source. -/
  request : ∀ {fork : Fork} {state after : BeaconState preset fork}
    {heze : .hegota ≤ fork ∧ fork < .pq} {request : ValidatorPQRegistrationRequest},
    processValidatorPqRegistrationRequest state heze request = .ok after →
    P (state.validatorPqRegistrations heze).data → P (after.validatorPqRegistrations heze).data

/-- From Heze, the validator registrations of a state have the property `P`. -/
def RegistrationsHold (P : Array ValidatorPQRegistration → Prop) (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) : Prop :=
  P (state.validatorPqRegistrations heze).data

variable {P : Array ValidatorPQRegistration → Prop}

/-- Removing the registration of a validator keeps a property that swap-remove keeps. -/
private theorem RegistrationLaws.removeValidator (laws : RegistrationLaws preset P)
    {index : ValidatorIndex} (held : RegistrationsHold P state heze) :
    RegistrationsHold P (removeValidatorPqRegistration state index) heze := by
  by_cases pq : .pq ≤ fork
  · simpa [RegistrationsHold, removeValidatorPqRegistration, pq] using held
  unfold RegistrationsHold
  simp only [ite_eq_right pq]
  exact laws.remove _ index held

/-- No registration is inherited from Gloas. -/
private theorem upgradeToHeze_holds (laws : RegistrationLaws preset P)
    {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    RegistrationsHold P post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  simpa [RegistrationsHold, upgradeHezeFields] using laws.empty

/-- A write of the registry keeps the registrations. -/
private theorem holds_putValidator {i : Nat} {inside : i < state.validators.data.size}
    {v : Validator} (held : RegistrationsHold P state heze) :
    RegistrationsHold P (state.putValidator i inside v) heze := held

/-- Before PQ, an exit removes the validator's registration, which keeps the owners distinct. -/
private theorem initiateValidatorExit_holds (laws : RegistrationLaws preset P)
    {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact held
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact laws.removeValidator held

/-- Before PQ, queueing a consolidation removes the source's registration. -/
private theorem queueConsolidation_holds (laws : RegistrationLaws preset P)
    {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  have base : RegistrationsHold P run.written heze := by rw [written]; exact held
  exact laws.removeValidator base

/-- A setter of one validator keeps the registrations. -/
private theorem holds_setValidatorAt {i : Nat} {w : Validator}
    (write : state.setValidatorAt i w = .ok after) (held : RegistrationsHold P state heze) :
    RegistrationsHold P after heze := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok write
  exact held

/-- Slashing initiates an exit, then writes the validator and balances. -/
private theorem slashValidator_holds (laws : RegistrationLaws preset P) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_holds laws run.exitedOk held
  have write := run.markedOk
  rw [setValidator_eq_setValidatorAt] at write
  have marked := holds_setValidatorAt write exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change RegistrationsHold P run.raised heze
  rw [raised]
  change RegistrationsHold P run.lowered heze
  rw [lowered]
  exact marked

private theorem holds_operations (laws : RegistrationLaws preset P)
    {checks : SignatureChecks} {body : BeaconBlockBody preset fork}
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  let R := fun s t : BeaconState preset fork => RegistrationsHold P s heze →
    RegistrationsHold P t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step => initiateValidatorExit_holds laws (processVoluntaryExit_initiates step))
    (fun step => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok step
      have write := run.nextOk
      rw [setValidator_eq_setValidatorAt] at write
      exact holds_setValidatorAt write)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h x =>
    slashValidator_holds laws (slashValidator_of_processProposerSlashing x) h) held prop
  have hs := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => RegistrationsHold P pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact slashValidator_holds laws slashed h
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

private theorem holds_withdrawalRequest (laws : RegistrationLaws preset P)
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact initiateValidatorExit_holds laws exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem holds_consolidationRequest (laws : RegistrationLaws preset P)
    {electra : .pectra ≤ fork} (_before : fork < .pq)
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, _, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change RegistrationsHold P run.queued heze
    rw [written]
    change RegistrationsHold P run.switched heze
    have write := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at write
    exact holds_setValidatorAt write held
  · exact queueConsolidation_holds laws queue held

/-- A payload's registration requests keep the owners distinct. -/
private theorem holds_parentPqRegistrations (laws : RegistrationLaws preset P)
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : RegistrationsHold P mid heze := foldlM_ok_invariant (RegistrationsHold P · heze)
    (fun _ _ _ old ok => laws.request ok old) held
    validators
  exact foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

private theorem holds_parent (laws : RegistrationLaws preset P)
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    (before : fork < .pq) {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, -, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩ | ⟨-, pq, -⟩
  · exact held
  rotate_left
  · exact absurd before (Nat.not_lt_of_ge pq)
  have zero : RegistrationsHold P settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok before ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (RegistrationsHold P · heze)
    (fun _ _ _ h ok => holds_withdrawalRequest laws ok h) one withdrawals
  have three := foldlM_ok_invariant (RegistrationsHold P · heze)
    (fun _ _ _ h ok => holds_consolidationRequest laws before ok h) two consolidations
  have four := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_eq before ok
    exact h) three builders
  have five := foldlM_ok_invariant (RegistrationsHold P · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have preserved := holds_parentPqRegistrations laws registrations five
  exact preserved

/-- A Heze block keeps the owners distinct. -/
private theorem processBlock_holds (laws : RegistrationLaws preset P)
    {engine : ExecutionEngine preset fork} (before : fork < .pq)
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  let R := fun s t : BeaconState preset fork => RegistrationsHold P s heze →
    RegistrationsHold P t heze
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => holds_parent laws before paid)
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
  rw [dite_eq_left ⟨altair, before⟩] at synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  have preserved := holds_operations laws operated (input held)
  exact preserved

/-- Ejection removes the registration; the other registry writes keep them. -/
private theorem processRegistryUpdates_holds (laws : RegistrationLaws preset P)
    (_before : fork < .pq)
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
    exact holds_setValidatorAt write prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact initiateValidatorExit_holds laws exit prior
  split at step
  · exact holds_setValidatorAt (liftAccessor_ok.mp step) prior
  · cases step
    exact prior

/-- Before PQ a pending deposit writes no registration. -/
private theorem holds_pendingDeposit {checks : SignatureChecks} {d : PendingDeposit}
    (before : fork < .pq) (ok : applyPendingDeposit config checks state d = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt before)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  exact held

private theorem holds_pendingConsolidations {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork => RegistrationsHold P s heze →
    RegistrationsHold P t heze
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id)
    (fun _ _ => trivial) passed).2 held

private theorem holds_epoch (laws : RegistrationLaws preset P)
    {checks : SignatureChecks} (before : fork < .pq)
    (ok : processEpoch config checks state = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  let R := fun s t : BeaconState preset fork => RegistrationsHold P s heze →
    RegistrationsHold P t heze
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
  case registry => exact processRegistryUpdates_holds laws before edge h
  case slashings => rw [processSlashings_frame edge]; exact h
  case eth1Reset => exact edge ▸ h
  case preregistrationExpiry =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ before] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => holds_pendingDeposit before step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact holds_pendingConsolidations edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (RegistrationsHold P · heze) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, _, _, _, _, write⟩ := step
    exact holds_setValidatorAt write prior
  case slashingsReset => obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact h
  case randaoReset => obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact h
  case history =>
    obtain ⟨_, updated⟩ := processHistoricalSummariesUpdate_eq edge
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

/-- Before PQ a slot keeps the owners distinct. -/
private theorem advanceSlot_holds (laws : RegistrationLaws preset P)
    {checks : SignatureChecks} (before : fork < .pq)
    (ok : advanceSlot config checks state = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : RegistrationsHold P run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact held
  change RegistrationsHold P run.epoched heze
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact holds_epoch laws before epoch cached
  · exact same ▸ cached

/-- An upgrade into Heze starts with no registration. -/
private theorem upgradeNext_holds (laws : RegistrationLaws preset P)
    {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (late : .hegota ≤ y.val.fork)
    (before : y.val.fork < .pq) : RegistrationsHold P y.val.state ⟨late, before⟩ := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_holds laws upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- From Heze until PQ, each validator of a run from genesis holds at most one registration. -/
theorem Run.registrationsHold (laws : RegistrationLaws preset P)
    {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .pq),
      RegistrationsHold P x.state ⟨heze, before⟩ := by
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
        ∀ (h : .hegota ≤ z.fork) (early : z.fork < .pq), RegistrationsHold P z.state ⟨h, early⟩)
        (fun {_ post} _ step h early => upgradeNext_holds laws step h early)
        (fun h early => advanceSlot_holds laws early slot (ih h middle)) upgrades
        late before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_holds laws before blockRun.processedOk (ih late middle)

/-! ## Distinct owners -/

/-- Distinct owners are a property that every step keeps. -/
theorem ownersLaws : RegistrationLaws preset fun entries =>
    (entries.toList.map (·.validatorIndex)).Nodup where
  empty := by simp
  remove _ _ held := swapRemoveRegistration_nodup held
  request computed held := processValidatorPqRegistrationRequest_indices_nodup computed held

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_ownersDistinct {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    OwnersDistinct post (by decide) :=
  upgradeToHeze_holds ownersLaws ok

/-- Before PQ, an exit removes the validator's registration, which keeps the owners distinct. -/
theorem initiateValidatorExit_ownersDistinct {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  initiateValidatorExit_holds ownersLaws computed held

/-- Before PQ, queueing a consolidation removes the source's registration. -/
theorem queueConsolidation_ownersDistinct {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  queueConsolidation_holds ownersLaws ok held

/-- Slashing initiates an exit, then writes the validator and balances. -/
theorem slashValidator_ownersDistinct {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  slashValidator_holds ownersLaws ok held

/-- A Heze block keeps the owners distinct. -/
theorem processBlock_ownersDistinct {engine : ExecutionEngine preset fork} (before : fork < .pq)
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  processBlock_holds ownersLaws before ok held

/-- Ejection removes the registration; the other registry writes keep them. -/
theorem processRegistryUpdates_ownersDistinct (_before : fork < .pq)
    (ok : processRegistryUpdates config state = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  processRegistryUpdates_holds ownersLaws _before ok held

/-- Before PQ a slot keeps the owners distinct. -/
theorem advanceSlot_ownersDistinct {checks : SignatureChecks} (before : fork < .pq)
    (ok : advanceSlot config checks state = .ok after)
    (held : OwnersDistinct state heze) : OwnersDistinct after heze :=
  advanceSlot_holds ownersLaws before ok held

/-- An upgrade into Heze starts with no registration. -/
theorem upgradeNext_ownersDistinct {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (late : .hegota ≤ y.val.fork)
    (before : y.val.fork < .pq) : OwnersDistinct y.val.state ⟨late, before⟩ :=
  upgradeNext_holds ownersLaws ok late before

/-- From Heze until PQ, each validator of a run from genesis holds at most one registration. -/
theorem Run.validatorPqOwnersDistinct {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .pq),
      OwnersDistinct x.state ⟨heze, before⟩ :=
  run.registrationsHold ownersLaws genesis

/-! ## No loop of consolidations -/

/-- The stored consolidation entries, as edges from a source to its target.

A stale entry counts: its target may have changed or withdrawn its own registration. -/
def storedConsolidations (entries : Array ValidatorPQRegistration)
    (source target : ValidatorIndex) : Prop :=
  ∃ r ∈ entries, r.validatorIndex = source ∧ r.targetIndex = target ∧ source ≠ target

/-- Distinct owners, and a strict ranking of the stored consolidation entries. -/
def RankedRegistrations (entries : Array ValidatorPQRegistration) : Prop :=
  (entries.toList.map (·.validatorIndex)).Nodup ∧
    MassConsolidation.Ranked (storedConsolidations entries)

/-- Two members of a list with distinct keys and the same key are equal. -/
private theorem eq_of_key_eq {α β : Type} {key : α → β} :
    ∀ {l : List α}, (l.map key).Nodup → ∀ {x y}, x ∈ l → y ∈ l → key x = key y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem inY) h.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem inX) h.1
    · exact eq_of_key_eq h.2 inX inY e

/-- Every step keeps the owners distinct and the stored consolidation entries ranked.

A new consolidation names a target with a self-registration.

By distinct owners that is the target's only entry, so the target has no outgoing edge.

Raising the rank of the target then keeps the ranking strict (`MassConsolidation.Ranked.write`).

A self-registration and a removal only remove edges. -/
theorem rankedLaws : RegistrationLaws preset RankedRegistrations where
  empty := ⟨by simp, MassConsolidation.ranked_empty.remove fun _ _ ⟨_, member, _⟩ => by
    simp at member⟩
  remove _ _ held := ⟨swapRemoveRegistration_nodup held.1, held.2.remove
    fun _ _ ⟨r, member, edge⟩ =>
      ⟨r, (mem_swapRemoveRegistration (keys := (·.validatorIndex)) held.1 member).1, edge⟩⟩
  request computed held := by
    obtain ⟨owners, ranked⟩ := held
    refine ⟨processValidatorPqRegistrationRequest_indices_nodup computed owners, ?_⟩
    rcases processValidatorPqRegistrationRequest_entries computed with same | ⟨item, frame, named⟩
    · rw [same]
      exact ranked
    by_cases consolidation : isConsolidationEntry item = true
    · obtain ⟨self, selfMember, selfOwner, selfTarget⟩ := named consolidation
      have distinct : item.validatorIndex ≠ item.targetIndex := by
        simp only [isConsolidationEntry, bne_iff_ne, ne_eq] at consolidation
        exact fun equal => consolidation equal.symm
      refine ranked.write distinct ?_ ?_
      · -- The only entry of the target is its self-registration, which is no edge.
        rintro u ⟨r, member, owner, target, apart⟩
        have same := eq_of_key_eq owners (Array.mem_toList_iff.mpr member)
          (Array.mem_toList_iff.mpr selfMember) (owner.trans selfOwner.symm)
        subst same
        exact apart (selfTarget.symm.trans target)
      · rintro i j ⟨r, member, owner, target, apart⟩
        rcases frame r member with same | old
        · subst same
          exact .inr ⟨owner.symm, target.symm⟩
        · exact .inl ⟨r, old, owner, target, apart⟩
    · refine ranked.remove fun i j ⟨r, member, owner, target, apart⟩ => ?_
      rcases frame r member with same | old
      · subst same
        simp only [isConsolidationEntry, bne_iff_ne, ne_eq, Decidable.not_not] at consolidation
        exact absurd (owner.symm.trans (consolidation.symm.trans target)) apart
      · exact ⟨r, old, owner, target, apart⟩

/-- From Heze until PQ, the stored consolidation entries of a run from genesis form no loop.

Chains are possible, so this is what the stored entries give.

Only the entries that the upgrade applies form stars. -/
theorem Run.storedConsolidations_noLoop {g x : ForkedBeaconState preset}
    {checks : SignatureChecks} (run : Run config checks g x) (genesis : Genesis config checks g)
    (heze : .hegota ≤ x.fork) (before : x.fork < .pq) (index : ValidatorIndex) :
    ¬Relation.TransGen
      (storedConsolidations (x.state.validatorPqRegistrations ⟨heze, before⟩).data) index index :=
  (run.registrationsHold rankedLaws genesis heze before).2.noLoop

end EthLib.Consensus
