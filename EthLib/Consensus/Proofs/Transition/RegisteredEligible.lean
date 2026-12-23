module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.RegistrationsRetained
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Registrations from Heze until Izar: what a run keeps

From Heze a validator keeps its PQ registration through an exit and through a consolidation of
which it is the source (ethlabs-org/consensus-specs 28bf3801c, PR 6050). So a registered
validator may have started to exit.

A run from genesis keeps two facts about the registrations of validators instead of the old
no-exit invariant:

- each names a validator with execution credentials (`Run.registeredCredentialed`);
- no two name the same validator (`Run.registrationOwnersDistinct`).

The Izar state holds no registration list, so the facts are stated only for states before Izar.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .izar}

/-- The two facts about the registrations of validators that a run keeps from Heze until Izar. -/
def RegistrationsReachable (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  RegisteredValidatorsCredentialed state heze ∧
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup

/-- Each registration names a validator with execution credentials. -/
theorem RegistrationsReachable.credentialed (held : RegistrationsReachable state heze) :
    RegisteredValidatorsCredentialed state heze :=
  held.1

/-- No two registrations name the same validator. -/
theorem RegistrationsReachable.ownersDistinct (held : RegistrationsReachable state heze) :
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup :=
  held.2

/-- A step that keeps the registrations of validators keeps the facts about the list. -/
private theorem reachable_of_registrations
    (same : after.validatorPqRegistrations = state.validatorPqRegistrations)
    (credentialed : RegisteredValidatorsCredentialed after heze)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze :=
  ⟨credentialed, by rw [same]; exact held.ownersDistinct⟩

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_registrationsReachable {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    RegistrationsReachable post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  exact ⟨fun r member => (Array.not_mem_empty r member).elim,
    by simp [upgradeHezeFields]⟩

/-- Writing a validator with execution credentials keeps each registration's validator
credentialed. -/
private theorem credentialed_setValidator {index : ValidatorIndex} {w : Validator}
    (write : state.setValidator index w = .ok after)
    (compound : hasExecutionWithdrawalCredential w = true)
    (held : RegisteredValidatorsCredentialed state heze) :
    RegisteredValidatorsCredentialed after heze := by
  rw [setValidator_eq_setValidatorAt] at write
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
  intro r member
  obtain ⟨old, found, credentials⟩ := held r member
  by_cases same : index.toNat = r.validatorIndex.toNat
  · rw [← same]
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      inside], compound⟩
  · exact ⟨old, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, Ne.symm same] using found, credentials⟩

/-- Writing a validator that keeps the execution credentials of the old one keeps each
registration's validator credentialed. -/
private theorem credentialed_setValidatorAt {i : Nat} {v w : Validator}
    (read : getValidatorAt state i = .ok v) (write : state.setValidatorAt i w = .ok after)
    (keeps : hasExecutionWithdrawalCredential v = true → hasExecutionWithdrawalCredential w = true)
    (held : RegisteredValidatorsCredentialed state heze) :
    RegisteredValidatorsCredentialed after heze := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
  intro r member
  obtain ⟨old, found, compound⟩ := held r member
  by_cases same : i = r.validatorIndex.toNat
  · subst i
    obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp read).symm.trans found)
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
      keeps compound⟩
  · exact ⟨old, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, Ne.symm same] using found, compound⟩

/-- An exit keeps the registrations and the credentials of every validator.

The validator may have a registration, which it keeps (45f5866cb). -/
theorem initiateValidatorExit_registrationsReachable {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  refine reachable_of_registrations (initiateValidatorExit_validatorPqRegistrations computed) ?_
    held
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact held.credentialed
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set
  refine credentialed_setValidatorAt (v := v) ?_ set ?_ ?_
  · have read := getValidatorAt_eq_ok_iff.mp found
    exact getValidatorAt_eq_ok_iff.mpr read
  · exact fun compound => compound
  · exact held.credentialed

/-- Before Izar, queueing a consolidation keeps every registration.

The source gets an exit, and its credentials stay the execution credentials that the request
checked. -/
theorem queueConsolidation_registrationsReachable {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (compound : hasExecutionWithdrawalCredential source = true)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  refine reachable_of_registrations (queueConsolidation_validatorPqRegistrations ok) ?_ held
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have written := credentialed_setValidator (heze := heze) run.writtenOk compound held.credentialed
  exact written

private theorem reachable_setValidatorAt {i : Nat} {v w : Validator}
    (read : getValidatorAt state i = .ok v) (write : state.setValidatorAt i w = .ok after)
    (keeps : hasExecutionWithdrawalCredential v = true → hasExecutionWithdrawalCredential w = true)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  have credentialed := credentialed_setValidatorAt read write keeps held.credentialed
  obtain ⟨_, rfl⟩ := setValidatorAt_ok write
  exact ⟨credentialed, held.ownersDistinct⟩

/-- Slashing initiates an exit before the penalty and whistleblower reward change balances. -/
theorem slashValidator_registrationsReachable {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_registrationsReachable run.exitedOk held
  have read := run.validatorOk
  have write := run.markedOk
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  have marked := reachable_setValidatorAt read write id exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change RegistrationsReachable run.raised heze
  rw [raised]
  change RegistrationsReachable run.lowered heze
  rw [lowered]
  exact marked

private theorem reachable_blsChange {checks : SignatureChecks} {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have read := run.validatorOk
  have write := run.nextOk
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  apply reachable_setValidatorAt read write _ held
  intro compound
  -- The change applies only to a BLS credential, which is not an execution credential.
  simp only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
    hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, run.blsPrefix]
    at compound
  contradiction

private theorem reachable_operations {checks : SignatureChecks} {body : BeaconBlockBody preset fork}
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegistrationsReachable s heze → RegistrationsReachable t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step =>
      initiateValidatorExit_registrationsReachable (processVoluntaryExit_initiates step))
    (fun step => reachable_blsChange step)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (RegistrationsReachable · heze) (fun _ _ _ h x =>
    slashValidator_registrationsReachable (slashValidator_of_processProposerSlashing x) h)
    held prop
  have hs := foldlM_ok_invariant (RegistrationsReachable · heze) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => RegistrationsReachable pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact slashValidator_registrationsReachable slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (RegistrationsReachable · heze) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem reachable_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact initiateValidatorExit_registrationsReachable exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem reachable_consolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, accepted, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change RegistrationsReachable run.queued heze
    rw [written]
    change RegistrationsReachable run.switched heze
    have read := run.validatorOk
    have write := run.switchedOk
    rw [getValidator_eq_getValidatorAt] at read
    rw [setValidator_eq_setValidatorAt] at write
    exact reachable_setValidatorAt read write (fun _ => by
      simp [hasExecutionWithdrawalCredential, hasCompoundingWithdrawalCredential,
        isCompoundingWithdrawalCredential]) held
  · exact queueConsolidation_registrationsReachable queue accepted.execution held

private theorem reachable_parent {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, -, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩ | ⟨-, pq, -⟩
  · exact held
  -- The PQ parent path is outside: the invariant is stated before Izar.
  rotate_left
  · exact absurd heze.2 (Nat.not_lt_of_ge pq)
  have zero : RegistrationsReachable settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (RegistrationsReachable · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok heze.2 ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (RegistrationsReachable · heze)
    (fun _ _ _ h ok => reachable_withdrawalRequest ok h) one withdrawals
  have three := foldlM_ok_invariant (RegistrationsReachable · heze)
    (fun _ _ _ h ok => reachable_consolidationRequest ok h) two consolidations
  have four := foldlM_ok_invariant (RegistrationsReachable · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (RegistrationsReachable · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have credentialed := processParentPqRegistrations_credentialed registrations five.credentialed
  have owners := processParentPqRegistrations_indices_nodup registrations five.ownersDistinct
  exact ⟨credentialed, owners⟩

/-- A Heze block keeps the facts about the registrations through its parent payload and its
operations. -/
theorem processBlock_registrationsReachable {engine : ExecutionEngine preset fork}
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegistrationsReachable s heze → RegistrationsReachable t heze
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => reachable_parent paid)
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
  have preserved := reachable_operations operated (input held)
  exact preserved

/-- Ejection starts an exit, which keeps the registrations; no update changes credentials. -/
theorem processRegistryUpdates_registrationsReachable
    (ok : processRegistryUpdates config state = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (RegistrationsReachable · heze) ?_ held ok
  intro epoch _ current i next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact reachable_setValidatorAt read write id prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact initiateValidatorExit_registrationsReachable exit prior
  split at step
  · exact reachable_setValidatorAt read (liftAccessor_ok.mp step) id prior
  · cases step
    exact prior

private theorem reachable_pendingDeposit {checks : SignatureChecks} {d : PendingDeposit}
    (ok : applyPendingDeposit config checks state d = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  -- An exit at once cannot happen before Izar.
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt heze.2)
  have pushed := addValidatorToRegistry_validators_eq_push added
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  refine ⟨fun r mem => ?_, held.ownersDistinct⟩
  obtain ⟨v, found, compound⟩ := held.credentialed r mem
  refine ⟨v, ?_, compound⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [pushed, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]
  exact found

private theorem reachable_pendingConsolidations {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork =>
    RegistrationsReachable s heze → RegistrationsReachable t heze
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id) (fun _ _ => trivial) passed).2 held

private theorem reachable_epoch {checks : SignatureChecks}
    (ok : processEpoch config checks state = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  have before : fork < .izar := heze.2
  let R := fun s t : BeaconState preset fork =>
    RegistrationsReachable s heze → RegistrationsReachable t heze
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
  case registry => exact processRegistryUpdates_registrationsReachable edge h
  case slashings => rw [processSlashings_frame edge]; exact h
  case eth1Reset => exact edge ▸ h
  case preregistrationExpiry =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  -- The attesting set update runs only from PQ.
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide : Fork.izar < .pq)))
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _
      (Nat.lt_trans before (by decide : Fork.izar < .pq))] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => reachable_pendingDeposit step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact reachable_pendingConsolidations edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (RegistrationsReachable · heze) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, read, _, _, _, _, write⟩ := step
    exact reachable_setValidatorAt read write id prior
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

theorem advanceSlot_registrationsReachable {checks : SignatureChecks}
    (ok : advanceSlot config checks state = .ok after)
    (held : RegistrationsReachable state heze) : RegistrationsReachable after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : RegistrationsReachable run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact held
  change RegistrationsReachable run.epoched heze
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact reachable_epoch epoch cached
  · exact same ▸ cached

theorem upgradeNext_registrationsReachable {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y)
    -- The upgrade to Izar removes the registration lists, so only Heze holds them.
    (holds : ∀ (late : .hegota ≤ x.fork) (before : x.fork < .izar),
      RegistrationsReachable x.state ⟨late, before⟩)
    (late : .hegota ≤ y.val.fork) (before : y.val.fork < .izar) :
    RegistrationsReachable y.val.state ⟨late, before⟩ := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_registrationsReachable upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- **From Heze until Izar a run keeps the two facts about the registrations of validators.**

The Izar state holds no registration list, so the facts are stated only before Izar. -/
theorem Run.registrationsReachable {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .izar),
      RegistrationsReachable x.state ⟨heze, before⟩ := by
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
        ∀ (h : .hegota ≤ z.fork) (early : z.fork < .izar),
          RegistrationsReachable z.state ⟨h, early⟩)
        (fun {_ post} held step h early => upgradeNext_registrationsReachable step held h early)
        (fun h _ => advanceSlot_registrationsReachable slot (ih h middle)) upgrades
        late before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_registrationsReachable blockRun.processedOk (ih late middle)

/-- **From Heze until Izar each registration of a reached state names a validator with execution
credentials.**

The validator may have started to exit since it registered. -/
theorem Run.registeredCredentialed {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) (heze : .hegota ≤ x.fork)
    (before : x.fork < .izar) : RegisteredValidatorsCredentialed x.state ⟨heze, before⟩ :=
  (run.registrationsReachable genesis heze before).credentialed

/-- **From Heze until Izar no two registrations of a reached state name the same validator.** -/
theorem Run.registrationOwnersDistinct {g x : ForkedBeaconState preset}
    {checks : SignatureChecks} (run : Run config checks g x) (genesis : Genesis config checks g)
    (heze : .hegota ≤ x.fork) (before : x.fork < .izar) :
    ((x.state.validatorPqRegistrations ⟨heze, before⟩).data.toList.map (·.validatorIndex)).Nodup :=
  (run.registrationsReachable genesis heze before).ownersDistinct

end EthLib.Consensus
