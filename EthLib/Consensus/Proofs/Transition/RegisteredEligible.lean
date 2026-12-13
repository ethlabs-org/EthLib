module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Registered validators are eligible, from Heze until PQ

From genesis through Heze, every registered validator has execution credentials and no exit.

From genesis through Heze, it also holds only one registration.

PQ keeps a registration when its validator exits, so the property stops at PQ.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_registeredEligible {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    RegisteredValidatorsEligible post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  exact And.intro (fun r member => (Array.not_mem_empty r member).elim)
    (by simp [upgradeHezeFields])

/-- Before PQ, queueing a consolidation removes the source and keeps every other registration. -/
theorem queueConsolidation_registeredEligible {electra : .pectra ≤ fork}
    (before : fork < .pq)
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  have distinct : ((run.written.validatorPqRegistrations heze).data.toList.map
      (·.validatorIndex)).Nodup := by
    rw [written]
    exact held.ownersDistinct
  refine And.intro (fun r member => ?_)
    (removeValidatorPqRegistration_nodup (index := sourceIndex) distinct)
  change r ∈ (if .pq ≤ fork then run.written.validatorPqRegistrations heze else
    ⟨swapRemoveRegistration (run.written.validatorPqRegistrations heze).data
      (·.validatorIndex == sourceIndex)⟩).data at member
  rw [ite_eq_right (show ¬ .pq ≤ fork from Nat.not_le_of_lt before)] at member
  -- The source has at most one registration, and the consolidation removed it.
  obtain ⟨old, other⟩ := mem_swapRemoveRegistration distinct member
  change r ∈ (run.written.validatorPqRegistrations heze).data at old
  rw [written] at old
  obtain ⟨v, found, stays, compound⟩ := held.eligible r old
  refine ⟨v, ?_, stays, compound⟩
  change run.written.validators.data[r.validatorIndex.toNat]? = some v
  apply getValidator_eq_ok_iff.mp
  rw [getValidator_setValidator_of_ne run.writtenOk other]
  exact getValidator_eq_ok_iff.mpr found

private theorem eligible_setValidatorAt {i : Nat} {v w : Validator}
    (read : getValidatorAt state i = .ok v) (write : state.setValidatorAt i w = .ok after)
    (keeps : v.exitEpoch = FAR_FUTURE_EPOCH → hasExecutionWithdrawalCredential v = true →
      w.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential w = true)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
  refine And.intro (fun r member => ?_) held.ownersDistinct
  obtain ⟨old, found, stays, compound⟩ := held.eligible r member
  by_cases same : i = r.validatorIndex.toNat
  · subst i
    obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp read).symm.trans found)
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
      keeps stays compound⟩
  · exact ⟨old, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, Ne.symm same] using found, stays, compound⟩

/-- Slashing initiates an exit before the penalty and whistleblower reward change balances. -/
theorem slashValidator_registeredEligible {index : ValidatorIndex} (before : fork < .pq)
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_registeredEligible before run.exitedOk held
  have read := run.validatorOk
  have write := run.markedOk
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  have marked := eligible_setValidatorAt read write (fun a b => ⟨a, b⟩) exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change RegisteredValidatorsEligible run.raised heze
  rw [raised]
  change RegisteredValidatorsEligible run.lowered heze
  rw [lowered]
  exact marked

private theorem eligible_blsChange {checks : SignatureChecks} {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have read := run.validatorOk
  have write := run.nextOk
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  apply eligible_setValidatorAt read write _ held
  intro _ compound
  -- The change applies only to a BLS credential, which is not an execution credential.
  simp only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
    hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, run.blsPrefix]
    at compound
  contradiction

private theorem eligible_operations {checks : SignatureChecks} {body : BeaconBlockBody preset fork}
    (before : fork < .pq)
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegisteredValidatorsEligible s heze → RegisteredValidatorsEligible t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step =>
      initiateValidatorExit_registeredEligible before (processVoluntaryExit_initiates step))
    (fun step => eligible_blsChange step)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h x =>
    slashValidator_registeredEligible before (slashValidator_of_processProposerSlashing x) h)
    held prop
  have hs := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => RegisteredValidatorsEligible pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact slashValidator_registeredEligible before slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (RegisteredValidatorsEligible · heze) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem eligible_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (before : fork < .pq)
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact initiateValidatorExit_registeredEligible before exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem eligible_consolidationRequest {electra : .pectra ≤ fork} (before : fork < .pq)
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, _, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change RegisteredValidatorsEligible run.queued heze
    rw [written]
    change RegisteredValidatorsEligible run.switched heze
    have read := run.validatorOk
    have write := run.switchedOk
    rw [getValidator_eq_getValidatorAt] at read
    rw [setValidator_eq_setValidatorAt] at write
    exact eligible_setValidatorAt read write (fun a _ => ⟨a, by
      simp [hasExecutionWithdrawalCredential, hasCompoundingWithdrawalCredential,
        isCompoundingWithdrawalCredential]⟩) held
  · exact queueConsolidation_registeredEligible before queue held

private theorem eligible_parent {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    (before : fork < .pq)
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, -, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩ | ⟨-, pq, -⟩
  · exact held
  -- The PQ parent path is outside: the invariant is stated before PQ.
  rotate_left
  · exact absurd before (Nat.not_lt_of_ge pq)
  have zero : RegisteredValidatorsEligible settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok before ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (RegisteredValidatorsEligible · heze)
    (fun _ _ _ h ok => eligible_withdrawalRequest before ok h) one withdrawals
  have three := foldlM_ok_invariant (RegisteredValidatorsEligible · heze)
    (fun _ _ _ h ok => eligible_consolidationRequest before ok h) two consolidations
  have four := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have preserved := processParentPqRegistrations_eligible registrations five
  exact preserved

/-- A Heze block keeps registration eligibility through its parent payload and its operations. -/
theorem processBlock_registeredEligible {engine : ExecutionEngine preset fork} (before : fork < .pq)
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegisteredValidatorsEligible s heze → RegisteredValidatorsEligible t heze
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => eligible_parent before paid)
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
  have preserved := eligible_operations before operated (input held)
  exact preserved

/-- Ejection removes the source registration; activation does not change its credentials or exit. -/
theorem processRegistryUpdates_registeredEligible (before : fork < .pq)
    (ok : processRegistryUpdates config state = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (RegisteredValidatorsEligible · heze) ?_ held ok
  intro epoch _ current i next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact eligible_setValidatorAt read write (fun a b => ⟨a, b⟩) prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact initiateValidatorExit_registeredEligible before exit prior
  split at step
  · exact eligible_setValidatorAt read (liftAccessor_ok.mp step) (fun a b => ⟨a, b⟩) prior
  · cases step
    exact prior

private theorem eligible_pendingDeposit {checks : SignatureChecks} {d : PendingDeposit}
    (before : fork < .pq) (ok : applyPendingDeposit config checks state d = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  -- An exit at once cannot happen before PQ.
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt before)
  have pushed := addValidatorToRegistry_validators_eq_push added
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  refine And.intro (fun r mem => ?_) held.ownersDistinct
  obtain ⟨v, found, stays, compound⟩ := held.eligible r mem
  refine ⟨v, ?_, stays, compound⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [pushed, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]
  exact found

private theorem eligible_pendingConsolidations {electra : .pectra ≤ fork} (_before : fork < .pq)
    (ok : processPendingConsolidations state electra = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork =>
    RegisteredValidatorsEligible s heze → RegisteredValidatorsEligible t heze
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id) (fun _ _ => trivial) passed).2 held

private theorem eligible_epoch {checks : SignatureChecks} (before : fork < .pq)
    (ok : processEpoch config checks state = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegisteredValidatorsEligible s heze → RegisteredValidatorsEligible t heze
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
  case registry => exact processRegistryUpdates_registeredEligible before edge h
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
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ before] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => eligible_pendingDeposit before step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact eligible_pendingConsolidations before edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (RegisteredValidatorsEligible · heze) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, read, _, _, _, _, write⟩ := step
    exact eligible_setValidatorAt read write (fun a b => ⟨a, b⟩) prior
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

theorem advanceSlot_registeredEligible {checks : SignatureChecks} (before : fork < .pq)
    (ok : advanceSlot config checks state = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : RegisteredValidatorsEligible run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact held
  change RegisteredValidatorsEligible run.epoched heze
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact eligible_epoch before epoch cached
  · exact same ▸ cached

theorem upgradeNext_registeredEligible {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (late : .hegota ≤ y.val.fork)
    (before : y.val.fork < .pq) :
    RegisteredValidatorsEligible y.val.state ⟨late, before⟩ := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_registeredEligible upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- A Heze registration names a validator with execution credentials and no assigned exit.

From PQ an exit keeps the registration, so the run must end before PQ. -/
theorem Run.registeredEligible {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .pq),
      RegisteredValidatorsEligible x.state ⟨heze, before⟩ := by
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
        ∀ (h : .hegota ≤ z.fork) (early : z.fork < .pq),
          RegisteredValidatorsEligible z.state ⟨h, early⟩)
        (fun {_ post} _ step h early => upgradeNext_registeredEligible step h early)
        (fun h early => advanceSlot_registeredEligible early slot (ih h middle)) upgrades
        late before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_registeredEligible before blockRun.processedOk (ih late middle)

end EthLib.Consensus
