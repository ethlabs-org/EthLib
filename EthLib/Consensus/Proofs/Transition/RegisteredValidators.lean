module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Registered validators before the PQ fork

From genesis through Heze, every registered validator has compounding credentials and no exit.

From PQ an exit keeps the registration of its validator, so the property stops at PQ.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork}

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_registeredEligible {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    RegisteredValidatorsEligible post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  intro r member
  exact (Array.not_mem_empty r member).elim

/-- Before PQ, queueing a consolidation removes the source and changes no other registered validator. -/
theorem queueConsolidation_registeredEligible {electra : .pectra ≤ fork}
    (before : fork < .pq)
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  intro r member
  change r ∈ (if .pq ≤ fork then run.written.validatorPqRegistrations heze else
    ⟨(run.written.validatorPqRegistrations heze).data.filter (·.validatorIndex != sourceIndex)⟩).data at member
  rw [ite_eq_right (show ¬ .pq ≤ fork from Nat.not_le_of_lt before)] at member
  obtain ⟨old, other⟩ := Array.mem_filter.mp member
  change r ∈ (run.written.validatorPqRegistrations heze).data at old
  rw [written] at old
  obtain ⟨v, found, stays, compound⟩ := held r old
  refine ⟨v, ?_, stays, compound⟩
  change run.written.validators.data[r.validatorIndex.toNat]? = some v
  apply getValidator_eq_ok_iff.mp
  rw [getValidator_setValidator_of_ne run.writtenOk (by simpa using other)]
  exact getValidator_eq_ok_iff.mpr found

private theorem eligible_setValidatorAt {i : Nat} {v w : Validator}
    (read : getValidatorAt state i = .ok v) (write : state.setValidatorAt i w = .ok after)
    (keeps : v.exitEpoch = FAR_FUTURE_EPOCH → hasCompoundingWithdrawalCredential v = true →
      w.exitEpoch = FAR_FUTURE_EPOCH ∧ hasCompoundingWithdrawalCredential w = true)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
  intro r member
  obtain ⟨old, found, stays, compound⟩ := held r member
  by_cases same : i = r.validatorIndex.toNat
  · subst i
    obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp read).symm.trans found)
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
      keeps stays compound⟩
  · exact ⟨old, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, Ne.symm same] using found, stays, compound⟩

/-- Before PQ, slashing initiates an exit before the penalty and reward change balances. -/
theorem slashValidator_registeredEligible (before : fork < .pq) {index : ValidatorIndex}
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
  -- The change applies only to a BLS credential, which cannot already be compounding.
  simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
    run.blsPrefix] at compound
  contradiction

private theorem eligible_operations (before : fork < .pq) {checks : SignatureChecks}
    {body : BeaconBlockBody preset fork}
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegisteredValidatorsEligible s heze → RegisteredValidatorsEligible t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze early).elim)
    (fun step => initiateValidatorExit_registeredEligible before
      (processVoluntaryExit_initiates step))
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
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem eligible_withdrawalRequest (before : fork < .pq) {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases withdrawalRequest_cases before ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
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

private theorem eligible_consolidationRequest (before : fork < .pq) {electra : .pectra ≤ fork}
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
      simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential]⟩) held
  · exact queueConsolidation_registeredEligible before queue held

private theorem eligible_parent (before : fork < .pq) {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases processParentExecutionPayload_ok before ok with ⟨_, _, rfl⟩ |
    ⟨_, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩
  · exact held
  have zero : RegisteredValidatorsEligible settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (RegisteredValidatorsEligible · heze)
    (fun _ _ _ h ok => eligible_withdrawalRequest before ok h) one withdrawals
  have three := foldlM_ok_invariant (RegisteredValidatorsEligible · heze)
    (fun _ _ _ h ok => eligible_consolidationRequest before ok h) two consolidations
  have four := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have preserved := processParentPqRegistrations_eligible registrations five
  exact preserved

/-- A Heze block keeps registration eligibility through its parent payload and its operations. -/
theorem processBlock_registeredEligible (before : fork < .pq) {engine : ExecutionEngine preset fork}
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
    (fun early _ => (Nat.not_lt_of_ge heze early).elim)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  rw [dite_eq_left altair] at synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  have preserved := eligible_operations before operated (input held)
  exact preserved

/-- Before PQ, ejection removes the registration, and activation keeps credentials and exit. -/
theorem processRegistryUpdates_registeredEligible (before : fork < .pq)
    (ok : processRegistryUpdates config state = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze) before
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
    (ok : applyPendingDeposit config checks state d = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  have pushed := addValidatorToRegistry_validators_eq_push added
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  intro r mem
  obtain ⟨v, found, stays, compound⟩ := held r mem
  refine ⟨v, ?_, stays, compound⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [pushed, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]
  exact found

private theorem eligible_pendingConsolidations {electra : .pectra ≤ fork}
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

private theorem eligible_epoch (before : fork < .pq) {checks : SignatureChecks}
    (ok : processEpoch config checks state = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  let R := fun s t : BeaconState preset fork =>
    RegisteredValidatorsEligible s heze → RegisteredValidatorsEligible t heze
  apply (processEpoch_trace ok).transport R (fun _ => id) (fun a b => b ∘ a) _ held
  intro stage _ s t action h
  have edge := EpochStage.action_cases.mp action
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) heze
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge heze
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  have sync : .altair ≤ fork ∧ fork < .pq := ⟨altair, before⟩
  cases stage <;> simp only [EpochStage.Edge, altair, capella, electra, fulu, gloas,
    late, notPq, sync, ↓reduceDIte] at edge
  case justification => rw [processJustificationAndFinalization_eq edge]; exact h
  case inactivity => rw [processInactivityUpdates_frame edge]; exact h
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact h
  case reserveRewards => exact edge ▸ h
  case registry => exact processRegistryUpdates_registeredEligible before edge h
  case slashings => rw [processSlashings_frame edge]; exact h
  case eth1Reset => exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ before] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => eligible_pendingDeposit step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact eligible_pendingConsolidations edge h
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
  case preregistrationExpiry => exact edge ▸ h

private theorem eligible_slot (before : fork < .pq) {checks : SignatureChecks}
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

private theorem eligible_upgrade {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (late : .hegota ≤ y.val.fork)
    (before : y.val.fork < .pq) : RegisteredValidatorsEligible y.val.state late := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_registeredEligible upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- At Heze a registration names a validator with compounding credentials and no assigned exit.

From PQ an exit keeps the registration, so the run must end before PQ. -/
theorem Run.registeredEligible {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze := by
  induction run with
  | nil =>
    intro late
    rw [genesis.phase0] at late
    exact absurd late (by decide)
  | snoc _ step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
        ∀ h : .hegota ≤ z.fork, z.fork < .pq → RegisteredValidatorsEligible z.state h)
        (fun _ step late before => eligible_upgrade step late before)
        (fun h before => eligible_slot before slot (ih h before)) upgrades
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact fun h before => processBlock_registeredEligible before blockRun.processedOk
        (ih h before)

/-- From genesis, a validator with no assigned exit cannot withdraw and has not been slashed. -/
theorem Run.unassignedExit {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH ∧ v.slashed = false := by
  have ordered := run.exitWithdrawableOrder genesis v (Array.mem_of_getElem? found)
  rw [unassigned] at ordered
  refine ⟨UInt64.le_antisymm ?_ ordered, ?_⟩
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_pred_of_lt v.withdrawableEpoch.toNat_lt)
  · cases flag : v.slashed with
    | false => rfl
    | true => exact (run_slashed_exit_assigned run genesis caps delay i v found flag unassigned).elim

/-- A registered validator is unslashed even if it has not activated. -/
theorem Run.registeredValidator {g : ForkedBeaconState preset} {pre : BeaconState preset .hegota}
    {checks : SignatureChecks} (run : Run config checks g ⟨.hegota, pre⟩)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (r : ValidatorPQRegistration) (mem : r ∈ (pre.validatorPqRegistrations (by decide)).data) :
    ∃ v, pre.validators.data[r.validatorIndex.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      v.slashed = false ∧ hasCompoundingWithdrawalCredential v = true := by
  obtain ⟨v, found, stays, compound⟩ :=
    run.registeredEligible genesis (Nat.le_refl _) (by decide) r mem
  exact ⟨v, found, stays, (run.unassignedExit genesis caps delay found stays).2, compound⟩

/-- Every compounding validator in a reachable Heze state is within the Electra cap. -/
theorem Run.heze_compounding_balance_le {g : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) {v : Validator} (mem : v ∈ pre.validators.data)
    (compound : hasCompoundingWithdrawalCredential v = true) :
    v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  have bound := (Internal.CapStep.run run caps).1.capped genesis.effectiveBalance_capped v mem
  simpa [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ .hegota by decide,
    getMaxEffectiveBalance, compound] using bound

/-- Registrations retain their validator guarantees between the slot advance and fork upgrade. -/
theorem Run.registeredValidator_afterSlot {g : ForkedBeaconState preset}
    {pre next : BeaconState preset .hegota} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slot : advanceSlot config checks pre = .ok next) (r : ValidatorPQRegistration)
    (mem : r ∈ (next.validatorPqRegistrations (by decide)).data) :
    ∃ v, next.validators.data[r.validatorIndex.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      v.slashed = false ∧ hasCompoundingWithdrawalCredential v = true ∧
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  obtain ⟨v, found, stays, compound⟩ := eligible_slot (by decide) slot
    (run.registeredEligible genesis (Nat.le_refl _) (by decide)) r mem
  have kept := (Internal.CapStep.run run caps).1.trans (Internal.CapStep.slot slot).1
  have bound := kept.capped genesis.effectiveBalance_capped v (Array.mem_of_getElem? found)
  refine ⟨v, found, stays, ?_, compound, ?_⟩
  · cases flag : v.slashed with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, _, initialized⟩ := genesis
      have clean := initializeBeaconStateFromEth1_unslashed initialized
      cases old : g.state.validators.data[r.validatorIndex.toNat]? with
      | none =>
        exact (kept.appended delay _ v (Array.getElem?_eq_none_iff.mp old) found flag stays).elim
      | some w => exact (((kept.withdrawal _ w v old found).2 delay
          (clean _ (Array.mem_of_getElem? old)) flag).1 stays).elim
  · simpa [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ .hegota by decide,
      getMaxEffectiveBalance, compound] using bound

end EthLib.Consensus
