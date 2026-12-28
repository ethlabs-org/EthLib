module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistrationsRetained
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Registered keys are distinct, from Heze until Izar

From genesis through Heze, no two registrations that hold a key hold the same key.

No two registrations name the same validator.

The registrations of builders hold distinct keys too.

Heze starts with none.

A registration request takes a key that no registration of another validator holds.

Exits and consolidations keep the registrations.

The Izar upgrade reads it: two validators that registered one key would share it after the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .izar}

/-- From Heze, the self-registrations hold distinct keys.

Each validator holds at most one registration.

The registrations of builders hold distinct keys. -/
def PqKeysDistinct (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .izar) :
    Prop :=
  (validatorPqKeys state heze).Nodup ∧ OwnersDistinct state heze ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup

/-- The filter of the upgrade to Izar keeps the keys and the owners of the registrations distinct.

It keeps a sublist of them. -/
theorem PqKeysDistinct.removeUnfinalizedPqRegistrations {pre : BeaconState preset .hegota}
    (held : PqKeysDistinct pre (by decide)) :
    PqKeysDistinct (removeUnfinalizedPqRegistrations pre) (by decide) := by
  unfold PqKeysDistinct OwnersDistinct validatorPqKeys at *
  simp only [Array.toList_filter]
  exact ⟨held.1.sublist ((List.filter_sublist.filter _).map _),
    held.2.1.sublist (List.filter_sublist.map _), held.2.2.sublist (List.filter_sublist.map _)⟩

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_pqKeysDistinct {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    PqKeysDistinct post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  simp [PqKeysDistinct, OwnersDistinct, validatorPqKeys, upgradeHezeFields]

/-- An exit keeps the registrations of builders. -/
private theorem initiateValidatorExit_builderPqRegistrations {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    after.builderPqRegistrations = state.builderPqRegistrations := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rfl

/-- A queued consolidation keeps the registrations of builders. -/
private theorem queueConsolidation_builderPqRegistrations {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) :
    after.builderPqRegistrations = state.builderPqRegistrations := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have write := run.writtenOk
  rw [setValidator_eq_setValidatorAt] at write
  obtain ⟨_, written⟩ := setValidatorAt_ok write
  change run.written.builderPqRegistrations = _
  rw [written]
  rfl

/-- A write of the registry keeps the registrations. -/
private theorem pqKeys_putValidator {i : Nat} {inside : i < state.validators.data.size}
    {v : Validator} (held : PqKeysDistinct state heze) :
    PqKeysDistinct (state.putValidator i inside v) heze := held

/-- An exit leaves registered keys and owners unchanged. -/
theorem initiateValidatorExit_pqKeysDistinct {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  unfold PqKeysDistinct OwnersDistinct validatorPqKeys
  rw [initiateValidatorExit_validatorPqRegistrations computed,
    initiateValidatorExit_builderPqRegistrations computed]
  exact held

/-- Queueing a consolidation keeps the source's registration. -/
theorem queueConsolidation_pqKeysDistinct {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  unfold PqKeysDistinct OwnersDistinct validatorPqKeys
  rw [queueConsolidation_validatorPqRegistrations ok, queueConsolidation_builderPqRegistrations ok]
  exact held

/-- A setter of one validator keeps the registrations. -/
private theorem pqKeys_setValidatorAt {i : Nat} {w : Validator}
    (write : state.setValidatorAt i w = .ok after) (held : PqKeysDistinct state heze) :
    PqKeysDistinct after heze := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok write
  exact held

/-- Slashing initiates an exit, then writes the validator and balances. -/
theorem slashValidator_pqKeysDistinct {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_pqKeysDistinct run.exitedOk held
  have write := run.markedOk
  rw [setValidator_eq_setValidatorAt] at write
  have marked := pqKeys_setValidatorAt write exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.whistleblowerPaidOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change PqKeysDistinct run.raised heze
  rw [raised]
  change PqKeysDistinct run.lowered heze
  rw [lowered]
  exact marked

private theorem pqKeys_operations {checks : SignatureChecks} {body : BeaconBlockBody preset fork}
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  let R := fun s t : BeaconState preset fork => PqKeysDistinct s heze → PqKeysDistinct t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step => initiateValidatorExit_pqKeysDistinct (processVoluntaryExit_initiates step))
    (fun step => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok step
      have write := run.nextOk
      rw [setValidator_eq_setValidatorAt] at write
      exact pqKeys_setValidatorAt write)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (PqKeysDistinct · heze) (fun _ _ _ h x =>
    slashValidator_pqKeysDistinct (slashValidator_of_processProposerSlashing x) h) held prop
  have hs := foldlM_ok_invariant (PqKeysDistinct · heze) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => PqKeysDistinct pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact slashValidator_pqKeysDistinct slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (PqKeysDistinct · heze) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem pqKeys_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact initiateValidatorExit_pqKeysDistinct exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem pqKeys_consolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, _, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change PqKeysDistinct run.queued heze
    rw [written]
    change PqKeysDistinct run.switched heze
    have write := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at write
    exact pqKeys_setValidatorAt write held
  · exact queueConsolidation_pqKeysDistinct queue held

/-- A payload's registration requests keep the owners distinct. -/
private theorem pqKeys_parentPqRegistrations {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : PqKeysDistinct mid heze := foldlM_ok_invariant (PqKeysDistinct · heze)
    (fun _ _ _ old ok => ⟨processValidatorPqRegistrationRequest_keys_nodup ok old.1 old.2.1,
      processValidatorPqRegistrationRequest_indices_nodup ok old.2.1, by
        obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq ok
        exact old.2.2⟩) held validators
  exact foldlM_ok_invariant (PqKeysDistinct · heze) (fun _ _ _ old ok => by
    have data := processBuilderPqRegistrationRequest_data_nodup ok old.2.2
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact ⟨old.1, old.2.1, data⟩) first builders

private theorem pqKeys_parent {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  have before : fork < .izar := heze.2
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩
  · exact held
  have zero : PqKeysDistinct settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (PqKeysDistinct · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok_of_lt_izar before ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (PqKeysDistinct · heze)
    (fun _ _ _ h ok => pqKeys_withdrawalRequest ok h) one withdrawals
  have three := foldlM_ok_invariant (PqKeysDistinct · heze)
    (fun _ _ _ h ok => pqKeys_consolidationRequest ok h) two consolidations
  have four := foldlM_ok_invariant (PqKeysDistinct · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (PqKeysDistinct · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have preserved := pqKeys_parentPqRegistrations registrations five
  exact preserved

/-- A Heze block keeps the owners distinct. -/
theorem processBlock_pqKeysDistinct {engine : ExecutionEngine preset fork}
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  let R := fun s t : BeaconState preset fork => PqKeysDistinct s heze → PqKeysDistinct t heze
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => pqKeys_parent paid)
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
  have preserved := pqKeys_operations operated (input held)
  exact preserved

/-- Registry writes keep registrations, including on ejection. -/
theorem processRegistryUpdates_pqKeysDistinct
    (ok : processRegistryUpdates config state = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (PqKeysDistinct · heze) ?_ held ok
  intro epoch _ current i next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact pqKeys_setValidatorAt write prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact initiateValidatorExit_pqKeysDistinct exit prior
  split at step
  · exact pqKeys_setValidatorAt (liftAccessor_ok.mp step) prior
  · cases step
    exact prior

/-- Before Izar a pending deposit writes no registration. -/
private theorem pqKeys_pendingDeposit {checks : SignatureChecks} {d : PendingDeposit}
    (ok : applyPendingDeposit config checks state d = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt heze.2)
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
  exact held

private theorem pqKeys_pendingConsolidations {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork => PqKeysDistinct s heze → PqKeysDistinct t heze
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id)
    (fun _ _ => trivial) passed).2 held

private theorem pqKeys_epoch {checks : SignatureChecks}
    (ok : processEpoch config checks state = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  have before : fork < .izar := heze.2
  let R := fun s t : BeaconState preset fork => PqKeysDistinct s heze → PqKeysDistinct t heze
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
  case registry => exact processRegistryUpdates_pqKeysDistinct edge h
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
      (fun step => pqKeys_pendingDeposit step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact pqKeys_pendingConsolidations edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (PqKeysDistinct · heze) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, _, _, _, _, write⟩ := step
    exact pqKeys_setValidatorAt write prior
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

/-- Before Izar a slot keeps the owners distinct. -/
theorem advanceSlot_pqKeysDistinct {checks : SignatureChecks}
    (ok : advanceSlot config checks state = .ok after)
    (held : PqKeysDistinct state heze) : PqKeysDistinct after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : PqKeysDistinct run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact held
  change PqKeysDistinct run.epoched heze
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact pqKeys_epoch epoch cached
  · exact same ▸ cached

/-- An upgrade into Heze starts with no registration, and the upgrade to Izar removes the lists. -/
theorem upgradeNext_pqKeysDistinct {checks : SignatureChecks} {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y)
    -- The upgrade to Izar removes the registration lists, so only Heze holds them.
    (holds : ∀ (late : .hegota ≤ x.fork) (before : x.fork < .izar),
      PqKeysDistinct x.state ⟨late, before⟩)
    (late : .hegota ≤ y.val.fork) (before : y.val.fork < .izar) :
    PqKeysDistinct y.val.state ⟨late, before⟩ := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_pqKeysDistinct upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- From Heze until Izar, a run keeps the registered keys and their owners distinct. -/
theorem Run.pqKeysDistinct {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x)
    -- At a start in Heze, the registrations hold distinct keys and owners.
    (start : ∀ heze : .hegota ≤ g.fork ∧ g.fork < .izar, PqKeysDistinct g.state heze) :
    -- At the end the registrations, if any, hold distinct keys and owners.
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .izar),
      PqKeysDistinct x.state ⟨heze, before⟩ := by
  induction run with
  | nil => exact fun late before => start ⟨late, before⟩
  | snoc pre step ih =>
    intro late before
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le before
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
        ∀ (h : .hegota ≤ z.fork) (early : z.fork < .izar), PqKeysDistinct z.state ⟨h, early⟩)
        (fun {_ post} held step h early => upgradeNext_pqKeysDistinct step held h early)
        (fun h _ => advanceSlot_pqKeysDistinct slot (ih h middle)) upgrades
        late before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_pqKeysDistinct blockRun.processedOk (ih late middle)

/-- From Heze until Izar, the registrations of a run from genesis hold distinct keys and owners. -/
theorem Run.validatorPqKeysDistinct {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .izar),
      PqKeysDistinct x.state ⟨heze, before⟩ :=
  -- Genesis is a Phase 0 state, which has no registrations.
  run.pqKeysDistinct fun heze => absurd heze.1 (by rw [genesis.phase0]; decide)

end EthLib.Consensus
