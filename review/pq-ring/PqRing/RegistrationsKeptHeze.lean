import PqRing.Model
import PqRing.Keys
import PqRing.Upgrade
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra

/-!
# RegistrationsKept, the Heze arm: a lost registration is an exit

Ring row b306 (#13 r568 item 4, narrowed by r569; statements.md, crossing section 2).

M6g's `RegistrationsKeptAt` assumes that an index registered at `x` keeps its registration.

It asks this of an index still active at the Heze state the upgrade reads.

Before PQ that fails: starting an exit (`initiateValidatorExit`) drops the registration.

So does queueing a consolidation (`queueConsolidation`).

No other Heze step removes one: a registration request replaces or appends by index.

This file states the exits that break it.
- `lostRegistrations x y`: the indices registered at `x`, active at `y` and not registered at `y`.
- **H1** (`Run.lostRegistration_exit`): on a run from Heze before PQ, a lost index had no exit.
- At `y` the lost index has an exit after the current epoch.
- `Run.lostRegistration_charged`: the run charges that exit (`Run.departureCharges`).
- **H2** (`Run.lostStake_le`): the lost stake is within the exit reserve at `y`.
- `Run.exitReserveWithin_le` bounds that reserve by its churn and an explicit excess `R`.
- **H3** (`registration_crossing`): across the upgrade, with R2's PQ arm, four cases remain (r2180).
- A registration at `x` is kept, lost before the upgrade, or its index is inactive there.
- Or the upgrade drops it: its last write is late, or it names a derived key.

The weight is the effective balance, `balanceAt`, as in `exitReserveWithin`.
-/

namespace EthLib.Consensus.Ring

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The registrations that a run loses -/

/-- A PQ registration names the index. Before Heze no index is registered. -/
def RegisteredAt (s : BeaconState preset fork) (i : ValidatorIndex) : Prop :=
  ∃ during : .hegota ≤ fork ∧ fork < .izar,
    (s.validatorPqRegistrations during).data.any (·.validatorIndex == i) = true

/-- The validator at the index has an assigned exit. -/
def ExitAssigned (s : BeaconState preset fork) (i : ValidatorIndex) : Prop :=
  ∃ v, s.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- The index is registered, or its validator has an assigned exit.

Before PQ a step keeps this: a registration goes only when the exit is assigned. -/
def Held (s : BeaconState preset fork) (i : ValidatorIndex) : Prop :=
  RegisteredAt s i ∨ ExitAssigned s i

open Classical in
/-- The indices registered at `x`, active at `y` and no longer registered at `y`.

These are the indices that M6g's `RegistrationsKeptAt x y` rules out. -/
noncomputable def lostRegistrations {f g : Fork} (x : BeaconState preset f)
    (y : BeaconState preset g) : Finset ValidatorIndex :=
  (Consensus.getActiveValidatorIndices y (getCurrentEpoch y)).toFinset.filter fun i =>
    RegisteredAt x i ∧ ¬ RegisteredAt y i

/-! ## Steps that write one validator -/

/-- A write keeps an index held when it keeps an assigned exit of the validator it writes. -/
private theorem held_setValidatorAt {position : Nat} {old new : Validator}
    (read : getValidatorAt state position = .ok old)
    (write : state.setValidatorAt position new = .ok after)
    (keeps : old.exitEpoch ≠ FAR_FUTURE_EPOCH → new.exitEpoch ≠ FAR_FUTURE_EPOCH)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
  rcases held with registered | ⟨v, found, assigned⟩
  · exact .inl registered
  · refine .inr ?_
    by_cases same : position = i.toNat
    · subst same
      obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp read).symm.trans found)
      exact ⟨new, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
        keeps assigned⟩
    · exact ⟨v, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, same] using found, assigned⟩

private theorem held_setValidator {index : ValidatorIndex} {old new : Validator}
    (read : getValidator state index = .ok old)
    (write : state.setValidator index new = .ok after)
    (keeps : old.exitEpoch ≠ FAR_FUTURE_EPOCH → new.exitEpoch ≠ FAR_FUTURE_EPOCH)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  exact held_setValidatorAt read write keeps held

/-- A checked addition of a positive delay leaves the exit epoch below the far future. -/
private theorem exit_ne_far_of_delay {exitEpoch withdrawable : Epoch}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (added :
      Uint64.addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawable) :
    exitEpoch ≠ FAR_FUTURE_EPOCH := by
  intro far
  have fits := (Uint64.addChecked_ok_iff.mp added).1
  rw [far] at fits
  change 18446744073709551615 + _ < 18446744073709551616 at fits
  omega

/-- Removing the registration of one index keeps the registrations of the others. -/
private theorem registeredAt_removeValidatorPqRegistration (_before : fork < .izar)
    {index i : ValidatorIndex} (other : i ≠ index)
    (registered : RegisteredAt state i) :
    RegisteredAt (removeValidatorPqRegistration state index) i := by
  obtain ⟨during, any⟩ := registered
  refine ⟨during, ?_⟩
  obtain ⟨r, member, same⟩ := Array.any_eq_true'.mp any
  have equal : r.validatorIndex = i := by simpa using same
  -- Swap-remove by `index` keeps every entry that names another index.
  refine Array.any_eq_true'.mpr ⟨r, ?_, same⟩
  exact mem_swapRemoveRegistration_of_ne (keys := (·.validatorIndex)) member
    (by rw [equal]; exact other)

/-- Starting an exit keeps every index held: the index it exits gets an assigned exit. -/
private theorem held_initiateValidatorExit (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {index : ValidatorIndex}
    (computed : Consensus.initiateValidatorExit config state index = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, added, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact held
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  have assigned := exit_ne_far_of_delay delay added
  by_cases same : i = index
  · subst same
    exact .inr ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self set), assigned⟩
  · refine held_setValidator (old := validator)
      (new := { validator with exitEpoch, withdrawableEpoch := withdrawable }) (by exact found) set
      (fun _ => assigned) ?_
    rcases held with registered | exited
    · exact .inl (registeredAt_removeValidatorPqRegistration before same registered)
    · exact .inr exited

/-- Queueing a consolidation keeps every index held: its source gets an assigned exit. -/
private theorem held_queueConsolidation {electra : .pectra ≤ fork} (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have assigned := exit_ne_far_of_delay delay run.withdrawalOk
  by_cases same : i = sourceIndex
  · subst same
    have self := getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
    exact .inr ⟨_, self, assigned⟩
  · have written : Held run.written i :=
      held_setValidator (old := source) (by exact getValidator_eq_ok_iff.mpr found)
        run.writtenOk (fun _ => assigned) (by exact held)
    rcases written with registered | exited
    · exact .inl (registeredAt_removeValidatorPqRegistration
        (state := { run.written with pendingConsolidations := fun _ => run.pending })
        before same registered)
    · exact .inr exited

/-- Slashing starts an exit, then marks the validator and moves balances. -/
private theorem held_slashValidator (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := held_initiateValidatorExit before delay run.exitedOk held
  have read := run.validatorOk
  have write := run.markedOk
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  have marked := held_setValidatorAt read write id exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change Held run.raised i
  rw [raised]
  change Held run.lowered i
  rw [lowered]
  exact marked

private theorem held_blsChange {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have read := run.validatorOk
  have write := run.nextOk
  rw [getValidator_eq_getValidatorAt] at read
  rw [setValidator_eq_setValidatorAt] at write
  exact held_setValidatorAt read write id held

/-! ## Blocks -/

private theorem held_operations {body : BeaconBlockBody preset fork} (heze : .hegota ≤ fork)
    (before : fork < .izar) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  let R := fun s t : BeaconState preset fork => Held s i → Held t i
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze early).elim)
    (fun step => held_initiateValidatorExit before delay (processVoluntaryExit_initiates step))
    (fun step => held_blsChange step)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (Held · i) (fun _ _ _ h x =>
    held_slashValidator before delay (slashValidator_of_processProposerSlashing x) h) held prop
  have hs := foldlM_ok_invariant (Held · i) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => Held pair.1 i)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact held_slashValidator before delay slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (Held · i) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem held_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (before : fork < .izar) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processWithdrawalRequest config state electra request = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact held_initiateValidatorExit before delay exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem held_consolidationRequest {electra : .pectra ≤ fork} (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ |
    ⟨_, _, _, _, accepted, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change Held run.queued i
    rw [written]
    change Held run.switched i
    have read := run.validatorOk
    have write := run.switchedOk
    rw [getValidator_eq_getValidatorAt] at read
    rw [setValidator_eq_setValidatorAt] at write
    exact held_setValidatorAt read write id held
  · exact held_queueConsolidation before delay accepted.sourceAt queue held

/-- Replacing an entry by one of the same index keeps each index named. -/
private theorem any_set_of_same {a : Array ValidatorPQRegistration} {j : Nat} (inside : j < a.size)
    {r : ValidatorPQRegistration} (same : (a[j].validatorIndex == r.validatorIndex) = true)
    {i : ValidatorIndex} (any : a.any (·.validatorIndex == i) = true) :
    (a.set j r inside).any (·.validatorIndex == i) = true := by
  obtain ⟨k, within, named⟩ := Array.any_eq_true.mp any
  refine Array.any_eq_true.mpr ⟨k, by simpa using within, ?_⟩
  rw [Array.getElem_set]
  split
  · rename_i equal
    subst equal
    have one := eq_of_beq same
    have two := eq_of_beq named
    simp [← one, two]
  · exact named

/-- A Heze registration request replaces or appends a registration, by index. -/
private theorem held_registrationRequest {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  unfold processValidatorPqRegistrationRequest writeValidatorPqRegistration at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try exact held
  all_goals
    rcases held with ⟨h, any⟩ | exited
    · refine .inl ⟨h, ?_⟩
      dsimp only
      first
        | (rw [Array.any_push, any]; rfl)
        | exact any_set_of_same _ (by
            rw [(Array.findFinIdx?_eq_some_iff.mp ‹_›).1.symm.trans rfl]
            simp) any
    · exact .inr exited

private theorem held_parentRegistrations {heze : .hegota ≤ fork ∧ fork < .izar}
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  unfold processParentPqRegistrations at computed
  rw [dite_eq_left heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Held mid i := foldlM_ok_invariant (Held · i)
    (fun _ _ _ old ok => held_registrationRequest ok old) held validators
  exact foldlM_ok_invariant (Held · i) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

private theorem held_parent {gloas : .glamsterdam ≤ fork} (heze : .hegota ≤ fork)
    (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, -, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩ | ⟨-, pq, -⟩
  · exact held
  rotate_left
  · exact absurd before (Nat.not_lt_of_ge pq)
  have zero : Held settled i := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (Held · i) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok before ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (Held · i)
    (fun _ _ _ h ok => held_withdrawalRequest before delay ok h) one withdrawals
  have three := foldlM_ok_invariant (Held · i)
    (fun _ _ _ h ok => held_consolidationRequest before delay ok h) two consolidations
  have four := foldlM_ok_invariant (Held · i) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (Held · i) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  exact held_parentRegistrations (heze := ⟨heze, before⟩) registrations five

/-- A Heze block keeps every index held. -/
theorem processBlock_held {engine : ExecutionEngine preset fork} (heze : .hegota ≤ fork)
    (before : fork < .izar) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  let R := fun s t : BeaconState preset fork => Held s i → Held t i
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => held_parent heze before delay paid)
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
  rw [dite_eq_left ⟨altair, before⟩] at synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  exact held_operations heze before delay operated (input held)

/-! ## Epochs and slots -/

/-- Registry updates activate, which keeps exits, or eject, which starts an exit. -/
private theorem held_registryUpdates (heze : .hegota ≤ fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : Consensus.processRegistryUpdates config state = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze)
    (Held · i) ?_ held ok
  intro epoch _ current j next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact held_setValidatorAt read write id prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact held_initiateValidatorExit before delay exit prior
  split at step
  · exact held_setValidatorAt read (liftAccessor_ok.mp step) id prior
  · cases step
    exact prior

private theorem held_pendingDeposit {d : PendingDeposit} (heze : .hegota ≤ fork)
    (before : fork < .izar) (ok : applyPendingDeposit config checks state d = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt before)
  have pushed := addValidatorToRegistry_validators_eq_push added
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  rcases held with registered | ⟨v, found, assigned⟩
  · exact .inl registered
  · refine .inr ⟨v, ?_, assigned⟩
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    rw [pushed, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]
    exact found

private theorem held_pendingConsolidations {electra : .pectra ≤ fork} (_before : fork < .izar)
    (ok : processPendingConsolidations state electra = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork => Held s i → Held t i
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id)
    (fun _ _ => trivial) passed).2 held

private theorem held_epoch (heze : .hegota ≤ fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processEpoch config checks state = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  let R := fun s t : BeaconState preset fork => Held s i → Held t i
  apply (processEpoch_trace ok).transport R (fun _ => id) (fun a b => b ∘ a) _ held
  intro stage _ s t action h
  have edge := EpochStage.action_cases.mp action
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) heze
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge heze
  cases stage <;> simp only [EpochStage.Edge, altair, capella, electra, fulu, gloas,
    late, ↓reduceDIte] at edge
  case justification => rw [processJustificationAndFinalization_eq edge]; exact h
  case inactivity => rw [processInactivityUpdates_frame edge]; exact h
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact h
  case registry => exact held_registryUpdates heze before delay edge h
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
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide)))
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ (Nat.lt_trans before (by decide))] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => held_pendingDeposit heze before step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact held_pendingConsolidations before edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (Held · i) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, read, _, _, _, _, write⟩ := step
    exact held_setValidatorAt read write id prior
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

/-- A Heze slot keeps every index held. -/
theorem advanceSlot_held (heze : .hegota ≤ fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : advanceSlot config checks state = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : Held run.cached i := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact held
  change Held run.epoched i
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact held_epoch heze before delay epoch cached
  · exact same ▸ cached

/-! ## Runs -/

/-- From Heze, every upgrade reaches Izar or later, so none stays before Izar.

The upgrade to Izar drops the registration lists (izar fork.md, `upgrade_to_izar`).

So `Held` is stated before Izar, and the upgrade is `registration_crossing`'s. -/
private theorem upgradeNext_held {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (_computed : upgradeNext config checks pre = .ok post) (heze : .hegota ≤ pre.fork)
    (early : post.val.fork < .izar) {i : ValidatorIndex} (_held : Held pre.state i) :
    Held post.val.state i := by
  have later : pre.fork.ctorIdx < post.val.fork.ctorIdx := post.property
  have low : Fork.hegota.ctorIdx ≤ pre.fork.ctorIdx := heze
  have high : post.val.fork.ctorIdx < Fork.izar.ctorIdx := early
  have next : Fork.izar.ctorIdx = Fork.hegota.ctorIdx + 1 := by decide
  exfalso
  omega

/-- A run that starts at Heze and stays before Izar keeps every index held. -/
theorem _root_.EthLib.Consensus.Run.held {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ValidatorIndex} (held : Held x.state i) : Held y.state i := by
  induction run with
  | nil => exact held
  | @snoc m n pre step ih =>
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le before
    have prior := ih middle
    have mHeze : .hegota ≤ m.fork := Nat.le_trans heze (fork_le_of_chainSteps pre.chainSteps)
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      have adv := advanceSlot_held mHeze middle delay slot prior
      -- Before Izar no upgrade from Heze is due.
      exact (processUpgrades_induction (forked := ⟨m.fork, advanced⟩)
        (property := fun z => .hegota ≤ z.fork ∧ (z.fork < .izar → Held z.state i))
        (fun {_ post} ⟨low, held⟩ stepOk => ⟨Nat.le_trans low (Nat.le_of_lt post.property),
          fun early => upgradeNext_held stepOk low early
            (held (Nat.lt_trans post.property early))⟩)
        ⟨mHeze, fun _ => adv⟩ upgrades).2 before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_held mHeze middle delay blockRun.processedOk prior

open Classical in
/-- **H1.** On a run from Heze that stays before Izar, a lost registration is an exit.

By `Run.registeredEligible` the index had no exit at `x`: a Heze registration names none.

At `y` it has an exit after the current epoch, since it is still active.

So `Run.departure_charge_of_assigned` charges it in the run, at that exit epoch. -/
theorem _root_.EthLib.Consensus.Run.lostRegistration_exit {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ValidatorIndex} (lost : i ∈ lostRegistrations x.state y.state) :
    (∃ v, x.state.validators.data[i.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH) ∧
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        getCurrentEpoch y.state < w.exitEpoch := by
  obtain ⟨active, registered, unregistered⟩ := Finset.mem_filter.mp lost
  have xBefore : x.fork < .izar :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) before
  -- At `x` the registration names a validator with no exit.
  have unset : ∃ v, x.state.validators.data[i.toNat]? = some v ∧
      v.exitEpoch = FAR_FUTURE_EPOCH := by
    obtain ⟨heze', any⟩ := registered
    obtain ⟨r, member, named⟩ := Array.any_eq_true'.mp any
    obtain ⟨v, found, far, -⟩ :=
      (shared.registeredEligible genesis heze'.1 heze'.2).eligible r member
    rw [eq_of_beq named] at found
    exact ⟨v, found, far⟩
  -- At `y` the index is held, and not registered, so its exit is assigned.
  obtain ⟨w, found, assigned⟩ :=
    (tail.held heze before delay (.inl registered)).resolve_left unregistered
  refine ⟨unset, w, found, assigned, ?_⟩
  -- Active at `y`, it exits after the current epoch.
  have indexable := (Run.invariant genesis.invariant (shared.append tail)).registryIndexable
  obtain ⟨w', found', attesting⟩ :=
    (mem_getActiveValidatorIndices_of_indexable indexable
      (AttestingSetsInRange.of_lt (Nat.lt_trans before (by decide)) _)).mp
      (List.mem_toFinset.mp active)
  obtain rfl := Option.some.inj (found'.symm.trans found)
  have live :=
    (isAttestingAtFork_of_lt (Nat.lt_trans before (by decide)) _ _ _ _).symm.trans attesting
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  exact live.2

open Classical in
/-- **H1, booked.** Each lost registration is charged by the run, at the exit it books.

The charge is the departure charge of the step that assigns the exit, from no exit at `x`. -/
theorem _root_.EthLib.Consensus.Run.lostRegistration_charged {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ValidatorIndex} (lost : i ∈ lostRegistrations x.state y.state) :
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      getCurrentEpoch y.state < w.exitEpoch ∧
      ∃ c ∈ tail.departureCharges, c.index = i.toNat ∧ c.epoch = w.exitEpoch.toNat := by
  obtain ⟨⟨v, initial, unset⟩, w, found, assigned, later⟩ :=
    Run.lostRegistration_exit shared genesis tail heze before delay lost
  obtain ⟨c, member, index, epoch⟩ :=
    tail.departure_charge_of_assigned i.toNat v w initial found unset assigned
  -- Before Izar no exit is outside the queue.
  exact ⟨w, found, assigned, later, c, member, index,
    epoch.resolve_right fun pq => absurd pq.1 (Nat.not_le_of_lt before)⟩

/-! ## H2: the lost stake is within the exit reserve -/

/-- The stake of the lost registrations, weighed by the effective balance at `y`. -/
noncomputable def lostStake {f g : Fork} (x : BeaconState preset f) (y : BeaconState preset g) :
    ℕ :=
  Models.stake (fun i => balanceAt y i.toNat) (lostRegistrations x y)

/-- How far past the current epoch of `y` the lost indices exit; `0` if none are lost. -/
noncomputable def lostHorizon {f g : Fork} (x : BeaconState preset f) (y : BeaconState preset g) :
    ℕ :=
  (lostRegistrations x y).sup fun i =>
    ((y.validators.data[i.toNat]?).map (·.exitEpoch.toNat)).getD 0 - (getCurrentEpoch y).toNat

open Classical in
/-- On a run from Heze that stays before Izar, the lost indices are in the exit window of `y`.

The window is `lostHorizon` epochs long. -/
theorem _root_.EthLib.Consensus.Run.lostRegistrations_subset_exitWindow
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    lostRegistrations x.state y.state ⊆
      Models.Network.exitWindow y.state (lostHorizon x.state y.state) := by
  intro i lost
  obtain ⟨-, w, found, assigned, later⟩ :=
    Run.lostRegistration_exit shared genesis tail heze before delay lost
  -- The lost index exits within the horizon, which is the latest such exit.
  have within : w.exitEpoch.toNat ≤
      (getCurrentEpoch y.state).toNat + lostHorizon x.state y.state := by
    have top := Finset.le_sup (f := fun i : ValidatorIndex =>
      ((y.state.validators.data[i.toNat]?).map (·.exitEpoch.toNat)).getD 0 -
        (getCurrentEpoch y.state).toNat) lost
    simp only [found, Option.map_some, Option.getD_some] at top
    unfold lostHorizon
    omega
  simp only [Models.Network.exitWindow, Finset.mem_filter]
  refine ⟨(Finset.mem_filter.mp lost).1, ?_⟩
  have after := UInt64.lt_iff_toNat_lt.mp later
  simp [found, assigned, after, within]

open Classical in
/-- **H2.** On a run from Heze that stays before Izar, the lost stake fits the exit reserve bound.

The lost indices are in the exit window of `y` (`Run.lostRegistrations_subset_exitWindow`).

So `Run.exitReserveWithin_le` bounds their stake, over `lostHorizon` epochs.

`R` is the explicit excess of each charge (r489): the rise of an effective balance since its charge.

Before Izar the PQ term of `Run.exitReserveWithin_le` is `0`, so it is dropped. -/
theorem _root_.EthLib.Consensus.Run.lostStake_le {g x : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis config checks g) (shared : Run config checks g x)
    (tail : Run config checks x ⟨fork, source⟩) (heze : .hegota ≤ x.fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (separated : config.ForkEpochsSeparated) (caps : CapOrder preset)
    (order : Models.Network.ExitChurnOrder config)
    -- `T` bounds the total of every state of the run from Electra on.
    {T : Gwei}
    (totals : ∀ {z : ForkedBeaconState preset} (pre : Run config checks g z)
      (post : Run config checks z ⟨fork, source⟩), pre.append post = shared.append tail →
        .pectra ≤ z.fork →
        ∀ total, Consensus.getTotalActiveBalance z.state = .ok total → total.toNat ≤ T.toNat)
    -- A validator's effective balance at `source` is at most its charge plus `R`.
    (R : ℕ)
    (rises : ∀ charge ∈ (shared.append tail).departureCharges,
      balanceAt source charge.index ≤ charge.amount + R)
    -- The window ends before the far future epoch.
    (finite : (getCurrentEpoch source).toNat + lostHorizon x.state source <
      FAR_FUTURE_EPOCH.toNat) :
    lostStake x.state source ≤
      Models.Network.exitReserveBoundWithin config preset fork T (lostHorizon x.state source) +
        lostHorizon x.state source *
          max 1 (DirectSafety.cohortCap config source.validators.data.size) *
          preset.MAX_EFFECTIVE_BALANCE.toNat +
        R * Models.Network.exitCountWithin source (lostHorizon x.state source) := by
  have electra : Fork.pectra ≤ fork :=
    Nat.le_trans (by decide) (Nat.le_trans heze (fork_le_of_chainSteps tail.chainSteps))
  have reserve := Models.Network.Run.exitReserveWithin_le genesis (shared.append tail) electra
    separated caps order totals R rises (lostHorizon x.state source) finite
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt (Nat.lt_trans before (by decide))
  simp only [notPq, ite_false, Nat.add_zero] at reserve
  refine le_trans ?_ reserve
  rw [Models.Network.exitReserveWithin_eq]
  exact Models.stake_mono
    (Run.lostRegistrations_subset_exitWindow shared genesis tail heze before delay)

/-! ## H2 at the state the upgrade reads (r687)

The upgrade reads `pre`, the result of the last Heze slot from `s`.

A registration lost at `pre` was lost at `s`, deleted on that slot, or newly active there.

`lostRegistrations_pre_subset` states this.

The stake of each part is weighed at `pre`.

One exit churn does not bound the keys ejected on that slot (`ejectedControl`).

The registry ejects every active key at or below `EJECTION_BALANCE`, with no limit. -/

/-- The indices active at the current epoch of a state. -/
noncomputable def activeAt (s : BeaconState preset fork) : Finset ValidatorIndex :=
  (Consensus.getActiveValidatorIndices s (getCurrentEpoch s)).toFinset

open Classical in
/-- The indices active at both ends whose registration the slot from `s` to `pre` deletes. -/
noncomputable def ejected (s pre : BeaconState preset fork) : Finset ValidatorIndex :=
  (activeAt pre).filter fun i => i ∈ activeAt s ∧ RegisteredAt s i ∧ ¬ RegisteredAt pre i

open Classical in
/-- The indices active at `pre` and not at `s`, whatever epoch scheduled their activation. -/
noncomputable def activated (s pre : BeaconState preset fork) : Finset ValidatorIndex :=
  (activeAt pre).filter fun i => i ∉ activeAt s

/-- The rise of the effective balances of the keys lost at `s`, from `s` to `pre`. -/
noncomputable def lostGrowth {f : Fork} (x : BeaconState preset f)
    (s pre : BeaconState preset fork) : ℕ :=
  ∑ i ∈ lostRegistrations x s, (balanceAt pre i.toNat - balanceAt s i.toNat)

open Classical in
/-- **(a′1), the sets.** A registration lost at `pre` falls in one of three parts.

It was lost at `s`, deleted on the slot to `pre`, or its index became active on that slot.

This holds for any two states.

Each endpoint tests activity at its own current epoch. -/
theorem lostRegistrations_pre_subset {f : Fork} (x : BeaconState preset f)
    (s pre : BeaconState preset fork) :
    lostRegistrations x pre ⊆ lostRegistrations x s ∪ ejected s pre ∪ activated s pre := by
  intro i lost
  obtain ⟨activePre, registered, unregistered⟩ := Finset.mem_filter.mp lost
  by_cases activeS : i ∈ activeAt s
  · by_cases kept : RegisteredAt s i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨activePre, activeS, kept, unregistered⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨activeS, registered, kept⟩))
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨activePre, activeS⟩)

open Classical in
/-- **(a′1), the stake.** The stake lost at `pre`, weighed at `pre`, has four exact parts.

They are the stake lost at `s`, the rise of those keys from `s` to `pre`, and two stakes at `pre`.

The two are the stakes of the deleted keys and of the newly active keys.

It takes no premise. -/
theorem lostStake_pre_le {f : Fork} (x : BeaconState preset f) (s pre : BeaconState preset fork) :
    lostStake x pre ≤ lostStake x s + lostGrowth x s pre +
      Models.stake (fun i => balanceAt pre i.toNat) (ejected s pre) +
      Models.stake (fun i => balanceAt pre i.toNat) (activated s pre) := by
  let w := fun i : ValidatorIndex => balanceAt pre i.toNat
  have cover := Models.stake_mono (w := w) (lostRegistrations_pre_subset x s pre)
  have split := (Models.stake_union_le (w := w) _ (activated s pre)).trans
    (Nat.add_le_add_right (Models.stake_union_le (w := w) (lostRegistrations x s)
      (ejected s pre)) _)
  -- At `pre` a key lost at `s` weighs its weight at `s` and its rise.
  have grown : Models.stake w (lostRegistrations x s) ≤ lostStake x s + lostGrowth x s pre := by
    unfold lostStake lostGrowth Models.stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simp only [w]; omega
  change Models.stake w (lostRegistrations x pre) ≤ lostStake x s + lostGrowth x s pre +
    Models.stake w (ejected s pre) + Models.stake w (activated s pre)
  omega

/-! ### The slot to `pre` ejects only at or below `EJECTION_BALANCE` -/

/-- The key at a position meets `good` on its exit and effective balance.

Otherwise `e0` is at most `EJECTION_BALANCE`. -/
private def Kept (config : Config) (good : Epoch → Gwei → Prop) (e0 : Gwei) (i : Nat)
    (t : BeaconState preset fork) : Prop :=
  (∃ w, t.validators.data[i]? = some w ∧ good w.exitEpoch w.effectiveBalance) ∨
    e0 ≤ config.EJECTION_BALANCE

private theorem kept_putValidator {good : Epoch → Gwei → Prop} {e0 : Gwei} {i position : Nat}
    {t : BeaconState preset fork} {old new : Validator}
    (inside : position < t.validators.data.size)
    (read : t.validators.data[position]? = some old)
    (keeps : position = i → good old.exitEpoch old.effectiveBalance →
      good new.exitEpoch new.effectiveBalance)
    (held : Kept config good e0 i t) :
    Kept config good e0 i (t.putValidator position inside new) := by
  rcases held with ⟨w, found, isGood⟩ | low
  · refine .inl ?_
    by_cases same : position = i
    · subst same
      obtain rfl := Option.some.inj (read.symm.trans found)
      exact ⟨new, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
        keeps rfl isGood⟩
    · exact ⟨w, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, same] using found, isGood⟩
  · exact .inr low

private theorem kept_of_validators {good : Epoch → Gwei → Prop} {e0 : Gwei} {i : Nat}
    {t u : BeaconState preset fork} (same : u.validators.data = t.validators.data)
    (held : Kept config good e0 i t) : Kept config good e0 i u := by
  unfold Kept at held ⊢
  rw [same]
  exact held

/-- A registry entry keeps the key, or ejects it when `good` forces `e0` to the ejection balance. -/
private theorem kept_registryEntry {good : Epoch → Gwei → Prop} {e0 : Gwei} {i : Nat}
    (ejects : ∀ ep e, good ep e → e ≤ config.EJECTION_BALANCE → e0 ≤ config.EJECTION_BALANCE)
    {activationEpoch : Epoch} {t u : BeaconState preset fork} {j : Nat}
    (step : updateRegistryEntryElectra config activationEpoch t j = .ok u)
    (held : Kept config good e0 i t) : Kept config good e0 i u := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  have found := getValidatorAt_eq_ok_iff.mp read
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
    exact kept_putValidator inside found (fun _ => id) held
  split at step
  · rename_i _ eject
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eject
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, Except.mapError] at step
    obtain ⟨index, converted, exit⟩ := step
    have toNat : index.toNat = j := by
      cases checked : Uint64.ofNatChecked j with
      | error => simp [checked] at converted
      | ok b =>
        simp only [checked, Except.ok.injEq] at converted
        subst converted
        exact (Uint64.ofNatChecked_ok_iff.mp checked).2
    obtain ⟨validator, atIndex, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok exit
    · exact held
    obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have atIndex' := getValidator_eq_ok_iff.mp atIndex
    subst toNat
    by_cases same : index.toNat = i
    · subst same
      rcases held with ⟨w, wFound, isGood⟩ | low
      · obtain rfl := Option.some.inj (found.symm.trans wFound)
        exact .inr (ejects _ _ isGood eject.2)
      · exact .inr low
    · exact kept_putValidator (t := removeValidatorPqRegistration t index) inside atIndex'
        (fun eq => absurd eq same) (kept_of_validators rfl held)
  split at step
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp step)
    exact kept_putValidator inside found (fun _ => id) held
  · cases step
    exact held

/-- One Heze epoch stage keeps the key.

Two premises say how `good` meets the registry and the effective-balance update. -/
private theorem kept_stage {good : Epoch → Gwei → Prop} {e0 : Gwei} {i : Nat}
    (heze : .hegota ≤ fork) (before : fork < .izar) {stage : EpochStage}
    (ejects : stage = .registry →
      ∀ ep e, good ep e → e ≤ config.EJECTION_BALANCE → e0 ≤ config.EJECTION_BALANCE)
    (balances : stage = .effectiveBalances → ∀ ep e e', good ep e → good ep e')
    {t u : BeaconState preset fork} (action : EpochStage.action config checks stage t = .ok u)
    (held : Kept config good e0 i t) : Kept config good e0 i u := by
  have edge := EpochStage.action_cases.mp action
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) heze
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge heze
  cases stage <;> simp only [EpochStage.Edge, altair, capella, electra, fulu, gloas,
    late, ↓reduceDIte] at edge
  case justification => rw [processJustificationAndFinalization_eq edge]; exact held
  case inactivity => rw [processInactivityUpdates_frame edge]; exact held
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact held
  case registry =>
    exact processRegistryUpdates_invariant_of_electra electra (Kept config good e0 i)
      (fun _ _ _ _ _ prior step => kept_registryEntry (ejects rfl) step prior) held edge
  case slashings => rw [processSlashings_frame edge]; exact held
  case eth1Reset => exact edge ▸ held
  case preregistrationExpiry =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ held
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide)))
    · exact edge ▸ held
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ (Nat.lt_trans before (by decide))] at edge
    let R := fun a b : BeaconState preset fork =>
      Kept config good e0 i a → Kept config good e0 i b
    refine processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a) ?_ (fun _ _ _ => id)
      edge held
    intro a b _ step prior
    rcases applyPendingDeposit_cases step with rfl | ⟨_, raised⟩ |
      ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
    · exact prior
    · rw [increaseBalance_frame raised]; exact prior
    · have pushed := addValidatorToRegistry_validators_eq_push added
      have kept : ∀ p, p < a.validators.data.size →
          b.validators.data[p]? = a.validators.data[p]? := fun p inside => by
        rw [pushed, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]
      rcases prior with ⟨w, found, isGood⟩ | low
      · exact .inl ⟨w, (kept i (Array.getElem?_eq_some_iff.mp found).1).trans found, isGood⟩
      · exact .inr low
    · exact absurd pq (Nat.not_le_of_lt before)
  case pendingConsolidations =>
    simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at edge
    obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := edge
    cases eq
    let R := fun a b : BeaconState preset fork =>
      Kept config good e0 i a → Kept config good e0 i b
    exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
      (fun _ _ _ lowered raised => by
        rw [increaseBalance_frame raised]
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        exact id)
      (fun _ _ => trivial) passed).2 held
  case payments => rw [processBuilderPendingPayments_eq edge]; exact held
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (Kept config good e0 i) ?_ held edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, read, _, _, _, _, write⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
    exact kept_putValidator inside (getValidatorAt_eq_ok_iff.mp read)
      (fun _ isGood => balances rfl _ _ _ isGood) prior
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact held
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact held
  case history =>
    obtain ⟨_, updated⟩ := processHistoricalSummariesUpdate_eq edge
    split at updated
    · obtain ⟨_, _, _, _, _, same⟩ := updated
      rw [← same] at held
      exact held
    · exact updated ▸ held
  case participation => subst u; exact held
  case syncCommittees =>
    unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact held
  case proposerLookahead =>
    simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact held
  case ptcWindow =>
    simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact held

/-- A Heze epoch that assigns an exit to a key without one ejects it.

The registry tests its effective balance at the start of the epoch against `EJECTION_BALANCE`.

No stage before the registry writes an effective balance, so the tested balance is `v`'s. -/
private theorem epoch_ejects (heze : .hegota ≤ fork) (before : fork < .izar)
    {s t : BeaconState preset fork} (ok : processEpoch config checks s = .ok t) {i : Nat}
    {v w : Validator} (initial : s.validators.data[i]? = some v)
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (final : t.validators.data[i]? = some w) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.effectiveBalance ≤ config.EJECTION_BALANCE := by
  obtain ⟨middle, next, head, updated, tail⟩ := processEpoch_cut .effectiveBalances ok
  -- Before the update the key has no exit and its effective balance, or was ejected.
  let early := fun (ep : Epoch) (e : Gwei) => ep = FAR_FUTURE_EPOCH ∧ e = v.effectiveBalance
  have toMiddle : Kept config early v.effectiveBalance i middle :=
    head.transport (fun a b => Kept config early v.effectiveBalance i a →
        Kept config early v.effectiveBalance i b) (fun _ => id) (fun a b => b ∘ a)
      (fun stage member a b action => kept_stage heze before
        (fun _ _ _ isGood low => isGood.2 ▸ low)
        (fun eq => absurd (eq ▸ member) (by decide)) action)
      (.inl ⟨v, initial, unset, rfl⟩)
  -- From the update on, the key keeps no exit, or was ejected.
  let later := fun (ep : Epoch) (_ : Gwei) => ep = FAR_FUTURE_EPOCH
  have weaken : Kept config later v.effectiveBalance i middle := by
    rcases toMiddle with ⟨u, found, isGood⟩ | low
    · exact .inl ⟨u, found, isGood.1⟩
    · exact .inr low
  have toNext : Kept config later v.effectiveBalance i next :=
    kept_stage heze before (fun eq => by cases eq) (fun _ _ _ _ => id) updated weaken
  have toEnd : Kept config later v.effectiveBalance i t :=
    tail.transport (fun a b => Kept config later v.effectiveBalance i a →
        Kept config later v.effectiveBalance i b) (fun _ => id) (fun a b => b ∘ a)
      (fun stage member a b action => kept_stage heze before
        (fun eq => absurd (eq ▸ member) (by decide)) (fun _ _ _ _ => id) action) toNext
  rcases toEnd with ⟨u, found, unchanged⟩ | low
  · obtain rfl := Option.some.inj (found.symm.trans final)
    exact absurd unchanged assigned
  · exact low

/-- A Heze slot that assigns an exit to a key without one ejects it.

It tests the effective balance at the start of the slot. -/
theorem advanceSlot_ejects (heze : .hegota ≤ fork) (before : fork < .izar)
    (ok : advanceSlot config checks state = .ok after) {i : Nat}
    {v w : Validator} (initial : state.validators.data[i]? = some v)
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (final : after.validators.data[i]? = some w) (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.effectiveBalance ≤ config.EJECTION_BALANCE := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : run.cached.validators.data[i]? = some v := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact initial
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact epoch_ejects heze before epoch cached unset final assigned
  · have kept : run.epoched.validators.data[i]? = some v := same ▸ cached
    exact absurd (Option.some.inj (kept.symm.trans final) ▸ unset) assigned

open Classical in
/-- **The witness of a deletion.** Take the last Heze slot from a run state `s` to `pre`.

Each key in `ejected s pre` had no exit at `s` and has one at `pre`.

It was ejected at its effective balance at `s`, which is at most `EJECTION_BALANCE`.

Its registration at `s` names a key with no exit (`Run.registeredEligible`).

At `pre` it is no longer registered, so its exit is assigned (`advanceSlot_held`).

The slot assigns that exit only by the ejection test (`advanceSlot_ejects`). -/
theorem _root_.EthLib.Consensus.Run.ejected_exit {g : ForkedBeaconState preset}
    {s pre : BeaconState preset fork}
    (run : Run config checks g ⟨fork, s⟩) (genesis : Genesis config checks g)
    (heze : .hegota ≤ fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slot : advanceSlot config checks s = .ok pre) {i : ValidatorIndex}
    (member : i ∈ ejected s pre) :
    ∃ v w, s.validators.data[i.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      pre.validators.data[i.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.effectiveBalance ≤ config.EJECTION_BALANCE := by
  obtain ⟨-, -, registered, unregistered⟩ := Finset.mem_filter.mp member
  obtain ⟨heze', any⟩ := id registered
  obtain ⟨r, inRegs, named⟩ := Array.any_eq_true'.mp any
  obtain ⟨v, initial, unset, -⟩ :=
    (run.registeredEligible genesis heze'.1 heze'.2).eligible r inRegs
  rw [eq_of_beq named] at initial
  obtain ⟨w, final, assigned⟩ :=
    (advanceSlot_held heze before delay slot (.inl registered)).resolve_left unregistered
  exact ⟨v, w, initial, unset, final, assigned,
    advanceSlot_ejects heze before slot initial unset final assigned⟩

open Classical in
/-- **(a′2).** Let each deleted key rise by at most `R` from its tested effective balance.

Then each weighs at most `EJECTION_BALANCE + R` at `pre`.

The registry tests the effective balance that the key has at `s` (`Run.ejected_exit`). -/
theorem _root_.EthLib.Consensus.Run.ejectedStake_le {g : ForkedBeaconState preset}
    {s pre : BeaconState preset fork}
    (run : Run config checks g ⟨fork, s⟩) (genesis : Genesis config checks g)
    (heze : .hegota ≤ fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slot : advanceSlot config checks s = .ok pre) (R : ℕ)
    (rises : ∀ i ∈ ejected s pre, balanceAt pre i.toNat ≤ balanceAt s i.toNat + R) :
    Models.stake (fun i => balanceAt pre i.toNat) (ejected s pre) ≤
      (ejected s pre).card * (config.EJECTION_BALANCE.toNat + R) := by
  rw [Models.stake, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i member => ?_
  obtain ⟨v, -, initial, -, -, -, low⟩ :=
    run.ejected_exit genesis heze before delay slot member
  have tested : balanceAt s i.toNat ≤ config.EJECTION_BALANCE.toNat := by
    simp only [balanceAt, initial, Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp low
  have := rises i member
  omega

open Classical in
/-- **H2 at `pre`.** Take a run from Heze to `s` before Izar, then the last Heze slot to `pre`.

The stake lost at `pre` fits H2's bound at `s` and three exact terms at `pre`.

They are the rise of the keys lost at `s`, the deleted keys, and the newly active keys. -/
theorem _root_.EthLib.Consensus.Run.lostStake_pre_le {g x : ForkedBeaconState preset}
    {source pre : BeaconState preset fork}
    (genesis : Genesis config checks g) (shared : Run config checks g x)
    (tail : Run config checks x ⟨fork, source⟩) (heze : .hegota ≤ x.fork) (before : fork < .izar)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (separated : config.ForkEpochsSeparated) (caps : CapOrder preset)
    (order : Models.Network.ExitChurnOrder config)
    {T : Gwei}
    (totals : ∀ {z : ForkedBeaconState preset} (pre : Run config checks g z)
      (post : Run config checks z ⟨fork, source⟩), pre.append post = shared.append tail →
        .pectra ≤ z.fork →
        ∀ total, Consensus.getTotalActiveBalance z.state = .ok total → total.toNat ≤ T.toNat)
    (R : ℕ)
    (rises : ∀ charge ∈ (shared.append tail).departureCharges,
      balanceAt source charge.index ≤ charge.amount + R)
    (finite : (getCurrentEpoch source).toNat + lostHorizon x.state source <
      FAR_FUTURE_EPOCH.toNat) :
    lostStake x.state pre ≤
      Models.Network.exitReserveBoundWithin config preset fork T (lostHorizon x.state source) +
        lostHorizon x.state source *
          max 1 (DirectSafety.cohortCap config source.validators.data.size) *
          preset.MAX_EFFECTIVE_BALANCE.toNat +
        R * Models.Network.exitCountWithin source (lostHorizon x.state source) +
        lostGrowth x.state source pre +
        Models.stake (fun i => balanceAt pre i.toNat) (ejected source pre) +
        Models.stake (fun i => balanceAt pre i.toNat) (activated source pre) := by
  have atS := Run.lostStake_le genesis shared tail heze before delay separated caps order totals
    R rises finite
  have split := Ring.lostStake_pre_le x.state source pre
  omega

/-- **The arithmetic of the control.** It takes mainnet, a total of 35.2M ETH and `R = 0`.

No key is lost at `s`.

There 357 keys at `EJECTION_BALANCE` outweigh r595's one-epoch form at `s`.

That form is H2's bound over no epoch, 4096 ETH of overshoot, plus one exit churn.

`exitReserveBoundWithin` over one epoch bounds it with one exit and one consolidation churn.

That is 5707 ETH.

The 357 keys weigh 5712 ETH.

`ejectedControl` builds a registry pass with these 357 keys. -/
theorem ejectedArithmetic :
    Models.Network.exitReserveBoundWithin Config.mainnet Preset.mainnet .hegota
        (35200000 * 10 ^ 9) 1 <
      357 * Config.mainnet.EJECTION_BALANCE.toNat := by
  decide

/-! ### The control: a registry pass that ejects 357 registered keys -/

/-- No two registrations of the state name the same index.

The run keeps this (`RegisteredValidatorsEligible`), and a removal keeps it. -/
private def RegsNodup (t : BeaconState preset fork) : Prop :=
  ∀ during : .hegota ≤ fork ∧ fork < .izar,
    ((t.validatorPqRegistrations during).data.toList.map (·.validatorIndex)).Nodup

/-- A removal keeps the registrations apart. -/
private theorem regsNodup_removeValidatorPqRegistration {t : BeaconState preset fork}
    {index : ValidatorIndex} (nodup : RegsNodup t) :
    RegsNodup (removeValidatorPqRegistration t index) := fun during =>
  swapRemoveRegistration_nodup (nodup during)

/-- A state whose registrations do not name `k` keeps that after one is removed. -/
private theorem unregistered_removeValidatorPqRegistration {t : BeaconState preset fork}
    {index k : ValidatorIndex} (nodup : RegsNodup t) (unregistered : ¬ RegisteredAt t k) :
    ¬ RegisteredAt (removeValidatorPqRegistration t index) k := by
  rintro ⟨during, any⟩
  apply unregistered
  refine ⟨during, ?_⟩
  obtain ⟨r, member, same⟩ := Array.any_eq_true'.mp any
  have kept := (mem_swapRemoveRegistration (keys := fun r : ValidatorPQRegistration =>
    r.validatorIndex) (nodup during) member).1
  exact Array.any_eq_true'.mpr ⟨r, kept, same⟩

/-- Removing the registration of `k` leaves `k` unregistered, when no two registrations share it.
-/
private theorem unregistered_removeValidatorPqRegistration_self {t : BeaconState preset fork}
    {k : ValidatorIndex} (nodup : RegsNodup t) :
    ¬ RegisteredAt (removeValidatorPqRegistration t k) k := by
  rintro ⟨during, any⟩
  obtain ⟨r, member, same⟩ := Array.any_eq_true'.mp any
  have other := (mem_swapRemoveRegistration (keys := fun r : ValidatorPQRegistration =>
    r.validatorIndex) (nodup during) member).2
  exact other (by simpa using same)

/-- The registry entry at another position keeps the key at `k` and the slot.

It also keeps `k` unregistered. -/
private theorem entry_other {a : Epoch} (_before : fork < .pq) {t u : BeaconState preset fork}
    {j : Nat} {k : ValidatorIndex}
    (step : updateRegistryEntryElectra config a t j = .ok u) (other : j ≠ k.toNat)
    (nodup : RegsNodup t) :
    u.validators.data[k.toNat]? = t.validators.data[k.toNat]? ∧ u.slot = t.slot ∧
      (¬ RegisteredAt t k → ¬ RegisteredAt u k) ∧ RegsNodup u := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, -, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok write
    exact ⟨by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      other], rfl, id, nodup⟩
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, Except.mapError] at step
    obtain ⟨index, converted, exit⟩ := step
    have toNat : index.toNat = j := by
      cases checked : Uint64.ofNatChecked j with
      | error => simp [checked] at converted
      | ok b =>
        simp only [checked, Except.ok.injEq] at converted
        subst converted
        exact (Uint64.ofNatChecked_ok_iff.mp checked).2
    obtain ⟨validator, -, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok exit
    · exact ⟨rfl, rfl, id, nodup⟩
    obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    refine ⟨by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      toNat, other], rfl, fun unregistered => ?_,
      regsNodup_removeValidatorPqRegistration (t := t) (index := index) nodup⟩
    exact unregistered_removeValidatorPqRegistration (t := t) (index := index) nodup unregistered
  split at step
  · obtain ⟨inside, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp step)
    exact ⟨by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      other], rfl, id, nodup⟩
  · cases step
    exact ⟨rfl, rfl, id, nodup⟩

/-- Entries at other positions keep the key at `k` and the slot.

They also keep `k` unregistered. -/
private theorem fold_others {a : Epoch} (before : fork < .pq) {k : ValidatorIndex} :
    ∀ {xs : List Nat} {t u : BeaconState preset fork}, (∀ j ∈ xs, j ≠ k.toNat) →
      xs.foldlM (updateRegistryEntryElectra config a) t = .ok u → RegsNodup t →
      u.validators.data[k.toNat]? = t.validators.data[k.toNat]? ∧ u.slot = t.slot ∧
        (¬ RegisteredAt t k → ¬ RegisteredAt u k) ∧ RegsNodup u
  | [], _, _, _, ok, nodup => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, rfl, id, nodup⟩
  | j :: rest, _, _, others, ok, nodup => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨_, first, ok⟩ := ok
    obtain ⟨e1, s1, r1, n1⟩ := entry_other before first (others j List.mem_cons_self) nodup
    obtain ⟨e2, s2, r2, n2⟩ := fold_others before
      (fun j' member => others j' (List.mem_cons_of_mem _ member)) ok n1
    exact ⟨e2.trans e1, s2.trans s1, r2 ∘ r1, n2⟩

/-- The entry at `k` ejects an active key with no exit at or below `EJECTION_BALANCE`.

Its exit is after the current epoch, and its registration is removed. -/
private theorem entry_self {a : Epoch} (electra : .pectra ≤ fork) (_before : fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {t u : BeaconState preset fork} {k : ValidatorIndex} {v : Validator}
    (found : t.validators.data[k.toNat]? = some v) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (queue : isEligibleForActivationQueue preset fork v = false)
    (active : isActiveValidator v (getCurrentEpoch t) = true)
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE) (nodup : RegsNodup t)
    (step : updateRegistryEntryElectra config a t k.toNat = .ok u) :
    ∃ w, u.validators.data[k.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch t).toNat < w.exitEpoch.toNat ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.activationEpoch = v.activationEpoch ∧
      u.slot = t.slot ∧ ¬ RegisteredAt u k ∧ RegsNodup u := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v', read, step⟩ := step
  obtain rfl := Option.some.inj ((getValidatorAt_eq_ok_iff.mp read).symm.trans found)
  rw [ite_eq_right_of_eq_false _ _ (by simp [queue]),
    ite_eq_left_of_eq_true _ _ (by simp [isActiveValidatorAtFork, active, low])] at step
  simp only [bind_ok_iff, liftAccessor_ok, liftArith, Except.mapError,
    Uint64.ofNatChecked_toNat] at step
  obtain ⟨index, converted, exit⟩ := step
  cases converted
  obtain ⟨validator, atIndex, ⟨assigned, -⟩ | ⟨_, queued, exitEpoch, withdrawable, queued', added,
    set⟩⟩ := initiateValidatorExit_ok exit
  · obtain rfl := Option.some.inj ((getValidator_eq_ok_iff.mp atIndex).symm.trans found)
    exact absurd unset assigned
  obtain rfl := Option.some.inj ((getValidator_eq_ok_iff.mp atIndex).symm.trans found)
  have churn := queued'
  simp only [exitQueue, electra, ↓reduceDIte] at churn
  have first := (computeExitEpochAndUpdateChurn_first churn).1
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queued'
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have far : exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have fits := (Uint64.addChecked_ok_iff.mp added).1
    rw [far] at fits
    change 18446744073709551615 + _ < 18446744073709551616 at fits
    omega
  refine ⟨{ validator with exitEpoch, withdrawableEpoch := withdrawable },
    by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set], far, ?_, rfl,
    rfl, rfl, unregistered_removeValidatorPqRegistration_self nodup,
    regsNodup_removeValidatorPqRegistration nodup⟩
  change (getCurrentEpoch t).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ exitEpoch.toNat at first
  show (getCurrentEpoch t).toNat < exitEpoch.toNat
  omega

/-- `List.range n` is the positions before `i`, then `i`, then the positions after it. -/
private theorem range_split {n i : Nat} (inside : i < n) :
    List.range n = List.range i ++ i :: List.range' (i + 1) (n - i - 1) := by
  rw [List.range_eq_range', List.range_eq_range']
  have whole : n = i + (n - i - 1 + 1) := by omega
  conv_lhs => rw [whole, ← List.range'_append_1]
  rw [List.range'_succ]
  simp only [Nat.zero_add]

/-- From Electra before PQ, the registry pass ejects a key at or below `EJECTION_BALANCE`.

The key is active, has no exit, and cannot join the activation queue.

Its exit is after the current epoch, and its effective balance and activation stay.

Its registration is gone. -/
private theorem registryPass_ejects {a : Epoch} (electra : .pectra ≤ fork) (before : fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {t u : BeaconState preset fork} {k : ValidatorIndex} {v : Validator}
    (found : t.validators.data[k.toNat]? = some v) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (queue : isEligibleForActivationQueue preset fork v = false)
    (active : isActiveValidator v (getCurrentEpoch t) = true)
    (low : v.effectiveBalance ≤ config.EJECTION_BALANCE) (nodup : RegsNodup t)
    (folded : (List.range t.validators.data.size).foldlM
      (updateRegistryEntryElectra config a) t = .ok u) :
    ∃ w, u.validators.data[k.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch t).toNat < w.exitEpoch.toNat ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.activationEpoch = v.activationEpoch ∧
      u.slot = t.slot ∧ ¬ RegisteredAt u k := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [range_split inside, List.foldlM_append, bind_ok_iff] at folded
  obtain ⟨m, head, rest⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨m', middle, tail⟩ := rest
  obtain ⟨e1, s1, -, n1⟩ := fold_others (k := k) before (fun j member => by
    have := List.mem_range.mp member; omega) head nodup
  have epoch : getCurrentEpoch m = getCurrentEpoch t := by
    simp only [getCurrentEpoch, s1]
  obtain ⟨w, f2, far, later, balance, activation, s2, unregistered, n2⟩ :=
    entry_self electra before delay (e1.trans found) unset queue (by rw [epoch]; exact active)
      low n1 middle
  obtain ⟨e3, s3, r3, -⟩ := fold_others (k := k) before (fun j member => by
    have := (List.mem_range'_1.mp member).1; omega) tail n2
  exact ⟨w, e3.trans f2, far, by rw [← epoch]; exact later, balance, activation,
    s3.trans (s2.trans s1), r3 unregistered⟩

/-- No registration is lost between a state and itself. -/
theorem lostRegistrations_self (s : BeaconState preset fork) : lostRegistrations s s = ∅ := by
  classical
  unfold lostRegistrations
  exact Finset.filter_false_of_mem fun _ _ held => held.2 held.1

namespace EjectControl

open Uint64 Serialization.Ssz

/-- The number of keys of the control. -/
abbrev keys : Nat := 357

/-- Their total active balance: 5712 ETH. -/
abbrev total : Gwei := 5712000000000

/-- The bound on the totals of the run, as in `ejectedArithmetic`: 35.2M ETH. -/
abbrev bound : Gwei := 35200000 * 10 ^ 9

/-- An active key at `EJECTION_BALANCE`, with no exit and no place in the activation queue. -/
def key : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 0, 16000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.mainnet .hegota where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 0
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed mainnet Heze state at slot 0 with `keys` copies of `key`, each registered. -/
def start : BeaconState Preset.mainnet .hegota where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 6, Vector.replicate 32 0, Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData (Array.replicate keys key) (fun h => absurd h (by decide))
  balances := ⟨Array.replicate keys 16000000000, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨Array.replicate keys 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate keys 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨Array.replicate keys 0, fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.mainnet)
  nextSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.mainnet)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ =>
    ⟨(Array.range keys).map fun i => ⟨i.toUInt64, Vector.replicate 80 3, i.toUInt64, 0, 0⟩⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

end EjectControl

/-- A position of the control fits a 64-bit index and keeps its value. -/
private theorem EjectControl.index {i : Nat} (inside : i < EjectControl.keys) :
    (i.toUInt64 : ValidatorIndex).toNat = i := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le inside (by decide))

/-- The control's registry holds `key` at each of its positions. -/
private theorem EjectControl.found {i : Nat} (inside : i < EjectControl.keys) :
    EjectControl.start.validators.data[(i.toUInt64 : ValidatorIndex).toNat]? =
      some EjectControl.key := by
  rw [EjectControl.index inside]
  show (Array.replicate EjectControl.keys EjectControl.key)[i]? = some EjectControl.key
  simp [inside]

open EjectControl in
/-- **The control, a registry pass.** It is a closed mainnet Heze state at slot 0.

It holds 357 distinct registered active validator indices at `EJECTION_BALANCE`, with no exit.

No key is lost at it.

It is a constructed state, not a run from genesis.

The step is the epoch's registry pass (`processRegistryUpdates`), not a whole `advanceSlot`.

The pass succeeds and ejects every key.

Each key ends active, unregistered and at its effective balance of 16 ETH.

So each is in `ejected` and in `lostRegistrations` of the two states.

Their stake, 5712 ETH, exceeds r595's one-epoch form with `R = 0` and `E = 0`.

That form is at most `exitReserveBoundWithin` over one epoch at `T` = 35.2M ETH: 5707 ETH.

`T` bounds the total of the state, 5712 ETH, as `Run.exitReserveWithin_le` asks. -/
theorem ejectedControl :
    ∃ pre, Consensus.processRegistryUpdates Config.mainnet start = .ok pre ∧
      Consensus.getTotalActiveBalance start = .ok total ∧ total.toNat ≤ bound.toNat ∧
      lostRegistrations start start = ∅ ∧
      (∀ i < keys, (i.toUInt64 : ValidatorIndex) ∈ ejected start pre ∧
        (i.toUInt64 : ValidatorIndex) ∈ lostRegistrations start pre) ∧
      Models.Network.exitReserveBoundWithin Config.mainnet Preset.mainnet .hegota bound 1 <
        lostStake start pre := by
  classical
  have exits : ∀ validator ∈ start.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ 5 := by
    intro validator member assigned
    have same : validator = key := (Array.mem_replicate.mp member).2
    subst same
    exact absurd rfl assigned
  obtain ⟨pre, ok, -, -, -, slot, -, balances⟩ :=
    processRegistryUpdates_total_of_electra (config := Config.mainnet) start (by decide)
      (by decide) (by decide)
      (by unfold BeaconState.RegistryWithinLimit; decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) 5 (by decide +kernel) (by decide +kernel) exits
      (by decide +kernel) (by decide +kernel)
  obtain ⟨activation, -, folded⟩ :=
    processRegistryUpdates_ok_of_electra (by decide) ok
  have size : pre.validators.data.size = keys := by
    have same := congrArg Array.size balances
    rw [Array.size_map, Array.size_map] at same
    rw [same]
    exact Array.size_replicate
  have epoch : getCurrentEpoch pre = 0 := by
    simp only [getCurrentEpoch, slot]
    rfl
  -- No two registrations of the control name one index.
  have nodup : RegsNodup start := by
    intro _
    show (((Array.range keys).map fun i =>
      (⟨i.toUInt64, Vector.replicate 80 3, i.toUInt64, 0, 0⟩ : ValidatorPQRegistration)).toList.map
        (·.validatorIndex)).Nodup
    rw [Array.toList_map, Array.toList_range, List.map_map]
    refine (List.nodup_range).map_on fun a member b member' same => ?_
    have := congrArg UInt64.toNat same
    simp only [Function.comp_apply] at this
    rwa [index (List.mem_range.mp member), index (List.mem_range.mp member')] at this
  -- Each key of the control ends ejected, active, unregistered and at 16 ETH.
  have each (i : Nat) (inside : i < keys) :
      ∃ w, pre.validators.data[i]? = some w ∧ (0 : Nat) < w.exitEpoch.toNat ∧
        w.effectiveBalance = 16000000000 ∧ w.activationEpoch = 0 ∧
        ¬ RegisteredAt pre (i.toUInt64 : ValidatorIndex) := by
    obtain ⟨w, final, -, later, balance, activated, -, unregistered⟩ :=
      registryPass_ejects (k := i.toUInt64) (by decide) (by decide) (by decide)
        (found inside) rfl (by decide) (by decide) (by decide) nodup folded
    rw [index inside] at final
    exact ⟨w, final, later, balance, activated, unregistered⟩
  -- A key is active at both states and registered at the first.
  have activeState (i : Nat) (inside : i < keys) :
      (i.toUInt64 : ValidatorIndex) ∈ activeAt start := by
    unfold activeAt
    rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable
      (by unfold BeaconState.RegistryIndexable; decide +kernel)
      (AttestingSetsInRange.of_lt (by decide) _)]
    refine ⟨key, found inside, ?_⟩
    simp only [isAttestingAtFork, show ¬ Fork.pq ≤ Fork.hegota by decide, ↓reduceDIte]
    decide
  have activePre (i : Nat) (inside : i < keys) :
      (i.toUInt64 : ValidatorIndex) ∈ activeAt pre := by
    obtain ⟨w, final, later, -, activated, -⟩ := each i inside
    unfold activeAt
    rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable
      (by unfold BeaconState.RegistryIndexable; rw [size]; decide)
      (AttestingSetsInRange.of_lt (by decide) _)]
    refine ⟨w, by rw [index inside]; exact final, ?_⟩
    simp only [isAttestingAtFork, show ¬ Fork.pq ≤ Fork.hegota by decide, ↓reduceDIte,
      isActiveValidator, epoch, activated, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨UInt64.le_refl _, ?_⟩
    rw [UInt64.lt_iff_toNat_lt]
    simpa using later
  have registered (i : Nat) (inside : i < keys) :
      RegisteredAt start (i.toUInt64 : ValidatorIndex) :=
    ⟨by decide, Array.any_eq_true'.mpr ⟨⟨i.toUInt64, Vector.replicate 80 3, i.toUInt64, 0, 0⟩,
      Array.mem_map.mpr ⟨i, Array.mem_range.mpr inside, rfl⟩, by simp⟩⟩
  have lost (i : Nat) (inside : i < keys) :
      (i.toUInt64 : ValidatorIndex) ∈ lostRegistrations start pre := by
    obtain ⟨-, -, -, -, -, unregistered⟩ := each i inside
    exact Finset.mem_filter.mpr ⟨activePre i inside, registered i inside, unregistered⟩
  have gone (i : Nat) (inside : i < keys) : ¬ RegisteredAt pre (i.toUInt64 : ValidatorIndex) := by
    obtain ⟨-, -, -, -, -, unregistered⟩ := each i inside
    exact unregistered
  refine ⟨pre, ok, by decide +kernel, by decide, lostRegistrations_self start,
    fun i inside => ⟨Finset.mem_filter.mpr ⟨activePre i inside, activeState i inside,
      registered i inside, gone i inside⟩, lost i inside⟩, ?_⟩
  -- The keys weigh 16 ETH each at the end, and they are all lost.
  have weighs : Models.stake (fun i : ValidatorIndex => balanceAt pre i.toNat)
      ((Finset.range keys).image fun i => (i.toUInt64 : ValidatorIndex)) =
        keys * 16000000000 := by
    unfold Models.stake
    rw [Finset.sum_image fun a member b member' same => by
      have := congrArg UInt64.toNat same
      rwa [index (Finset.mem_range.mp member), index (Finset.mem_range.mp member')] at this]
    rw [Finset.sum_congr rfl fun i member => by
      obtain ⟨w, final, -, balance, -, -⟩ := each i (Finset.mem_range.mp member)
      show balanceAt pre (i.toUInt64 : ValidatorIndex).toNat = 16000000000
      simp only [balanceAt, index (Finset.mem_range.mp member), final, balance,
        Option.map_some, Option.getD_some]
      rfl]
    simp
  have covered := Models.stake_mono (w := fun i : ValidatorIndex => balanceAt pre i.toNat)
    (show (Finset.range keys).image (fun i => (i.toUInt64 : ValidatorIndex)) ⊆
      lostRegistrations start pre from fun j member => by
        obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
        exact lost i (Finset.mem_range.mp inside))
  have rhs : Models.Network.exitReserveBoundWithin Config.mainnet Preset.mainnet .hegota bound 1 <
      keys * 16000000000 := by decide
  unfold lostStake
  omega

/-! ## The PQ arm and the upgrade -/

/-- A registration of `i` at the Heze state was last written after its finalized slot.

Its finalized slot is `finalized.epoch × SLOTS_PER_EPOCH`, read as the upgrade's filter reads it.

So the upgrade drops that registration. -/
def lateWrite (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = i ∧
    pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < r.slot.toNat

/-- A registration of `i` at the Heze state names the derived key of one of its validators.

`getValidatorPqRegistrations` filters such a registration out. -/
def derivedKeyRegistered (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = i ∧
    (pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
      (pqKey r.pqData) = true

/-- A registration of `i` at the Heze state is a consolidation into another validator.

From spec af30c331f `getValidatorPqRegistrations` keeps only self-registrations (task 526). -/
def consolidationRegistered (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = i ∧
    r.targetIndex ≠ r.validatorIndex

/-- A registered index that the upgrade puts in `L₀` has a late write, derived key or consolidation.

Every other registration survives both filters of the upgrade.

They are `removeUnfinalizedPqRegistrations` and `getValidatorPqRegistrations`. -/
theorem lateWrite_or_derived_of_upgradeLegacy {pre : BeaconState preset .hegota}
    {i : ValidatorIndex} (registered : RegisteredAt pre i)
    (legacy : upgradeLegacy (removeUnfinalizedPqRegistrations pre) i) :
    lateWrite pre i ∨ derivedKeyRegistered pre i ∨ consolidationRegistered pre i := by
  obtain ⟨_, any⟩ := registered
  obtain ⟨r, member, named⟩ := Array.any_eq_true'.mp any
  have same : r.validatorIndex = i := by simpa using named
  by_cases late : pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
      r.slot.toNat
  · exact .inl ⟨r, member, same, late⟩
  by_cases derived :
      (pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
        (pqKey r.pqData) = true
  · exact .inr (.inl ⟨r, member, same, derived⟩)
  by_cases target : r.targetIndex ≠ r.validatorIndex
  · exact .inr (.inr ⟨r, member, same, target⟩)
  exfalso
  -- The registration survives both filters, so the upgrade registers its index.
  have kept : r ∈ getValidatorPqRegistrations (removeUnfinalizedPqRegistrations pre) := by
    rw [getValidatorPqRegistrations_eq_filter]
    refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨member, ?_⟩, ?_⟩
    · simpa using Nat.le_of_not_lt late
    · simpa [not_not.mp target] using derived
  have named := pqRegisteredIndices_contains kept
  rw [same, legacy.2] at named
  cases named

/-- **H3.** Across the upgrades to Izar and PQ, a registration at `x` has one of four ends (r2180).

The upgrade to Izar places the keys in the records and drops the registration lists.

The upgrade to PQ keeps the records, so the PQ state holds the key in the record (`keyOf`).

So the first arm reads the legacy set of the segment (`PqRing.Keys`, K0).

It is kept: its validator is not legacy at the end of the segment from `L₀`.

`L₀` is the legacy set of the upgrade (`KChain.legacy_lt_size_iff`).

It holds the key of its last registration that the upgrade keeps (`upgradeToPq_keyOf`).

That registration need not be the one at `x`.

It is lost by the Heze state the upgrade to Izar reads, which H1 and H2 bound.

Its index is not active at that state.

Or the upgrade does not keep it, though it is still there.

Then a registration of the index was last written after the finalized slot (`lateWrite`).

Or it names a derived key (`derivedKeyRegistered`).

Or it is a consolidation into another validator (`consolidationRegistered`, task 526).

Only the address in the validator's credentials can write it (r2180); this file does not prove it.

Its validator is in `L₀`, and the Izar upgrade exits it without exit churn (`upgradeToPq_exited`).

No lemma here bounds that stake; H2 bounds only arm 2's pre-upgrade losses. -/
theorem registration_crossing {f : Fork} {x : BeaconState preset f}
    {pre : BeaconState preset .hegota} {t z : BeaconState preset .pq} {L : ValidatorIndex → Prop}
    {mid : BeaconState preset .izar} (izar : upgradeToIzar config pre = .ok mid)
    (upgraded : upgradeToPq config mid = .ok t)
    (segment : KChain t z (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) L)
    {i : ValidatorIndex} (registered : RegisteredAt x i) :
    (¬ L i ∧ keyOf z i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i) ∨
      i ∈ lostRegistrations x pre ∨
      i ∉ (Consensus.getActiveValidatorIndices pre (getCurrentEpoch pre)).toFinset ∨
      (RegisteredAt pre i ∧ upgradeLegacy (removeUnfinalizedPqRegistrations pre) i ∧
        (lateWrite pre i ∨ derivedKeyRegistered pre i ∨ consolidationRegistered pre i)) := by
  classical
  by_cases active : i ∈ (Consensus.getActiveValidatorIndices pre (getCurrentEpoch pre)).toFinset
  swap
  · exact .inr (.inr (.inl active))
  by_cases kept : RegisteredAt pre i
  swap
  · exact .inr (.inl (Finset.mem_filter.mpr ⟨active, registered, kept⟩))
  by_cases legacy : upgradeLegacy (removeUnfinalizedPqRegistrations pre) i
  · exact .inr (.inr (.inr ⟨kept, legacy, lateWrite_or_derived_of_upgradeLegacy kept legacy⟩))
  left
  -- An active index is a position of the registry, which the upgrade keeps.
  have inPre : i.toNat < pre.validators.data.size :=
    lt_size_of_mem_getActiveValidatorIndices (AttestingSetsInRange.of_lt (by decide) pre)
      (List.mem_toFinset.mp active)
  have atT : (keyOf t i).isSome := by
    rw [upgradeToPq_keyOf izar upgraded, hezeKeyOf, Option.isSome_map]
    exact Option.isSome_iff_exists.mpr ⟨_, Array.getElem?_eq_getElem inPre⟩
  have inside : i.toNat < t.validators.data.size := keyOf_isSome_iff.mp atT
  refine ⟨fun l => legacy ((segment.legacy_lt_size_iff inside).mp l), ?_⟩
  rw [segment.keeps.kept i inside, upgradeToPq_keyOf izar upgraded]

/-- The control's state at slot 1 with one registration, of index 0.

It was written at slot 1, one past the finalized slot 0. -/
def EjectControl.lateState : BeaconState Preset.mainnet .hegota :=
  { EjectControl.start with
    slot := 1
    validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 80 3, 0, 0, 1⟩]⟩ }

/-- **The control of H3's fourth arm (r2180).** A registration one slot past the finalized slot.

The index is registered at the Heze state, and its write is late.

The upgrade's filters keep no registration, so the index is in `L₀`.

It checks the filters only, as r2180 asks, not an upgrade.

The upgrade fails on this state: every index is in `L₀`, so no proposer candidate is left.

It is a constructed state, not a run from genesis. -/
theorem lateWriteControl :
    RegisteredAt EjectControl.lateState 0 ∧ lateWrite EjectControl.lateState 0 ∧
      getValidatorPqRegistrations (removeUnfinalizedPqRegistrations EjectControl.lateState) = #[] ∧
      upgradeLegacy (removeUnfinalizedPqRegistrations EjectControl.lateState) 0 := by
  -- The filter of the upgrade drops the one registration: its slot 1 is past slot 0.
  have dropped : ((removeUnfinalizedPqRegistrations EjectControl.lateState).validatorPqRegistrations
      (by decide)).data = #[] := by decide +kernel
  have empty : getValidatorPqRegistrations
      (removeUnfinalizedPqRegistrations EjectControl.lateState) = #[] := by
    rw [getValidatorPqRegistrations_eq_filter, dropped]
    rfl
  refine ⟨⟨by decide, by decide +kernel⟩,
    ⟨⟨0, Vector.replicate 80 3, 0, 0, 1⟩, ?_, rfl, by decide +kernel⟩, empty, ?_, ?_⟩
  · show _ ∈ (#[⟨0, Vector.replicate 80 3, 0, 0, 1⟩] : Array ValidatorPQRegistration)
    simp
  · show 0 < (Array.replicate EjectControl.keys EjectControl.key).size
    rw [Array.size_replicate]
    decide
  · unfold pqRegisteredIndices
    rw [empty]
    rfl

end EthLib.Consensus.Ring
