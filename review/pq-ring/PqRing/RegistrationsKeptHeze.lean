import PqRing.Model
import PqRing.Finality
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound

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
- **H3** (`registration_crossing`): across the upgrade, with R2's PQ arm, three cases remain.
- A registration at `x` is kept, lost before the upgrade, or its index is inactive there.

The weight is the effective balance, `balanceAt`, as in `exitReserveWithin`.
-/

namespace EthLib.Consensus.Ring

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The registrations that a run loses -/

/-- A PQ registration names the index. Before Heze no index is registered. -/
def RegisteredAt (s : BeaconState preset fork) (i : ValidatorIndex) : Prop :=
  ∃ heze : .hegota ≤ fork, (s.validatorPqRegistrations heze).data.any (·.validatorIndex == i) = true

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
private theorem registeredAt_removeValidatorPqRegistration (before : fork < .pq)
    {index i : ValidatorIndex} (other : i ≠ index)
    (registered : RegisteredAt state i) :
    RegisteredAt (removeValidatorPqRegistration state index) i := by
  obtain ⟨heze, any⟩ := registered
  refine ⟨heze, ?_⟩
  change (if .pq ≤ fork then state.validatorPqRegistrations heze else
    ⟨(state.validatorPqRegistrations heze).data.filter (·.validatorIndex != index)⟩).data.any
      (·.validatorIndex == i) = true
  rw [ite_eq_right (show ¬ .pq ≤ fork from Nat.not_le_of_lt before)]
  obtain ⟨r, member, same⟩ := Array.any_eq_true'.mp any
  have equal : r.validatorIndex = i := by simpa using same
  refine Array.any_eq_true'.mpr ⟨r, Array.mem_filter.mpr ⟨member, ?_⟩, same⟩
  simpa [equal] using other

/-- Starting an exit keeps every index held: the index it exits gets an assigned exit. -/
private theorem held_initiateValidatorExit (before : fork < .pq)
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
private theorem held_queueConsolidation {electra : .pectra ≤ fork} (before : fork < .pq)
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
private theorem held_slashValidator (before : fork < .pq)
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
    (before : fork < .pq) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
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
    (before : fork < .pq) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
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

private theorem held_consolidationRequest {electra : .pectra ≤ fork} (before : fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ |
    ⟨_, _, _, _, accepted, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
      fun _ _ path => absurd path.1 (Nat.not_le_of_lt before)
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
private theorem held_registrationRequest {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  unfold processValidatorPqRegistrationRequest at computed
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

private theorem held_parentRegistrations {heze : .hegota ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  unfold processParentPqRegistrations at computed
  simp only [heze, ↓reduceDIte, bind_ok_iff] at computed
  obtain ⟨mid, validators, builders⟩ := computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Held mid i := foldlM_ok_invariant (Held · i)
    (fun _ _ _ old ok => held_registrationRequest ok old) held validators
  exact foldlM_ok_invariant (Held · i) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

private theorem held_parent {gloas : .glamsterdam ≤ fork} (heze : .hegota ≤ fork)
    (before : fork < .pq)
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
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (Held · i) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  exact held_parentRegistrations (heze := heze) registrations five

/-- A Heze block keeps every index held. -/
theorem processBlock_held {engine : ExecutionEngine preset fork} (heze : .hegota ≤ fork)
    (before : fork < .pq) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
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
private theorem held_registryUpdates (heze : .hegota ≤ fork) (before : fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : Consensus.processRegistryUpdates config state = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze) before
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
    (before : fork < .pq) (ok : applyPendingDeposit config checks state d = .ok after)
    {i : ValidatorIndex} (held : Held state i) : Held after i := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, pq, -⟩⟩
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

private theorem held_pendingConsolidations {electra : .pectra ≤ fork} (before : fork < .pq)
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
    (fun pq _ _ => absurd before (Nat.not_lt_of_ge pq)) (fun _ _ => trivial) passed).2 held

private theorem held_epoch (heze : .hegota ≤ fork) (before : fork < .pq)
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
  case reserveRewards =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  case preregistrationExpiry =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  case seats =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt before)
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ before] at edge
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
theorem advanceSlot_held (heze : .hegota ≤ fork) (before : fork < .pq)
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

/-- Between Heze and PQ there is no other fork. -/
private theorem fork_le_of_heze {f g : Fork} (low : .hegota ≤ g) (high : f < .pq) : f ≤ g := by
  revert low high
  cases f <;> cases g <;> decide

/-- A run that starts at Heze and stays before PQ keeps every index held. -/
theorem _root_.EthLib.Consensus.Run.held {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .pq)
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
      have stays : n.fork ≤ m.fork := fork_le_of_heze mHeze before
      rw [processUpgrades_eq_of_fork_le upgrades stays]
      exact adv
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_held mHeze middle delay blockRun.processedOk prior

open Classical in
/-- **H1.** On a run from Heze that stays before PQ, a lost registration is an exit.

By `Run.registeredEligible` the index had no exit at `x`: a Heze registration names none.

At `y` it has an exit after the current epoch, since it is still active.

So `Run.departure_charge_of_assigned` charges it in the run, at that exit epoch. -/
theorem _root_.EthLib.Consensus.Run.lostRegistration_exit {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ValidatorIndex} (lost : i ∈ lostRegistrations x.state y.state) :
    (∃ v, x.state.validators.data[i.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH) ∧
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        getCurrentEpoch y.state < w.exitEpoch := by
  obtain ⟨active, registered, unregistered⟩ := Finset.mem_filter.mp lost
  have xBefore : x.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) before
  -- At `x` the registration names a validator with no exit.
  have unset : ∃ v, x.state.validators.data[i.toNat]? = some v ∧
      v.exitEpoch = FAR_FUTURE_EPOCH := by
    obtain ⟨heze', any⟩ := registered
    obtain ⟨r, member, named⟩ := Array.any_eq_true'.mp any
    obtain ⟨v, found, far, -⟩ := shared.registeredEligible genesis heze' xBefore r member
    rw [eq_of_beq named] at found
    exact ⟨v, found, far⟩
  -- At `y` the index is held, and not registered, so its exit is assigned.
  obtain ⟨w, found, assigned⟩ :=
    (tail.held heze before delay (.inl registered)).resolve_left unregistered
  refine ⟨unset, w, found, assigned, ?_⟩
  -- Active at `y`, it exits after the current epoch.
  have indexable := (Run.invariant genesis.invariant (shared.append tail)).registryIndexable
  obtain ⟨w', found', attesting⟩ :=
    (mem_getActiveValidatorIndices_of_indexable indexable).mp (List.mem_toFinset.mp active)
  obtain rfl := Option.some.inj (found'.symm.trans found)
  have live := isActiveValidator_of_isAttestingAtFork found' attesting
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  exact live.2

open Classical in
/-- **H1, booked.** Each lost registration is charged by the run, at the exit it books.

The charge is the departure charge of the step that assigns the exit, from no exit at `x`. -/
theorem _root_.EthLib.Consensus.Run.lostRegistration_charged {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ValidatorIndex} (lost : i ∈ lostRegistrations x.state y.state) :
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      getCurrentEpoch y.state < w.exitEpoch ∧
      ∃ c ∈ tail.departureCharges, c.index = i.toNat ∧ c.epoch = w.exitEpoch.toNat := by
  obtain ⟨⟨v, initial, unset⟩, w, found, assigned, later⟩ :=
    Run.lostRegistration_exit shared genesis tail heze before delay lost
  obtain ⟨c, member, index, epoch⟩ :=
    tail.departure_charge_of_assigned i.toNat v w initial found unset assigned
  -- Before PQ no exit is outside the queue.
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

/-- Before PQ a run records no handover: the seats start at PQ. -/
private theorem handoverCharges_of_lt_pq {a b : ForkedBeaconState preset}
    (run : Run config checks a b) (before : b.fork < .pq) : run.handoverCharges = [] := by
  induction run with
  | nil => rfl
  | @snoc m n pre step ih =>
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le before
    have notPq : ¬ Fork.pq ≤ m.fork := Nat.not_le_of_lt middle
    simp only [Run.handoverCharges, ih middle, Step.handoverCharges, notPq, ↓reduceDIte,
      List.append_nil]

open Classical in
/-- On a run from Heze that stays before PQ, the lost indices are in the exit window of `y`.

The window is `lostHorizon` epochs long. -/
theorem _root_.EthLib.Consensus.Run.lostRegistrations_subset_exitWindow
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .pq)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    lostRegistrations x.state y.state ⊆
      Models.Network.exitWindow y.state (lostHorizon x.state y.state) := by
  intro i lost
  obtain ⟨-, w, found, -, later⟩ :=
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
  rw [Bool.or_eq_true]
  left
  simpa [found] using within

open Classical in
/-- **H2.** On a run from Heze that stays before PQ, the lost stake fits the exit reserve bound.

The lost indices are in the exit window of `y` (`Run.lostRegistrations_subset_exitWindow`).

So `Run.exitReserveWithin_le` bounds their stake, over `lostHorizon` epochs.

`R` is the explicit excess of each charge (r489): the rise of an effective balance since its charge.

Before PQ the run records no handover and queues no consolidation at PQ.

So the premises `booked` and `risesHandover` of `Run.exitReserveWithin_le` hold, and are dropped. -/
theorem _root_.EthLib.Consensus.Run.lostStake_le {g x : ForkedBeaconState preset} {fork : Fork}
    {source : BeaconState preset fork}
    (genesis : Genesis config checks g) (shared : Run config checks g x)
    (tail : Run config checks x ⟨fork, source⟩) (heze : .hegota ≤ x.fork) (before : fork < .pq)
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
  have noHandover := handoverCharges_of_lt_pq (shared.append tail) before
  have reserve := Models.Network.Run.exitReserveWithin_le genesis (shared.append tail) electra
    separated caps order totals
    (fun pre post _ pq => absurd (Nat.le_trans pq (fork_le_of_chainSteps post.chainSteps))
      (Nat.not_le_of_lt before))
    R rises (by simp [noHandover]) (lostHorizon x.state source) finite
  refine le_trans ?_ reserve
  rw [Models.Network.exitReserveWithin_eq]
  exact Models.stake_mono
    (Run.lostRegistrations_subset_exitWindow shared genesis tail heze before delay)

/-! ## The PQ arm and the upgrade -/

/-- The upgrade to PQ carries the registrations of the Heze state over. -/
theorem upgradeToPq_validatorPqRegistrations {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    post.validatorPqRegistrations (by decide) = pre.validatorPqRegistrations (by decide) := by
  unfold upgradeToPq at upgraded
  simp only [bind_ok_iff] at upgraded
  obtain ⟨_, _, _, _, upgraded⟩ := upgraded
  split at upgraded
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, _, _, rfl⟩ := upgraded
    rfl
  · simp only [bind_ok_iff, liftSsz, Except.mapError] at upgraded
    obtain ⟨_, impossible, _⟩ := upgraded
    cases impossible

/-- **H3.** Across the upgrade to PQ, a registration at `x` ends in one of three ways.

It is kept to the end of R2's PQ segment, or lost by the Heze state the upgrade reads.

Otherwise its index is not active at that state.

The upgrade copies the registrations (`upgradeToPq_validatorPqRegistrations`).

From PQ R2's `RegChain.registrationsKept` keeps them to the end of the segment.

So a registration missing at the end is in `lostRegistrations x pre`, which H1 bounds.

Otherwise it belongs to an index inactive when the upgrade runs. -/
theorem registration_crossing {f : Fork} {x : BeaconState preset f}
    {pre : BeaconState preset .hegota} {t z : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok t) (segment : RegChain t z)
    {i : ValidatorIndex} (registered : RegisteredAt x i) :
    (keyOf z i).isSome ∨ i ∈ lostRegistrations x pre ∨
      i ∉ (Consensus.getActiveValidatorIndices pre (getCurrentEpoch pre)).toFinset := by
  classical
  by_cases kept : RegisteredAt pre i
  · left
    obtain ⟨_, any⟩ := kept
    obtain ⟨r, member, named⟩ := Array.any_eq_true'.mp any
    have atT : (keyOf t i).isSome := by
      unfold keyOf regsOf
      rw [upgradeToPq_validatorPqRegistrations upgraded, Option.isSome_map]
      exact List.find?_isSome.mpr ⟨r, Array.mem_toList_iff.mpr member, named⟩
    rw [segment.registrationsKept atT]
    exact atT
  · right
    by_cases active : i ∈ (Consensus.getActiveValidatorIndices pre (getCurrentEpoch pre)).toFinset
    · exact .inl (Finset.mem_filter.mpr ⟨active, registered, kept⟩)
    · exact .inr active

end EthLib.Consensus.Ring
