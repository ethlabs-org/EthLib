module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Queue
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.SyncAggregate
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# The consolidation queue and the registrations across a block, from Heze until PQ

See heze/beacon-chain.md:610–690 and 725–792 at d6491af02.

A block keeps `QueueHolds` when the withdrawal delay is positive.

Its parent payload runs the EL and PQ requests, which Queue covers.

Its other steps write no registration and no pending consolidation, or cancel one registration.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state middle after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-! ## Steps that only remove -/

/-- A step keeps the owners distinct, and each of its registrations was there before.

It reads distinct owners before the step, since a removal is exact only then. -/
def EntriesShrink (state after : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) :
    Prop :=
  OwnersDistinct state heze → OwnersDistinct after heze ∧
    ∀ r ∈ (after.validatorPqRegistrations heze).data, r ∈ (state.validatorPqRegistrations heze).data

/-- Each pending consolidation after a step was pending before it. -/
def QueueShrinks (state after : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) :
    Prop :=
  ∀ p ∈ pendingQueue after heze, p ∈ pendingQueue state heze

theorem EntriesShrink.refl (state : BeaconState preset fork) : EntriesShrink state state heze :=
  fun owners => ⟨owners, fun _ => id⟩

theorem EntriesShrink.trans (one : EntriesShrink state middle heze)
    (two : EntriesShrink middle after heze) : EntriesShrink state after heze := fun owners =>
  have first := one owners
  have second := two first.1
  ⟨second.1, fun r member => first.2 r (second.2 r member)⟩

/-- A step that keeps the registrations shrinks them. -/
theorem EntriesShrink.of_eq
    (same : (after.validatorPqRegistrations heze).data =
      (state.validatorPqRegistrations heze).data) :
    EntriesShrink state after heze := fun owners => by
  unfold OwnersDistinct
  rw [same]
  exact ⟨owners, fun _ => id⟩

/-- A step that cancels one registration shrinks them. -/
theorem EntriesShrink.of_cancel {index : ValidatorIndex}
    (cancelled : (after.validatorPqRegistrations heze).data =
      cancel (state.validatorPqRegistrations heze).data index) :
    EntriesShrink state after heze := fun owners => by
  unfold OwnersDistinct
  rw [cancelled]
  exact ⟨cancel_nodup owners, fun _ member => ((mem_cancel owners).mp member).1⟩

/-- A step that cancels one registration when its validator was not exiting shrinks them. -/
theorem EntriesShrink.of_exit {index : ValidatorIndex}
    (entries : ∃ v, state.validators.data[index.toNat]? = some v ∧
      (after.validatorPqRegistrations heze).data =
        if v.exitEpoch = FAR_FUTURE_EPOCH then
          cancel (state.validatorPqRegistrations heze).data index
        else (state.validatorPqRegistrations heze).data) :
    EntriesShrink state after heze := by
  obtain ⟨_, _, entries⟩ := entries
  split at entries
  · exact .of_cancel entries
  · exact .of_eq entries

theorem QueueShrinks.refl (state : BeaconState preset fork) : QueueShrinks state state heze :=
  fun _ => id

theorem QueueShrinks.trans (one : QueueShrinks state middle heze)
    (two : QueueShrinks middle after heze) : QueueShrinks state after heze :=
  fun p member => one p (two p member)

/-- A step that keeps the queue shrinks it. -/
theorem QueueShrinks.of_same (same : SamePendingQueue state after) :
    QueueShrinks state after heze := fun p member => by
  have queue : pendingQueue after heze = pendingQueue state heze := by
    unfold pendingQueue
    rw [same]
  exact queue ▸ member

/-- A step keeps the queue facts if it keeps the registry's lifecycle and shrinks both lists.

The lists are the registrations and the queue. -/
theorem QueueHolds.of_shrink (holds : QueueHolds state heze) (life : RegistryLifecycle state after)
    (entries : EntriesShrink state after heze) (queue : QueueShrinks state after heze) :
    QueueHolds after heze where
  owners := (entries holds.owners).1
  exiting p member := exiting_of_lifecycle life (holds.exiting p (queue p member))
  excluded p member r stored :=
    holds.excluded p (queue p member) r ((entries holds.owners).2 r stored)

/-! ## The operations of a block -/

/-- A write of one validator keeps the registrations. -/
theorem entriesShrink_setValidatorAt {position : Nat} {validator : Validator}
    (write : state.setValidatorAt position validator = .ok after) :
    EntriesShrink state after heze := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok write
  exact .of_eq rfl

/-- An attestation writes the participation flags and balances, and keeps the registrations. -/
private theorem registrations_processAttestation {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at computed
  obtain ⟨_, _, _, _, raised, written⟩ := processAttestationAltair_writes computed
  obtain ⟨_, set⟩ := increaseBalance_ok raised
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> rfl

/-- Slashings, attestations, exits and credential changes shrink the registrations.

A slashing or an exit cancels one registration, or none. -/
private theorem entriesLaws (heze : .hegota ≤ fork ∧ fork < .pq) :
    BlockOperationLaws config checks
      fun s t : BeaconState preset fork => EntriesShrink s t heze where
  refl := .refl
  trans one two := one.trans two
  proposerSlashing computed :=
    .of_exit (slashValidator_registrations (slashValidator_of_processProposerSlashing computed))
  attesterSlashing {s _ _} computed := by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
    exact foldlM_ok_invariant (fun pair : BeaconState preset fork × Bool =>
      EntriesShrink s pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ prior step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact prior.trans (.of_exit (slashValidator_registrations slashed))
        · exact prior) (.refl s) folded
  attestation computed := .of_eq (registrations_processAttestation computed)
  deposit {_ _ early} _ := (Nat.not_lt_of_ge heze.1 early).elim
  initiateValidatorExit computed := .of_exit (initiateValidatorExit_registrations computed)
  setValidatorAt _ write _ _ := entriesShrink_setValidatorAt write
  executionRequests {_ _ _ electra} _ :=
    (Nat.not_lt_of_ge (Nat.le_trans (by decide) heze.1) electra.2).elim

/-- The operations of a block keep the queue.

A block from Heze carries no EL request among its operations, and no deposit. -/
private theorem samePendingQueue_processOperations (heze : .hegota ≤ fork ∧ fork < .pq)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    SamePendingQueue state after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze.1
  have trans : ∀ {s t u : BeaconState preset fork}, SamePendingQueue s t → SamePendingQueue t u →
      SamePendingQueue s u := fun one two => Eq.trans two one
  obtain ⟨_, first, last⟩ := processOperations_parts_of SamePendingQueue SamePendingQueue
    SamePendingQueue.refl trans SamePendingQueue.proposer SamePendingQueue.attester
    (SamePendingQueue.attestation electra) SamePendingQueue.refl trans
    (fun {_ _ early} _ => (Nat.not_lt_of_ge heze.1 early).elim) SamePendingQueue.voluntary
    SamePendingQueue.bls (fun {_ _ _ early} _ =>
      (Nat.not_lt_of_ge (Nat.le_trans (by decide) heze.1 : Fork.glamsterdam ≤ fork) early.2).elim)
    computed
  exact trans first last

/-- The operations of a block keep the queue facts.

Its slashings and voluntary exits cancel the entry of a validator that starts to exit. -/
theorem queueHolds_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze :=
  holds.of_shrink (registryLifecycle_processOperations computed)
    ((entriesLaws heze).processOperations computed)
    (.of_same (samePendingQueue_processOperations heze computed))

/-! ## The steps before the operations -/

/-- The execution part of a block keeps the registrations.

Its withdrawals write balances, builders and the withdrawal bookkeeping. -/
private theorem registrations_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data :=
  processBlockExecution_of_writes
    (fun a b => (b.validatorPqRegistrations heze).data = (a.validatorPqRegistrations heze).data)
    rfl (fun one two => two.trans one)
    (fun withdrew => processWithdrawals_of
      (fun a b => (b.validatorPqRegistrations heze).data = (a.validatorPqRegistrations heze).data)
      rfl (fun _ applied => applyExpectedWithdrawals_of_setters
        (fun a b => (b.validatorPqRegistrations heze).data =
          (a.validatorPqRegistrations heze).data)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun withdrawn => by rw [applyWithdrawal_eq withdrawn]) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied) withdrew)
    (fun _ _ => rfl) computed

/-- The steps of a block before its operations keep the queue facts.

The parent payload runs its EL requests and PQ registrations, and needs the positive delay.

An empty parent leaves the state. -/
private theorem queueHolds_operationsInput
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after)
    (holds : QueueHolds state heze) : QueueHolds after heze :=
  BlockInputLaws.walk (R := fun s t => QueueHolds s heze → QueueHolds t heze)
    { refl := fun _ => id
      trans := fun one two => two ∘ one
      parentPayload := fun computed => queueHolds_parentExecutionPayload delay computed
      header := fun computed held => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
        exact held.of_kept (.of_data rfl) rfl rfl
      execution := fun computed held =>
        held.of_kept (.of_data (congrArg (·.data) (processBlockExecution_validators computed)))
          (registrations_processBlockExecution computed)
          (by unfold pendingQueue; rw [SamePendingQueue.blockExecution computed])
      randao := fun computed held => by
        obtain ⟨_, rfl⟩ := processRandao_eq computed
        exact held.of_kept (.of_data rfl) rfl rfl
      eth1 := fun {_ _ early} _ => (Nat.not_lt_of_ge heze.1 early).elim } started holds

/-! ## A block -/

/-- A block keeps the queue facts, when the withdrawal delay is positive.

Its parent payload runs the EL and PQ requests, and its operations only cancel.

Its sync aggregate writes balances. -/
theorem queueHolds_processBlock (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  obtain ⟨_, _, -, -, -, input, operations, tail⟩ := processBlock_parts_of
    (fun s t => QueueHolds s heze → QueueHolds t heze)
    (fun s t => QueueHolds s heze → QueueHolds t heze)
    (fun s t => QueueHolds s heze → QueueHolds t heze)
    (fun started => queueHolds_operationsInput delay started)
    (fun operated => queueHolds_processOperations operated) (fun _ => id)
    (fun synced held => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact held.of_kept (.of_data rfl) rfl rfl)
    computed
  exact tail (operations (input holds))

end EthLib.Consensus.MassConsolidation.Ranked
