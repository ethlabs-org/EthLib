module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Cancellation
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# The consolidation queue and the registrations, from Heze until PQ

See heze/beacon-chain.md:610–690 and 725–792 at d6491af02.

From empty registrations, EL and PQ requests keep a pending source unregistered.

They also keep each entry of a pending target a self-registration.

Only the first needs every source of the starting queue to be exiting.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

/-! ## The stored entries and the queue -/

/-- A pending source holds no entry, and each entry of a pending target is a self-registration. -/
def QueueExcluded (entries : Array ValidatorPQRegistration)
    (pending : Array PendingConsolidation) : Prop :=
  ∀ p ∈ pending, ∀ r ∈ entries, r.validatorIndex ≠ p.sourceIndex ∧
    (r.validatorIndex = p.targetIndex → r.targetIndex = p.targetIndex)

/-- The entries and the queue after an EL consolidation request from `source` into `target`.

It projects the request onto the stored entries and the queue.

It holds for a request that passed the other checks of the EL step.

A request with one validator only switches its credentials, and reads and writes neither.

A target with a consolidation entry of its own refuses the request.

Otherwise the entry of the source goes, and the pair joins the queue. -/
def enqueue (entries : Array ValidatorPQRegistration) (pending : Array PendingConsolidation)
    (source target : ValidatorIndex) :
    Array ValidatorPQRegistration × Array PendingConsolidation :=
  if source = target then (entries, pending)
  else if entries.any (fun r => r.validatorIndex == target && r.targetIndex != target) then
    (entries, pending)
  else (cancel entries source, pending.push ⟨source, target⟩)

variable {entries : Array ValidatorPQRegistration} {pending : Array PendingConsolidation}

/-- A switch request, with one validator, keeps the entries and the queue.

It keeps them even when that validator holds a consolidation entry. -/
theorem enqueue_self (index : ValidatorIndex) :
    enqueue entries pending index index = (entries, pending) := by
  simp [enqueue]

/-- With distinct owners, an EL consolidation request keeps the exclusions. -/
theorem queueExcluded_enqueue (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    (held : QueueExcluded entries pending) (source target : ValidatorIndex) :
    QueueExcluded (enqueue entries pending source target).1
      (enqueue entries pending source target).2 := by
  unfold enqueue
  split
  · exact held
  split
  · exact held
  rename_i _ free
  intro p member r inside
  obtain ⟨kept, other⟩ := (mem_cancel distinct).mp inside
  rcases Array.mem_push.mp member with old | rfl
  · exact held p old r kept
  · refine ⟨other, fun owner => Classical.byContradiction fun apart => free ?_⟩
    exact Array.any_eq_true'.mpr ⟨r, kept, by simp [owner, apart]⟩

/-- A PQ request of a source that is no pending source keeps the exclusions.

The request reads whether its source is a pending target, as the spec does. -/
theorem queueExcluded_step (held : QueueExcluded entries pending)
    {source : ValidatorIndex} (live : ∀ p ∈ pending, p.sourceIndex ≠ source)
    (target : ValidatorIndex) (pqData : Vector UInt8 72) (threshold : UInt16) (slot : Slot) :
    QueueExcluded
      (step entries (pending.any (·.targetIndex == source)) source target pqData threshold slot)
      pending := by
  unfold step
  split
  case isFalse => exact held
  rename_i admitted
  intro p member r inside
  rcases mem_store_of_mem inside with rfl | old
  · refine ⟨fun same => live p member same.symm, fun owner => ?_⟩
    dsimp only at owner ⊢
    by_cases same : source = target
    · exact same ▸ owner
    · have queued : pending.any (·.targetIndex == source) = true :=
        Array.any_eq_true'.mpr ⟨p, member, by simp [owner]⟩
      simp [admits, same, queued] at admitted
  · exact held p member r old

/-! ## A state -/

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-- The pending consolidations of a state from Heze. -/
abbrev pendingQueue (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) :
    Array PendingConsolidation :=
  (state.pendingConsolidations (Nat.le_trans (by decide) heze.1)).data

/-- Each pending source has started to exit. -/
def SourcesExiting (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) :
    Prop :=
  ∀ p ∈ pendingQueue state heze, ∃ v, state.validators.data[p.sourceIndex.toNat]? = some v ∧
    v.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- The queue facts of a state from Heze until PQ.

Each validator holds at most one registration, and each pending source is exiting.

A pending source holds no registration, and a pending target only a self-registration. -/
structure QueueHolds (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) :
    Prop where
  owners : OwnersDistinct state heze
  exiting : SourcesExiting state heze
  excluded : QueueExcluded (state.validatorPqRegistrations heze).data (pendingQueue state heze)

/-- A pending source holds no registration. -/
theorem QueueHolds.source_unregistered (holds : QueueHolds state heze)
    {p : PendingConsolidation} (queued : p ∈ pendingQueue state heze)
    {r : ValidatorPQRegistration} (stored : r ∈ (state.validatorPqRegistrations heze).data) :
    r.validatorIndex ≠ p.sourceIndex :=
  (holds.excluded p queued r stored).1

/-- Each registration of a pending target is a self-registration. -/
theorem QueueHolds.target_self (holds : QueueHolds state heze)
    {p : PendingConsolidation} (queued : p ∈ pendingQueue state heze)
    {r : ValidatorPQRegistration} (stored : r ∈ (state.validatorPqRegistrations heze).data)
    (owner : r.validatorIndex = p.targetIndex) : r.targetIndex = p.targetIndex :=
  (holds.excluded p queued r stored).2 owner

/-- Empty registrations and exiting pending sources give the queue facts. -/
theorem queueHolds_of_empty_registrations
    (empty : (state.validatorPqRegistrations heze).data = #[])
    (exiting : SourcesExiting state heze) : QueueHolds state heze where
  owners := by simp [OwnersDistinct, empty]
  exiting := exiting
  excluded := by
    intro _ _ r stored
    rw [empty] at stored
    exact absurd stored (Array.not_mem_empty r)

/-- A validator that has started to exit keeps an exit epoch later in the registry's lifecycle. -/
theorem exiting_of_lifecycle (life : RegistryLifecycle state after) {index : ValidatorIndex}
    (held : ∃ v, state.validators.data[index.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, after.validators.data[index.toNat]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨v, found, set⟩ := held
  obtain ⟨w, later, kept⟩ := life.validators _ v found
  exact ⟨w, later, by rw [kept.exitEpoch set]; exact set⟩

/-- A step that keeps the registry's lifecycle and the queue keeps the exiting sources. -/
theorem SourcesExiting.of_lifecycle (held : SourcesExiting state heze)
    (life : RegistryLifecycle state after)
    (same : pendingQueue after heze = pendingQueue state heze) : SourcesExiting after heze := by
  intro p member
  rw [same] at member
  exact exiting_of_lifecycle life (held p member)

/-- A step that keeps the registrations and the queue, and the registry's lifecycle, keeps them.
-/
theorem QueueHolds.of_kept (holds : QueueHolds state heze) (life : RegistryLifecycle state after)
    (entries : (after.validatorPqRegistrations heze).data =
      (state.validatorPqRegistrations heze).data)
    (same : pendingQueue after heze = pendingQueue state heze) : QueueHolds after heze where
  owners := by
    unfold OwnersDistinct
    rw [entries]
    exact holds.owners
  exiting := holds.exiting.of_lifecycle life same
  excluded := by
    rw [entries, same]
    exact holds.excluded

/-- A step that cancels one entry, or none, and keeps the queue and the lifecycle keeps them. -/
theorem QueueHolds.of_cancel (holds : QueueHolds state heze)
    (life : RegistryLifecycle state after) {index : ValidatorIndex}
    (entries : (after.validatorPqRegistrations heze).data =
        cancel (state.validatorPqRegistrations heze).data index ∨
      (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data)
    (same : pendingQueue after heze = pendingQueue state heze) : QueueHolds after heze := by
  rcases entries with cancelled | kept
  · refine ⟨?_, holds.exiting.of_lifecycle life same, ?_⟩
    · unfold OwnersDistinct
      rw [cancelled]
      exact cancel_nodup holds.owners
    · rw [cancelled, same]
      intro p member r inside
      exact holds.excluded p member r ((mem_cancel holds.owners).mp inside).1
  · exact holds.of_kept life kept same

/-! ## A PQ registration request -/

/-- A PQ registration request changes nothing, or its source passes the checks on validators. -/
theorem registrationRequest_cases {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ source target, SourceChecked state request source target := by
  unfold processValidatorPqRegistrationRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  -- Both keys resolve, and both positions fit an index.
  split at ok
  rotate_left
  · cases ok
    exact .inl rfl
  rename_i p sourceFound
  split at ok
  rotate_left
  · cases ok
    exact .inl rfl
  rename_i q targetFound
  split at ok
  · cases ok
  rename_i source sourceIndex
  split at ok
  · cases ok
  rename_i target targetIndex
  -- A source that fails a check on validators leaves the state.
  by_cases live : (state.validators.data[p].exitEpoch == FAR_FUTURE_EPOCH) = true
  · by_cases execution : hasExecutionWithdrawalCredential state.validators.data[p] = true
    · by_cases sender : (credentialAddress state.validators.data[p].withdrawalCredentials ==
          request.sourceAddress) = true
      · exact .inr ⟨source, target, p, q, sourceFound, targetFound,
          mapError_ok_iff.mp (liftAccessor_ok.mp sourceIndex),
          mapError_ok_iff.mp (liftAccessor_ok.mp targetIndex), beq_iff_eq.mp live, execution,
          beq_iff_eq.mp sender⟩
      · simp only [live, execution, sender, ↓reduceIte, Bool.false_eq_true] at ok
        cases ok
        exact .inl rfl
    · simp only [live, execution, ↓reduceIte, Bool.false_eq_true] at ok
      cases ok
      exact .inl rfl
  · simp only [live, ↓reduceIte, Bool.false_eq_true] at ok
    cases ok
    exact .inl rfl

/-- A checked request keeps the registry and the queue. -/
theorem admitted_kept {request : ValidatorPQRegistrationRequest} {source target : ValidatorIndex} :
    (admitted state heze request source target).validators = state.validators ∧
      pendingQueue (admitted state heze request source target) heze = pendingQueue state heze := by
  unfold admitted
  split <;> exact ⟨rfl, rfl⟩

/-- A PQ registration request keeps the queue facts.

Its source has not started to exit, so it is no pending source.

A consolidation of a pending target is refused. -/
theorem queueHolds_registrationRequest {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequest state heze request = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  rcases registrationRequest_cases ok with rfl | ⟨source, target, checked⟩
  · exact holds
  have same : after = admitted state heze request source target := by
    rw [request_eq checked] at ok
    exact (Except.ok.inj ok).symm
  obtain ⟨validators, queue⟩ := admitted_kept (state := state) (heze := heze)
    (request := request) (source := source) (target := target)
  obtain ⟨position, _, found, _, index, _, live, _, _⟩ := checked
  have at_source : state.validators.data[source.toNat]? = some state.validators.data[position] := by
    rw [Uint64.getElem?_toNat_eq_of_ofNatChecked index]
    simp
  refine ⟨processValidatorPqRegistrationRequest_indices_nodup ok holds.owners, ?_, ?_⟩
  · subst same
    refine holds.exiting.of_lifecycle (.of_data ?_) queue
    rw [validators]
  · subst same
    rw [admitted_registrations, queue]
    refine queueExcluded_step holds.excluded (fun p member equal => ?_) _ _ _ _
    obtain ⟨v, at_pending, exiting⟩ := holds.exiting p member
    rw [equal, at_source] at at_pending
    cases at_pending
    exact exiting live

/-! ## An EL consolidation request -/

/-- What a queued consolidation does to the entries and the queue.

Its indices differ, and its target holds no consolidation entry.

The entry of the source goes, and the pair joins the queue. -/
private theorem queued_facts {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    {sourceIndex targetIndex : ValidatorIndex} {source target : Validator}
    (accepted :
      ConsolidationAccepted config state electra request sourceIndex source targetIndex target)
    (queued : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    sourceIndex ≠ targetIndex ∧
      (state.validatorPqRegistrations heze).data.any
        (fun r => r.validatorIndex == targetIndex && r.targetIndex != targetIndex) = false ∧
      (after.validatorPqRegistrations heze).data =
        cancel (state.validatorPqRegistrations heze).data sourceIndex ∧
      pendingQueue after heze = (pendingQueue state heze).push ⟨sourceIndex, targetIndex⟩ := by
  refine ⟨fun same => ?_, ?_, queueConsolidation_registrations queued, ?_⟩
  · -- Two keys that resolve to one position are one key.
    subst same
    obtain ⟨a, foundA, indexA⟩ := Option.map_eq_some_iff.mp accepted.sourceFirst
    obtain ⟨b, foundB, indexB⟩ := Option.map_eq_some_iff.mp accepted.targetFirst
    obtain rfl : a = b := Fin.ext (indexA.trans indexB.symm)
    unfold findValidatorByPubkey at foundA foundB
    have keyA := (Array.findFinIdx?_eq_some_iff.mp foundA).1
    have keyB := (Array.findFinIdx?_eq_some_iff.mp foundB).1
    simp only [beq_iff_eq] at keyA keyB
    exact accepted.different (keyA.symm.trans keyB)
  · have free := accepted.free
    simpa [registeredConsolidation, heze] using free
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    have pushed := appendWithinLimit_data run.pendingOk
    change run.pending.data = _
    rw [pushed, written]
    rfl

/-- A switch to compounding credentials keeps the entries and the queue. -/
private theorem switch_kept {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (switched : switchToCompoundingValidator state electra index = .ok after) :
    (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data ∧
      pendingQueue after heze = pendingQueue state heze := by
  -- The switch writes the credentials, the balances and the pending deposits.
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
  obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
  obtain ⟨_, set⟩ := setValidator_ok run.switchedOk
  change (run.queued.validatorPqRegistrations heze).data = _ ∧ pendingQueue run.queued heze = _
  rw [written, set]
  exact ⟨rfl, rfl⟩

/-- An EL consolidation request keeps the entries and the queue, or is `enqueue` of its indices.

A switch, with one key, keeps both, and so does a refused request. -/
theorem consolidationRequest_queue {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after) :
    ((after.validatorPqRegistrations heze).data, pendingQueue after heze) =
        ((state.validatorPqRegistrations heze).data, pendingQueue state heze) ∨
      ∃ sourceIndex source targetIndex target,
        ConsolidationAccepted config state electra request sourceIndex source targetIndex target ∧
        ((after.validatorPqRegistrations heze).data, pendingQueue after heze) =
          enqueue (state.validatorPqRegistrations heze).data (pendingQueue state heze)
            sourceIndex targetIndex := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, target, accepted, queued⟩
  · exact .inl rfl
  · obtain ⟨entries, same⟩ := switch_kept (heze := heze) switched
    exact .inl (by rw [entries, same])
  · obtain ⟨apart, free, entries, pushed⟩ := queued_facts (heze := heze) accepted queued
    refine .inr ⟨sourceIndex, source, targetIndex, target, accepted, ?_⟩
    simp [enqueue, apart, free, entries, pushed]

/-- An EL consolidation request keeps the queue facts, when the withdrawal delay is positive.

The delay keeps the exit epoch of a queued source below `FAR_FUTURE_EPOCH`. -/
theorem queueHolds_consolidationRequest
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  have life := registryLifecycle_processConsolidationRequest ok
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, target, accepted, queued⟩
  · exact holds
  · obtain ⟨entries, same⟩ := switch_kept (heze := heze) switched
    exact holds.of_kept life entries same
  obtain ⟨apart, free, entries, pushed⟩ := queued_facts (heze := heze) accepted queued
  -- The queued source exits at an epoch below `FAR_FUTURE_EPOCH`, since adding the delay fits.
  obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  have far : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
    have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
    intro equal
    rw [equal] at sum
    simp [FAR_FUTURE_EPOCH] at sum
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold OwnersDistinct
    rw [entries]
    exact cancel_nodup holds.owners
  · intro p member
    rw [pushed] at member
    rcases Array.mem_push.mp member with old | rfl
    · exact exiting_of_lifecycle life (holds.exiting p old)
    · refine ⟨{ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal },
        ?_, far⟩
      change run.written.validators.data[sourceIndex.toNat]? = _
      rw [written]
      simp [BeaconState.putValidator]
  · have step := queueExcluded_enqueue holds.owners holds.excluded sourceIndex targetIndex
    simp only [enqueue, apart, ↓reduceIte, free, Bool.false_eq_true] at step
    rw [entries, pushed]
    exact step

/-! ## An EL withdrawal request -/

/-- An EL withdrawal request keeps the queue facts.

A full exit cancels the entry of its validator, and a partial withdrawal keeps every entry. -/
theorem queueHolds_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  have life := registryLifecycle_processWithdrawalRequest heze.2 ok
  rcases withdrawalRequest_cases ok with rfl | ⟨index, _, _, exited⟩ | ⟨_, _, _, _, partialOk⟩
  · exact holds
  · obtain ⟨_, _, entries⟩ := initiateValidatorExit_registrations (heze := heze) exited
    -- An exit writes the exit churn, the validator and the registrations, and keeps the queue.
    have same : pendingQueue after heze = pendingQueue state heze := by
      obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exited
      · rfl
      obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rfl
    refine holds.of_cancel life (index := index) ?_ same
    split at entries
    · exact .inl entries
    · exact .inr entries
  · -- A partial withdrawal writes the exit churn and the pending partial withdrawals.
    simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at partialOk
    obtain ⟨_, _, _, _, rest⟩ := partialOk
    split at rest
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact holds.of_kept life rfl rfl
    · cases rest
      exact holds.of_kept life rfl rfl

/-! ## A parent payload -/

/-- The PQ registrations of a payload keep the queue facts. -/
private theorem queueHolds_parentPqRegistrations {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : QueueHolds mid heze := foldlM_ok_invariant (QueueHolds · heze)
    (fun _ _ _ old ok => queueHolds_registrationRequest ok old) holds validators
  exact foldlM_ok_invariant (QueueHolds · heze) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old.of_kept (.of_data rfl) rfl rfl) first builders

/-- A parent payload keeps the queue facts, when the withdrawal delay is positive.

Its EL requests run first and its PQ registrations last, as the spec orders them. -/
theorem queueHolds_parentExecutionPayload
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, -, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩ | ⟨-, pq, -⟩
  · exact holds
  rotate_left
  · exact absurd heze.2 (Nat.not_lt_of_ge pq)
  have zero : QueueHolds settled heze := by
    rw [settleParentPayment_eq pay]
    exact holds.of_kept (.of_data rfl) rfl rfl
  have one := foldlM_ok_invariant (QueueHolds · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok heze.2 ok
    exact h.of_kept (.of_data rfl) rfl rfl) zero deposits
  have two := foldlM_ok_invariant (QueueHolds · heze)
    (fun _ _ _ h ok => queueHolds_withdrawalRequest ok h) one withdrawals
  have three := foldlM_ok_invariant (QueueHolds · heze)
    (fun _ _ _ h ok => queueHolds_consolidationRequest delay ok h) two consolidations
  have four := foldlM_ok_invariant (QueueHolds · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_eq heze.2 ok
    exact h.of_kept (.of_data rfl) rfl rfl) three builders
  have five := foldlM_ok_invariant (QueueHolds · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact h.of_kept (.of_data rfl) rfl rfl) four exits
  exact (queueHolds_parentPqRegistrations registrations five).of_kept (.of_data rfl) rfl rfl

/-! ## The induction -/

/-- EL and PQ requests from Heze until PQ, one after another, in any order.

Each step is an EL consolidation or withdrawal request, a PQ registration request or a payload. -/
inductive RequestSteps (config : Config) (checks : SignatureChecks)
    (heze : .hegota ≤ fork ∧ fork < .pq) :
    BeaconState preset fork → BeaconState preset fork → Prop where
  | refl (state : BeaconState preset fork) : RequestSteps config checks heze state state
  | consolidation {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
      {request : ConsolidationRequest} : RequestSteps config checks heze first state →
      processConsolidationRequest config state electra request = .ok after →
      RequestSteps config checks heze first after
  | withdrawal {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
      {request : WithdrawalRequest} : RequestSteps config checks heze first state →
      processWithdrawalRequest config state electra request = .ok after →
      RequestSteps config checks heze first after
  | registration {first state after : BeaconState preset fork}
      {request : ValidatorPQRegistrationRequest} : RequestSteps config checks heze first state →
      processValidatorPqRegistrationRequest state heze request = .ok after →
      RequestSteps config checks heze first after
  | payload {first state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
      {body : BeaconBlockBody preset fork} : RequestSteps config checks heze first state →
      processParentExecutionPayload config checks state gloas body = .ok after →
      RequestSteps config checks heze first after

/-- EL and PQ requests in any order keep the queue facts, when the withdrawal delay is positive. -/
theorem RequestSteps.queueHolds (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {checks : SignatureChecks} {first last : BeaconState preset fork}
    (steps : RequestSteps config checks heze first last) (holds : QueueHolds first heze) :
    QueueHolds last heze := by
  induction steps with
  | refl => exact holds
  | consolidation _ ok held => exact queueHolds_consolidationRequest delay ok held
  | withdrawal _ ok held => exact queueHolds_withdrawalRequest ok held
  | registration _ ok held => exact queueHolds_registrationRequest ok held
  | payload _ ok held => exact queueHolds_parentExecutionPayload delay ok held

/-- From empty registrations, EL and PQ requests in any order keep a pending source unregistered.

They keep each registration of a pending target a self-registration.

Every source of the starting queue must be exiting, and the withdrawal delay positive. -/
theorem queueHolds_of_empty (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {checks : SignatureChecks} {first last : BeaconState preset fork}
    (empty : (first.validatorPqRegistrations heze).data = #[])
    (exiting : SourcesExiting first heze) (steps : RequestSteps config checks heze first last) :
    QueueHolds last heze :=
  steps.queueHolds delay (queueHolds_of_empty_registrations empty exiting)

/-- The upgrade to Heze starts the queue facts, when every pending source of Gloas is exiting. -/
theorem queueHolds_upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post)
    (exiting : ∀ p ∈ (pre.pendingConsolidations (by decide)).data, ∃ v,
      pre.validators.data[p.sourceIndex.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    QueueHolds post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  exact queueHolds_of_empty_registrations rfl exiting

/-! ## The two orders and the switch -/

/-- An EL consolidation `source → target` and a PQ consolidation `target → other`, in both orders.

EL first: the pair joins the queue, and the PQ request of the pending target is refused.

EL last: the PQ entry is stored, and the EL request into its now registered target is refused.

So the two orders end in different states.

Both keep the exclusions only under the premises of the two preservation lemmas.

They are `queueExcluded_enqueue` and `queueExcluded_step`. -/
theorem enqueue_orders {source target other : ValidatorIndex} (apart : source ≠ target)
    (away : target ≠ other)
    (free : entries.any (fun r => r.validatorIndex == target && r.targetIndex != target) = false)
    (unqueued : pending.any (·.targetIndex == target) = false)
    {pqData : Vector UInt8 72} {threshold : UInt16} {slot : Slot}
    (matched : admits entries false target other pqData threshold = true) :
    (step (enqueue entries pending source target).1
        ((enqueue entries pending source target).2.any (·.targetIndex == target)) target other
        pqData threshold slot = (enqueue entries pending source target).1 ∧
      (enqueue entries pending source target).2 = pending.push ⟨source, target⟩) ∧
    (enqueue (step entries (pending.any (·.targetIndex == target)) target other pqData threshold
        slot) pending source target =
      (step entries (pending.any (·.targetIndex == target)) target other pqData threshold slot,
        pending) ∧
      ⟨target, other, pqData, threshold, slot⟩ ∈
        step entries (pending.any (·.targetIndex == target)) target other pqData threshold
          slot) := by
  have queued : (enqueue entries pending source target).2 = pending.push ⟨source, target⟩ := by
    simp [enqueue, apart, free]
  have stored : step entries (pending.any (·.targetIndex == target)) target other pqData threshold
      slot = store entries ⟨target, other, pqData, threshold, slot⟩ := by
    simp [step, unqueued, matched]
  refine ⟨⟨?_, queued⟩, ?_, by rw [stored]; exact mem_store_self⟩
  · -- The target is now pending, so its consolidation is refused.
    have pendingNow : (enqueue entries pending source target).2.any (·.targetIndex == target) =
        true := by
      rw [queued]
      exact Array.any_eq_true'.mpr ⟨_, Array.mem_push_self, by simp⟩
    simp [step, pendingNow, admits, away]
  · -- The target now holds a consolidation entry, so the EL request is refused.
    have registered : (step entries (pending.any (·.targetIndex == target)) target other pqData
        threshold slot).any (fun r => r.validatorIndex == target && r.targetIndex != target) =
          true := by
      rw [stored]
      exact Array.any_eq_true'.mpr ⟨_, mem_store_self, by simp [Ne.symm away]⟩
    simp [enqueue, apart, registered]

/-- EL first, on a state: once `source → target` is queued, the target's consolidation is refused.

A checked request of the target that names another validator leaves the state. -/
theorem registrationRequest_refused_of_queued {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {sourceIndex targetIndex : ValidatorIndex}
    {source target : Validator}
    (accepted :
      ConsolidationAccepted config state electra request sourceIndex source targetIndex target)
    (queued : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    {pqRequest : ValidatorPQRegistrationRequest} {other : ValidatorIndex}
    (checked : SourceChecked after pqRequest targetIndex other) (away : targetIndex ≠ other) :
    processValidatorPqRegistrationRequest after heze pqRequest = .ok after := by
  obtain ⟨_, _, _, pushed⟩ := queued_facts (heze := heze) accepted queued
  have pendingNow : pendingTarget after heze targetIndex = true := by
    change (pendingQueue after heze).any (·.targetIndex == targetIndex) = true
    rw [pushed]
    exact Array.any_eq_true'.mpr ⟨_, Array.mem_push_self, by simp⟩
  exact request_rejected checked (by simp [admits, away, pendingNow])

/-- EL last, on a state: once `target → other` is stored, no EL consolidation into `target` passes.

The refusal lasts while that entry stays. -/
theorem consolidation_refused_of_registered {pqRequest : ValidatorPQRegistrationRequest}
    {targetIndex other : ValidatorIndex} (away : targetIndex ≠ other)
    (admitted : admits (state.validatorPqRegistrations heze).data
      (pendingTarget state heze targetIndex) targetIndex other pqRequest.pqData
      pqRequest.sweepThreshold = true)
    {electra : .pectra ≤ fork} {request : ConsolidationRequest} {sourceIndex : ValidatorIndex}
    {source target : Validator} :
    ¬ConsolidationAccepted config (Ranked.admitted state heze pqRequest targetIndex other) electra
      request sourceIndex source targetIndex target := by
  intro accepted
  have stored : (⟨targetIndex, other, pqRequest.pqData, pqRequest.sweepThreshold, state.slot⟩ :
      ValidatorPQRegistration) ∈
      ((Ranked.admitted state heze pqRequest targetIndex other).validatorPqRegistrations
        heze).data := by
    rw [admitted_registrations]
    simp only [step, admitted, ↓reduceIte]
    exact mem_store_self
  have hit : ((Ranked.admitted state heze pqRequest targetIndex other).validatorPqRegistrations
      heze).data.any (fun r => r.validatorIndex == targetIndex && r.targetIndex != targetIndex) =
        true :=
    Array.any_eq_true'.mpr ⟨_, stored, by simp [Ne.symm away]⟩
  have free := accepted.free
  simp [registeredConsolidation, heze, hit] at free

/-- The switch exception: a request with one key keeps the entries and the queue.

It never reads the registration guard, so a validator with a consolidation entry may switch. -/
theorem consolidationRequest_switch_kept {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (same : request.sourcePubkey = request.targetPubkey)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data ∧
      pendingQueue after heze = pendingQueue state heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, _⟩
  · exact ⟨rfl, rfl⟩
  · exact switch_kept switched
  · exact absurd same accepted.different

/-- The switch exception: a checked switch runs whatever the stored registrations hold. -/
theorem processConsolidationRequest_eq_switch (before : fork < .pq) {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : ValidatorIndex} {validator : Validator}
    (switch : SwitchAccepted state request index validator) :
    processConsolidationRequest config state electra request =
      liftAccessor (switchToCompoundingValidator state electra index) := by
  obtain ⟨same, first, found, valid⟩ := switch
  obtain ⟨position, located, value⟩ := Option.map_eq_some_iff.mp first
  have checked : Uint64.ofNatChecked position.val = .ok index :=
    Uint64.ofNatChecked_ok_iff.mpr ⟨value ▸ index.toNat_lt, value.symm⟩
  have read : state.validators.data[position] = validator := by
    rw [← value] at found
    simpa using found
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  rw [same] at located
  unfold processConsolidationRequest
  simp [notPq, same, located, checked, liftAccessor, liftArith, read, valid, bind, Except.bind,
    Except.mapError]

/-! ## The exiting premise -/

/-- Without exiting sources the exclusion fails: a live pending source can register itself.

A self-registration reads no queue, so an admitted one stores an entry of the pending source. -/
theorem registered_of_live_source {request : ValidatorPQRegistrationRequest}
    {p : PendingConsolidation} (queued : p ∈ pendingQueue state heze)
    (checked : SourceChecked state request p.sourceIndex p.sourceIndex)
    (fresh : admits (state.validatorPqRegistrations heze).data
      (pendingTarget state heze p.sourceIndex) p.sourceIndex p.sourceIndex request.pqData
      request.sweepThreshold = true) :
    ∃ after, processValidatorPqRegistrationRequest state heze request = .ok after ∧
      p ∈ pendingQueue after heze ∧
      ∃ r ∈ (after.validatorPqRegistrations heze).data, r.validatorIndex = p.sourceIndex := by
  refine ⟨_, request_eq checked, ?_, ?_⟩
  · rw [admitted_kept.2]
    exact queued
  · refine ⟨⟨p.sourceIndex, p.sourceIndex, request.pqData, request.sweepThreshold, state.slot⟩,
      ?_, rfl⟩
    rw [admitted_registrations]
    simp only [step, fresh, ↓reduceIte]
    exact mem_store_self

end EthLib.Consensus.MassConsolidation.Ranked
