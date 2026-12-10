module

public import EthLib.Consensus.Proofs.Transition.AttesterRecordsEpoch
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ConsolidationMono
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: the attester records over a run

From PQ every step of a chain keeps the attester records unique, and keeps each record following
the activation of its validator, as the invariant of the transition carries them.

A block also keeps the records well formed: it writes no record, and it sets an exit only from
`FAR_FUTURE_EPOCH` to an epoch after the current one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base AttesterRecords

variable {preset : Preset} {fork : Base.Fork}

/-! ## Exits over a block -/

/-- A step that keeps the slot and each validator it had. Each exit epoch stays, or goes from
`FAR_FUTURE_EPOCH` to an epoch after the current one. -/
structure ExitsLater (s t : BeaconState preset fork) : Prop where
  slot : t.slot = s.slot
  exits : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → ∃ w,
    t.validators.data[i]? = some w ∧ (w.exitEpoch = v.exitEpoch ∨
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ (getCurrentEpoch s).toNat + 1 ≤ w.exitEpoch.toNat)

namespace ExitsLater

theorem refl (s : BeaconState preset fork) : ExitsLater s s :=
  ⟨rfl, fun _ v found => ⟨v, found, .inl rfl⟩⟩

theorem trans {s m t : BeaconState preset fork} (one : ExitsLater s m) (two : ExitsLater m t) :
    ExitsLater s t := by
  refine ⟨two.slot.trans one.slot, fun i v found => ?_⟩
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, one.slot]
  obtain ⟨u, mid, first⟩ := one.exits i v found
  obtain ⟨w, last, second⟩ := two.exits i u mid
  refine ⟨w, last, ?_⟩
  rw [epoch] at second
  rcases first with same | ⟨far, late⟩ <;> rcases second with same' | ⟨far', late'⟩
  · exact .inl (same'.trans same)
  · exact .inr ⟨same ▸ far', late'⟩
  · exact .inr ⟨far, same' ▸ late⟩
  · exact .inr ⟨far, late'⟩

theorem of_data {s t : BeaconState preset fork} (same : t.validators.data = s.validators.data)
    (slot : t.slot = s.slot) : ExitsLater s t :=
  ⟨slot, fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩⟩

theorem setValidatorAt {s t : BeaconState preset fork} {i : Nat} {r : Validator}
    (set : s.setValidatorAt i r = .ok t)
    (keep : ∀ v, s.validators.data[i]? = some v → r.exitEpoch = v.exitEpoch ∨
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ (getCurrentEpoch s).toNat + 1 ≤ r.exitEpoch.toNat) :
    ExitsLater s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun j v found => ?_⟩
  by_cases at_ : j = i
  · subst at_
    exact ⟨r, by simp [BeaconState.putValidator, inside], keep v found⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Ne.symm at_] using found, .inl rfl⟩

theorem setValidator {s t : BeaconState preset fork} {index : ValidatorIndex} {r : Validator}
    (set : s.setValidator index r = .ok t)
    (keep : ∀ v, s.validators.data[index.toNat]? = some v → r.exitEpoch = v.exitEpoch ∨
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ (getCurrentEpoch s).toNat + 1 ≤ r.exitEpoch.toNat) :
    ExitsLater s t :=
  .setValidatorAt (by rwa [← setValidator_eq_setValidatorAt]) keep

end ExitsLater

/-- From Electra, starting an exit sets it to an epoch after the current one. -/
theorem exitsLater_initiateValidatorExit {config : Config} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : ExitsLater s t := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, epoch, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  have same := (exitQueue_validators_removed queue).1
  unfold exitQueue at queue
  simp only [electra, ↓reduceDIte] at queue
  have late := (computeExitEpochAndUpdateChurn_first queue).1
  have slot : queued.slot = s.slot := by
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    rfl
  have read : s.validators.data[index.toNat]? = some validator := getValidator_eq_ok_iff.mp found
  refine (ExitsLater.of_data (congrArg (·.data) same) slot).trans
    (.setValidator set fun v found' => ?_)
  rw [same, read] at found'
  obtain rfl := Option.some.inj found'
  have epochEq : getCurrentEpoch queued = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  refine .inr ⟨far, ?_⟩
  rw [epochEq]
  change (getCurrentEpoch s).toNat + 1 ≤ epoch.toNat
  have := late
  simp only [getCurrentEpoch] at this ⊢
  omega

/-- From Electra, a slashing starts an exit and keeps it. -/
private theorem exitsLater_slashValidator {config : Config} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config s index whistleblower = .ok t) : ExitsLater s t := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have exited := exitsLater_initiateValidatorExit electra run.exitedOk
  have read := getValidator_eq_ok_iff.mp run.validatorOk
  have marked : ExitsLater run.exited run.marked :=
    .setValidator run.markedOk fun v' found' => by
      obtain rfl : v' = run.validator := Option.some.inj (found'.symm.trans read)
      exact .inl rfl
  have cancelled : t.validators = run.marked.validators := by
    rw [done, run.validators_result, increaseBalance_validators run.lastOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  have head := exited.trans marked
  have slot : t.slot = run.marked.slot :=
    (frame_slashValidator computed).slot.trans head.slot.symm
  exact head.trans (.of_data (congrArg (·.data) cancelled) slot)

/-- A frame that keeps the registry keeps every exit. -/
theorem ExitsLater.of_frame {s t : BeaconState preset fork} (frame : Frame s t)
    (same : t.validators = s.validators) : ExitsLater s t :=
  .of_data (congrArg (·.data) same) frame.slot

/-- From Electra, a withdrawal request keeps each exit or starts one. -/
private theorem exitsLater_processWithdrawalRequest {config : Config}
    {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) : ExitsLater s t := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact exitsLater_initiateValidatorExit electra exited
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact .of_data rfl rfl
    · cases withdrawn
      exact .refl _

/-- From Electra, a consolidation request keeps each exit, or starts the exit of its source. -/
private theorem exitsLater_processConsolidationRequest {config : Config}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (computed : processConsolidationRequest config s electra request = .ok t) :
    ExitsLater s t := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, source, _, _, accepted, queued⟩
  · exact .refl _
  · rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr =>
      have read := getValidator_eq_ok_iff.mp rRead
      exact ExitsLater.setValidator rWrite fun v found => by
        obtain rfl := Option.some.inj (found.symm.trans read)
        exact .inl rfl
    have read := getValidator_eq_ok_iff.mp run.validatorOk
    refine (ExitsLater.setValidator run.switchedOk fun v found => ?_).trans ?_
    · obtain rfl := Option.some.inj (found.symm.trans read)
      exact .inl rfl
    · obtain ⟨_, same⟩ := queueExcessActiveBalance_writes run.queuedOk
      change ExitsLater run.switched run.queued
      rw [same]
      exact .of_data rfl rfl
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have churned := run.churned
    have late := (computeConsolidationEpochAndUpdateChurn_first churned).1
    obtain ⟨_, same, -⟩ := computeConsolidationEpochAndUpdateChurn_earliest churned
    have slot : run.churn.result.1.slot = s.slot := rfl
    have written : ExitsLater run.churn.result.1 run.written :=
      .setValidator run.writtenOk fun v found => by
        rw [same] at found
        obtain rfl := Option.some.inj (found.symm.trans accepted.sourceAt)
        refine .inr ⟨accepted.sourceStays, ?_⟩
        simp only [getCurrentEpoch] at late ⊢
        omega
    exact (ExitsLater.of_data (congrArg (·.data) same) slot).trans
      (written.trans (.of_data rfl rfl))

/-- From PQ, an exit request keeps each exit or starts one. -/
private theorem exitsLater_processVoluntaryExitRequest {config : Config}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config s pq request = .ok t) : ExitsLater s t := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact exitsLater_initiateValidatorExit (Nat.le_trans (by decide) pq) exited

/-- From PQ, the operations of a block keep each exit or start one. -/
private theorem exitsLaterBlockLaws {config : Config} {checks : SignatureChecks} (pq : .pq ≤ fork) :
    BlockOperationLaws (fork := fork) config checks
      (fun (s t : BeaconState preset fork) => ExitsLater s t) where
  refl := .refl
  trans := fun one two => one.trans two
  proposerSlashing := fun ok => by
    obtain ⟨run, rfl⟩ := processProposerSlashing_steps ok
    exact exitsLater_slashValidator (Nat.le_trans (by decide) pq) run.nextOk
  attesterSlashing := fun ok =>
    foldlM_slashIfSlashable_rel (fun (s t : BeaconState preset fork) => ExitsLater s t) .refl
      (fun one two => one.trans two)
      (fun _ _ slashed => exitsLater_slashValidator (Nat.le_trans (by decide) pq) slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
  attestation := fun ok => .of_frame (frame_processAttestation ok)
    (processAttestation_registry ok).1
  deposit := fun {_ _ before} _ => absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
  initiateValidatorExit := exitsLater_initiateValidatorExit (Nat.le_trans (by decide) pq)
  setValidatorAt := by
    intro _ _ _ old new _ found written _ credentials
    subst credentials
    exact .setValidatorAt written fun v read => by
      obtain rfl := Option.some.inj (read.symm.trans (getValidatorAt_eq_ok_iff.mp found))
      exact .inl rfl
  executionRequests := fun {_ _ _ electra} _ =>
    absurd electra.2 (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))

/-- From PQ, a late registration keeps the slot and every exit.

It writes only the eligibility epoch of one validator. -/
private theorem exitsLater_lateRegistration {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequestPq s pq request = .ok t) : ExitsLater s t := by
  rcases processValidatorPqRegistrationRequestPq_eq ok with rfl |
    ⟨position, inside, -, eligibility, -, -, -, rfl⟩
  · exact .refl _
  refine ⟨rfl, fun j v found => ?_⟩
  by_cases at_ : j = position
  · subst at_
    have read : s.validators.data[j] = v := by simpa [inside] using found
    exact ⟨{ s.validators.data[j] with activationEligibilityEpoch := eligibility },
      by simp [writeLateRegistration, BeaconState.putValidator, inside], .inl (by rw [read])⟩
  · exact ⟨v, by simpa [writeLateRegistration, BeaconState.putValidator, Ne.symm at_] using found,
      .inl rfl⟩

/-- From PQ, a block keeps each exit, or sets one from `FAR_FUTURE_EPOCH` to an epoch after the
current one. -/
theorem exitsLater_processBlock {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork)
    (computed : processBlock config checks engine s block = .ok t) : ExitsLater s t := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of (fun a b => ExitsLater a b) (fun a b => ExitsLater a b)
      (fun a b => ExitsLater a b)
      (fun started => BlockInputLaws.walk
        { refl := .refl
          trans := fun one two => one.trans two
          parentPayload := fun ok => processParentExecutionPayload_step_of
            (fun a b => ExitsLater a b) .refl (fun one two => one.trans two)
            (fun frame same => .of_frame frame.toFrame same)
            (fun ok => exitsLater_processWithdrawalRequest ok)
            (fun ok => exitsLater_processConsolidationRequest ok)
            (fun ok => exitsLater_processVoluntaryExitRequest ok)
            (fun ok => exitsLater_lateRegistration ok) ok
          header := fun ok => by
            obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
            exact .of_data rfl rfl
          execution := fun ok => .of_frame (frame_processBlockExecution ok).toFrame
            (processBlockExecution_validators ok)
          randao := fun ok => by
            obtain ⟨_, rfl⟩ := processRandao_eq ok
            exact .of_data rfl rfl
          eth1 := fun {_ _ before} _ =>
            absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq)) } started)
      (fun ok => (exitsLaterBlockLaws pq).processOperations ok) .refl
      (fun {_ _ during} _ => absurd during.2 (Nat.not_lt_of_le pq)) computed
  exact first.trans (middle.trans last)

/-- From PQ, a block keeps the records well formed, with no ceiling: it writes no record, moves
neither the epoch nor the end of the consolidation queue back, and sets an exit only after the
current epoch. -/
theorem RecordsWellFormed.of_processBlock {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq)
    (computed : processBlock config checks engine s block = .ok t) :
    RecordsWellFormed config t pq := by
  have kept := activationKept_processBlock computed
  have same : records t pq = records s pq := by
    simp [records, attesterRecords_processBlock computed]
  have exits := exitsLater_processBlock pq computed
  have grows := (frame_processBlock computed).registryGrows
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, exits.slot]
  refine ⟨fun pq' => ?_, fun r member => ?_, fun r member => ?_, ?_⟩
  · unfold getAttesterIndices
    rw [attesterRecords_processBlock computed]
    exact wf.unique pq'
  · exact Nat.lt_of_lt_of_le (wf.inRegistry r (same ▸ member)) grows
  · obtain ⟨v, read, notFar⟩ := wf.activated r (same ▸ member)
    obtain ⟨w, read', back⟩ := kept _ v read
    exact ⟨w, read', fun far => notFar (back far)⟩
  · rw [same, epoch]
    have raised := wf.counted.raise (earliestLe_processBlock pq computed)
    refine raised.exits (fun r member => ?_) ?_
    · obtain ⟨v, read, -⟩ := wf.activated r member
      obtain ⟨w, read', change⟩ := exits.exits _ v read
      simp only [exitOf, read, read', Option.map_some, Option.getD_some]
      rcases change with keep | ⟨far, late⟩
      · exact .inl (by rw [keep])
      · refine .inr ⟨by rw [far], by omega, ?_⟩
        rw [far]
        have := w.exitEpoch.toNat_lt
        change _ ≤ 2 ^ 64 - 1
        omega
    · have := (getCurrentEpoch s).toNat_lt
      change _ < 2 ^ 64 - 1
      omega

/-! ## A chain and a run -/

/-- One step of a chain keeps each record following the activation of its validator. -/
theorem ChainStep.recordsFollowActivation {config : Config} {checks : SignatureChecks}
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (holds : Invariant x.state) (pq : .pq ≤ y.fork) : RecordsFollowActivation y.state pq :=
  ((step.invariant holds).records pq).2

/-- One step of a chain keeps the attester records unique. -/
theorem ChainStep.attesterRecordsUnique {config : Config} {checks : SignatureChecks}
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (holds : Invariant x.state) : y.state.AttesterRecordsUnique :=
  fun pq => ((step.invariant holds).records pq).1 pq

/-- Every state of a run has unique attester records, with no ceiling. -/
theorem Run.attesterRecordsUnique {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (holds : Invariant first.state)
    (run : Run config checks first last) : last.state.AttesterRecordsUnique :=
  fun pq => ((run.invariant holds).records pq).1 pq

/-- Every record of every PQ state of a run follows the activation of its validator. -/
theorem Run.recordsFollowActivation {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (holds : Invariant first.state)
    (run : Run config checks first last) (pq : .pq ≤ last.fork) :
    RecordsFollowActivation last.state pq :=
  ((run.invariant holds).records pq).2

end EthLib.Consensus
