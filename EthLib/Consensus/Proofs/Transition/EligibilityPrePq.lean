module

public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.SyncAggregate
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.UpgradePq
-- The block proof reads `MarksKept` and its step theorems, private in this module.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.UInt

/-!
# Proofs: Q from genesis through Heze and into PQ

Q holds at genesis, and each step before PQ keeps it, so every state of a run before PQ has it.

The upgrade to PQ keeps Q, so the first PQ state has it too, with no premise on the run.

Each PQ step keeps Q unless an epoch is one slot.

So every state of a run from genesis has it (`Run.activatedEligible`).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## Steps that keep the activation and eligibility epochs -/

/-- A write of other fields keeps Q. -/
private theorem qOfData {post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (same : t.validators.data = s.validators.data)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (.of_data same) (.of_size (Nat.le_of_eq (congrArg Array.size same)))

/-- A step that keeps the marks of each old validator and appends none keeps Q. -/
private theorem qOfMarks {s t : BeaconState preset fork} (marks : MarksKept s t)
    (size : t.validators.data.size ≤ s.validators.data.size) (held : ActivatedEligible s) :
    ActivatedEligible t := by
  refine held.of_kept (fun i v found good => ?_) (.of_size size)
  obtain ⟨w, read, activation, eligibility⟩ := marks i v found
  exact ⟨w, read, assignedEligible_of_marks activation eligibility good⟩

/-- A write of one position keeps Q when the new validator meets Q whenever the old did. -/
private theorem qSetValidatorAt {s t : BeaconState preset fork} {position : Nat}
    {old w : Validator} (found : s.validators.data[position]? = some old)
    (set : s.setValidatorAt position w = .ok t)
    (kept : AssignedEligible old → AssignedEligible w) (held : ActivatedEligible s) :
    ActivatedEligible t :=
  EligibleKept.activatedEligible (.setValidatorAt found set kept)
    (Nat.le_of_eq (sameSizes_setValidatorAt set).1) held

/-! ## A block keeps Q

Before PQ a block writes no activation or eligibility epoch.

Before Heze its deposits append validators with no activation epoch.

From PQ a late registration sets an eligibility epoch to the epoch after the current one.

That is an eligibility epoch unless it is FAR. -/

/-- Before PQ, a block keeps Q, with no premise. -/
theorem activatedEligible_processBlock_of_lt_pq (before : fork < .pq)
    {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    ActivatedEligible s → ActivatedEligible t := by
  let Q := fun (a b : BeaconState preset fork) => ActivatedEligible a → ActivatedEligible b
  have marked {a b : BeaconState preset fork} (marks : MarksKept a b)
      (size : b.validators.data.size = a.validators.data.size) : Q a b :=
    qOfMarks marks (Nat.le_of_eq size)
  obtain ⟨first, last, started, operated, synced, head, middle, tail⟩ :=
    processBlock_parts_of Q Q Q
      (fun started => marked
        (started.step_of MarksKept MarksKept.refl (fun one two => one.trans two)
          (fun _ ok => marksKept_processParentExecutionPayload_of_lt_pq before ok)
          (fun ok => marksKept_processBlockHeader ok)
          (fun _ ok => marksKept_processBlockExecution ok)
          (fun ok => marksKept_processRandao ok) (fun _ ok => marksKept_processEth1Data ok))
        started.validators_size_eq)
      (fun operated => by
        obtain ⟨_, first, last⟩ := processOperations_parts_of Q Q (fun _ => id)
          (fun one two => two ∘ one)
          (fun ok => marked (marksKept_processProposerSlashing ok)
            (sameSizes_processProposerSlashing ok).1)
          (fun ok => marked (marksKept_processAttesterSlashing ok)
            (sameSizes_processAttesterSlashing ok).1)
          (fun ok => qOfData (congrArg (·.data) (processAttestation_registry ok).1))
          (fun _ => id) (fun one two => two ∘ one)
          (fun ok => activatedEligible_processDeposit ok)
          (fun ok => marked (marksKept_processVoluntaryExit ok)
            (sameSizes_initiateValidatorExit (processVoluntaryExit_initiates ok)).1)
          (fun ok => by
            have marks := marksKept_processBlsToExecutionChange ok
            obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
            exact marked marks (sameSizes_setValidator run.nextOk).1)
          (fun ok => marked (marksKept_processExecutionRequests ok)
            (sameSizes_processExecutionRequests ok).1)
          operated
        exact last ∘ first)
      (fun _ => id)
      (fun synced => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact qOfData rfl)
      computed
  exact tail ∘ middle ∘ head

/-- At every fork, a block keeps Q.

From PQ this needs the epoch after the current one to be below FAR. -/
theorem activatedEligible_processBlock_any {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (room : .pq ≤ fork → (getCurrentEpoch s).toNat + 1 ≠ FAR_FUTURE_EPOCH.toNat)
    (computed : processBlock config checks engine s block = .ok t) :
    ActivatedEligible s → ActivatedEligible t := by
  by_cases pq : .pq ≤ fork
  · exact activatedEligible_processBlock pq (room pq) computed
  · exact activatedEligible_processBlock_of_lt_pq (Nat.lt_of_not_le pq) computed

/-! ## The registry before PQ keeps Q, given a finalized epoch below FAR

It activates only a validator whose eligibility epoch is at most the finalized epoch. -/

/-- Before Electra, a first-pass visit of the registry keeps Q and the finalized checkpoint. -/
private theorem updateRegistryEntry_kept {s t : BeaconState preset fork} {position : Nat}
    (step : updateRegistryEntry config s position = .ok t) :
    EligibleKept s t ∧ t.validators.data.size = s.validators.data.size ∧
      t.finalizedCheckpoint = s.finalizedCheckpoint := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, queued, joined, middle, set, rest⟩ := step
  have first : EligibleKept s middle := by
    refine .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) set fun held => ?_
    unfold queueForActivation at joined
    split at joined
    · rename_i queue
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at joined
      obtain ⟨_, _, rfl⟩ := joined
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
      exact fun assigned => absurd queue.1 (held assigned)
    · cases joined
      exact held
  have middleSize := (sameSizes_setValidatorAt set).1
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨_, _, exited⟩ := rest
    exact ⟨first.trans (eligibleKept_initiateValidatorExit exited),
      (sameSizes_initiateValidatorExit exited).1.trans middleSize,
      (frame_initiateValidatorExit exited).finalized⟩
  · cases rest
    exact ⟨first, middleSize, rfl⟩

/-- A member of the activation queue meets Q once activated, given a finalized epoch below FAR.

Its eligibility epoch is at most the finalized epoch. -/
private theorem eligibility_of_mem_activationQueue {s : BeaconState preset fork}
    (within : s.RegistryWithinLimit) (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    {index : ValidatorIndex} (member : index ∈ activationQueue s) :
    ∃ v, s.validators.data[index.toNat]? = some v ∧
      v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [activationQueue, List.mem_map] at member
  obtain ⟨⟨eligibility, found⟩, sorted, rfl⟩ := member
  have inEligible := (List.mergeSort_perm _ _).mem_iff.mp sorted
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    List.mem_zipIdx_iff_getElem?, Prod.exists, Prod.mk.injEq] at inEligible
  obtain ⟨validator, i, atI, eligible, -, rfl⟩ := inEligible
  have lt : i < s.validators.data.size := by
    have := (List.getElem?_eq_some_iff.mp atI).1
    simpa using this
  simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    at eligible
  simp only [Array.getElem?_toList] at atI
  refine ⟨validator, by rw [toNat_toUInt64_of_lt within lt]; exact atI, fun far => finalized ?_⟩
  have low := eligible.1
  rw [far] at low
  exact UInt64.le_antisymm (by
    have := s.finalizedCheckpoint.epoch.toNat_lt
    rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) low

/-- Before Electra, the activations keep Q, given a finalized epoch below FAR.

Each one writes only the activation epoch of a queue member, chosen in the first-pass state. -/
private theorem activations_kept {s t : BeaconState preset fork} {indices : List ValidatorIndex}
    (within : s.RegistryWithinLimit) (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (queued : ∀ index ∈ indices, index ∈ activationQueue s)
    (computed : indices.foldlM activateValidator s = .ok t) (held : ActivatedEligible s) :
    ActivatedEligible t := by
  -- Each visited state keeps the size and the eligibility epochs of the first one.
  let Same := fun u : BeaconState preset fork =>
    ActivatedEligible u ∧ u.validators.data.size = s.validators.data.size ∧
      ∀ (i : Nat) (v : Validator), u.validators.data[i]? = some v →
        ∃ w : Validator, s.validators.data[i]? = some w ∧
          v.activationEligibilityEpoch = w.activationEligibilityEpoch
  refine (foldlM_ok_invariant_of_mem Same (fun u index u' member same step => ?_)
    ⟨held, rfl, fun i v read => ⟨v, read, rfl⟩⟩ computed).1
  obtain ⟨good, size, eligible⟩ := same
  simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, _, _, set⟩ := step
  have read := getValidator_eq_ok_iff.mp found
  obtain ⟨w, original, equal⟩ := eligible _ v read
  obtain ⟨w', original', assigned⟩ :=
    eligibility_of_mem_activationQueue within finalized (queued index member)
  rw [original] at original'
  cases original'
  rw [setValidator_eq_setValidatorAt] at set
  have setSize := (sameSizes_setValidatorAt set).1
  refine ⟨qSetValidatorAt read set (fun _ _ far => assigned (equal ▸ far)) good,
    setSize.trans size, fun i u found' => ?_⟩
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at found'
  split at found'
  · rename_i here
    subst here
    cases found'
    exact ⟨w, original, equal⟩
  · exact eligible i u found'

/-- Before PQ, the registry stage keeps Q, given a finalized epoch below `FAR_FUTURE_EPOCH`. -/
theorem activatedEligible_processRegistryUpdates_prePq (before : fork < .pq)
    {s t : BeaconState preset fork} (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processRegistryUpdates config s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := by
  intro held
  by_cases electra : Fork.pectra ≤ fork
  · obtain ⟨_, _, pass⟩ := processRegistryUpdates_ok_of_electra electra before computed
    -- Each visit keeps the finalized checkpoint, which the next visit reads.
    have kept := foldlM_ok_invariant
      (fun u => EligibleKept s u ∧ u.validators.data.size = s.validators.data.size ∧
        u.finalizedCheckpoint = s.finalizedCheckpoint)
      (fun u _ _ ⟨keptU, size, same⟩ step => by
        have stepKept := eligibleKept_updateRegistryEntryElectra_of_finalized
          (by rw [same]; exact finalized) step
        refine ⟨keptU.trans stepKept, (sameSizes_updateRegistryEntryElectra step).1.trans size,
          ?_⟩
        rw [← same]
        simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
        obtain ⟨_, _, step⟩ := step
        split at step
        · simp only [bind_ok_iff, liftAccessor_ok] at step
          obtain ⟨_, _, set⟩ := step
          obtain ⟨_, rfl⟩ := setValidatorAt_ok set
          rfl
        split at step
        · simp only [bind_ok_iff, liftAccessor_ok] at step
          obtain ⟨_, _, exited⟩ := step
          exact (frame_initiateValidatorExit exited).finalized
        split at step
        · obtain ⟨_, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp step)
          rfl
        · cases step
          rfl)
      ⟨.refl _, rfl, rfl⟩ pass
    exact kept.1.activatedEligible (Nat.le_of_eq kept.2.1) held
  · obtain ⟨updated, _, first, _, last⟩ :=
      processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
    have kept := foldlM_ok_invariant
      (fun u => EligibleKept s u ∧ u.validators.data.size = s.validators.data.size ∧
        u.finalizedCheckpoint = s.finalizedCheckpoint)
      (fun _ _ _ ⟨keptU, size, same⟩ step => by
        obtain ⟨stepKept, stepSize, stepSame⟩ := updateRegistryEntry_kept step
        exact ⟨keptU.trans stepKept, stepSize.trans size, stepSame.trans same⟩)
      ⟨.refl _, rfl, rfl⟩ first
    exact activations_kept (updated.validators.bound (Nat.lt_trans (Nat.lt_of_not_le electra)
        (by decide))) (by rw [kept.2.2]; exact finalized)
      (fun _ member => List.mem_of_mem_take member) last
      (kept.1.activatedEligible (Nat.le_of_eq kept.2.1) held)

/-! ## An epoch and a slot before PQ keep Q, given the state invariant

The finalized epoch after justification is an old checkpoint, which the invariant bounds by
the previous epoch, below FAR. The registry stage reads it. -/

/-- Before PQ, each stage other than the registry keeps Q, with no premise. -/
private theorem activatedEligible_stage_prePq (before : fork < .pq) {k : EpochStage}
    (other : k ≠ .registry) {s t : BeaconState preset fork}
    (action : EpochStage.action config checks k s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := by
  intro h
  have edge := EpochStage.action_cases.mp action
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  cases k <;> simp only [EpochStage.Edge, notPq, ↓reduceDIte] at edge
  case registry => exact absurd rfl other
  case justification => rw [processJustificationAndFinalization_eq edge]; exact h
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact h
  case slashings => rw [processSlashings_frame edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction ActivatedEligible ?_ h edge
    intro _ _ _ prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, rest⟩ := update
    -- The cap is read at the fork; either way only the effective balance is written.
    obtain ⟨effectiveBalance, _, set⟩ := rest
    exact qSetValidatorAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) set (assignedEligible_of_marks rfl rfl) prior
  case slashingsReset => obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact h
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact h
  case reserveRewards | seats | preregistrationExpiry => subst edge; exact h
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]; exact h
    · subst edge; exact h
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]; exact h
    · subst edge; exact h
  case pendingDeposits =>
    split at edge
    · simp only [processPendingDepositsAtFork] at edge
      exact processPendingDeposits_of (fun a b => ActivatedEligible a → ActivatedEligible b)
        (fun _ => id) (fun one two => two ∘ one)
        (fun step => activatedEligible_applyPendingDeposit step) (fun _ _ _ => qOfData rfl)
        edge h
    · subst edge; exact h
  case pendingConsolidations =>
    split at edge
    · -- The pass writes only effective balances.
      intro i w read
      have same := (processPendingConsolidations_kept edge).1.2.2 i
      rw [read, Option.map_some] at same
      obtain ⟨v, earlier, eq⟩ := Option.map_eq_some_iff.mp same.symm
      have act := congrArg Validator.activationEpoch eq
      have elig := congrArg Validator.activationEligibilityEpoch eq
      exact assignedEligible_of_marks act.symm elig.symm (h i v earlier)
    · subst edge; exact h
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]; exact h
    · subst edge; exact h
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact h
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact h
  case participation =>
    split at edge
    · subst edge; exact h
    · simp only [processParticipationRecordUpdates, pure, Except.pure, Except.ok.injEq] at edge
      subst edge
      exact h
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact h
    · subst edge; exact h
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact h
    · subst edge; exact h
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact h
    · subst edge; exact h

/-- The previous epoch is below `FAR_FUTURE_EPOCH`. -/
private theorem getPreviousEpoch_lt_far (s : BeaconState preset fork) :
    getPreviousEpoch s < FAR_FUTURE_EPOCH := by
  unfold getPreviousEpoch
  rw [UInt64.lt_iff_toNat_lt, toNat_saturatingSub]
  have := (getCurrentEpoch s).toNat_lt
  change _ < 2 ^ 64 - 1
  simp only [UInt64.toNat_one]
  omega

/-- With ordered and settled checkpoints, justification leaves a finalized epoch below FAR. -/
private theorem finalized_lt_far_of_justification {s t : BeaconState preset fork}
    (ordered : CheckpointsOrdered s) (settled : JustifiedSettled s)
    (computed : processJustificationAndFinalization s = .ok t) :
    t.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH := by
  have previous := UInt64.lt_iff_toNat_lt.mp (getPreviousEpoch_lt_far s)
  obtain ⟨finalizedLe, previousLe⟩ := ordered
  unfold JustifiedSettled at settled
  rw [UInt64.le_iff_toNat_le] at finalizedLe previousLe settled
  rw [UInt64.lt_iff_toNat_lt]
  rcases processJustificationAndFinalization_ok computed with rfl | ⟨_, _, _, weighed⟩
  · omega
  · obtain ⟨_, _, finalized, _⟩ := weighJustificationAndFinalization_checkpoints weighed
    rcases finalized with same | same | same <;> rw [same] <;> omega

/-- Before PQ, an epoch keeps Q, given ordered and settled checkpoints at its start.

Both hold in every state that a run from genesis reaches (`Invariant`). -/
theorem activatedEligible_processEpoch_prePq (before : fork < .pq)
    {s t : BeaconState preset fork} (ordered : CheckpointsOrdered s)
    (settled : JustifiedSettled s) (computed : processEpoch config checks s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := by
  intro held
  obtain ⟨atRegistry, registered, head, registryOk, tail⟩ := processEpoch_cut .registry computed
  have headQ := head.transport (fun a b => ActivatedEligible a → ActivatedEligible b)
    (fun _ => id) (fun one two => two ∘ one) fun k member _ _ action =>
      activatedEligible_stage_prePq before (by rintro rfl; exact absurd member (by decide))
        action
  have tailQ := tail.transport (fun a b => ActivatedEligible a → ActivatedEligible b)
    (fun _ => id) (fun one two => two ∘ one) fun k member _ _ action =>
      activatedEligible_stage_prePq before (by rintro rfl; exact absurd member (by decide))
        action
  -- The finalized epoch at the registry stage is the one that justification leaves.
  have finalized : atRegistry.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH := by
    have shape : EpochStage.stagesBefore EpochStage.registry =
        [.justification, .inactivity, .rewards, .reserveRewards] := rfl
    rw [shape] at head
    cases head with
    | cons justified rest =>
      have edge := EpochStage.action_cases.mp justified
      simp only [EpochStage.Edge] at edge
      have below := finalized_lt_far_of_justification ordered settled edge
      have same := rest.transport (fun a b => b.finalizedCheckpoint = a.finalizedCheckpoint)
        (fun _ => rfl)
        (fun {a b c} (one : b.finalizedCheckpoint = a.finalizedCheckpoint)
          (two : c.finalizedCheckpoint = b.finalizedCheckpoint) => two.trans one)
        fun k member _ _ action => by
          have ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
              k ≠ .pendingDeposits := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl <;> decide
          exact (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge ordinary action).finalized
      rw [same]
      exact UInt64.ne_of_lt below
  have edge := EpochStage.action_cases.mp registryOk
  simp only [EpochStage.Edge] at edge
  exact tailQ (activatedEligible_processRegistryUpdates_prePq before finalized edge (headQ held))

/-- Before PQ, a slot keeps Q, given the state invariant. -/
theorem activatedEligible_advanceSlot_prePq (before : fork < .pq)
    {s t : BeaconState preset fork} (holds : Invariant s)
    (computed : advanceSlot config checks s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := by
  intro held
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cachedHolds := (frame_processSlot run.cachedOk).invariant holds fun pq =>
    (holds.records pq).of_processSlot run.cachedOk
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : ActivatedEligible run.cached := qOfData (by rw [cached]) held
  have second : ActivatedEligible run.epoched := by
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact activatedEligible_processEpoch_prePq before cachedHolds.ordered
        cachedHolds.settled crossed first
    · rw [same]
      exact first
  exact qOfData rfl second

/-! ## Each upgrade keeps Q, with no premise

The upgrade to Electra queues each validator with no activation epoch, and clears its
eligibility epoch; that validator still has no activation epoch. -/

/-- Before Gloas, queueing each validator with no activation epoch keeps Q.

Each queued validator keeps no activation epoch, so clearing its eligibility epoch keeps Q. -/
private theorem activatedEligible_queuePreActivations (early : fork < .glamsterdam)
    {electra : .pectra ≤ fork} {start middle : BeaconState preset fork}
    (queued : (preActivationIndices start).foldlM
      (fun state index => queuePreActivation state electra index) start = .ok middle)
    (startQ : ActivatedEligible start) : ActivatedEligible middle := by
  have within : start.RegistryWithinLimit := start.validators.bound early
  -- Each visited state keeps the size and activation epochs of the start, and the eligibility
  -- epoch of each activated validator.
  let Same := fun u : BeaconState preset fork =>
    u.validators.data.size = start.validators.data.size ∧
      ∀ (i : Nat) (v : Validator), u.validators.data[i]? = some v →
        ∃ w : Validator, start.validators.data[i]? = some w ∧
          v.activationEpoch = w.activationEpoch ∧
          (w.activationEpoch ≠ FAR_FUTURE_EPOCH →
            v.activationEligibilityEpoch = w.activationEligibilityEpoch)
  have middleSame : Same middle := by
    refine foldlM_ok_invariant_of_mem Same (fun u index u' member same step => ?_)
      ⟨rfl, fun i v read => ⟨v, read, rfl, fun _ => rfl⟩⟩ queued
    obtain ⟨size, kept⟩ := same
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at step
    obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := step
    obtain ⟨_, rfl⟩ := setBalance_ok set₁
    -- The queued validator has no activation epoch in the start state.
    simp only [preActivationIndices, List.mem_map, List.mem_mergeSort, List.mem_filter,
      decide_eq_true_eq] at member
    obtain ⟨⟨w, position⟩, ⟨atPosition, waiting⟩, rfl⟩ := member
    have startAt : start.validators.data[position]? = some w := by
      simpa [List.mem_zipIdx_iff_getElem?] using atPosition
    have lt := (Array.getElem?_eq_some_iff.mp startAt).1
    have indexNat : position.toUInt64.toNat = position := toNat_toUInt64_of_lt within lt
    have read := getValidator_eq_ok_iff.mp found
    rw [indexNat] at read
    obtain ⟨w', startAt', activation, _⟩ := kept _ _ read
    rw [startAt] at startAt'
    cases startAt'
    rw [setValidator_eq_setValidatorAt] at set₂
    have setSize := (sameSizes_setValidatorAt set₂).1
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set₂
    refine ⟨setSize.trans size, fun i v found' => ?_⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, indexNat] at found'
    split at found'
    · rename_i here
      subst here
      cases found'
      exact ⟨w, startAt, activation, fun assigned => absurd waiting assigned⟩
    · exact kept i v found'
  intro i v read activated
  obtain ⟨w, startAt, activation, eligibility⟩ := middleSame.2 i v read
  rw [eligibility (activation ▸ activated)]
  exact startQ i w startAt (activation ▸ activated)

/-- The upgrade to Electra keeps Q. -/
private theorem activatedEligible_upgradeToElectra {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok post)
    (held : ActivatedEligible pre) : ActivatedEligible post := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have middleQ := activatedEligible_queuePreActivations (by decide) queued (qOfData rfl held)
  refine foldlM_ok_invariant ActivatedEligible (fun _ _ _ prior step => ?_) middleQ compounded
  unfold queueCompoundingExcess at step
  split at step
  · split at step
    · exact qOfData (congrArg (·.data)
        (queueExcessActiveBalance_validators (liftAccessor_ok.mp step))) prior
    · cases step; exact prior
  · cases step; exact prior

/-- An epoch at most the previous epoch is below FAR. -/
private theorem ne_far_of_le_previous {state : BeaconState preset fork} {epoch : Epoch}
    (le : epoch ≤ getPreviousEpoch state) : epoch ≠ FAR_FUTURE_EPOCH := by
  intro far
  rw [far, UInt64.le_iff_toNat_le] at le
  have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have current := (getCurrentEpoch state).toNat_lt
  unfold getPreviousEpoch at le
  rw [toNat_saturatingSub, value] at le
  have one : (1 : UInt64).toNat = 1 := rfl
  omega

/-- Under the invariant the finalized epoch is at most the previous epoch, so below FAR. -/
private theorem finalized_ne_far {state : BeaconState preset fork} (holds : Invariant state) :
    state.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH :=
  ne_far_of_le_previous
    (UInt64.le_trans (UInt64.le_trans holds.ordered.1 holds.ordered.2) holds.settled)

/-- Under the invariant all three checkpoint epochs are at most the previous epoch, so below FAR. -/
private theorem checkpoints_ne_far {state : BeaconState preset fork} (holds : Invariant state) :
    state.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      state.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      state.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH :=
  ⟨ne_far_of_le_previous (UInt64.le_trans holds.ordered.2 holds.settled),
    ne_far_of_le_previous holds.settled, finalized_ne_far holds⟩

/-- Under the invariant, every upgrade keeps Q, including the upgrade to PQ.

The upgrade to PQ activates registered validators whose eligibility epoch is at most the
finalized epoch, which the invariant keeps below `FAR_FUTURE_EPOCH`. -/
theorem activatedEligible_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : Invariant pre.state)
    (computed : upgradeNext config checks pre = .ok post) :
    ActivatedEligible pre.state → ActivatedEligible post.val.state := by
  intro held
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact qOfData (upgradeToAltair_spec upgraded).1 held
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact qOfData rfl held
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact activatedEligible_upgradeToElectra upgraded held
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact qOfData (upgradeToFulu_spec upgraded).1 held
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact qOfData (upgradeToGloas_spec upgraded).1 held
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact qOfData (upgradeHezeFields_lists _).1 held
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact activatedEligible_upgradeToPq (finalized_ne_far holds) upgraded held
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-! ## A run from genesis: Q up to the first PQ state, with no premise

From PQ on, the arbitrary-anchor step lemmas take over, with no premise.

A PQ block keeps Q (`activatedEligible_processBlock`).

So does a PQ slot (`activatedEligible_advanceSlot_pq`). -/

/-- A step that starts at PQ or later ends at PQ or later. -/
private theorem Step.pq_le {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (pq : .pq ≤ x.fork) : .pq ≤ y.fork := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, _, upgrades⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (property := fun z => .pq ≤ z.fork)
      (forked := ⟨_, advanced⟩)
      (fun {_ post} earlier _ => Nat.le_trans earlier (Nat.le_of_lt post.property)) pq upgrades
  | block _ _ _ _ => exact pq

/-- A step from a state before PQ with Q and the invariant ends in a state with Q.

The step may cross into PQ, through the upgrade. -/
theorem Step.activatedEligible_of_prePq {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (before : x.fork < .pq) (holds : Invariant x.state)
    (held : ActivatedEligible x.state) : ActivatedEligible y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
    -- Each upgrade keeps the invariant, which keeps the finalized epoch below FAR.
    exact (processUpgrades_induction (forked := ⟨_, advanced⟩)
      (property := fun z => Invariant z.state ∧ ActivatedEligible z.state)
      (fun earlier upgraded => ⟨(upgradeNext_invariant earlier.1 upgraded).1,
        activatedEligible_upgradeNext earlier.1 upgraded earlier.2⟩)
      ⟨(advanceSlot_invariant holds slot).1,
        activatedEligible_advanceSlot_prePq before holds slot held⟩ upgrades).2
  | block _ _ _ applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    exact activatedEligible_processBlock_of_lt_pq before blockRun.processedOk held

/-- Every state of a run from genesis holds the invariant, and is at PQ or has Q. -/
private theorem Run.invariant_activatedEligible {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    Invariant x.state ∧ (.pq ≤ x.fork ∨ ActivatedEligible x.state) := by
  induction run with
  | nil =>
    obtain ⟨_, _, _, _, ok⟩ := genesis
    exact ⟨initializeBeaconStateFromEth1_invariant ok,
      .inr (activatedEligible_initializeBeaconStateFromEth1 ok)⟩
  | @snoc middle _ _ step ih =>
    obtain ⟨holds, pqOr⟩ := ih
    refine ⟨?_, ?_⟩
    · cases step with
      | slot computed => exact (advanceSlotAcross_invariant holds computed).1
      | block engine signed due applied =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
        exact (frame_processBlock blockRun.processedOk).invariant holds fun pq =>
          (holds.records pq).of_processBlock blockRun.processedOk
    rcases pqOr with pq | held
    · exact .inl (step.pq_le pq)
    · by_cases before : middle.fork < Fork.pq
      · exact .inr (step.activatedEligible_of_prePq before holds held)
      · exact .inl (step.pq_le (Nat.le_of_not_lt before))

/-- Q holds in every state before PQ that a run from genesis reaches, with no premise. -/
theorem Run.activatedEligible_prePq {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (before : x.fork < .pq) : ActivatedEligible x.state := by
  rcases (run.invariant_activatedEligible genesis).2 with pq | held
  · exact absurd before (Nat.not_lt_of_ge pq)
  · exact held

/-- Q holds after the step from the last state before PQ, which is the first PQ state when
the step crosses the fork. No premise on the run. -/
theorem Run.activatedEligible_firstPq {g x y : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (before : x.fork < .pq) (step : Step config checks x y) : ActivatedEligible y.state :=
  step.activatedEligible_of_prePq before (run.invariant_activatedEligible genesis).1
    (run.activatedEligible_prePq genesis before)

/-- From PQ, a step from a state with the invariant keeps Q, unless an epoch is one slot.

No upgrade is due from PQ, so a slot step is one slot.

The invariant keeps the three checkpoint epochs below FAR, which the seat pass of an epoch needs.

A late registration in a block sets an eligibility epoch to the epoch after the current one.

That epoch is not FAR unless an epoch is one slot. -/
theorem Step.activatedEligible_of_pq (slots : preset.SLOTS_PER_EPOCH ≠ 1)
    {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (pq : .pq ≤ x.fork) (holds : Invariant x.state)
    (held : ActivatedEligible x.state) : ActivatedEligible y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨_, advanced⟩) pq upgrades
    exact activatedEligible_advanceSlot_pq pq (checkpoints_ne_far holds) slot held
  | block _ _ _ applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    exact activatedEligible_processBlock pq (room_of_slotsPerEpoch slots _) blockRun.processedOk
      held

/-- Q holds in every state that a run from genesis reaches, at every fork.

The exception is an epoch of one slot; mainnet has 32 and minimal 8.

With one slot per epoch, a late registration at epoch `2^64 - 2` writes FAR.

It writes it as the eligibility epoch of an activated validator.

Before PQ it is `Run.activatedEligible_prePq`.

The step into PQ is `Run.activatedEligible_firstPq`.

Each later step is `Step.activatedEligible_of_pq`. -/
theorem Run.activatedEligible (slots : preset.SLOTS_PER_EPOCH ≠ 1)
    {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g) :
    ActivatedEligible x.state := by
  induction run with
  | nil =>
    obtain ⟨_, _, _, _, ok⟩ := genesis
    exact activatedEligible_initializeBeaconStateFromEth1 ok
  | @snoc middle _ pre step ih =>
    by_cases before : middle.fork < .pq
    · exact pre.activatedEligible_firstPq genesis before step
    · exact step.activatedEligible_of_pq slots (Nat.le_of_not_lt before)
        (pre.invariant_activatedEligible genesis).1 ih

/-! ## Control -/

/-- Control, on an arbitrary state from Electra to Heze: a finalized epoch of FAR lets the
registry activate a validator with no eligibility epoch, which breaks Q.

The validator has no activation and no eligibility epoch, and too little effective balance to
join the queue. With the finalized epoch at FAR it is eligible for activation, and the write
gives it an activation epoch below FAR. -/
theorem updateRegistryEntryElectra_breaks_of_finalized_far (electra : .pectra ≤ fork)
    (before : fork < .pq) {s t : BeaconState preset fork} {position : Nat} {activation : Epoch}
    {v : Validator} (found : s.validators.data[position]? = some v)
    (unassigned : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (fresh : v.activationEpoch = FAR_FUTURE_EPOCH)
    (small : v.effectiveBalance < preset.MIN_ACTIVATION_BALANCE)
    (finalized : s.finalizedCheckpoint.epoch = FAR_FUTURE_EPOCH)
    (live : activation ≠ FAR_FUTURE_EPOCH)
    (step : updateRegistryEntryElectra config activation s position = .ok t) :
    ¬ ActivatedEligible t := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have read : getValidatorAt s position = .ok v := getValidatorAt_eq_ok_iff.mpr found
  have notQueued : isEligibleForActivationQueue preset fork v = false := by
    simp [isEligibleForActivationQueue, electra, UInt64.not_le.mpr small]
  have notActive : isActiveValidatorAtFork fork v (getCurrentEpoch s) = false := by
    have bound := (getCurrentEpoch s).toNat_lt
    have exitBound := v.exitEpoch.toNat_lt
    simp only [isActiveValidatorAtFork]
    simp only [isActiveValidator, fresh, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    change ¬ 2 ^ 64 - 1 ≤ (getCurrentEpoch s).toNat ∨
      ¬ (getCurrentEpoch s).toNat < v.exitEpoch.toNat
    omega
  have eligible : isEligibleForActivation s v = true := by
    simp [isEligibleForActivation, unassigned, finalized, fresh]
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨w, found', step⟩ := step
  rw [read] at found'
  cases found'
  split at step
  · rename_i queue
    rw [notQueued] at queue
    cases queue
  split at step
  · rename_i ejected
    rw [notActive] at ejected
    cases ejected
  split at step
  · obtain ⟨_, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp step)
    intro held
    refine held position { v with activationEpoch := activation } ?_ live unassigned
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
  · rename_i notEligible
    simp [eligible, before] at notEligible

end EthLib.Consensus
