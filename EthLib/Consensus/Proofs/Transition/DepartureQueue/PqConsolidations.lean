module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatBlock
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private lemmas that keep the pending consolidations.
import all EthLib.Consensus.Proofs.Transition.PendingConsolidations
-- The proofs use the private lemmas that each step keeps the attesting sets.
import all EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# The queue of pending consolidations along a run from PQ

From PQ only the consolidation requests of a parent payload append to the queue.

Each appended entry names the source of a call of the consolidation queue.

An epoch's pass of the pending consolidations removes a prefix of the queue.

Along a run from PQ, take the removed entries, then the queue at the end.

They are the queue at the start, then the appended entries.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The consolidation calls of a block, with their queued entries -/

/-- The entries `added` extend the queue of pending consolidations from `s` to `t`.

Each names the source of the call at its place in `calls`. -/
private def ConsAppended {fork : Fork} (electra : .pectra ≤ fork) (s t : BeaconState preset fork)
    (calls : List (IndexedDepartureCall preset config)) (added : List PendingConsolidation) :
    Prop :=
  (t.pendingConsolidations electra).data.toList =
      (s.pendingConsolidations electra).data.toList ++ added ∧
    calls.map (·.index) = added.map fun c => some c.sourceIndex.toNat

private theorem ConsAppended.append {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} {first second : List (IndexedDepartureCall preset config)}
    {a b : List PendingConsolidation}
    (one : ConsAppended electra s t first a) (two : ConsAppended electra t u second b) :
    ConsAppended electra s u (first ++ second) (a ++ b) :=
  ⟨by rw [two.1, one.1, List.append_assoc], by rw [List.map_append, List.map_append, one.2, two.2]⟩

/-- From `s` to `t` the activity, the attesting sets and the registry size are kept.

The consolidation calls trace the consolidation queue, and append their entries.

Each reads the consolidation churn and the epoch of `s`. -/
private structure PqConsSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop where
  kept : SitePrefix s t
  frame : SiteFrame s t
  calls : ∃ (calls : List (IndexedDepartureCall preset config)) (added : List PendingConsolidation),
    DepartureQueueTrace (s.earliestConsolidationEpoch electra)
      (s.consolidationBalanceToConsume electra) (calls.map (·.call))
      (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
    ConsAppended electra s t calls added ∧
    ∀ called ∈ calls, getConsolidationChurnLimit config s = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first

/-- A step that keeps the queue of pending consolidations and its churn makes no call. -/
private theorem PqConsSites.of_kept {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (kept : SitePrefix s t) (frame : SiteFrame s t)
    (queue : SamePendingQueue s t)
    (epoch : t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra)
    (balance : t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra) :
    PqConsSites config electra s t := by
  refine ⟨kept, frame, [], [], ?_, ⟨?_, rfl⟩, by simp⟩
  · rw [epoch, balance]
    exact .nil _ _
  · unfold SamePendingQueue at queue
    rw [queue, List.append_nil]

private theorem PqConsSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : PqConsSites config electra s s :=
  .of_kept (.refl s) ⟨SetsKept.refl s, rfl⟩ rfl rfl rfl

/-- The second part's calls read the churn and the epoch of its input, which the first keeps. -/
private theorem PqConsSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork}
    (one : PqConsSites config electra s t) (two : PqConsSites config electra t u) :
    PqConsSites config electra s u := by
  obtain ⟨first, a, firstTrace, firstAppended, firstRates⟩ := one.calls
  obtain ⟨later, b, laterTrace, laterAppended, laterRates⟩ := two.calls
  have churn := (churns_of_prefix (config := config) one.kept one.frame).2
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.kept.active.1]
  refine ⟨one.kept.trans two.kept, one.frame.trans two.frame, first ++ later, a ++ b, ?_,
    firstAppended.append laterAppended, ?_⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact firstRates called member
    · obtain ⟨rate, first⟩ := laterRates called member
      rw [churn] at rate
      rw [epoch] at first
      exact ⟨rate, first⟩

/-- Each step of a fold keeps the relation, so the fold keeps it. -/
private theorem PqConsSites.fold {fork : Fork} {α : Type} {electra : .pectra ≤ fork}
    {operation : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, operation s a = .ok t → PqConsSites config electra s t)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM operation s = .ok t) :
    PqConsSites config electra s t :=
  foldlM_ok_rel (PqConsSites config electra) PqConsSites.refl
    (fun one two => one.trans two) each ok

/-- A step that keeps the registry, the slot, the queues and the sets makes no call. -/
private theorem PqConsSites.of_same {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (validators : t.validators = s.validators)
    (slot : t.slot = s.slot) (queue : SamePendingQueue s t)
    (queues : departureQueues electra t = departureQueues electra s) (frame : SetsKept s t) :
    PqConsSites config electra s t :=
  .of_kept ⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
      ActiveStep.of_validators (congrArg (·.data) validators) slot,
      effectiveKept_data (congrArg (·.data) validators)⟩
    ⟨frame, congrArg (·.data.size) validators⟩ queue
    (congrArg (·.2.2.1) queues) (congrArg (·.2.2.2.1) queues)

private theorem PqConsSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    PqConsSites config electra s t := by
  have frame := slashing_consolidationFrame electra ok
  exact .of_kept ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩
    ⟨(setsSame_slashValidator ok).setsKept, (sameSizes_slashValidator ok).1⟩
    (QueueKept.slash ok).queue (congrArg Prod.fst frame) (congrArg (·.2.1) frame)

private theorem PqConsSites.exit {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : PqConsSites config electra s t := by
  have frame := initiateExit_consolidationFrame electra ok
  exact .of_kept ⟨(frame_initiateValidatorExit ok).registryGrows,
      activeStep_initiateValidatorExit ok, effectiveKept_exit ok⟩
    ⟨(setsSame_initiateValidatorExit ok).setsKept, (sameSizes_initiateValidatorExit ok).1⟩
    (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq ok).2
    (congrArg Prod.fst frame) (congrArg (·.2.1) frame)

/-- From PQ, the operations of a block keep the queue of pending consolidations and its churn. -/
private theorem pqConsSitesLaws {fork : Fork} (pq : .pq ≤ fork) (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks (PqConsSites config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  exact {
    refl := PqConsSites.refl
    trans := fun one two => one.trans two
    proposerSlashing := fun ok =>
      PqConsSites.slash electra (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (PqConsSites config electra) PqConsSites.refl
        (fun one two => one.trans two) (fun _ _ slashed => PqConsSites.slash electra slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok =>
      let queues := attestation_departureQueues electra ok
      .of_kept (sites.attestation ok)
        ⟨setsKept_processAttestation ok, (sameSizes_processAttestation ok).1⟩
        (SamePendingQueue.attestation electra ok) (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues)
    -- From Heze a block holds no deposit.
    deposit := fun {_ _ before} _ =>
      absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
    initiateValidatorExit := fun ok => PqConsSites.exit electra ok
    setValidatorAt := fun found written bls credentials =>
      let queues := departureQueues_setValidatorAt electra written
      .of_kept (sites.setValidatorAt found written bls credentials)
        ⟨by obtain ⟨_, rfl⟩ := setValidatorAt_ok written; exact ⟨rfl, rfl⟩,
          (sameSizes_setValidatorAt written).1⟩
        (QueueKept.setValidatorAt written).queue (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues) }

/-- Queueing a consolidation appends its entry, naming its source and target. -/
private theorem queueConsolidation_queue {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    (t.pendingConsolidations electra).data.toList =
      (s.pendingConsolidations electra).data.toList ++ [⟨sourceIndex, targetIndex⟩] := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  have pending := appendWithinLimit_data run.pendingOk
  change (run.pending.data).toList = _
  rw [pending, Array.toList_push, written]
  rfl

/-- A consolidation request queues at most one entry, with its call at the churn of its input. -/
private theorem PqConsSites.request {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    PqConsSites config electra s t := by
  have kept : SitePrefix s t := ⟨(frame_processConsolidationRequest ok).registryGrows,
    activeStep_processConsolidationRequest ok, effectiveKept_consolidationRequest ok⟩
  have frame : SiteFrame s t := ⟨(setsSame_processConsolidationRequest ok).setsKept,
    (sameSizes_processConsolidationRequest ok).1⟩
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, _, -, queued⟩
  · exact .refl _
  · have queues := switchToCompounding_departureQueues electra switched
    exact .of_kept kept frame (SamePendingQueue.compounding switched)
      (congrArg (·.2.2.1) queues) (congrArg (·.2.2.2.1) queues)
  · obtain ⟨call, -, earliest, available, placed, left, rate, firstOk, -⟩ :=
      queueConsolidation_call electra queued
    refine ⟨kept, frame, [⟨some sourceIndex.toNat, call, none, by simp, nofun⟩],
      [⟨sourceIndex, targetIndex⟩], ?_, ⟨queueConsolidation_queue queued, rfl⟩, ?_⟩
    · change DepartureQueueTrace _ _ [call] _ _
      rw [← earliest, ← available, ← placed, ← left]
      exact .cons call (.nil _ _)
    · intro called member
      rw [List.mem_singleton] at member
      subst member
      exact ⟨rate, firstOk⟩

/-- From Izar a sweep threshold request makes no call.

It writes at most the stored maximum effective balance of one validator. -/
private theorem PqConsSites.thresholdRequest {fork : Fork} {pq : .izar ≤ fork}
    (electra : .pectra ≤ fork) {s t : BeaconState preset fork} {request : SetSweepThresholdRequest}
    (ok : processSetSweepThresholdRequest s pq request = .ok t) :
    PqConsSites config electra s t := by
  rcases processSetSweepThresholdRequest_frame ok with rfl | ⟨position, -, rfl⟩
  · exact .refl _
  have found : getValidatorAt s position.val = .ok s.validators.data[position] := by
    simp [getValidatorAt]
  have set : s.setValidatorAt position.val { s.validators.data[position] with
      maxEffectiveBalance := request.threshold } = .ok (s.putValidator position.val position.isLt
        { s.validators.data[position] with maxEffectiveBalance := request.threshold }) := by
    simp [BeaconState.setValidatorAt]
  exact .of_kept
      ⟨Nat.le_of_eq (by simp [BeaconState.putValidator]),
        activeStep_setValidatorAt found (by exact fun _ _ => rfl) set,
        effectiveKept_setValidatorAt found set rfl⟩
      ⟨⟨rfl, rfl⟩, by simp [BeaconState.putValidator]⟩
      rfl rfl rfl

/-- From PQ, the parent payload's consolidation calls append their entries to the queue.

Each call reads the consolidation churn and the epoch of the state before the payload. -/
private theorem parentPayload_cons_pq {fork : Fork} (pq : .pq ≤ fork)
    (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork) {s parented : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    PqConsSites config electra s parented := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ | ⟨-, early, -⟩ | ⟨-, -, applied⟩
  · exact .refl _
  · exact absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt early)
  obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, voluntarilyExited,
    requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk,
    voluntaryOk, thresholdsOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq (Nat.le_trans (by decide) pq) applied
  have settledSites : PqConsSites config electra s settled := by
    obtain ⟨kept, validators, queues⟩ := settle_sitePrefix electra settledOk
    have same := settleParentPayment_eq settledOk
    exact .of_same validators kept.active.1 (by unfold SamePendingQueue; rw [same]) queues
      (by rw [same]; exact ⟨rfl, rfl⟩)
  have depositedSites : PqConsSites config electra settled deposited :=
    .fold (fun _ _ _ step => by
      have queues := depositRequest_departureQueues electra step
      exact .of_kept ⟨(frame_processDepositRequest step).registryGrows,
          activeStep_processDepositRequest step, effectiveKept_depositRequest step⟩
        ⟨(setsSame_processDepositRequest step).setsKept,
          by rw [(processDepositRequest_registry_balances step).1]⟩
        (SamePendingQueue.depositRequest step) (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues)) depositsOk
  have withdrawnSites : PqConsSites config electra deposited withdrawn :=
    .fold (fun _ _ _ step => by
      have frame := withdrawalRequest_consolidationFrame electra step
      exact .of_kept ⟨(frame_processWithdrawalRequest step).registryGrows,
          activeStep_processWithdrawalRequest step, effectiveKept_withdrawalRequest step⟩
        ⟨(setsSame_processWithdrawalRequest step).setsKept,
          (sameSizes_processWithdrawalRequest step).1⟩
        (SamePendingQueue.withdrawalRequest step) (congrArg Prod.fst frame)
        (congrArg Prod.snd frame)) withdrawalsOk
  have consolidatedSites : PqConsSites config electra withdrawn consolidated :=
    .fold (fun _ _ _ step => .request electra step) consolidationsOk
  have builderSites : PqConsSites config electra consolidated builderDeposited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) buildersOk
  have builderExitSites : PqConsSites config electra builderDeposited exited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) exitsOk
  have voluntarySites : PqConsSites config electra exited voluntarilyExited :=
    .fold (fun _ _ _ step => by
      rcases processVoluntaryExitRequest_cases step with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact .exit electra exited) voluntaryOk
  have thresholdSites : PqConsSites config electra voluntarilyExited requested :=
    .fold (fun _ _ _ step => .thresholdRequest electra step) thresholdsOk
  have recordedSites : PqConsSites config electra requested { requested with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } :=
    .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩
  exact settledSites.trans (depositedSites.trans (withdrawnSites.trans (consolidatedSites.trans
    (builderSites.trans (builderExitSites.trans (voluntarySites.trans
    (thresholdSites.trans recordedSites)))))))

/-- From PQ, a block's consolidation calls trace the consolidation queue and append their entries.

Each call reads the consolidation churn and the epoch of the block's input. -/
private theorem block_cons_pq {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    PqConsSites config (Nat.le_trans (by decide) pq) s t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  -- From PQ no sync aggregate runs, so the block ends with its operations.
  rw [dite_eq_right (fun during : .altair ≤ fork ∧ fork < .izar =>
    Nat.not_le_of_lt (Nat.lt_trans during.2 (by decide)) pq)]
    at synced
  simp only [pure, Except.pure, Except.ok.injEq] at synced
  subst synced
  have inputSets := setsKept_operationsInput started
  obtain ⟨run, rfl⟩ := started.exists_run
  have parentedOk := run.parentedOk gloas
  have parentSites := parentPayload_cons_pq pq gloas electra parentedOk
  have parentPrefix := parentPayload_sitePrefix parentedOk
  have headPrefix := blockHead_sitePrefix (Nat.le_trans (by decide) electra) run
  obtain ⟨headData, headQueues⟩ := blockHead_queues electra run
  -- The head keeps the queue of pending consolidations and its churn.
  have headQueue : SamePendingQueue run.parented run.result := by
    obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.headedOk
    obtain ⟨_, revealedEq⟩ := processRandao_eq run.revealedOk
    have executed := SamePendingQueue.blockExecution (run.executedOk bellatrix)
    unfold SamePendingQueue at executed ⊢
    rw [StateBeforeOperationsRun.result, run.votedSkipped heze, revealedEq]
    change run.executed.pendingConsolidations = _
    rw [executed, headedEq]
  have headFields : run.result.earliestConsolidationEpoch electra =
        run.parented.earliestConsolidationEpoch electra ∧
      run.result.consolidationBalanceToConsume electra =
        run.parented.consolidationBalanceToConsume electra := by
    rcases headQueues with ⟨-, _, -, frame⟩ | ⟨_, -, frame⟩ <;>
    exact ⟨congrArg (·.2.2.1) frame, congrArg (·.2.2.2.1) frame⟩
  have inputFrame : SiteFrame s run.result :=
    ⟨inputSets, by rw [headData, (effectiveKept_parentPayload parentedOk).2]⟩
  have toResult := parentPrefix.trans headPrefix
  have churn := (churns_of_prefix (config := config) toResult inputFrame).2
  have resultEpoch : getCurrentEpoch run.result = getCurrentEpoch s := by
    simp only [getCurrentEpoch, toResult.active.1]
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas operated
  have opsSites :=
    operationsGloas_rel (pqConsSitesLaws (checks := checks) pq electra) opsRun
  obtain ⟨parentCalls, a, parentTrace, parentAppended, parentRates⟩ := parentSites.calls
  obtain ⟨opCalls, b, opTrace, opAppended, opRates⟩ := opsSites.calls
  refine ⟨toResult.trans opsSites.kept, inputFrame.trans opsSites.frame, parentCalls ++ opCalls,
    a ++ b, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [headFields.1, headFields.2] at opTrace
    rw [List.map_append]
    exact parentTrace.append opTrace
  · rw [opAppended.1]
    unfold SamePendingQueue at headQueue
    rw [headQueue, parentAppended.1, List.append_assoc]
  · rw [List.map_append, List.map_append, parentAppended.2, opAppended.2]
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact parentRates called member
    · obtain ⟨rate, first⟩ := opRates called member
      rw [churn] at rate
      rw [resultEpoch] at first
      exact ⟨rate, first⟩

/-! ## The pending consolidations of an epoch -/

/-- An epoch removes a prefix of the queue of pending consolidations and keeps its churn. -/
private theorem epoch_cons {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (ok : processEpoch config checks s = .ok t) :
    (∃ removed : List PendingConsolidation,
      removed ++ (t.pendingConsolidations electra).data.toList =
        (s.pendingConsolidations electra).data.toList) ∧
      t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
      t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra := by
  have fields := epoch_consolidationFrame (config := config) electra ok
  refine ⟨?_, congrArg Prod.fst fields, congrArg (·.2.1) fields⟩
  apply (processEpoch_trace ok).transport (fun a b => ∃ removed : List PendingConsolidation,
      removed ++ (b.pendingConsolidations electra).data.toList =
        (a.pendingConsolidations electra).data.toList)
    (fun _ => ⟨[], rfl⟩)
  · rintro a b c ⟨one, first⟩ ⟨two, second⟩
    exact ⟨one ++ two, by rw [List.append_assoc, second, first]⟩
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  by_cases stage : k = .pendingConsolidations
  · subst stage
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    rw [processPendingConsolidations_queue edge]
    exact ⟨_, List.takeWhile_append_dropWhile⟩
  · have same : SamePendingQueue a b := edge.samePendingQueue stage
    unfold SamePendingQueue at same
    exact ⟨[], by rw [same, List.nil_append]⟩

/-! ## The queue along a run from PQ -/

/-- From PQ, a step's consolidation calls trace the queue and append their entries.

The step removes a prefix of the queue.

Each call reads the consolidation churn and the epoch of the step's input. -/
private theorem step_cons_pq {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (pq : .pq ≤ x.fork) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) :
    ∃ (calls : List (IndexedDepartureCall preset config))
      (added removed : List PendingConsolidation),
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (calls.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      removed ++ (y.state.pendingConsolidations targetElectra).data.toList =
        (x.state.pendingConsolidations electra).data.toList ++ added ∧
      calls.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      ∀ called ∈ calls, getConsolidationChurnLimit config x.state = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch x.state) = .ok called.call.first := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
    obtain ⟨_, epoched⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · rw [cachedEq] at epoched
      obtain ⟨⟨removed, queue⟩, epoch, balance⟩ := epoch_cons electra epoched
      refine ⟨[], [], removed, ?_, ?_, rfl, by simp⟩
      · change DepartureQueueTrace _ _ []
          (run.epoched.earliestConsolidationEpoch electra)
          (run.epoched.consolidationBalanceToConsume electra)
        simp only [epoch, balance]
        exact .nil _ _
      · change removed ++ (run.epoched.pendingConsolidations electra).data.toList = _
        rw [List.append_nil]
        exact queue
    · have kept : run.epoched = writes.apply x.state := same.trans cachedEq
      refine ⟨[], [], [], ?_, ?_, rfl, by simp⟩
      · change DepartureQueueTrace _ _ []
          (run.epoched.earliestConsolidationEpoch electra)
          (run.epoched.consolidationBalanceToConsume electra)
        simp only [kept]
        exact .nil _ _
      · change [] ++ (run.epoched.pendingConsolidations electra).data.toList = _
        simp only [kept, List.nil_append, List.append_nil]
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨-, -, calls, added, trace, appended, rates⟩ := block_cons_pq pq run.processedOk
    exact ⟨calls, added, [], trace, by rw [List.nil_append]; exact appended.1, appended.2, rates⟩

/-- **From PQ, a run's consolidation calls tie the queue of pending consolidations to the run.**

Take the entries the run's epochs remove, then the queue at `y`.

They are the queue at `x`, then the entries that the run's consolidation requests append.

Each appended entry names the source of the call at its place.

The calls trace the consolidation queue from `x` to `y`.

Each starts at or after the epoch of `x` plus one plus `MAX_SEED_LOOKAHEAD`.

Each spends at most `cap` an epoch, the bound on the consolidation churn at every step's input. -/
theorem _root_.EthLib.Consensus.Run.consolidationQueue_pq {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (cap : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      removed ++ (y.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (y.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        cons ∧
      ∀ called ∈ cons, called.call.rate.toNat ≤ cap := by
  suffices each : ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y)
      (targetElectra : .pectra ≤ y.fork),
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
        tail.Contains step → ∀ rate : Gwei,
          getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) →
      ∃ (removed added : List PendingConsolidation)
        (cons : List (IndexedDepartureCall preset config)),
        removed ++ (y.state.pendingConsolidations targetElectra).data.toList =
          (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
        cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
        DepartureQueueTrace (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
          (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
          (cons.map (·.call)) (y.state.earliestConsolidationEpoch targetElectra)
          (y.state.consolidationBalanceToConsume targetElectra) ∧
        DepartureCallsFrom
          ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) cons ∧
        ∀ called ∈ cons, called.call.rate.toNat ≤ cap from each tail _ rates
  intro y tail
  induction tail with
  | nil =>
    intro _ _
    exact ⟨[], [], [], by simp, rfl, .nil _ _, by simp [DepartureCallsFrom], by simp⟩
  | @snoc middle last pre step ih =>
    intro targetElectra rates
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans (Nat.le_trans (show Fork.pectra ≤ Fork.pq by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstRemoved, firstAdded, firstCons, firstQueue, firstIndex, firstTrace, firstFrom,
      firstRates⟩ := ih middleElectra (fun step' contained => rates step' (.earlier contained step))
    obtain ⟨lastCons, lastAdded, lastRemoved, lastTrace, lastQueue, lastIndex, lastSites⟩ :=
      step_cons_pq step middlePq middleElectra targetElectra
    have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    refine ⟨firstRemoved ++ lastRemoved, firstAdded ++ lastAdded, firstCons ++ lastCons, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [List.append_assoc, lastQueue, ← List.append_assoc, firstQueue, List.append_assoc]
    · rw [List.map_append, List.map_append, firstIndex, lastIndex]
    · simpa only [List.map_append] using firstTrace.append lastTrace
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstFrom called member
      · have bound := (computeActivationExitEpoch_ok_iff.mp (lastSites called member).2).2
        omega
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstRates called member
      · exact rates step (.last pre step) _ (lastSites called member).1

end EthLib.Consensus.DirectSafety
