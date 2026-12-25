module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatBlock
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private lemmas that each step keeps the attesting sets.
import all EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.EffectiveFall

/-!
# The queue of partial withdrawals along a run from PQ

From PQ the exit calls of a step append their partial withdrawals to the queue.

A block's withdrawals then remove a prefix of it, each entry due by the block's epoch.

Along a run from PQ, take the removed entries, then the queue at the end.

They are the queue at the start, then the entries of the run's exit calls.

Those calls trace the exit queue from the start to the end.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The exit calls of a block, with their partial withdrawals -/

/-- From `s` to `t` the activity, the attesting sets and the registry size are kept.

The exit calls trace the exit queue, append their partial withdrawals, and read `s`. -/
private structure PqPartialSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop where
  kept : SitePrefix s t
  frame : SiteFrame s t
  calls : ∃ calls : List (IndexedDepartureCall preset config),
    DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
      (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
    PartialsAppended electra s t calls ∧
    ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first

private theorem PqPartialSites.of_queues {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (kept : SitePrefix s t) (frame : SiteFrame s t)
    (queues : departureQueues electra t = departureQueues electra s) :
    PqPartialSites config electra s t := by
  refine ⟨kept, frame, [], ?_, .of_kept (congrArg (·.2.2.2.2) queues), by simp⟩
  have epoch := congrArg Prod.fst queues
  have balance := congrArg (·.2.1) queues
  change t.earliestExitEpoch electra = s.earliestExitEpoch electra at epoch
  change t.exitBalanceToConsume electra = s.exitBalanceToConsume electra at balance
  rw [epoch, balance]
  exact .nil _ _

private theorem PqPartialSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : PqPartialSites config electra s s :=
  .of_queues (.refl s) ⟨SetsKept.refl s, rfl⟩ rfl

/-- The second part's calls read the churn and the epoch of its input, which the first keeps. -/
private theorem PqPartialSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork}
    (one : PqPartialSites config electra s t) (two : PqPartialSites config electra t u) :
    PqPartialSites config electra s u := by
  obtain ⟨first, firstTrace, firstAppended, firstRates⟩ := one.calls
  obtain ⟨later, laterTrace, laterAppended, laterRates⟩ := two.calls
  have churn := (churns_of_prefix (config := config) one.kept one.frame).1
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.kept.active.1]
  refine ⟨one.kept.trans two.kept, one.frame.trans two.frame, first ++ later, ?_,
    firstAppended.append laterAppended, ?_⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact firstRates called member
    · obtain ⟨rate, first⟩ := laterRates called member
      rw [churn] at rate
      rw [epoch] at first
      exact ⟨rate, first⟩

/-- If each registry position of `s` fits a 64-bit index, `s` to `t` records its exit calls.

Each registry position of `t` then fits one too. -/
private def IndexedPqPartialSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop :=
  s.RegistryIndexable → PqPartialSites config electra s t ∧ t.RegistryIndexable

private theorem IndexedPqPartialSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : IndexedPqPartialSites config electra s s :=
  fun indexable => ⟨.refl s, indexable⟩

private theorem IndexedPqPartialSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} (one : IndexedPqPartialSites config electra s t)
    (two : IndexedPqPartialSites config electra t u) : IndexedPqPartialSites config electra s u :=
  fun indexable =>
    let first := one indexable
    let second := two first.2
    ⟨first.1.trans second.1, second.2⟩

/-- A step that keeps the registry, the slot, the queues and the sets makes no call. -/
private theorem IndexedPqPartialSites.of_same {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (validators : t.validators = s.validators)
    (slot : t.slot = s.slot) (queues : departureQueues electra t = departureQueues electra s)
    (frame : SetsKept s t) : IndexedPqPartialSites config electra s t := fun indexable =>
  ⟨.of_queues
      ⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
        ActiveStep.of_validators (congrArg (·.data) validators) slot,
        effectiveKept_data (congrArg (·.data) validators)⟩
      ⟨frame, congrArg (·.data.size) validators⟩ queues,
    by unfold BeaconState.RegistryIndexable; rw [validators]; exact indexable⟩

/-- Each step of a fold keeps the relation, so the fold keeps it. -/
private theorem IndexedPqPartialSites.fold {fork : Fork} {α : Type} {electra : .pectra ≤ fork}
    {operation : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, operation s a = .ok t → IndexedPqPartialSites config electra s t)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM operation s = .ok t) :
    IndexedPqPartialSites config electra s t :=
  foldlM_ok_rel (IndexedPqPartialSites config electra) IndexedPqPartialSites.refl
    (fun one two => one.trans two) each ok

private theorem IndexedPqPartialSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    IndexedPqPartialSites config electra s t := fun indexable => by
  obtain ⟨calls, trace, -, appended, read⟩ := slashing_exit_site electra indexable ok
  exact ⟨⟨⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩,
    ⟨(setsSame_slashValidator ok).setsKept, (sameSizes_slashValidator ok).1⟩,
    calls, trace, appended, read⟩, (frame_slashValidator ok).registryIndexable indexable⟩

private theorem IndexedPqPartialSites.exit {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    IndexedPqPartialSites config electra s t := fun indexable => by
  obtain ⟨calls, trace, appended, read, -⟩ := initiate_exit_site electra ok
  exact ⟨⟨⟨(frame_initiateValidatorExit ok).registryGrows, activeStep_initiateValidatorExit ok,
      effectiveKept_exit ok⟩,
    ⟨(setsSame_initiateValidatorExit ok).setsKept, (sameSizes_initiateValidatorExit ok).1⟩,
    calls, trace, appended, read⟩, (frame_initiateValidatorExit ok).registryIndexable indexable⟩

private theorem IndexedPqPartialSites.withdrawalRequest {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    IndexedPqPartialSites config electra s t := fun indexable => by
  obtain ⟨calls, trace, -, appended, read⟩ := withdrawal_request_exit_site electra indexable ok
  exact ⟨⟨⟨(frame_processWithdrawalRequest ok).registryGrows,
      activeStep_processWithdrawalRequest ok, effectiveKept_withdrawalRequest ok⟩,
    ⟨(setsSame_processWithdrawalRequest ok).setsKept, (sameSizes_processWithdrawalRequest ok).1⟩,
    calls, trace, appended, read⟩, (sameSizes_processWithdrawalRequest ok).1.trans_le indexable⟩

/-- From PQ, slashings and exits record calls, and each other operation keeps the queues. -/
private theorem pqPartialSitesLaws {fork : Fork} (pq : .izar ≤ fork) (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks
      (IndexedPqPartialSites config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  exact {
    refl := IndexedPqPartialSites.refl
    trans := fun one two => one.trans two
    proposerSlashing := fun ok =>
      IndexedPqPartialSites.slash electra (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (IndexedPqPartialSites config electra)
        IndexedPqPartialSites.refl (fun one two => one.trans two)
        (fun _ _ slashed => IndexedPqPartialSites.slash electra slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok indexable =>
      ⟨.of_queues (sites.attestation ok)
        ⟨setsKept_processAttestation ok, (sameSizes_processAttestation ok).1⟩
        (attestation_departureQueues electra ok),
        (frame_processAttestation ok).registryIndexable indexable⟩
    -- From Heze a block holds no deposit.
    deposit := fun {_ _ before} _ =>
      absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
    initiateValidatorExit := fun ok => IndexedPqPartialSites.exit electra ok
    setValidatorAt := fun found written bls credentials indexable =>
      ⟨.of_queues (sites.setValidatorAt found written bls credentials)
        ⟨by obtain ⟨_, rfl⟩ := setValidatorAt_ok written; exact ⟨rfl, rfl⟩,
          (sameSizes_setValidatorAt written).1⟩
        (departureQueues_setValidatorAt electra written),
        (sameSizes_setValidatorAt written).1.trans_le indexable⟩ }

private theorem IndexedPqPartialSites.depositRequest {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    IndexedPqPartialSites config electra s t := fun indexable => by
  have validators := (processDepositRequest_registry_balances ok).1
  exact ⟨.of_queues
      ⟨(frame_processDepositRequest ok).registryGrows, activeStep_processDepositRequest ok,
        effectiveKept_depositRequest ok⟩
      ⟨(setsSame_processDepositRequest ok).setsKept, by rw [validators]⟩
      (depositRequest_departureQueues electra ok),
    by unfold BeaconState.RegistryIndexable; rw [validators]; exact indexable⟩

/-- A consolidation request keeps the exit queue and the queue of partial withdrawals. -/
private theorem IndexedPqPartialSites.consolidationRequest {fork : Fork}
    (electra : .pectra ≤ fork) {s t : BeaconState preset fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    IndexedPqPartialSites config electra s t := fun indexable => by
  obtain ⟨epoch, balance, partials⟩ := consolidationRequest_exitFrame electra ok
  refine ⟨⟨⟨(frame_processConsolidationRequest ok).registryGrows,
      activeStep_processConsolidationRequest ok, effectiveKept_consolidationRequest ok⟩,
    ⟨(setsSame_processConsolidationRequest ok).setsKept,
      (sameSizes_processConsolidationRequest ok).1⟩,
    [], ?_, .of_kept partials, by simp⟩,
    (sameSizes_processConsolidationRequest ok).1.trans_le indexable⟩
  rw [epoch, balance]
  exact .nil _ _

/-- From PQ, the parent payload's exit calls append their partial withdrawals to the queue.

Each call reads the churn and the epoch of the state before the payload. -/
private theorem parentPayload_partials_pq {fork : Fork}
    (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork) {s parented : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    IndexedPqPartialSites config electra s parented := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, withdrawn, consolidated, builderDeposited, exited,
      registered, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, registeredOk, -, rfl⟩
  -- An empty parent runs no request.
  · exact .refl _
  have settledSites : IndexedPqPartialSites config electra s settled := by
    obtain ⟨kept, validators, queues⟩ := settle_sitePrefix electra settledOk
    exact .of_same electra validators kept.active.1 queues
      (by rw [settleParentPayment_eq settledOk]; exact ⟨rfl, rfl⟩)
  have depositedSites : IndexedPqPartialSites config electra settled deposited :=
    .fold (fun _ _ _ step => .depositRequest electra step) depositsOk
  have withdrawnSites : IndexedPqPartialSites config electra deposited withdrawn :=
    .fold (fun _ _ _ step => .withdrawalRequest electra step) withdrawalsOk
  have consolidatedSites : IndexedPqPartialSites config electra withdrawn consolidated :=
    .fold (fun _ _ _ step => .consolidationRequest electra step) consolidationsOk
  have builderSites : IndexedPqPartialSites config electra consolidated builderDeposited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
      exact .of_same electra rfl rfl rfl ⟨rfl, rfl⟩) buildersOk
  have builderExitSites : IndexedPqPartialSites config electra builderDeposited exited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders step
      exact .of_same electra rfl rfl rfl ⟨rfl, rfl⟩) exitsOk
  -- A late registration writes one balance and the queue of pending deposits.
  have registeredSites : IndexedPqPartialSites config electra exited registered :=
    processParentPqRegistrations_of (IndexedPqPartialSites config electra) .refl
      (fun one two => one.trans two)
      (fun _ _ _ => .of_same electra rfl rfl rfl ⟨rfl, rfl⟩)
      (fun run => by
        obtain ⟨_, _, _, rfl, -⟩ := run.after_eq
        exact .of_same electra rfl rfl rfl ⟨rfl, rfl⟩) registeredOk
  have recordedSites : IndexedPqPartialSites config electra registered { registered with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } :=
    .of_same electra rfl rfl rfl ⟨rfl, rfl⟩
  exact settledSites.trans (depositedSites.trans (withdrawnSites.trans (consolidatedSites.trans
    (builderSites.trans (builderExitSites.trans (registeredSites.trans recordedSites))))))

/-- From PQ, a block's exit calls trace the exit queue and append their partial withdrawals.

Its withdrawals remove a prefix of the queue after the parent payload, each entry due by its epoch.

Each call reads the churn and the epoch of the block's input.

The read of the queue after the header pays each validator at most its removed entries. -/
private theorem block_partials_pq {fork : Fork} (pq : .izar ≤ fork)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    -- The registry positions of `s` fit 64-bit indices.
    {block : BeaconBlock preset fork} (indexable : s.RegistryIndexable)
    -- Processing the block on `s` succeeds with `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- There are a list `exits` of calls to the exit queue and a list `removed` of queue entries.
    ∃ (exits : List (IndexedDepartureCall preset config))
      (removed : List PendingPartialWithdrawal),
      -- The calls lead in order from the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      -- Each call reads the exit churn of `s` and the activation-exit epoch of its current epoch.
      (∀ called ∈ exits, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first) ∧
      -- The removed entries, then the queue of `t`, are the queue of `s`, then the calls' entries.
      removed ++ (t.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList =
        (s.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
          exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the current epoch of `s`.
      (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch s) ∧
      -- Take the state `parented` after the parent payload, and `headed` after the header.
      ∀ (parented headed : BeaconState preset fork),
        processParentExecutionPayload config checks s (Nat.le_trans (by decide) pq) block.body =
          .ok parented →
        processBlockHeader parented block = .ok headed → ∀ v : ValidatorIndex,
          -- The queue read at `headed` pays each validator at most the sum of its removed entries.
          queuePaidOf headed v ≤
            ((removed.filter (·.validatorIndex = v)).map (·.amount.toNat)).sum := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  -- From Izar no sync aggregate runs, so the block ends with its operations.
  rw [dite_eq_right (fun during : .altair ≤ fork ∧ fork < .izar => Nat.not_le_of_lt during.2 pq)]
    at synced
  simp only [pure, Except.pure, Except.ok.injEq] at synced
  subst synced
  have inputSets := setsKept_operationsInput started
  obtain ⟨run, rfl⟩ := started.exists_run
  have parentedOk := run.parentedOk gloas
  obtain ⟨parentSites, -⟩ := parentPayload_partials_pq gloas electra parentedOk indexable
  obtain ⟨parentExits, parentTrace, parentAppended, parentRates⟩ := parentSites.calls
  have parentPrefix := parentPayload_sitePrefix parentedOk
  have headPrefix := blockHead_sitePrefix (Nat.le_trans (by decide) electra) run
  obtain ⟨headData, headQueues⟩ := blockHead_queues electra run
  have resultIndexable : run.result.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headData, (effectiveKept_parentPayload parentedOk).2]
    exact indexable
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas operated
  obtain ⟨opsSites, -⟩ :=
    operationsGloas_rel (pqPartialSitesLaws (checks := checks) pq electra) opsRun resultIndexable
  obtain ⟨opExits, opTrace, opAppended, opRates⟩ := opsSites.calls
  -- The operations read the churn and the epoch of their input, which are the block input's.
  have inputFrame : SiteFrame s run.result :=
    ⟨inputSets, by rw [headData, (effectiveKept_parentPayload parentedOk).2]⟩
  have toResult := parentPrefix.trans headPrefix
  have churn := (churns_of_prefix (config := config) toResult inputFrame).1
  have resultEpoch : getCurrentEpoch run.result = getCurrentEpoch s := by
    simp only [getCurrentEpoch, toResult.active.1]
  -- The header keeps the queue and the slot of the state after the parent payload.
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.headedOk
  have headedQueue : run.headed.pendingPartialWithdrawals electra =
      run.parented.pendingPartialWithdrawals electra := by rw [headedEq]
  have headedEpoch : getCurrentEpoch run.headed = getCurrentEpoch s := by
    rw [headedEq]
    simp only [getCurrentEpoch, parentPrefix.active.1]
  -- The withdrawals remove a prefix of that queue, of entries due by the epoch.
  obtain ⟨count, resultQueue, due, paid⟩ : ∃ count : Nat,
      (run.result.pendingPartialWithdrawals electra).data.toList =
        (run.parented.pendingPartialWithdrawals electra).data.toList.drop count ∧
      (∀ entry ∈ (run.parented.pendingPartialWithdrawals electra).data.toList.take count,
        entry.withdrawableEpoch ≤ getCurrentEpoch s) ∧
      ∀ v : ValidatorIndex, queuePaidOf run.headed v ≤
        ((((run.parented.pendingPartialWithdrawals electra).data.toList.take count).filter
          (·.validatorIndex = v)).map (·.amount.toNat)).sum := by
    rcases headQueues with ⟨full, expected, expectedOk, frame⟩ | ⟨_, empty, frame⟩
    · obtain ⟨prior, partials, start, next, partialsOk, read⟩ :=
        getExpectedWithdrawals_partials electra expectedOk
      have taken := getPendingPartialWithdrawals_taken partialsOk
      rw [headedQueue] at taken
      refine ⟨expected.processedPartialWithdrawalsCount.toNat, ?_, ?_, fun v => ?_⟩
      · rw [← updatePendingPartialWithdrawals_toList run.parented electra]
        exact congrArg (·.toList) (congrArg (·.2.2.2.2) frame)
      · intro entry member
        rw [← headedEpoch]
        exact taken.1 entry member
      · rcases read with ⟨early, -, -⟩ | ⟨_, builderCount, buildersOk⟩
        · exact absurd early (Nat.not_lt_of_le gloas)
        have queued : queueRead run.headed electra =
            .ok (partials, expected.processedPartialWithdrawalsCount.toNat) := by
          unfold queueRead
          simp only [gloas, ↓reduceDIte, full gloas, ↓reduceIte, buildersOk, partialsOk, bind,
            Except.bind, pure, Except.pure]
        simp only [queuePaidOf, electra, ↓reduceDIte, queuePaidAt, queued, Except.map,
          Except.toOption, Option.getD_some]
        exact taken.2 v
    · refine ⟨0, ?_, by simp, fun v => ?_⟩
      · rw [List.drop_zero]
        exact congrArg (·.toList) (congrArg (·.2.2.2.2) frame)
      · have queued : queueRead run.headed electra = .ok (#[], 0) := by
          unfold queueRead
          simp only [gloas, ↓reduceDIte, empty, Bool.false_eq_true, ↓reduceIte, pure,
            Except.pure]
        simp [queuePaidOf, electra, queuePaidAt, queued, Except.map, Except.toOption,
          withdrawnFrom]
  -- The head keeps the exit queue.
  have headKept : run.result.earliestExitEpoch electra = run.parented.earliestExitEpoch electra ∧
      run.result.exitBalanceToConsume electra = run.parented.exitBalanceToConsume electra := by
    rcases headQueues with ⟨-, _, -, frame⟩ | ⟨_, -, frame⟩ <;>
    exact ⟨congrArg Prod.fst frame, congrArg (·.2.1) frame⟩
  refine ⟨parentExits ++ opExits,
    (run.parented.pendingPartialWithdrawals electra).data.toList.take count, ?_, ?_, ?_, due,
    fun parented headed parentOk headerOk v => ?_⟩
  · rw [headKept.1, headKept.2] at opTrace
    rw [List.map_append]
    exact parentTrace.append opTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact parentRates called member
    · obtain ⟨rate, first⟩ := opRates called member
      rw [churn] at rate
      rw [resultEpoch] at first
      exact ⟨rate, first⟩
  · change (opsRun.result.pendingPartialWithdrawals electra).data.toList = _ at opAppended
    rw [opAppended, resultQueue, ← List.append_assoc, List.take_append_drop, parentAppended,
      List.filterMap_append, List.append_assoc]
  · obtain rfl := Except.ok.inj (parentOk.symm.trans parentedOk)
    obtain rfl := Except.ok.inj (headerOk.symm.trans run.headedOk)
    exact paid v

/-! ## The exit calls of an epoch, with their partial withdrawals -/

/-- From Electra, at every fork, an epoch's exit calls trace the exit queue.

They append their partial withdrawals, and read the churn and the epoch of the epoch's input. -/
private theorem epoch_partials {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later, and the registry positions of `s` fit 64-bit indices.
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable)
    -- The epoch processing of `s` succeeds with `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- There is a list `calls` of calls to the exit queue.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls lead in order from the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- Each call reads the exit churn of `s`.
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- Its first epoch is the activation-exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  obtain ⟨rewarded, registered, head, entriesOk, tail⟩ := processEpoch_registryCut ok
  -- The stages before the registry pass keep the slot, the registry, the queues and the sets.
  have headKept : rewarded.slot = s.slot ∧ rewarded.validators = s.validators ∧
      departureQueues electra rewarded = departureQueues electra s ∧ SetsKept s rewarded := by
    apply head.transport (fun a b => b.slot = a.slot ∧ b.validators = a.validators ∧
        departureQueues electra b = departureQueues electra a ∧ SetsKept a b)
      (fun a => ⟨rfl, rfl, rfl, SetsKept.refl a⟩)
      (by
        intro _ _ _ one two
        exact ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
          one.2.2.2.trans two.2.2.2⟩)
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have other : k ≠ .registry := by rintro rfl; simp at member
    exact ⟨edge.slot_eq, edge.validators_eq ⟨other, by rintro rfl; simp at member,
      by rintro rfl; simp at member, fun _ => by rintro rfl; simp at member⟩,
      epochStage_departureQueues electra edge other,
      setsKept_epochStage (fun same => by subst same; simp at member) computed⟩
  -- The stages after it keep the queues.
  have tailKept : departureQueues electra t = departureQueues electra registered := by
    apply tail.transport (fun a b => departureQueues electra b = departureQueues electra a)
      (fun _ => rfl) (fun one two => two.trans one)
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have other : k ≠ .registry := by
      rintro rfl
      simp [EpochStage.middleStages, EpochStage.tailStages] at member
    exact epochStage_departureQueues electra edge other
  obtain ⟨activation, computed, entries⟩ := processRegistryUpdates_ok_of_electra electra entriesOk
  have exactEpoch := (computeActivationExitEpoch_ok_iff.mp computed).2
  have later : (getCurrentEpoch rewarded).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat := by omega
  have rewardedIndexable : rewarded.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headKept.2.1]
    exact indexable
  have lifecycle : ∀ (a : BeaconState preset fork) (index : Nat) (b : BeaconState preset fork),
      updateRegistryEntryElectra config activation a index = .ok b → RegistryLifecycle a b := by
    intro a index b computed
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨validator, found, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, set⟩ := computed
      exact .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, exited⟩ := computed
      exact registryLifecycle_initiateValidatorExit exited
    split at computed
    · rename_i eligible
      have far := activationEpoch_of_isEligibleForActivation eligible
      exact .setValidatorAt found (liftAccessor_ok.mp computed)
        ⟨fun set => absurd far set, fun _ => rfl⟩
    · cases computed
      exact .refl _
  obtain ⟨calls, queued, -, appended, sites⟩ := exit_sites_fold_invariant electra
    (fun state => ((getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      activation.toNat ∧ state.RegistryIndexable) ∧ SiteFrame rewarded state)
    (fun _ _ _ computed bound => registry_entry_exit_site electra bound.1.2 computed)
    lifecycle (fun a index b computed bound => by
      have framed := registry_entry_site_frame bound.1.1 computed
      refine ⟨framed.1, framed.2, ⟨?_, ?_⟩, bound.2.trans
        ⟨setsKept_updateRegistryEntryElectra computed,
          (sameSizes_updateRegistryEntryElectra computed).1⟩⟩
      · simpa only [getCurrentEpoch, framed.2] using bound.1.1
      · exact (sameSizes_updateRegistryEntryElectra computed).1.trans_le bound.1.2)
    entries ⟨⟨later, rewardedIndexable⟩, ⟨SetsKept.refl rewarded, rfl⟩⟩
  -- The registry pass reads the exit churn and the epoch of the epoch's input.
  have toRewarded : SitePrefix s rewarded :=
    ⟨Nat.le_of_eq (congrArg (·.data.size) headKept.2.1).symm,
      ActiveStep.of_validators (congrArg (·.data) headKept.2.1) headKept.1,
      effectiveKept_data (congrArg (·.data) headKept.2.1)⟩
  have frameRewarded : SiteFrame s rewarded :=
    ⟨headKept.2.2.2, congrArg (·.data.size) headKept.2.1⟩
  refine ⟨calls, ?_, ?_, fun called member => ?_⟩
  · have firstEpoch := congrArg Prod.fst headKept.2.2.1
    have firstBalance := congrArg (fun q => q.2.1) headKept.2.2.1
    have lastEpoch := congrArg Prod.fst tailKept
    have lastBalance := congrArg (fun q => q.2.1) tailKept
    change rewarded.earliestExitEpoch electra = s.earliestExitEpoch electra at firstEpoch
    change rewarded.exitBalanceToConsume electra = s.exitBalanceToConsume electra at firstBalance
    change t.earliestExitEpoch electra = registered.earliestExitEpoch electra at lastEpoch
    change t.exitBalanceToConsume electra = registered.exitBalanceToConsume electra at lastBalance
    rw [firstEpoch, firstBalance] at queued
    rw [lastEpoch, lastBalance]
    exact queued
  · exact (appended.kept_left (congrArg (fun q => q.2.2.2.2) headKept.2.2.1)).kept_right
      (congrArg (fun q => q.2.2.2.2) tailKept)
  · obtain ⟨site, kept, slot, held, rate, first⟩ := sites called member
    have total := total_of_sitePrefix (toRewarded.trans kept) (frameRewarded.trans held.2)
    refine ⟨?_, ?_⟩
    · rw [← rate]
      simp only [exitChurnLimitAtFork, getExitChurnLimit, getActivationExitChurnLimit,
        getBalanceChurnLimit, total]
    · have epoch : getCurrentEpoch site = getCurrentEpoch s := by
        simp only [getCurrentEpoch, slot, headKept.1]
      rwa [epoch] at first

/-- From Electra, a slot's exit calls trace the exit queue and append their partial withdrawals.

They read the churn and the epoch of the slot's input. -/
private theorem slot_partials {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later, and the registry positions of `s` fit 64-bit indices.
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable)
    -- Advancing `s` by one slot succeeds with `t`.
    (ok : advanceSlot config checks s = .ok t) :
    -- There is a list `calls` of calls to the exit queue.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- The calls lead in order from the exit queue of `s` to that of `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The calls append their entries, in order, to the queue of partial withdrawals.
      PartialsAppended electra s t calls ∧
      -- Each call reads the exit churn of `s`.
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- Its first epoch is the activation-exit epoch of the current epoch of `s`.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epoched⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cachedEq] at epoched
    have cachedIndexable : (writes.apply s).RegistryIndexable := indexable
    obtain ⟨calls, trace, appended, sites⟩ := epoch_partials electra cachedIndexable epoched
    exact ⟨calls, trace, appended, sites⟩
  · have kept : run.epoched = writes.apply s := same.trans cachedEq
    refine ⟨[], ?_, ?_, by simp⟩
    · change DepartureQueueTrace _ _ _ ({ run.epoched with slot := run.next }.earliestExitEpoch
        electra) ({ run.epoched with slot := run.next }.exitBalanceToConsume electra)
      simp only [kept]
      exact .nil _ _
    · change PartialsAppended electra s { run.epoched with slot := run.next } []
      simp only [kept]
      exact .of_kept rfl

/-! ## The queue along a run from PQ -/

/-- From PQ, a step's exit calls trace the exit queue and append their partial withdrawals.

The step removes a prefix of the queue, each entry due by its epoch.

Each call reads the churn and the epoch of the step's input. -/
private theorem step_partials_pq {x y : ForkedBeaconState preset}
    -- A step leads from `x` to `y`, and the fork of `x` is PQ or later, so also Electra or later.
    (step : Step config checks x y) (pq : .pq ≤ x.fork) (electra : .pectra ≤ x.fork)
    -- The fork of `y` is Electra or later, and the registry positions of `x` fit 64-bit indices.
    (targetElectra : .pectra ≤ y.fork) (indexable : x.state.RegistryIndexable) :
    -- There are a list `exits` of calls to the exit queue and a list `removed` of queue entries.
    ∃ (exits : List (IndexedDepartureCall preset config))
      (removed : List PendingPartialWithdrawal),
      -- The calls lead in order from the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- Each call reads the exit churn of `x` and the activation-exit epoch of its current epoch.
      (∀ called ∈ exits, exitChurnLimitAtFork config x.state = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch x.state) = .ok called.call.first) ∧
      -- The removed entries, then the queue of `y`, are the queue of `x`, then the calls' entries.
      removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++ exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the current epoch of `x`.
      ∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch x.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    obtain ⟨calls, trace, appended, sites⟩ := slot_partials electra indexable advancedOk
    exact ⟨calls, [], trace, sites, appended, by simp⟩
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨exits, removed, trace, sites, queue, due, -⟩ :=
      block_partials_pq (Nat.le_trans (by decide) pq) indexable run.processedOk
    exact ⟨exits, removed, trace, sites, queue, due⟩

/-- From PQ, a run's exit calls trace the exit queue and append their partial withdrawals.

Its blocks remove entries, each due by the run's end. -/
private theorem run_partials_pq {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The fork of `x` is PQ or later, and both forks are Electra or later.
    (pq : .pq ≤ x.fork) (electra : .pectra ≤ x.fork) (targetElectra : .pectra ≤ y.fork)
    -- The number `exitCap` is a bound on the exit churn.
    (exitCap : Nat)
    -- The registry positions of the input of each step fit 64-bit indices.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each exit churn limit read at the input of a step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap) :
    -- There are a list `removed` of queue entries and a list `exits` of calls to the exit queue.
    ∃ (removed : List PendingPartialWithdrawal)
      (exits : List (IndexedDepartureCall preset config)),
      -- The removed entries, then the queue of `y`, are the queue of `x`, then the calls' entries.
      removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++ exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the current epoch of `y`.
      (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch y.state) ∧
      -- The calls lead in order from the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The first epoch of each call is at least the epoch of `x` plus `1 + MAX_SEED_LOOKAHEAD`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        exits ∧
      -- Each call reads a churn of at most `exitCap`.
      ∀ called ∈ exits, called.call.rate.toNat ≤ exitCap := by
  induction tail with
  | nil =>
    exact ⟨[], [], by simp, by simp, .nil _ _, by simp [DepartureCallsFrom], by simp⟩
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstRemoved, firstExits, firstQueue, firstDue, firstTrace, firstFrom, firstRates⟩ :=
      ih middleElectra (fun step' contained => indexable step' (.earlier contained step))
        (fun step' contained => exitRates step' (.earlier contained step))
    obtain ⟨lastExits, lastRemoved, lastTrace, lastSites, lastQueue, lastDue⟩ :=
      step_partials_pq step middlePq middleElectra targetElectra (indexable step (.last pre step))
    have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have toLast := step.chainStep.currentEpoch_le
    refine ⟨firstRemoved ++ lastRemoved, firstExits ++ lastExits, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, lastQueue, ← List.append_assoc, firstQueue, List.filterMap_append,
        List.append_assoc]
    · intro entry member
      rcases List.mem_append.mp member with member | member
      · exact UInt64.le_trans (firstDue entry member) toLast
      · exact UInt64.le_trans (lastDue entry member) toLast
    · simpa only [List.map_append] using firstTrace.append lastTrace
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstFrom called member
      · have bound := (computeActivationExitEpoch_ok_iff.mp (lastSites called member).2).2
        omega
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstRates called member
      · exact exitRates step (.last pre step) _ (lastSites called member).1

/-- **From PQ, a run's exit calls tie the queue of partial withdrawals to the run.**

Take the entries the run removes, then the queue at `y`.

They are the queue at `x`, then the entries of the run's exit calls.

Each removed entry is due by the epoch of `y`.

The calls trace the exit queue from `x` to `y`.

Each starts at or after the epoch of `x` plus one plus `MAX_SEED_LOOKAHEAD`.

Each spends at most `exitCap` an epoch, the bound on the exit churn at every step's input. -/
theorem _root_.EthLib.Consensus.Run.partialQueue_pq {x y : ForkedBeaconState preset}
    -- A run leads from `x` to `y`.
    (tail : Run config checks x y)
    -- The fork of `x` is PQ or later, and `exitCap` is a bound on the exit churn.
    (pq : .pq ≤ x.fork) (exitCap : Nat)
    -- The registry positions of the input of each step fit 64-bit indices.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each exit churn limit read at the input of a step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap) :
    -- There are a list `removed` of queue entries and a list `exits` of calls to the exit queue.
    ∃ (removed : List PendingPartialWithdrawal)
      (exits : List (IndexedDepartureCall preset config)),
      -- The removed entries, then the queue of `y`, are the queue of `x`, then the calls' entries.
      removed ++ (y.state.pendingPartialWithdrawals (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList =
        (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
          exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the current epoch of `y`.
      (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch y.state) ∧
      -- The calls lead in order from the exit queue of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (x.state.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (y.state.earliestExitEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.exitBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      -- The first epoch of each call is at least the epoch of `x` plus `1 + MAX_SEED_LOOKAHEAD`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        exits ∧
      -- Each call reads a churn of at most `exitCap`.
      ∀ called ∈ exits, called.call.rate.toNat ≤ exitCap :=
  run_partials_pq tail pq _ _ exitCap indexable exitRates

end EthLib.Consensus.DirectSafety
