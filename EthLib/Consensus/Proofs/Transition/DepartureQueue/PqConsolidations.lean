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

/-- The call books the exit of its source `j` in the consolidation queue.

At `s` the source has no exit, and its effective balance is the amount of the call.

The withdrawability delay still fits after the epoch of the call.

If that epoch is assigned, the source holds it at `t`. -/
private def ConsBooked {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h)
    (called : IndexedDepartureCall preset config) : Prop :=
  ∃ (j : Nat) (old : Validator), called.index = some j ∧ s.validators.data[j]? = some old ∧
    old.exitEpoch = FAR_FUTURE_EPOCH ∧ called.call.amount = old.effectiveBalance ∧
    called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 ∧
    (called.call.epoch ≠ FAR_FUTURE_EPOCH →
      ∃ next, t.validators.data[j]? = some next ∧ next.exitEpoch = called.call.epoch)

/-- A booking stays while the registry keeps its assigned exits. -/
private theorem ConsBooked.later {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {called : IndexedDepartureCall preset config} (booked : ConsBooked s t called)
    (life : RegistryLifecycle t u) : ConsBooked s u called := by
  obtain ⟨j, old, index, found, unset, amount, fits, assigned⟩ := booked
  refine ⟨j, old, index, found, unset, amount, fits, fun live => ?_⟩
  obtain ⟨next, nextFound, exit⟩ := assigned live
  obtain ⟨later, laterFound, kept⟩ := life.validators j next nextFound
  exact ⟨later, laterFound, (kept.exitEpoch (exit ▸ live)).trans exit⟩

/-- A booking reads its source at an earlier state that has the same registry size.

The source had no exit there, and had the same effective balance. -/
private theorem ConsBooked.earlier {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    {called : IndexedDepartureCall preset config} (booked : ConsBooked t u called)
    (life : RegistryLifecycle s t) (size : t.validators.data.size = s.validators.data.size)
    (effective : EffectiveKept s t) : ConsBooked s u called := by
  obtain ⟨j, old, index, found, unset, amount, fits, assigned⟩ := booked
  have inside : j < s.validators.data.size := size ▸ (Array.getElem?_eq_some_iff.mp found).1
  have firstFound : s.validators.data[j]? = some s.validators.data[j] :=
    Array.getElem?_eq_getElem inside
  obtain ⟨middle, middleFound, kept⟩ := life.validators j _ firstFound
  obtain rfl : middle = old := Option.some.inj (middleFound.symm.trans found)
  have firstUnset : s.validators.data[j].exitEpoch = FAR_FUTURE_EPOCH := by
    by_contra set
    exact set ((kept.exitEpoch set).symm.trans unset)
  have balance := effective j inside
  simp only [effectiveAt, found, firstFound, Option.map_some, Option.getD_some] at balance
  exact ⟨j, _, index, firstFound, firstUnset, amount.trans (UInt64.toNat_inj.mp balance), fits,
    assigned⟩

/-- From `s` to `t` the activity, the attesting sets and the registry size are kept.

Each assigned exit is kept.

The consolidation calls trace the consolidation queue, and append their entries.

Each reads the consolidation churn and the epoch of `s`, and books the exit of its source. -/
private structure PqConsSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop where
  kept : SitePrefix s t
  frame : SiteFrame s t
  lifecycle : RegistryLifecycle s t
  calls : ∃ (calls : List (IndexedDepartureCall preset config)) (added : List PendingConsolidation),
    DepartureQueueTrace (s.earliestConsolidationEpoch electra)
      (s.consolidationBalanceToConsume electra) (calls.map (·.call))
      (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
    ConsAppended electra s t calls added ∧
    ∀ called ∈ calls, getConsolidationChurnLimit config s = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first ∧
      ConsBooked s t called

/-- A step that keeps the queue of pending consolidations and its churn makes no call. -/
private theorem PqConsSites.of_kept {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (life : RegistryLifecycle s t) (kept : SitePrefix s t)
    (frame : SiteFrame s t) (queue : SamePendingQueue s t)
    (epoch : t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra)
    (balance : t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra) :
    PqConsSites config electra s t := by
  refine ⟨kept, frame, life, [], [], ?_, ⟨?_, rfl⟩, by simp⟩
  · rw [epoch, balance]
    exact .nil _ _
  · unfold SamePendingQueue at queue
    rw [queue, List.append_nil]

private theorem PqConsSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : PqConsSites config electra s s :=
  .of_kept (.refl s) (.refl s) ⟨SetsKept.refl s, rfl⟩ rfl rfl rfl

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
  refine ⟨one.kept.trans two.kept, one.frame.trans two.frame,
    one.lifecycle.trans two.lifecycle, first ++ later, a ++ b, ?_,
    firstAppended.append laterAppended, ?_⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨rate, first, booked⟩ := firstRates called member
      exact ⟨rate, first, booked.later two.lifecycle⟩
    · obtain ⟨rate, first, booked⟩ := laterRates called member
      rw [churn] at rate
      rw [epoch] at first
      exact ⟨rate, first, booked.earlier one.lifecycle one.frame.2 one.kept.effective⟩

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
  .of_kept (.of_data (congrArg (·.data) validators))
    ⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
      ActiveStep.of_validators (congrArg (·.data) validators) slot,
      effectiveKept_data (congrArg (·.data) validators)⟩
    ⟨frame, congrArg (·.data.size) validators⟩ queue
    (congrArg (·.2.2.1) queues) (congrArg (·.2.2.2.1) queues)

private theorem PqConsSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    PqConsSites config electra s t := by
  have frame := slashing_consolidationFrame electra ok
  exact .of_kept (registryLifecycle_slashValidator ok)
    ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩
    ⟨(setsSame_slashValidator ok).setsKept, (sameSizes_slashValidator ok).1⟩
    (QueueKept.slash ok).queue (congrArg Prod.fst frame) (congrArg (·.2.1) frame)

private theorem PqConsSites.exit {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : PqConsSites config electra s t := by
  have frame := initiateExit_consolidationFrame electra ok
  exact .of_kept (registryLifecycle_initiateValidatorExit ok)
    ⟨(frame_initiateValidatorExit ok).registryGrows,
      activeStep_initiateValidatorExit ok, effectiveKept_exit ok⟩
    ⟨(setsSame_initiateValidatorExit ok).setsKept, (sameSizes_initiateValidatorExit ok).1⟩
    (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq ok).2
    (congrArg Prod.fst frame) (congrArg (·.2.1) frame)

/-- From PQ, the operations of a block keep the queue of pending consolidations and its churn. -/
private theorem pqConsSitesLaws {fork : Fork} (pq : .pq ≤ fork) (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks (PqConsSites config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  let life := (registryLifecycleBlockLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)).toBlockPreRequestLaws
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
      .of_kept (registryLifecycle_processAttestation ok) (sites.attestation ok)
        ⟨setsKept_processAttestation ok, (sameSizes_processAttestation ok).1⟩
        (SamePendingQueue.attestation electra ok) (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues)
    -- From Heze a block holds no deposit.
    deposit := fun {_ _ before} _ =>
      absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
    initiateValidatorExit := fun ok => PqConsSites.exit electra ok
    setValidatorAt := fun found written bls credentials =>
      let queues := departureQueues_setValidatorAt electra written
      .of_kept (life.setValidatorAt found written bls credentials)
        (sites.setValidatorAt found written bls credentials)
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

/-- Queueing a consolidation gives its source an exit epoch after which the delay still fits. -/
private theorem queueConsolidation_fits {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    ∃ next, getValidator t sourceIndex = .ok next ∧
      next.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have read := getValidator_setValidator_self run.writtenOk
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  unfold ConsolidationRun.result
  rw [written] at read ⊢
  exact ⟨_, read, (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1⟩

/-- A consolidation request queues at most one entry, with its call at the churn of its input. -/
private theorem PqConsSites.request {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    PqConsSites config electra s t := by
  have kept : SitePrefix s t := ⟨(frame_processConsolidationRequest ok).registryGrows,
    activeStep_processConsolidationRequest ok, effectiveKept_consolidationRequest ok⟩
  have frame : SiteFrame s t := ⟨(setsSame_processConsolidationRequest ok).setsKept,
    (sameSizes_processConsolidationRequest ok).1⟩
  have life := registryLifecycle_processConsolidationRequest ok
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, _, accepted, queued⟩
  · exact .refl _
  · have queues := switchToCompounding_departureQueues electra switched
    exact .of_kept life kept frame (SamePendingQueue.compounding switched)
      (congrArg (·.2.2.1) queues) (congrArg (·.2.2.2.1) queues)
  · obtain ⟨call, amount, earliest, available, placed, left, rate, firstOk, next, read, exit⟩ :=
      queueConsolidation_call electra queued
    obtain ⟨fitted, fittedRead, fits⟩ := queueConsolidation_fits queued
    obtain rfl : fitted = next := Except.ok.inj (fittedRead.symm.trans read)
    refine ⟨kept, frame, life, [⟨some sourceIndex.toNat, call, none, by simp, nofun⟩],
      [⟨sourceIndex, targetIndex⟩], ?_, ⟨queueConsolidation_queue queued, rfl⟩, ?_⟩
    · change DepartureQueueTrace _ _ [call] _ _
      rw [← earliest, ← available, ← placed, ← left]
      exact .cons call (.nil _ _)
    · intro called member
      rw [List.mem_singleton] at member
      subst member
      exact ⟨rate, firstOk, sourceIndex.toNat, source, rfl, accepted.sourceAt,
        accepted.sourceStays, amount, by rw [← exit]; exact fits,
        fun _ => ⟨_, getValidator_eq_ok_iff.mp read, exit⟩⟩

/-- From PQ, the parent payload's consolidation calls append their entries to the queue.

Each call reads the consolidation churn and the epoch of the state before the payload. -/
private theorem parentPayload_cons_pq {fork : Fork} (pq : .pq ≤ fork)
    (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork) {s parented : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    PqConsSites config electra s parented := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ | ⟨-, early, -⟩ | ⟨-, -, applied⟩
  · exact .refl _
  · exact absurd pq (Nat.not_le_of_lt early)
  obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, preregistered,
    builderPreregistered, requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
    buildersOk, exitsOk, preregisteredOk, builderPreregisteredOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq pq applied
  have settledSites : PqConsSites config electra s settled := by
    obtain ⟨kept, validators, queues⟩ := settle_sitePrefix electra settledOk
    have same := settleParentPayment_eq settledOk
    exact .of_same validators kept.active.1 (by unfold SamePendingQueue; rw [same]) queues
      (by rw [same]; exact ⟨rfl, rfl⟩)
  have depositedSites : PqConsSites config electra settled deposited :=
    .fold (fun _ _ _ step => by
      have queues := depositRequest_departureQueues electra step
      exact .of_kept (registryLifecycle_processDepositRequest step)
        ⟨(frame_processDepositRequest step).registryGrows,
          activeStep_processDepositRequest step, effectiveKept_depositRequest step⟩
        ⟨(setsSame_processDepositRequest step).setsKept,
          by rw [(processDepositRequest_registry_balances step).1]⟩
        (SamePendingQueue.depositRequest step) (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues)) depositsOk
  have withdrawnSites : PqConsSites config electra deposited withdrawn :=
    .fold (fun _ _ _ step => by
      have frame := withdrawalRequest_consolidationFrame electra step
      exact .of_kept (registryLifecycle_processWithdrawalRequest_atFork step)
        ⟨(frame_processWithdrawalRequest step).registryGrows,
          activeStep_processWithdrawalRequest step, effectiveKept_withdrawalRequest step⟩
        ⟨(setsSame_processWithdrawalRequest step).setsKept,
          (sameSizes_processWithdrawalRequest step).1⟩
        (SamePendingQueue.withdrawalRequest step) (congrArg Prod.fst frame)
        (congrArg Prod.snd frame)) withdrawalsOk
  have consolidatedSites : PqConsSites config electra withdrawn consolidated :=
    .fold (fun _ _ _ step => .request electra step) consolidationsOk
  have builderSites : PqConsSites config electra consolidated builderDeposited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) buildersOk
  have builderExitSites : PqConsSites config electra builderDeposited exited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) exitsOk
  have preregisteredSites : PqConsSites config electra exited preregistered :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) preregisteredOk
  have builderPreregisteredSites : PqConsSites config electra preregistered
      builderPreregistered :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) builderPreregisteredOk
  have requestedSites : PqConsSites config electra builderPreregistered requested :=
    .fold (fun _ _ _ step => by
      rcases processVoluntaryExitRequest_cases step with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact .exit electra exited) requestedOk
  have recordedSites : PqConsSites config electra requested { requested with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } :=
    .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩
  exact settledSites.trans (depositedSites.trans (withdrawnSites.trans (consolidatedSites.trans
    (builderSites.trans (builderExitSites.trans (preregisteredSites.trans
      (builderPreregisteredSites.trans (requestedSites.trans recordedSites))))))))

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
  rw [dite_eq_right (fun during : .altair ≤ fork ∧ fork < .pq => Nat.not_le_of_lt during.2 pq)]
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
  have headLife : RegistryLifecycle run.parented run.result := .of_data (congrArg (·.data) headData)
  have resultLife := parentSites.lifecycle.trans headLife
  refine ⟨toResult.trans opsSites.kept, inputFrame.trans opsSites.frame,
    resultLife.trans opsSites.lifecycle, parentCalls ++ opCalls, a ++ b, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [headFields.1, headFields.2] at opTrace
    rw [List.map_append]
    exact parentTrace.append opTrace
  · rw [opAppended.1]
    unfold SamePendingQueue at headQueue
    rw [headQueue, parentAppended.1, List.append_assoc]
  · rw [List.map_append, List.map_append, parentAppended.2, opAppended.2]
  · intro called member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨rate, first, booked⟩ := parentRates called member
      exact ⟨rate, first, booked.later (headLife.trans opsSites.lifecycle)⟩
    · obtain ⟨rate, first, booked⟩ := opRates called member
      rw [churn] at rate
      rw [resultEpoch] at first
      exact ⟨rate, first, booked.earlier resultLife inputFrame.2 toResult.effective⟩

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

Each call reads the consolidation churn and the epoch of the step's input, and books its source. -/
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
        computeActivationExitEpoch preset (getCurrentEpoch x.state) = .ok called.call.first ∧
        ConsBooked x.state y.state called := by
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
    obtain ⟨-, -, -, calls, added, trace, appended, rates⟩ := block_cons_pq pq run.processedOk
    exact ⟨calls, added, [], trace, by rw [List.nil_append]; exact appended.1, appended.2, rates⟩

/-- A booking of a step is a departure charge of that step, once its epoch is assigned. -/
private theorem Step.charge_of_booked {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {called : IndexedDepartureCall preset config}
    (booked : ConsBooked x.state y.state called) :
    ∃ j, called.index = some j ∧
      called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 ∧
      (called.call.epoch ≠ FAR_FUTURE_EPOCH →
        ⟨j, called.call.epoch.toNat, called.call.amount.toNat⟩ ∈ step.departureCharges) := by
  obtain ⟨j, old, index, found, unset, amount, fits, assigned⟩ := booked
  refine ⟨j, index, fits, fun live => ?_⟩
  obtain ⟨next, nextFound, exit⟩ := assigned live
  apply List.mem_filterMap.mpr
  refine ⟨(old, j), ?_, ?_⟩
  · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using found
  · simp [nextFound, unset, exit, live, amount]

/-- From PQ, a run's consolidation calls tie the queue of pending consolidations to the run.

Each call books the exit of its source, and is a departure charge of the run once assigned. -/
private theorem run_cons_pq {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (targetElectra : .pectra ≤ y.fork)
    (cap : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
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
      (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
      ∀ called ∈ cons, ∃ j, called.index = some j ∧
        called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 ∧
        (called.call.epoch ≠ FAR_FUTURE_EPOCH →
          ⟨j, called.call.epoch.toNat, called.call.amount.toNat⟩ ∈ tail.departureCharges) := by
  induction tail with
  | nil =>
    exact ⟨[], [], [], by simp, rfl, .nil _ _, by simp [DepartureCallsFrom], by simp, by simp⟩
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans (Nat.le_trans (show Fork.pectra ≤ Fork.pq by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstRemoved, firstAdded, firstCons, firstQueue, firstIndex, firstTrace, firstFrom,
      firstRates, firstCharged⟩ :=
      ih middleElectra (fun step' contained => rates step' (.earlier contained step))
    obtain ⟨lastCons, lastAdded, lastRemoved, lastTrace, lastQueue, lastIndex, lastSites⟩ :=
      step_cons_pq step middlePq middleElectra targetElectra
    have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    refine ⟨firstRemoved ++ lastRemoved, firstAdded ++ lastAdded, firstCons ++ lastCons, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, lastQueue, ← List.append_assoc, firstQueue, List.append_assoc]
    · rw [List.map_append, List.map_append, firstIndex, lastIndex]
    · simpa only [List.map_append] using firstTrace.append lastTrace
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstFrom called member
      · have bound := (computeActivationExitEpoch_ok_iff.mp (lastSites called member).2.1).2
        omega
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstRates called member
      · exact rates step (.last pre step) _ (lastSites called member).1
    · intro called member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨j, index, fits, charged⟩ := firstCharged called member
        exact ⟨j, index, fits, fun live => List.mem_append_left _ (charged live)⟩
      · obtain ⟨j, index, fits, charged⟩ :=
          Step.charge_of_booked step (lastSites called member).2.2
        exact ⟨j, index, fits, fun live => List.mem_append_right _ (charged live)⟩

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
  obtain ⟨removed, added, cons, queue, index, trace, from_, capped, -⟩ :=
    run_cons_pq tail pq _ cap rates
  exact ⟨removed, added, cons, queue, index, trace, from_, capped⟩

/-- In one step, a validator has at most one departure charge. -/
private theorem Step.departureCharges_index_unique {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {one two : DepartureCharge}
    (oneMember : one ∈ step.departureCharges) (twoMember : two ∈ step.departureCharges)
    (same : one.index = two.index) : one = two := by
  -- Each charge carries the registry position it was read from.
  have indexOf : ∀ (v : Validator) (k : Nat) (c : DepartureCharge),
      (match y.state.validators.data[k]? with
        | none => none
        | some next =>
          if v.exitEpoch == FAR_FUTURE_EPOCH && next.exitEpoch != FAR_FUTURE_EPOCH then
            some (⟨k, next.exitEpoch.toNat, v.effectiveBalance.toNat⟩ : DepartureCharge)
          else none) = some c → c.index = k := by
    intro v k c produced
    split at produced
    · cases produced
    · split at produced
      · cases Option.some.inj produced
        rfl
      · cases produced
  obtain ⟨⟨a, i⟩, aFound, aProduced⟩ := List.mem_filterMap.mp oneMember
  obtain ⟨⟨b, k⟩, bFound, bProduced⟩ := List.mem_filterMap.mp twoMember
  dsimp only at aProduced bProduced
  have positions : i = k := by
    rw [← indexOf _ _ _ aProduced, ← indexOf _ _ _ bProduced]
    exact same
  subst positions
  have aAt := List.mem_zipIdx_iff_getElem?.mp aFound
  have bAt := List.mem_zipIdx_iff_getElem?.mp bFound
  obtain rfl : a = b := Option.some.inj (aAt.symm.trans bAt)
  exact Option.some.inj (aProduced.symm.trans bProduced)

/-- In a run, a validator has at most one departure charge.

Its exit stays assigned after the step that charges it, so no later step charges it again. -/
private theorem Run.departureCharges_index_unique {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {one two : DepartureCharge}
    (oneMember : one ∈ tail.departureCharges) (twoMember : two ∈ tail.departureCharges)
    (same : one.index = two.index) : one = two := by
  induction tail with
  | nil => simp [Run.departureCharges] at oneMember
  | snoc pre step ih =>
    -- A charge of the earlier part names an exit that the later step finds assigned.
    have later : ∀ {early late : DepartureCharge}, early ∈ pre.departureCharges →
        late ∈ step.departureCharges → early.index ≠ late.index := by
      intro early late earlyMember lateMember equal
      obtain ⟨v, found, assigned, -⟩ := pre.departure_charge_exit early earlyMember
      exact (Run.nil.snoc step).departure_charge_ne_of_assigned early.index v found assigned late
        (by simpa [Run.departureCharges] using lateMember) equal.symm
    rcases List.mem_append.mp oneMember with oneEarly | oneLate <;>
      rcases List.mem_append.mp twoMember with twoEarly | twoLate
    · exact ih oneEarly twoEarly
    · exact absurd same (later oneEarly twoLate)
    · exact absurd same.symm (later twoEarly oneLate)
    · exact Step.departureCharges_index_unique step oneLate twoLate same

/-- **From PQ, one consolidation trace books every source queued since the start.**

Each such source has its call there, and its only departure charge has the call's epoch and amount.

The calls start from the epoch of `split` plus `1 + MAX_SEED_LOOKAHEAD`, at rates up to `cap`. -/
theorem _root_.EthLib.Consensus.Run.firstExits_consolidationBookings
    {split fin : ForkedBeaconState preset} (tail : Run config checks split fin)
    (pq : .pq ≤ split.fork) (cap : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∃ cons : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (split.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (split.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (fin.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (fin.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      DepartureCallsFrom
        ((getCurrentEpoch split.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) cons ∧
      (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
      ∀ i : Nat,
        (∀ c ∈ (split.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
          c.sourceIndex.toNat ≠ i) →
        (∃ c ∈ (fin.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList, c.sourceIndex.toNat = i) →
        ∃ called ∈ cons, called.index = some i ∧ called.call.epoch ≠ FAR_FUTURE_EPOCH ∧
          ⟨i, called.call.epoch.toNat, called.call.amount.toNat⟩ ∈ tail.departureCharges ∧
          tail.departureCharges.find? (fun charge => charge.index == i) =
            some ⟨i, called.call.epoch.toNat, called.call.amount.toNat⟩ ∧
          ∀ charge ∈ tail.departureCharges, charge.index = i →
            charge = ⟨i, called.call.epoch.toNat, called.call.amount.toNat⟩ := by
  obtain ⟨removed, added, cons, queue, index, trace, from_, capped, charged⟩ :=
    run_cons_pq tail pq _ cap rates
  refine ⟨cons, trace, from_, capped, fun i fresh queued => ?_⟩
  -- The booking is read by queue membership: the entry at `fin` names its call.
  obtain ⟨entry, atFin, source⟩ := queued
  -- The entry is not in the queue at `split`, so a request of the run appended it.
  have appended : entry ∈ added := by
    have kept := List.mem_append_right removed atFin
    rw [queue] at kept
    rcases List.mem_append.mp kept with old | new
    · exact absurd source (fresh entry old)
    · exact new
  have named : some i ∈ cons.map (·.index) := by
    rw [index]
    exact List.mem_map.mpr ⟨entry, appended, by rw [source]⟩
  obtain ⟨called, member, calledIndex⟩ := List.mem_map.mp named
  obtain ⟨j, bookedIndex, fits, booked⟩ := charged called member
  obtain rfl : j = i := Option.some.inj (bookedIndex.symm.trans calledIndex)
  -- A positive delay after the booked epoch fits in 64 bits, so that epoch is assigned.
  have live : called.call.epoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    rw [far] at fits
    have farValue : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  have chargeMember := booked live
  have unique : ∀ charge ∈ tail.departureCharges, charge.index = j →
      charge = ⟨j, called.call.epoch.toNat, called.call.amount.toNat⟩ :=
    fun charge other same => Run.departureCharges_index_unique tail other chargeMember same
  refine ⟨called, member, calledIndex, live, chargeMember, ?_, unique⟩
  cases found : tail.departureCharges.find? (fun charge => charge.index == j) with
  | none => exact absurd (List.find?_eq_none.mp found _ chargeMember) (by simp)
  | some charge =>
    have same : charge.index = j := by simpa using List.find?_some found
    rw [unique charge (List.mem_of_find?_eq_some found) same]

/-- **From PQ, the first exit of a queued consolidation source is its consolidation booking.**

A source queued at `fin` but not at `split` was booked by a call of the consolidation queue's trace.

That booking is the run's only departure charge of the source, at the call's epoch and amount. -/
theorem _root_.EthLib.Consensus.Run.firstExit_consolidationBooking
    {split fin : ForkedBeaconState preset} (tail : Run config checks split fin)
    (pq : .pq ≤ split.fork) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat)
    (fresh : ∀ c ∈ (split.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      c.sourceIndex.toNat ≠ i)
    (queued : ∃ c ∈ (fin.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
        (fork_le_of_chainSteps tail.chainSteps))).data.toList, c.sourceIndex.toNat = i) :
    ∃ (cons : List (IndexedDepartureCall preset config))
      (called : IndexedDepartureCall preset config),
      DepartureQueueTrace (split.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (split.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (fin.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (fin.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      called ∈ cons ∧ called.index = some i ∧ called.call.epoch ≠ FAR_FUTURE_EPOCH ∧
      tail.departureCharges.find? (fun charge => charge.index == i) =
        some ⟨i, called.call.epoch.toNat, called.call.amount.toNat⟩ ∧
      ∀ charge ∈ tail.departureCharges, charge.index = i →
        charge = ⟨i, called.call.epoch.toNat, called.call.amount.toNat⟩ := by
  -- Every rate fits in 64 bits, so the joint form needs no cap.
  obtain ⟨cons, trace, -, -, booked⟩ := tail.firstExits_consolidationBookings pq (2 ^ 64)
    (fun _ _ rate _ => Nat.le_of_lt rate.toNat_lt) delay
  obtain ⟨called, member, index, live, -, first, unique⟩ := booked i fresh queued
  exact ⟨cons, called, trace, member, index, live, first, unique⟩

end EthLib.Consensus.DirectSafety
