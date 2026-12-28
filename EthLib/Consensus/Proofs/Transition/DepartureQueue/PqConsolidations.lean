module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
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

/-- Each call books its source, which has no exit set at `s`.

At `t` the source is in the registry, at the call's amount as its effective balance.

Unless the call's epoch is the far future, the source exits at it in `t`.

The withdrawal delay after the call's epoch fits an epoch. -/
def ConsBooked (config : Config) {fork : Fork} (s t : BeaconState preset fork)
    (calls : List (IndexedDepartureCall preset config)) : Prop :=
  ∀ called ∈ calls, ∀ i, called.index = some i →
    (∃ v, t.validators.data[i]? = some v ∧
      v.effectiveBalance.toNat = called.call.amount.toNat) ∧
    (∀ v, s.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) ∧
    (called.call.epoch ≠ FAR_FUTURE_EPOCH →
      ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch = called.call.epoch) ∧
    called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64

/-- Bookings stay booked over a later part that keeps effective balances and assigned exits. -/
private theorem ConsBooked.after {fork : Fork} {s t u : BeaconState preset fork}
    {calls : List (IndexedDepartureCall preset config)} (booked : ConsBooked config s t calls)
    (later : SitePrefix t u) (life : RegistryLifecycle t u) : ConsBooked config s u calls := by
  intro called member i named
  obtain ⟨⟨v, atT, amount⟩, unset, exit, fits⟩ := booked called member i named
  have inside := (Array.getElem?_eq_some_iff.mp atT).1
  have insideU := Nat.lt_of_lt_of_le inside later.grows
  have same := later.effective i inside
  refine ⟨⟨_, Array.getElem?_eq_getElem insideU, ?_⟩, unset, fun far => ?_, fits⟩
  · simp only [effectiveAt, atT, Array.getElem?_eq_getElem insideU, Option.map_some,
      Option.getD_some] at same
    rw [same, amount]
  · obtain ⟨w, found, sameExit⟩ := exit far
    obtain ⟨w', read, kept⟩ := life.validators i w found
    exact ⟨w', read, (kept.exitEpoch (by rw [sameExit]; exact far)).trans sameExit⟩

/-- Bookings stay booked after an earlier part that keeps assigned exits.

An exit set before the part would still be set after it. -/
private theorem ConsBooked.before {fork : Fork} {s t u : BeaconState preset fork}
    {calls : List (IndexedDepartureCall preset config)} (booked : ConsBooked config t u calls)
    (life : RegistryLifecycle s t) : ConsBooked config s u calls := by
  intro called member i named
  obtain ⟨amount, unset, exit, fits⟩ := booked called member i named
  refine ⟨amount, fun v found => ?_, exit, fits⟩
  by_contra assigned
  obtain ⟨w, read, kept⟩ := life.validators i v found
  have same := kept.exitEpoch assigned
  rw [unset w read] at same
  exact assigned same.symm

private theorem ConsBooked.append {fork : Fork} {s t : BeaconState preset fork}
    {first second : List (IndexedDepartureCall preset config)}
    (one : ConsBooked config s t first) (two : ConsBooked config s t second) :
    ConsBooked config s t (first ++ second) := by
  intro called member
  rcases List.mem_append.mp member with member | member
  · exact one called member
  · exact two called member

private theorem ConsBooked.nil {fork : Fork} {s t : BeaconState preset fork} :
    ConsBooked config s t [] := fun _ member => by cases member

/-- From `s` to `t` the activity, the attesting sets and the registry size are kept.

The consolidation calls trace the consolidation queue, and append their entries.

Each reads the consolidation churn and the epoch of `s`, and books its source (`ConsBooked`).

Each validator keeps an assigned activation and exit.

There are at most `budget` calls. -/
private structure PqConsSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) (budget : Nat) : Prop where
  kept : SitePrefix s t
  frame : SiteFrame s t
  calls : ∃ (calls : List (IndexedDepartureCall preset config)) (added : List PendingConsolidation),
    DepartureQueueTrace (s.earliestConsolidationEpoch electra)
      (s.consolidationBalanceToConsume electra) (calls.map (·.call))
      (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
    ConsAppended electra s t calls added ∧
    (∀ called ∈ calls, getConsolidationChurnLimit config s = .ok called.call.rate ∧
      computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first) ∧
    ConsBooked config s t calls ∧ calls.length ≤ budget
  life : RegistryLifecycle s t

/-- A step that keeps the queue of pending consolidations and its churn makes no call. -/
private theorem PqConsSites.of_kept {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {budget : Nat} (kept : SitePrefix s t) (frame : SiteFrame s t)
    (queue : SamePendingQueue s t)
    (epoch : t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra)
    (balance : t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra)
    (life : RegistryLifecycle s t) :
    PqConsSites config electra s t budget := by
  refine ⟨kept, frame, ⟨[], [], ?_, ⟨?_, rfl⟩, by simp, .nil, Nat.zero_le _⟩, life⟩
  · rw [epoch, balance]
    exact .nil _ _
  · unfold SamePendingQueue at queue
    rw [queue, List.append_nil]

private theorem PqConsSites.refl {fork : Fork} {electra : .pectra ≤ fork} {budget : Nat}
    (s : BeaconState preset fork) : PqConsSites config electra s s budget :=
  .of_kept (.refl s) ⟨SetsKept.refl s, rfl⟩ rfl rfl rfl (.refl s)

/-- The second part's calls read the churn and the epoch of its input, which the first keeps. -/
private theorem PqConsSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork}
    {n m : Nat} (one : PqConsSites config electra s t n) (two : PqConsSites config electra t u m) :
    PqConsSites config electra s u (n + m) := by
  obtain ⟨first, a, firstTrace, firstAppended, firstRates, firstBooked, firstCount⟩ := one.calls
  obtain ⟨later, b, laterTrace, laterAppended, laterRates, laterBooked, laterCount⟩ := two.calls
  have churn := (churns_of_prefix (config := config) one.kept one.frame).2
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.kept.active.1]
  refine ⟨one.kept.trans two.kept, one.frame.trans two.frame, ⟨first ++ later, a ++ b, ?_,
    firstAppended.append laterAppended, ?_, (firstBooked.after two.kept two.life).append
      (laterBooked.before one.life),
      by rw [List.length_append]; omega⟩,
    one.life.trans two.life⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact firstRates called member
    · obtain ⟨rate, first⟩ := laterRates called member
      rw [churn] at rate
      rw [epoch] at first
      exact ⟨rate, first⟩

/-- A larger budget keeps the relation. -/
private theorem PqConsSites.mono {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {n m : Nat} (sites : PqConsSites config electra s t n)
    (le : n ≤ m) : PqConsSites config electra s t m := by
  obtain ⟨calls, added, trace, appended, rates, booked, count⟩ := sites.calls
  exact ⟨sites.kept, sites.frame, ⟨calls, added, trace, appended, rates, booked,
    Nat.le_trans count le⟩, sites.life⟩

/-- Each step of a fold keeps the relation with no call, so the fold keeps it. -/
private theorem PqConsSites.fold {fork : Fork} {α : Type} {electra : .pectra ≤ fork}
    {operation : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, operation s a = .ok t → PqConsSites config electra s t 0)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM operation s = .ok t) :
    PqConsSites config electra s t 0 :=
  foldlM_ok_rel (fun s t => PqConsSites config electra s t 0) (fun b => PqConsSites.refl b)
    (fun one two => (one.trans two).mono (Nat.le_refl _)) each ok

/-- Each step of a fold makes at most one call, so the fold makes at most one per item. -/
private theorem PqConsSites.foldCount {fork : Fork} {α : Type} {electra : .pectra ≤ fork}
    {operation : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, operation s a = .ok t → PqConsSites config electra s t 1) :
    ∀ {items : List α} {s t : BeaconState preset fork}, items.foldlM operation s = .ok t →
      PqConsSites config electra s t items.length
  | [], s, t, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact PqConsSites.refl _
  | a :: rest, s, t, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, later⟩ := ok
    exact ((each s a middle first).trans (PqConsSites.foldCount each later)).mono
      (by simp only [List.length_cons]; omega)

/-- A step that keeps the registry, the slot, the queues and the sets makes no call. -/
private theorem PqConsSites.of_same {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {budget : Nat} (validators : t.validators = s.validators)
    (slot : t.slot = s.slot) (queue : SamePendingQueue s t)
    (queues : departureQueues electra t = departureQueues electra s) (frame : SetsKept s t) :
    PqConsSites config electra s t budget :=
  .of_kept ⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
      ActiveStep.of_validators (congrArg (·.data) validators) slot,
      effectiveKept_data (congrArg (·.data) validators)⟩
    ⟨frame, congrArg (·.data.size) validators⟩ queue
    (congrArg (·.2.2.1) queues) (congrArg (·.2.2.2.1) queues)
    (.of_data (congrArg (·.data) validators))

private theorem PqConsSites.slash {fork : Fork} {s t : BeaconState preset fork} {budget : Nat}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    PqConsSites config electra s t budget := by
  have frame := slashing_consolidationFrame electra ok
  exact .of_kept ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩
    ⟨(setsSame_slashValidator ok).setsKept, (sameSizes_slashValidator ok).1⟩
    (QueueKept.slash ok).queue (congrArg Prod.fst frame) (congrArg (·.2.1) frame)
    (registryLifecycle_slashValidator ok)

private theorem PqConsSites.exit {fork : Fork} {s t : BeaconState preset fork} {budget : Nat}
    (electra : .pectra ≤ fork) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    PqConsSites config electra s t budget := by
  have frame := initiateExit_consolidationFrame electra ok
  exact .of_kept ⟨(frame_initiateValidatorExit ok).registryGrows,
      activeStep_initiateValidatorExit ok, effectiveKept_exit ok⟩
    ⟨(setsSame_initiateValidatorExit ok).setsKept, (sameSizes_initiateValidatorExit ok).1⟩
    (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq ok).2
    (congrArg Prod.fst frame) (congrArg (·.2.1) frame) (registryLifecycle_initiateValidatorExit ok)

/-- From PQ, the operations of a block keep the queue of pending consolidations and its churn. -/
private theorem pqConsSitesLaws {fork : Fork} (pq : .pq ≤ fork) (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks
      (fun s t => PqConsSites config electra s t 0) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  exact {
    refl := fun s => PqConsSites.refl s
    trans := fun one two => (one.trans two).mono (Nat.le_refl _)
    proposerSlashing := fun ok =>
      PqConsSites.slash electra (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (fun s t => PqConsSites config electra s t 0)
        (fun s => PqConsSites.refl s) (fun one two => (one.trans two).mono (Nat.le_refl _))
        (fun _ _ slashed => PqConsSites.slash electra slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok =>
      let queues := attestation_departureQueues electra ok
      .of_kept (sites.attestation ok)
        ⟨setsKept_processAttestation ok, (sameSizes_processAttestation ok).1⟩
        (SamePendingQueue.attestation electra ok) (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues) (registryLifecycle_processAttestation ok)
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
        (congrArg (·.2.2.2.1) queues)
        (RegistryLifecycle.setValidatorAt found written
          (by subst credentials; exact ⟨fun _ => rfl, fun _ => rfl⟩)) }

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
    PqConsSites config electra s t 1 := by
  have kept : SitePrefix s t := ⟨(frame_processConsolidationRequest ok).registryGrows,
    activeStep_processConsolidationRequest ok, effectiveKept_consolidationRequest ok⟩
  have frame : SiteFrame s t := ⟨(setsSame_processConsolidationRequest ok).setsKept,
    (sameSizes_processConsolidationRequest ok).1⟩
  have life := registryLifecycle_processConsolidationRequest ok
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, source, targetIndex, _, accepted, queued⟩
  · exact .refl _
  · have queues := switchToCompounding_departureQueues electra switched
    exact .of_kept kept frame (SamePendingQueue.compounding switched)
      (congrArg (·.2.2.1) queues) (congrArg (·.2.2.2.1) queues) life
  · obtain ⟨call, amount, earliest, available, placed, left, rate, firstOk, next, nextRead,
      nextExit⟩ := queueConsolidation_call electra queued
    refine ⟨kept, frame, ⟨[⟨some sourceIndex.toNat, call, none, by simp, nofun⟩],
      [⟨sourceIndex, targetIndex⟩], ?_, ⟨queueConsolidation_queue queued, rfl⟩, ?_, ?_,
      Nat.le_refl _⟩, life⟩
    · change DepartureQueueTrace _ _ [call] _ _
      rw [← earliest, ← available, ← placed, ← left]
      exact .cons call (.nil _ _)
    · intro called member
      rw [List.mem_singleton] at member
      subst member
      exact ⟨rate, firstOk⟩
    · intro called member i named
      rw [List.mem_singleton] at member
      subst member
      obtain rfl : sourceIndex.toNat = i := Option.some.inj named
      -- The source's exit and the checked withdrawal delay come from the queueing run.
      have nextAt := getValidator_eq_ok_iff.mp nextRead
      obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
      have written := getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
      have same : run.result.validators = run.written.validators := rfl
      rw [same, written, Option.some.injEq] at nextAt
      subst nextAt
      refine ⟨⟨_, getValidator_eq_ok_iff.mp nextRead, by simp [amount]⟩, fun v found => ?_,
        fun _ => ⟨_, getValidator_eq_ok_iff.mp nextRead, nextExit⟩, ?_⟩
      · rw [accepted.sourceAt, Option.some.injEq] at found
        subst found
        exact accepted.sourceStays
      · have fits := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
        rw [← nextExit]
        exact fits

/-- A list of consolidation requests holds at most the payload's limit. -/
private theorem consolidationRequests_le {fork : Fork}
    (requests : ConsolidationRequests preset fork) :
    requests.data.size ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat := by
  have bound := requests.bound
  unfold Serialization.Ssz.forkLimit at bound
  split at bound <;> simpa [Serialization.Ssz.withinBound] using bound

/-- From PQ, the parent payload's consolidation calls append their entries to the queue.

Each call reads the consolidation churn and the epoch of the state before the payload.

There is at most one call for each of the payload's consolidation requests. -/
private theorem parentPayload_cons_pq {fork : Fork}
    (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork) {s parented : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    PqConsSites config electra s parented
      preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, withdrawn, consolidated, builderDeposited, exited,
      validatorRegistrations, builderRegistrations, bits, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩
  · exact .refl _
  have settledSites : PqConsSites config electra s settled 0 := by
    obtain ⟨kept, validators, queues⟩ := settle_sitePrefix electra settledOk
    have same := settleParentPayment_eq settledOk
    exact .of_same validators kept.active.1 (by unfold SamePendingQueue; rw [same]) queues
      (by rw [same]; exact ⟨rfl, rfl⟩)
  have depositedSites : PqConsSites config electra settled deposited 0 :=
    .fold (fun _ _ _ step => by
      have queues := depositRequest_departureQueues electra step
      exact .of_kept ⟨(frame_processDepositRequest step).registryGrows,
          activeStep_processDepositRequest step, effectiveKept_depositRequest step⟩
        ⟨(setsSame_processDepositRequest step).setsKept,
          by rw [(processDepositRequest_registry_balances step).1]⟩
        (SamePendingQueue.depositRequest step) (congrArg (·.2.2.1) queues)
        (congrArg (·.2.2.2.1) queues) (registryLifecycle_processDepositRequest step)) depositsOk
  have withdrawnSites : PqConsSites config electra deposited withdrawn 0 :=
    .fold (fun _ _ _ step => by
      have frame := withdrawalRequest_consolidationFrame electra step
      exact .of_kept ⟨(frame_processWithdrawalRequest step).registryGrows,
          activeStep_processWithdrawalRequest step, effectiveKept_withdrawalRequest step⟩
        ⟨(setsSame_processWithdrawalRequest step).setsKept,
          (sameSizes_processWithdrawalRequest step).1⟩
        (SamePendingQueue.withdrawalRequest step) (congrArg Prod.fst frame)
        (congrArg Prod.snd frame) (registryLifecycle_processWithdrawalRequest_atFork step))
      withdrawalsOk
  have consolidatedSites : PqConsSites config electra withdrawn consolidated
      preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat :=
    (PqConsSites.foldCount (fun _ _ _ step => .request electra step) consolidationsOk).mono
      (by rw [Array.length_toList]; exact consolidationRequests_le _)
  have builderSites : PqConsSites config electra consolidated builderDeposited 0 :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) buildersOk
  have builderExitSites : PqConsSites config electra builderDeposited exited 0 :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders step
      exact .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩) exitsOk
  have recordedSites : PqConsSites config electra exited { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } 0 :=
    .of_same rfl rfl rfl rfl ⟨rfl, rfl⟩
  exact (settledSites.trans (depositedSites.trans (withdrawnSites.trans (consolidatedSites.trans
    (builderSites.trans (builderExitSites.trans recordedSites)))))).mono (by omega)

/-- From PQ, a block's consolidation calls trace the consolidation queue and append their entries.

Each call reads the consolidation churn and the epoch of the block's input. -/
private theorem block_cons_pq {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    PqConsSites config (Nat.le_trans (by decide) pq) s t
      preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat := by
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
  have parentSites := parentPayload_cons_pq gloas electra parentedOk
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
  have opsSites : PqConsSites config electra _ opsRun.result 0 :=
    operationsGloas_rel (pqConsSitesLaws (checks := checks) pq electra) opsRun
  obtain ⟨parentCalls, a, parentTrace, parentAppended, parentRates, parentBooked,
    parentCount⟩ := parentSites.calls
  obtain ⟨opCalls, b, opTrace, opAppended, opRates, opBooked, opCount⟩ := opsSites.calls
  -- The header, the execution and the randao keep every validator; the vote is skipped.
  have headLife : RegistryLifecycle run.parented run.result := by
    have header := registryLifecycle_processBlockHeader run.headedOk
    have executed : RegistryLifecycle run.headed run.executed :=
      .of_data (congrArg (·.data) (processBlockExecution_validators (run.executedOk bellatrix)))
    have revealed := registryLifecycle_processRandao run.revealedOk
    rw [StateBeforeOperationsRun.result, run.votedSkipped heze]
    exact header.trans (executed.trans revealed)
  refine ⟨toResult.trans opsSites.kept, inputFrame.trans opsSites.frame, ⟨parentCalls ++ opCalls,
    a ++ b, ?_, ⟨?_, ?_⟩, ?_, (parentBooked.after (headPrefix.trans opsSites.kept)
        (headLife.trans opsSites.life)).append
      (opBooked.before
        (parentSites.life.trans headLife)),
      by rw [List.length_append]; omega⟩,
    parentSites.life.trans (headLife.trans opsSites.life)⟩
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
private theorem step_cons_pq {x y : ForkedBeaconState preset} (step : Step config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The state `y` is at Electra or later.
    (targetElectra : .pectra ≤ y.fork) :
    -- There are calls, and entries `added` and `removed`.
    ∃ (calls : List (IndexedDepartureCall preset config))
      (added removed : List PendingConsolidation),
      -- The calls take the consolidation churn of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (calls.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The queue of `y` is what is left of the queue of `x` and `added`.
      removed ++ (y.state.pendingConsolidations targetElectra).data.toList =
        (x.state.pendingConsolidations electra).data.toList ++ added ∧
      -- The calls are those of the added entries, in order.
      calls.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      -- Each call reads the consolidation churn and the activation exit epoch of `x`.
      (∀ called ∈ calls, getConsolidationChurnLimit config x.state = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch x.state) = .ok called.call.first) ∧
      -- The calls are at most the request limit if the step is a block, and none otherwise.
      calls.length ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
        ((Run.nil (first := x)).snoc step).blockCount ∧
      -- Take a call and its validator `i`.
      ∀ called ∈ calls, ∀ i, called.index = some i →
        -- The call's amount is the effective balance at `y`.
        (∃ v, y.state.validators.data[i]? = some v ∧
          v.effectiveBalance.toNat = called.call.amount.toNat) ∧
        -- The validator has no exit epoch at `x`.
        (∀ v, x.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) ∧
        -- An assigned call epoch is its exit epoch at `y`.
        (called.call.epoch ≠ FAR_FUTURE_EPOCH →
          ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch = called.call.epoch) ∧
        -- The withdrawal delay after the call epoch fits 64 bits.
        called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
    obtain ⟨_, epoched⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · rw [cachedEq] at epoched
      obtain ⟨⟨removed, queue⟩, epoch, balance⟩ := epoch_cons electra epoched
      refine ⟨[], [], removed, ?_, ?_, rfl, by simp, Nat.zero_le _,
        fun _ member => by cases member⟩
      · change DepartureQueueTrace _ _ []
          (run.epoched.earliestConsolidationEpoch electra)
          (run.epoched.consolidationBalanceToConsume electra)
        simp only [epoch, balance]
        exact .nil _ _
      · change removed ++ (run.epoched.pendingConsolidations electra).data.toList = _
        rw [List.append_nil]
        exact queue
    · have kept : run.epoched = writes.apply x.state := same.trans cachedEq
      refine ⟨[], [], [], ?_, ?_, rfl, by simp, Nat.zero_le _,
        fun _ member => by cases member⟩
      · change DepartureQueueTrace _ _ []
          (run.epoched.earliestConsolidationEpoch electra)
          (run.epoched.consolidationBalanceToConsume electra)
        simp only [kept]
        exact .nil _ _
      · change [] ++ (run.epoched.pendingConsolidations electra).data.toList = _
        simp only [kept, List.nil_append, List.append_nil]
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨-, -, ⟨calls, added, trace, appended, rates, booked, count⟩, -⟩ :=
      block_cons_pq pq run.processedOk
    exact ⟨calls, added, [], trace, by rw [List.nil_append]; exact appended.1, appended.2, rates,
      by simp only [Run.blockCount]; omega, booked⟩

/-- **From PQ, a run's consolidation calls book their sources.**

It is `Run.consolidationQueue_pq` with one more fact for each call that names a source `i`.

- Some step of the run books it: `i` has no exit set at the step's input.
  At the step's end, `i` is in the registry with the call's amount as its effective balance.
- Unless the call's epoch is the far future, `i` exits at it at the end of the run.
- The withdrawal delay after the call's epoch fits an epoch.

The calls are at most `MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD` for each block of the run. -/
theorem _root_.EthLib.Consensus.Run.consolidationQueue_pq_booked {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    (cap : Nat)
    -- Every consolidation churn limit that a step of the run reads is at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- There are entries `removed` and `added`, and calls `cons`.
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      -- The queue of `y` is what is left of the queue of `x` and `added`.
      removed ++ (y.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      -- The calls are those of the added entries, in order.
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      -- The calls take the consolidation churn of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (y.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      -- Each call starts after the epoch of `x` and the lookahead.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        cons ∧
      -- Each call reads a churn of at most `cap`.
      (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
      -- The calls are at most the request limit for each block of the tail.
      cons.length ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * tail.blockCount ∧
      -- Take a call and its validator `i`: a step from `a` to `b` books it.
      ∀ called ∈ cons, ∀ i, called.index = some i →
        (∃ (a b : ForkedBeaconState preset) (pre : Run config checks x a)
          (step : Step config checks a b) (rest : Run config checks b y),
          (pre.snoc step).append rest = tail ∧
            -- The call's amount is the effective balance after the step.
            (∃ v, b.state.validators.data[i]? = some v ∧
              v.effectiveBalance.toNat = called.call.amount.toNat) ∧
            -- The validator has no exit epoch before the step.
            ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) ∧
        -- An assigned call epoch is its exit epoch at `y`.
        (called.call.epoch ≠ FAR_FUTURE_EPOCH →
          ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch = called.call.epoch) ∧
        -- The withdrawal delay after the call epoch fits 64 bits.
        called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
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
        (∀ called ∈ cons, called.call.rate.toNat ≤ cap) ∧
        cons.length ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * tail.blockCount ∧
        ∀ called ∈ cons, ∀ i, called.index = some i →
          (∃ (a b : ForkedBeaconState preset) (pre : Run config checks x a)
            (step : Step config checks a b) (rest : Run config checks b y),
            (pre.snoc step).append rest = tail ∧
              (∃ v, b.state.validators.data[i]? = some v ∧
                v.effectiveBalance.toNat = called.call.amount.toNat) ∧
              ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) ∧
          (called.call.epoch ≠ FAR_FUTURE_EPOCH →
            ∃ w, y.state.validators.data[i]? = some w ∧ w.exitEpoch = called.call.epoch) ∧
          called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
    from each tail _ rates
  intro y tail
  induction tail with
  | nil =>
    intro _ _
    exact ⟨[], [], [], by simp, rfl, .nil _ _, by simp [DepartureCallsFrom], by simp,
      by simp [Run.blockCount], fun _ member => by cases member⟩
  | @snoc middle last pre step ih =>
    intro targetElectra rates
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans (Nat.le_trans (show Fork.pectra ≤ Fork.pq by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstRemoved, firstAdded, firstCons, firstQueue, firstIndex, firstTrace, firstFrom,
      firstRates, firstCount, firstBooked⟩ :=
      ih middleElectra (fun step' contained => rates step' (.earlier contained step))
    obtain ⟨lastCons, lastAdded, lastRemoved, lastTrace, lastQueue, lastIndex, lastSites,
      lastCount, lastBooked⟩ := step_cons_pq step middlePq middleElectra targetElectra
    have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    -- The step keeps every assigned exit, since it starts at PQ.
    have stepLife := (Run.nil.snoc step).registryLifecycle_of_pq
      (Nat.le_trans (by decide) middlePq)
    -- The blocks of the run are those of its prefix and of its last step.
    have blocks : (pre.snoc step).blockCount =
        pre.blockCount + ((Run.nil (first := middle)).snoc step).blockCount := by
      cases step <;> rfl
    refine ⟨firstRemoved ++ lastRemoved, firstAdded ++ lastAdded, firstCons ++ lastCons, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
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
    · rw [List.length_append, blocks, Nat.mul_add]
      omega
    · intro called member i named
      rcases List.mem_append.mp member with member | member
      · obtain ⟨⟨a, b, pre', step', rest', split, amount, unset⟩, exit, fits⟩ :=
          firstBooked called member i named
        refine ⟨⟨a, b, pre', step', rest'.snoc step, congrArg (fun r => r.snoc step) split,
          amount, unset⟩, fun far => ?_, fits⟩
        obtain ⟨w, found, same⟩ := exit far
        obtain ⟨later, read, kept⟩ := stepLife.validators i w found
        exact ⟨later, read, (kept.exitEpoch (by rw [same]; exact far)).trans same⟩
      · obtain ⟨amount, unset, exit, fits⟩ := lastBooked called member i named
        exact ⟨⟨middle, last, pre, step, .nil, rfl, amount, unset⟩, exit, fits⟩

/-- **From PQ, a run's consolidation calls tie the queue of pending consolidations to the run.**

Take the entries the run's epochs remove, then the queue at `y`.

They are the queue at `x`, then the entries that the run's consolidation requests append.

Each appended entry names the source of the call at its place.

The calls trace the consolidation queue from `x` to `y`.

Each starts at or after the epoch of `x` plus one plus `MAX_SEED_LOOKAHEAD`.

Each spends at most `cap` an epoch, the bound on the consolidation churn at every step's input. -/
theorem _root_.EthLib.Consensus.Run.consolidationQueue_pq {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    (cap : Nat)
    -- Every consolidation churn limit that a step of the run reads is at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- There are entries `removed` and `added`, and calls `cons`.
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      -- The queue of `y` is what is left of the queue of `x` and `added`.
      removed ++ (y.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      -- The calls are those of the added entries, in order.
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      -- The calls take the consolidation churn of `x` to that of `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (cons.map (·.call))
        (y.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))) ∧
      -- Each call starts after the epoch of `x` and the lookahead.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        cons ∧
      -- Each call reads a churn of at most `cap`.
      ∀ called ∈ cons, called.call.rate.toNat ≤ cap := by
  obtain ⟨removed, added, cons, queue, index, trace, firsts, bounded, -, -⟩ :=
    tail.consolidationQueue_pq_booked pq cap rates
  exact ⟨removed, added, cons, queue, index, trace, firsts, bounded⟩

/-- **From PQ, a step makes a bounded number of consolidation calls.**

A step that is a block makes at most `MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD` of them.

A step that is a slot makes none.

It is the count clause of `Run.consolidationQueue_pq_booked` on a one-step run. -/
theorem _root_.EthLib.Consensus.Step.block_consCalls_le {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    (cap : Nat)
    -- The consolidation churn limit at `x` is at most `cap`.
    (rates : ∀ rate : Gwei, getConsolidationChurnLimit config x.state = .ok rate →
      rate.toNat ≤ cap) :
    -- There are entries `removed` and `added`, and calls `cons`.
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      -- The queue of `y` is what is left of the queue of `x` and `added`.
      removed ++ (y.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          step.chainStep.fork_le)).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      -- The calls are those of the added entries, in order.
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      -- The calls are at most the request limit if the step is a block, and none otherwise.
      cons.length ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
        ((Run.nil (first := x)).snoc step).blockCount := by
  obtain ⟨removed, added, cons, queue, index, -, -, -, count, -⟩ :=
    ((Run.nil (first := x)).snoc step).consolidationQueue_pq_booked pq cap
      fun step' contained rate ok => by
        cases contained with
        | last => exact rates rate ok
        | earlier member => cases member
  exact ⟨removed, added, cons, queue, index, count⟩

end EthLib.Consensus.DirectSafety
