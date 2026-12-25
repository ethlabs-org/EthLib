module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatBlock
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private lemmas that each step keeps the attesting sets.
import all EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# The departure calls of a run from PQ, with the queue of partial withdrawals

From PQ every departure of a step has its call in the exit or the consolidation queue.

The exit calls also append their partial withdrawals, and a block removes due entries.

So one list of exit calls covers the run's departures and ties its queue of partial withdrawals.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From `s` to `t` the registry, activity, attesting sets and consolidation queue are kept.

The exit calls read the exit churn of `s` and append their partial withdrawals. -/
private structure PqExitPartials (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop where
  lifecycle : RegistryLifecycle s t
  kept : SitePrefix s t
  frame : SiteFrame s t
  epoch : t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
  balance : t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
  calls : ∃ calls : List (IndexedDepartureCall preset config),
    DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
      (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
    DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first

private theorem PqExitPartials.of_queues {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (life : RegistryLifecycle s t) (kept : SitePrefix s t)
    (frame : SiteFrame s t)
    (coverage : DepartureCoverage (config := config) s t [])
    (queues : departureQueues electra t = departureQueues electra s) :
    PqExitPartials config electra s t := by
  refine ⟨life, kept, frame, congrArg (·.2.2.1) queues, congrArg (·.2.2.2.1) queues, [], ?_,
    coverage, .of_kept (congrArg (·.2.2.2.2) queues), by simp⟩
  have epoch := congrArg Prod.fst queues
  have balance := congrArg (·.2.1) queues
  change t.earliestExitEpoch electra = s.earliestExitEpoch electra at epoch
  change t.exitBalanceToConsume electra = s.exitBalanceToConsume electra at balance
  rw [epoch, balance]
  exact .nil _ _

private theorem PqExitPartials.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : PqExitPartials config electra s s :=
  .of_queues (.refl s) (.refl s) ⟨SetsKept.refl s, rfl⟩ (.of_data rfl) rfl

/-- The second part's calls read the churn of its input, which the first part keeps. -/
private theorem PqExitPartials.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork}
    (one : PqExitPartials config electra s t) (two : PqExitPartials config electra t u) :
    PqExitPartials config electra s u := by
  obtain ⟨first, firstTrace, firstCoverage, firstAppended, firstRates⟩ := one.calls
  obtain ⟨later, laterTrace, laterCoverage, laterAppended, laterRates⟩ := two.calls
  have churn := (churns_of_prefix (config := config) one.kept one.frame).1
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.kept.active.1]
  refine ⟨one.lifecycle.trans two.lifecycle, one.kept.trans two.kept,
    one.frame.trans two.frame, two.epoch.trans one.epoch, two.balance.trans one.balance,
    first ++ later, ?_, firstCoverage.append_of_effectiveKept laterCoverage one.lifecycle
      two.lifecycle one.kept.effective, firstAppended.append laterAppended, ?_⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact firstRates called member
    · rw [← churn, ← epoch]
      exact laterRates called member

private theorem PqExitPartials.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    PqExitPartials config electra s t := by
  obtain ⟨calls, trace, coverage, appended, read⟩ := slashing_exit_site electra indexable ok
  have frame := slashing_consolidationFrame electra ok
  exact ⟨registryLifecycle_slashValidator ok,
    ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩,
      ⟨(setsSame_slashValidator ok).setsKept, (sameSizes_slashValidator ok).1⟩,
      congrArg (·.1) frame,
    congrArg (·.2.1) frame, calls, trace, coverage, appended,
    fun called member => read called member⟩

private theorem PqExitPartials.exit {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : PqExitPartials config electra s t := by
  obtain ⟨calls, trace, appended, read, coverage⟩ := initiate_exit_site electra ok
  have frame := initiateExit_consolidationFrame electra ok
  exact ⟨registryLifecycle_initiateValidatorExit ok,
    ⟨(frame_initiateValidatorExit ok).registryGrows, activeStep_initiateValidatorExit ok,
      effectiveKept_exit ok⟩,
      ⟨(setsSame_initiateValidatorExit ok).setsKept, (sameSizes_initiateValidatorExit ok).1⟩,
      congrArg (·.1) frame,
    congrArg (·.2.1) frame, calls, trace, .of_accessor indexable coverage, appended,
    fun called member => read called member⟩

/-- If each registry position of `s` fits a 64-bit index, `s` to `t` records its exit calls.

Each registry position of `t` then fits one too. -/
private def IndexedPqExitPartials (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop :=
  s.RegistryIndexable → PqExitPartials config electra s t ∧ t.RegistryIndexable

private theorem IndexedPqExitPartials.of_sites {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (sites : PqExitPartials config electra s t)
    (kept : s.RegistryIndexable → t.RegistryIndexable) : IndexedPqExitPartials config electra s t :=
  fun indexable => ⟨sites, kept indexable⟩

private theorem IndexedPqExitPartials.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : IndexedPqExitPartials config electra s s :=
  .of_sites (.refl s) id

private theorem IndexedPqExitPartials.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} (one : IndexedPqExitPartials config electra s t)
    (two : IndexedPqExitPartials config electra t u) : IndexedPqExitPartials config electra s u :=
  fun indexable =>
    let first := one indexable
    let second := two first.2
    ⟨first.1.trans second.1, second.2⟩

private theorem IndexedPqExitPartials.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    IndexedPqExitPartials config electra s t :=
  fun indexable => ⟨PqExitPartials.slash electra indexable ok,
    (frame_slashValidator ok).registryIndexable indexable⟩

/-- A step that keeps the registry, the slot, the queues and the sets makes no call. -/
private theorem IndexedPqExitPartials.of_same {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (validators : t.validators = s.validators)
    (slot : t.slot = s.slot) (queues : departureQueues electra t = departureQueues electra s)
    (frame : SetsKept s t) : IndexedPqExitPartials config electra s t :=
  .of_sites (.of_queues (.of_data (congrArg (·.data) validators))
      ⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
        ActiveStep.of_validators (congrArg (·.data) validators) slot,
        effectiveKept_data (congrArg (·.data) validators)⟩
      ⟨frame, congrArg (·.data.size) validators⟩ (.of_data (congrArg (·.data) validators)) queues)
    fun indexable => by
      unfold BeaconState.RegistryIndexable
      rw [validators]
      exact indexable

/-- Each step of a fold keeps the relation, so the fold keeps it. -/
private theorem IndexedPqExitPartials.fold {fork : Fork} {α : Type} {electra : .pectra ≤ fork}
    {operation : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, operation s a = .ok t → IndexedPqExitPartials config electra s t)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM operation s = .ok t) :
    IndexedPqExitPartials config electra s t :=
  foldlM_ok_rel (IndexedPqExitPartials config electra) IndexedPqExitPartials.refl
    (fun one two => one.trans two) each ok

/-- From PQ, slashings and exits record calls, and each other operation keeps both queues. -/
private theorem pqExitPartialsLaws {fork : Fork} (pq : .pq ≤ fork) (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks
      (IndexedPqExitPartials config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  let life := (registryLifecycleBlockLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)).toBlockPreRequestLaws
  exact {
    refl := IndexedPqExitPartials.refl
    trans := fun one two => one.trans two
    proposerSlashing := fun ok =>
      IndexedPqExitPartials.slash electra (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (IndexedPqExitPartials config electra) IndexedPqExitPartials.refl
        (fun one two => one.trans two)
        (fun _ _ slashed => IndexedPqExitPartials.slash electra slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok =>
      .of_sites (.of_queues (registryLifecycle_processAttestation ok) (sites.attestation ok)
        ⟨setsKept_processAttestation ok, (sameSizes_processAttestation ok).1⟩
        (.of_data (congrArg (·.data) (processAttestation_registry ok).1))
        (attestation_departureQueues electra ok)) (frame_processAttestation ok).registryIndexable
    -- From Heze a block holds no deposit.
    deposit := fun {_ _ before} _ =>
      absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
    initiateValidatorExit := fun ok indexable =>
      ⟨PqExitPartials.exit electra indexable ok,
        (frame_initiateValidatorExit ok).registryIndexable indexable⟩
    setValidatorAt := fun found written bls credentials =>
      .of_sites (.of_queues (life.setValidatorAt found written bls credentials)
        (sites.setValidatorAt found written bls credentials)
        ⟨by obtain ⟨_, rfl⟩ := setValidatorAt_ok written; exact ⟨rfl, rfl⟩,
          (sameSizes_setValidatorAt written).1⟩
        (.setValidatorAt found written (by rw [credentials]))
        (departureQueues_setValidatorAt electra written))
        fun indexable => (sameSizes_setValidatorAt written).1.trans_le indexable }

private theorem IndexedPqExitPartials.depositRequest {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    IndexedPqExitPartials config electra s t := by
  have validators := (processDepositRequest_registry_balances ok).1
  exact .of_sites (.of_queues (registryLifecycle_processDepositRequest ok)
      ⟨(frame_processDepositRequest ok).registryGrows, activeStep_processDepositRequest ok,
        effectiveKept_depositRequest ok⟩
      ⟨(setsSame_processDepositRequest ok).setsKept, by rw [validators]⟩
      (.of_data (congrArg (·.data) validators))
      (depositRequest_departureQueues electra ok))
    fun indexable => by
      unfold BeaconState.RegistryIndexable
      rw [validators]
      exact indexable

private theorem IndexedPqExitPartials.withdrawalRequest {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    IndexedPqExitPartials config electra s t := fun indexable => by
  obtain ⟨calls, trace, coverage, appended, read⟩ :=
    withdrawal_request_exit_site electra indexable ok
  have frame := withdrawalRequest_consolidationFrame electra ok
  exact ⟨⟨registryLifecycle_processWithdrawalRequest_atFork ok,
    ⟨(frame_processWithdrawalRequest ok).registryGrows, activeStep_processWithdrawalRequest ok,
      effectiveKept_withdrawalRequest ok⟩,
    ⟨(setsSame_processWithdrawalRequest ok).setsKept, (sameSizes_processWithdrawalRequest ok).1⟩,
    congrArg Prod.fst frame, congrArg Prod.snd frame, calls, trace, coverage, appended,
    fun called member => read called member⟩,
    (sameSizes_processWithdrawalRequest ok).1.trans_le indexable⟩

private theorem parentPayload_partials_calls_pq {fork : Fork}
    -- The fork is Gloas or later, and Electra or later.
    (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork) {s parented : BeaconState preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    {body : BeaconBlockBody preset fork} (indexable : s.RegistryIndexable)
    -- The parent payload of the body takes `s` to `parented`.
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    -- The payload makes a list of exit calls and a list of consolidation calls.
    ∃ exits cons : List (IndexedDepartureCall preset config),
      -- The registry keeps each validator at its index, with its assigned epochs.
      RegistryLifecycle s parented ∧
      -- The calls cover each exit epoch that the payload assigns.
      DepartureCoverage s parented (exits ++ cons) ∧
      -- The exit calls append their entries to the queue of partial withdrawals.
      PartialsAppended electra s parented exits ∧
      -- The exit calls trace the exit queue from `s` to `parented`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (exits.map (·.call)) (parented.earliestExitEpoch electra)
        (parented.exitBalanceToConsume electra) ∧
      -- The consolidation calls trace the consolidation queue from `s` to `parented`.
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (cons.map (·.call))
        (parented.earliestConsolidationEpoch electra)
        (parented.consolidationBalanceToConsume electra) ∧
      -- The rate of each exit call is the exit churn limit of `s`.
      (∀ called ∈ exits, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- Its first epoch is the activation exit epoch of the current epoch.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first) ∧
      -- The rate of each consolidation call is the consolidation churn limit of `s`.
      (∀ called ∈ cons, getConsolidationChurnLimit config s = .ok called.call.rate) := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, withdrawn, consolidated, builderDeposited, exited,
      registered, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, registeredOk, -, rfl⟩
  -- An empty parent runs no request.
  · exact ⟨[], [], .refl _, .of_data rfl, .of_kept rfl, .nil _ _, .nil _ _, by simp, by simp⟩
  -- The payment, the deposit requests and the withdrawal requests.
  have settledSites : IndexedPqExitPartials config electra s settled := by
    obtain ⟨kept, validators, queues⟩ := settle_sitePrefix electra settledOk
    exact .of_same electra validators kept.active.1 queues
      (by rw [settleParentPayment_eq settledOk]; exact ⟨rfl, rfl⟩)
  have depositedSites : IndexedPqExitPartials config electra settled deposited :=
    .fold (fun _ _ _ step => .depositRequest electra step) depositsOk
  have withdrawnSites : IndexedPqExitPartials config electra deposited withdrawn :=
    .fold (fun _ _ _ step => .withdrawalRequest electra step) withdrawalsOk
  obtain ⟨first, withdrawnIndexable⟩ :=
    (settledSites.trans (depositedSites.trans withdrawnSites)) indexable
  -- The consolidation requests, which keep the exit queue.
  obtain ⟨cons, consTrace, consCoverage, consRates⟩ :=
    consolidationRequests_calls electra withdrawnIndexable consolidationsOk
  have consPrefix : SitePrefix withdrawn consolidated :=
    SitePrefix.fold (fun _ _ _ step => ⟨(frame_processConsolidationRequest step).registryGrows,
      activeStep_processConsolidationRequest step, effectiveKept_consolidationRequest step⟩)
      consolidationsOk
  have consFrame : SiteFrame withdrawn consolidated :=
    foldlM_ok_rel (fun (a b : BeaconState preset fork) => SiteFrame a b)
      (fun a => ⟨SetsKept.refl a, rfl⟩) (fun one two => one.trans two)
      (fun _ _ _ step => ⟨(setsSame_processConsolidationRequest step).setsKept,
        (sameSizes_processConsolidationRequest step).1⟩) consolidationsOk
  have consLife : RegistryLifecycle withdrawn consolidated := RegistryLifecycle.foldlM
    (fun _ _ _ step => registryLifecycle_processConsolidationRequest step) consolidationsOk
  have consExit : (consolidated.earliestExitEpoch electra, consolidated.exitBalanceToConsume
      electra) = (withdrawn.earliestExitEpoch electra, withdrawn.exitBalanceToConsume electra) :=
    foldlM_ok_rel (fun (a b : BeaconState preset fork) =>
        (b.earliestExitEpoch electra, b.exitBalanceToConsume electra) =
          (a.earliestExitEpoch electra, a.exitBalanceToConsume electra))
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step =>
        let frame := consolidationRequest_exitFrame electra step
        Prod.ext frame.1 frame.2.1) consolidationsOk
  have consIndexable : consolidated.RegistryIndexable :=
    foldlM_ok_invariant BeaconState.RegistryIndexable
      (fun _ _ _ bound step => (sameSizes_processConsolidationRequest step).1.trans_le bound)
      withdrawnIndexable consolidationsOk
  -- The builder requests and the payload record.
  have builderSites : IndexedPqExitPartials config electra consolidated builderDeposited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
      exact .of_same electra rfl rfl rfl ⟨rfl, rfl⟩) buildersOk
  have builderExitSites : IndexedPqExitPartials config electra builderDeposited exited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders step
      exact .of_same electra rfl rfl rfl ⟨rfl, rfl⟩) exitsOk
  -- A late registration writes one balance and the queue of pending deposits.
  have registeredSites : IndexedPqExitPartials config electra exited registered :=
    processParentPqRegistrations_of (IndexedPqExitPartials config electra) .refl
      (fun one two => one.trans two)
      (fun _ _ _ => .of_same electra rfl rfl rfl ⟨rfl, rfl⟩)
      (fun run => by
        obtain ⟨_, _, _, rfl, -⟩ := run.after_eq
        exact .of_same electra rfl rfl rfl ⟨rfl, rfl⟩) registeredOk
  have recordedSites : IndexedPqExitPartials config electra registered { registered with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } :=
    .of_same electra rfl rfl rfl ⟨rfl, rfl⟩
  obtain ⟨second, -⟩ := (builderSites.trans (builderExitSites.trans
    (registeredSites.trans recordedSites))) consIndexable
  obtain ⟨early, earlyTrace, earlyCoverage, earlyAppended, earlyRates⟩ := first.calls
  obtain ⟨late, lateTrace, lateCoverage, lateAppended, lateRates⟩ := second.calls
  have consPartials : (consolidated.pendingPartialWithdrawals electra).data =
      (withdrawn.pendingPartialWithdrawals electra).data :=
    foldlM_ok_rel (fun (a b : BeaconState preset fork) =>
        (b.pendingPartialWithdrawals electra).data = (a.pendingPartialWithdrawals electra).data)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step => (consolidationRequest_exitFrame electra step).2.2) consolidationsOk
  have toConsolidated := first.kept.trans consPrefix
  refine ⟨early ++ late, cons, first.lifecycle.trans (consLife.trans second.lifecycle), ?_,
    (earlyAppended.kept_right consPartials).append lateAppended, ?_, ?_, ?_, ?_⟩
  · refine ((earlyCoverage.append_of_effectiveKept consCoverage first.lifecycle consLife
      first.kept.effective).append_of_effectiveKept lateCoverage
      (first.lifecycle.trans consLife) second.lifecycle toConsolidated.effective).of_subset ?_
    intro called member
    simp only [List.mem_append] at member ⊢
    tauto
  · obtain ⟨consEpoch, consBalance⟩ := Prod.mk.inj consExit
    rw [consEpoch, consBalance] at lateTrace
    simpa only [List.map_append] using earlyTrace.append lateTrace
  · rw [second.epoch, second.balance, ← first.epoch, ← first.balance]
    exact consTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact earlyRates called member
    · have epoch : getCurrentEpoch consolidated = getCurrentEpoch s := by
        simp only [getCurrentEpoch, toConsolidated.active.1]
      rw [← (churns_of_prefix (config := config) toConsolidated
        (first.frame.trans consFrame)).1, ← epoch]
      exact lateRates called member
  · intro called member
    rw [← (churns_of_prefix (config := config) first.kept first.frame).2]
    exact consRates called member


/-- From PQ, a block traces both departure queues with calls at the churn of its input.

Every exit goes through the exit queue.

Its exit calls append their partial withdrawals, and its withdrawals remove due entries. -/
private theorem block_departures_partials_pq {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    -- Each position of the registry of `s` fits a 64-bit validator index.
    {block : BeaconBlock preset fork} (indexable : s.RegistryIndexable)
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- The block makes a list of exit calls and a list of consolidation calls.
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      -- The calls cover each exit epoch that the block assigns.
      DepartureCoverage s t (exits ++ consolidations) ∧
      -- The exit calls trace the exit queue from `s` to `t`.
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      -- The consolidation calls trace the consolidation queue from `s` to `t`.
      DepartureQueueTrace (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (s.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (t.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      -- The rate of each exit call is the exit churn limit of `s`.
      (∀ called ∈ exits, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- Its first epoch is the activation exit epoch of the current epoch.
        computeActivationExitEpoch preset (getCurrentEpoch s) = .ok called.call.first) ∧
      -- The rate of each consolidation call is the consolidation churn limit of `s`.
      (∀ called ∈ consolidations, getConsolidationChurnLimit config s = .ok called.call.rate) ∧
      -- The block removes some entries from the queue of partial withdrawals.
      ∃ removed : List PendingPartialWithdrawal,
        -- The removed entries, then the queue of `t`, are the queue of `s`, then the new entries.
        removed ++ (t.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList =
          (s.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
            exits.filterMap (·.entry) ∧
        -- Each removed entry is withdrawable by the epoch of `s`.
        (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch s) ∧
        -- Take the state after the parent payload, and then the state after the block header.
        ∀ (parented headed : BeaconState preset fork),
          processParentExecutionPayload config checks s (Nat.le_trans (by decide) pq)
            block.body = .ok parented →
          processBlockHeader parented block = .ok headed → ∀ v : ValidatorIndex,
            -- The queued withdrawals pay each validator at most the amounts of its removed entries.
            queuePaidOf headed v ≤
              ((removed.filter (·.validatorIndex = v)).map (·.amount.toNat)).sum := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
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
  obtain ⟨parentExits, cons, parentLife, parentCoverage, parentAppended, parentExitTrace,
    parentConsTrace, parentExitRates, parentConsRates⟩ :=
    parentPayload_partials_calls_pq gloas electra indexable parentedOk
  have parentPrefix := parentPayload_sitePrefix parentedOk
  have headPrefix := blockHead_sitePrefix (Nat.le_trans (by decide) electra) run
  obtain ⟨headData, headQueues⟩ := blockHead_queues electra run
  have resultIndexable : run.result.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headData, (effectiveKept_parentPayload parentedOk).2]
    exact indexable
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas operated
  obtain ⟨opsSites, -⟩ :=
    operationsGloas_rel (pqExitPartialsLaws (checks := checks) pq electra) opsRun resultIndexable
  obtain ⟨opExits, opTrace, opCoverage, opAppended, opRates⟩ := opsSites.calls
  -- The head keeps both queue epochs and balances, so the parent and the operations chain.
  have headKept : run.result.earliestExitEpoch electra = run.parented.earliestExitEpoch electra ∧
      run.result.exitBalanceToConsume electra = run.parented.exitBalanceToConsume electra ∧
      run.result.earliestConsolidationEpoch electra =
        run.parented.earliestConsolidationEpoch electra ∧
      run.result.consolidationBalanceToConsume electra =
        run.parented.consolidationBalanceToConsume electra := by
    rcases headQueues with ⟨-, _, -, frame⟩ | ⟨_, -, frame⟩ <;>
    exact ⟨congrArg Prod.fst frame, congrArg (·.2.1) frame, congrArg (·.2.2.1) frame,
      congrArg (·.2.2.2.1) frame⟩
  have opLife : RegistryLifecycle run.parented opsRun.result :=
    (RegistryLifecycle.of_data (congrArg (·.data) headData)).trans opsSites.lifecycle
  -- The operations read the churn of their input, which is that of the block's input.
  have inputFrame : SiteFrame s run.result :=
    ⟨inputSets, by rw [headData, (effectiveKept_parentPayload parentedOk).2]⟩
  have churn := (churns_of_prefix (config := config) (parentPrefix.trans headPrefix)
    inputFrame).1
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
  refine ⟨parentExits ++ opExits, cons, ?_, ?_, ?_, ?_, parentConsRates,
    (run.parented.pendingPartialWithdrawals electra).data.toList.take count, ?_, due,
    fun parented headed parentOk headerOk v => ?_⟩
  · refine (parentCoverage.append_of_effectiveKept
      (opCoverage.of_eq_data (congrArg (·.data) headData.symm) rfl) parentLife opLife
      parentPrefix.effective).of_subset ?_
    intro called member
    simp only [List.mem_append] at member ⊢
    tauto
  · rw [headKept.1, headKept.2.1] at opTrace
    rw [List.map_append]
    exact parentExitTrace.append opTrace
  · rw [opsSites.epoch, opsSites.balance, headKept.2.2.1, headKept.2.2.2]
    exact parentConsTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact parentExitRates called member
    · have epoch : getCurrentEpoch run.result = getCurrentEpoch s := by
        simp only [getCurrentEpoch, (parentPrefix.trans headPrefix).active.1]
      rw [← churn, ← epoch]
      exact opRates called member
  · change (opsRun.result.pendingPartialWithdrawals electra).data.toList = _ at opAppended
    rw [opAppended, resultQueue, ← List.append_assoc, List.take_append_drop, parentAppended,
      List.filterMap_append, List.append_assoc]
  · obtain rfl := Except.ok.inj (parentOk.symm.trans parentedOk)
    obtain rfl := Except.ok.inj (headerOk.symm.trans run.headedOk)
    exact paid v

/-- From Electra, at every fork, an epoch's exit calls cover its exits and trace the exit queue.

They append their partial withdrawals and read the exit churn of the epoch's input. -/
private theorem epoch_departures_partials {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later, and each registry position of `s` fits a 64-bit index.
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable)
    -- The epoch processing takes `s` to `t`.
    (ok : processEpoch config checks s = .ok t) :
    -- The epoch makes a list of exit calls.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- They cover each exit it assigns, and append their entries to the partial withdrawals.
      DepartureCoverage s t calls ∧ PartialsAppended electra s t calls ∧
      -- They trace the exit queue from `s` to `t`.
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
      -- The earliest consolidation epoch stays.
      t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra ∧
      -- The consolidation balance left stays.
      t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra ∧
      -- The rate of each call is the exit churn limit of `s`.
      ∀ called ∈ calls, exitChurnLimitAtFork config s = .ok called.call.rate ∧
        -- Its first epoch is the activation exit epoch of the current epoch.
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
  -- The stages after it keep both queues and assign no exit to an existing validator.
  have tailKept : departureQueues electra t = departureQueues electra registered ∧
      DepartureCoverage (config := config) registered t [] ∧ RegistryLifecycle registered t := by
    apply tail.transport (fun a b => departureQueues electra b = departureQueues electra a ∧
        DepartureCoverage (config := config) a b [] ∧ RegistryLifecycle a b)
      (fun _ => ⟨rfl, .of_data rfl, .refl _⟩)
      (by
        intro _ _ _ one two
        exact ⟨two.1.trans one.1, one.2.1.suffix_of_empty two.2.1 one.2.2 two.2.2,
          one.2.2.trans two.2.2⟩)
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have other : k ≠ .registry := by
      rintro rfl
      simp [EpochStage.middleStages, EpochStage.tailStages] at member
    exact ⟨epochStage_departureQueues electra edge other, epochStage_coverage edge other⟩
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
  obtain ⟨calls, queued, covered, appended, sites⟩ := exit_sites_fold_invariant electra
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
  have registryLife : RegistryLifecycle rewarded registered := by
    by_cases pq : Fork.pq ≤ fork
    · exact registryLifecycle_processRegistryUpdates_of_pq pq entriesOk
    · exact registryLifecycle_processRegistryUpdates (Nat.lt_of_not_le pq) entriesOk
  -- The registry pass reads the exit churn of the epoch's input.
  have toRewarded : SitePrefix s rewarded :=
    ⟨Nat.le_of_eq (congrArg (·.data.size) headKept.2.1).symm,
      ActiveStep.of_validators (congrArg (·.data) headKept.2.1) headKept.1,
      effectiveKept_data (congrArg (·.data) headKept.2.1)⟩
  have frameRewarded : SiteFrame s rewarded :=
    ⟨headKept.2.2.2, congrArg (·.data.size) headKept.2.1⟩
  refine ⟨calls, ?_, (appended.kept_left (congrArg (fun q => q.2.2.2.2) headKept.2.2.1)).kept_right
    (congrArg (fun q => q.2.2.2.2) tailKept.1), ?_, ?_, ?_, fun called member => ?_⟩
  · intro i old next a b
    apply covered.suffix_of_empty tailKept.2.1 registryLife tailKept.2.2 i old next _ b
    simpa only [headKept.2.1] using a
  · have firstEpoch := congrArg Prod.fst headKept.2.2.1
    have firstBalance := congrArg (fun q => q.2.1) headKept.2.2.1
    have lastEpoch := congrArg Prod.fst tailKept.1
    have lastBalance := congrArg (fun q => q.2.1) tailKept.1
    change rewarded.earliestExitEpoch electra = s.earliestExitEpoch electra at firstEpoch
    change rewarded.exitBalanceToConsume electra = s.exitBalanceToConsume electra at firstBalance
    change t.earliestExitEpoch electra = registered.earliestExitEpoch electra at lastEpoch
    change t.exitBalanceToConsume electra = registered.exitBalanceToConsume electra at lastBalance
    rw [firstEpoch, firstBalance] at queued
    rw [lastEpoch, lastBalance]
    exact queued
  · exact congrArg (fun q => q.1) (epoch_consolidationFrame electra ok)
  · exact congrArg (fun q => q.2.1) (epoch_consolidationFrame electra ok)
  · obtain ⟨site, kept, slot, held, rate, first⟩ := sites called member
    have total := total_of_sitePrefix (toRewarded.trans kept) (frameRewarded.trans held.2)
    refine ⟨?_, ?_⟩
    · rw [← rate]
      simp only [exitChurnLimitAtFork, getExitChurnLimit, getActivationExitChurnLimit,
        getBalanceChurnLimit, total]
    · have epoch : getCurrentEpoch site = getCurrentEpoch s := by
        simp only [getCurrentEpoch, slot, headKept.1]
      rwa [epoch] at first

/-! ## The departure calls of a run from PQ -/

/-- A step's departures are covered by any calls that cover its newly assigned exits. -/
private theorem charges_of_covers {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {calls : List (IndexedDepartureCall preset config)}
    (covered : PqCoverage (getCurrentEpoch y.state).toNat x.state y.state calls) :
    ChargesCovered step.departureCharges calls (getCurrentEpoch y.state).toNat := by
  intro charge member
  obtain ⟨⟨old, i⟩, before, produced⟩ := List.mem_filterMap.mp member
  have found : x.state.validators.data[i]? = some old := by
    simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
  dsimp only at produced
  split at produced
  · cases produced
  · rename_i next after
    split at produced
    · rename_i assigned
      have conditions : old.exitEpoch = FAR_FUTURE_EPOCH ∧
          next.exitEpoch ≠ FAR_FUTURE_EPOCH := by simpa using assigned
      cases Option.some.inj produced
      rcases covered i old next found after conditions.1 conditions.2 with
        ⟨called, present, index, epoch, amount⟩ | low
      · exact .inl ⟨called, present, index, congrArg UInt64.toNat epoch,
          congrArg UInt64.toNat amount⟩
      · exact .inr ⟨low.1, congrArg UInt64.toNat low.2⟩
    · cases produced

/-- From PQ, a step's calls cover its departures and trace both queues.

The exit calls append their partial withdrawals, and the step removes entries due by its epoch. -/
private theorem step_departures_partials_pq {x y : ForkedBeaconState preset}
    -- The step starts at `x`, at PQ or later, and so at Electra or later.
    (step : Step config checks x y) (pq : .pq ≤ x.fork) (electra : .pectra ≤ x.fork)
    -- The state `y` is at Electra or later, and the registry positions of `x` fit 64 bits.
    (targetElectra : .pectra ≤ y.fork) (indexable : x.state.RegistryIndexable) :
    -- The step makes exit calls and consolidation calls, and removes partial withdrawals.
    ∃ (exits consolidations : List (IndexedDepartureCall preset config))
      (removed : List PendingPartialWithdrawal),
      -- Each departure charge of the step has a call, or its exit is the Izar fork epoch.
      ChargesCovered step.departureCharges (exits ++ consolidations)
        (getCurrentEpoch y.state).toNat ∧
      -- The exit calls trace the exit queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls trace the consolidation queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The rate of each exit call is the exit churn limit of `x`.
      (∀ called ∈ exits, exitChurnLimitAtFork config x.state = .ok called.call.rate ∧
        -- Its first epoch is the activation exit epoch of the current epoch.
        computeActivationExitEpoch preset (getCurrentEpoch x.state) = .ok called.call.first) ∧
      -- The rate of each consolidation call is the consolidation churn limit of `x`.
      (∀ called ∈ consolidations,
        getConsolidationChurnLimit config x.state = .ok called.call.rate) ∧
      -- The removed entries, then the queue of `y`, are the queue of `x`, then the new entries.
      removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++ exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the epoch of `x`.
      ∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch x.state := by
  have later := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
    obtain ⟨_, epoched⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · rw [cachedEq] at epoched
      have cachedIndexable : (writes.apply x.state).RegistryIndexable := indexable
      obtain ⟨exits, covered, appended, exitTrace, consEpoch, consBalance, exitRates⟩ :=
        epoch_departures_partials electra cachedIndexable epoched
      refine ⟨exits, [], [], charges_of_covers _ ((PqCoverage.of_coverage covered _).mono
        (Nat.le_refl _) (fun _ member => List.mem_append_left _ member)), exitTrace, ?_,
        exitRates, by simp, by rw [List.nil_append]; exact appended, by simp⟩
      change DepartureQueueTrace _ _ [] (run.epoched.earliestConsolidationEpoch electra)
        (run.epoched.consolidationBalanceToConsume electra)
      rw [consEpoch, consBalance]
      exact .nil _ _
    · have kept : run.epoched = writes.apply x.state := same.trans cachedEq
      refine ⟨[], [], [], ?_, ?_, ?_, by simp, by simp, ?_, by simp⟩
      · intro charge member
        obtain ⟨⟨old, i⟩, before, produced⟩ := List.mem_filterMap.mp member
        have found : x.state.validators.data[i]? = some old := by
          simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
        dsimp only at produced
        split at produced
        · cases produced
        · rename_i next after
          change run.epoched.validators.data[i]? = some next at after
          simp only [kept] at after
          rw [found] at after
          cases after
          simp at produced
      · change DepartureQueueTrace _ _ [] (run.epoched.earliestExitEpoch electra)
          (run.epoched.exitBalanceToConsume electra)
        simp only [kept]
        exact .nil _ _
      · change DepartureQueueTrace _ _ [] (run.epoched.earliestConsolidationEpoch electra)
          (run.epoched.consolidationBalanceToConsume electra)
        simp only [kept]
        exact .nil _ _
      · change [] ++ (run.epoched.pendingPartialWithdrawals electra).data.toList = _
        simp only [kept, List.nil_append, List.filterMap_nil, List.append_nil]
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨exits, consolidations, covered, exitTrace, consTrace, exitRates, consRates,
      removed, queue, removedDue, -⟩ := block_departures_partials_pq pq indexable run.processedOk
    exact ⟨exits, consolidations, removed,
      charges_of_covers _ (PqCoverage.of_coverage covered _), exitTrace, consTrace, exitRates,
      consRates, queue, removedDue⟩

/-- From PQ, a run's calls cover its departures and trace both queues.

Its exit calls append their partial withdrawals, and its blocks remove entries due by its end. -/
private theorem run_departures_partials_pq {x y : ForkedBeaconState preset}
    -- The run starts at `x`, at PQ or later, and so at Electra or later.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (electra : .pectra ≤ x.fork)
    -- The state `y` is at Electra or later.
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    -- Each step of the run starts with registry positions that fit 64 bits.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each step of the run starts with an exit churn limit of at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- Each step of the run starts with a consolidation churn limit of at most `cap`.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- The run makes exit calls and consolidation calls, and removes partial withdrawals.
    ∃ (exits consolidations : List (IndexedDepartureCall preset config))
      (removed : List PendingPartialWithdrawal),
      -- Each departure charge of the run has a call, or its exit is the Izar fork epoch.
      ChargesCovered tail.departureCharges (exits ++ consolidations)
        (getCurrentEpoch y.state).toNat ∧
      -- The exit calls trace the exit queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls trace the consolidation queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- The rate of each exit call is at most `exitCap`.
      (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
      -- Each exit call starts later than the epoch of `x` plus the largest seed lookahead.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        exits ∧
      -- The rate of each consolidation call is at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- The removed entries, then the queue of `y`, are the queue of `x`, then the new entries.
      removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++ exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the epoch of `y`.
      ∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch y.state := by
  induction tail with
  | nil =>
    exact ⟨[], [], [], by simp [ChargesCovered, Run.departureCharges], .nil _ _, .nil _ _,
      by simp, by simp [DepartureCallsFrom], by simp, by simp, by simp⟩
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstExits, firstCons, firstRemoved, firstCovered, firstExitTrace, firstConsTrace,
      firstExitRates, firstFrom, firstConsRates, firstQueue, firstDue⟩ :=
      ih middleElectra (fun step' contained => indexable step' (.earlier contained step))
        (fun step' contained => exitRates step' (.earlier contained step))
        (fun step' contained => rates step' (.earlier contained step))
    obtain ⟨lastExits, lastCons, lastRemoved, lastCovered, lastExitTrace, lastConsTrace,
      lastExitSites, lastConsSites, lastQueue, lastDue⟩ :=
      step_departures_partials_pq step middlePq middleElectra targetElectra
        (indexable step (.last pre step))
    have toLast := step.chainStep.currentEpoch_le
    refine ⟨firstExits ++ lastExits, firstCons ++ lastCons, firstRemoved ++ lastRemoved,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro charge member
      rcases List.mem_append.mp member with earlier | latest
      · refine (firstCovered.mono ?_ (UInt64.le_iff_toNat_le.mp toLast)) charge earlier
        intro a present
        simp only [List.mem_append] at present ⊢
        tauto
      · refine (lastCovered.mono ?_ (Nat.le_refl _)) charge latest
        intro a present
        simp only [List.mem_append] at present ⊢
        tauto
    · simpa only [List.map_append] using firstExitTrace.append lastExitTrace
    · simpa only [List.map_append] using firstConsTrace.append lastConsTrace
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstExitRates called member
      · exact exitRates step (.last pre step) _ (lastExitSites called member).1
    · have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstFrom called member
      · have bound := (computeActivationExitEpoch_ok_iff.mp (lastExitSites called member).2).2
        omega
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstConsRates called member
      · exact rates step (.last pre step) _ (lastConsSites called member)
    · rw [List.append_assoc, lastQueue, ← List.append_assoc, firstQueue, List.filterMap_append,
        List.append_assoc]
    · intro entry member
      rcases List.mem_append.mp member with member | member
      · exact UInt64.le_trans (firstDue entry member) toLast
      · exact UInt64.le_trans (lastDue entry member) toLast

end EthLib.Consensus.DirectSafety
