module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private lemmas that each step keeps the attester records.
import all EthLib.Consensus.Proofs.Transition.Invariants
-- The proofs use the private lemma that a late registration keeps the lifecycle.
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# The departure queues of a PQ block

From PQ a block calls the exit queue for slashings, voluntary exits and requests of its parent.

It calls the consolidation queue only in the consolidation requests of its parent payload.

A block keeps the attester records, so each of these calls reads the churn of the block's input.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A prefix that keeps the attester records keeps the total active balance, at every fork. -/
private theorem total_of_prefix {fork : Fork} {s u : BeaconState preset fork}
    (kept : SitePrefix s u) (records : u.attesterRecords = s.attesterRecords) :
    getTotalActiveBalance u = getTotalActiveBalance s := by
  have epoch : getCurrentEpoch u = getCurrentEpoch s := by
    simp only [getCurrentEpoch, kept.active.1]
  refine total_active_congr_atFork ?_ epoch kept.effective (fun _ pq => congrFun records pq)
  -- The active-index test is ordinary activity at every fork.
  intro other le position
  have same :=
    kept.active.2 other (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch s)) position
  simp only [isActiveAt] at same
  simpa only [isActiveAtFork, isActiveValidatorAtFork] using same

/-- Such a prefix keeps the exit churn and the consolidation churn. -/
private theorem churns_of_prefix {fork : Fork} {s u : BeaconState preset fork}
    (kept : SitePrefix s u) (records : u.attesterRecords = s.attesterRecords) :
    exitChurnLimit config u = exitChurnLimit config s ∧
      getConsolidationChurnLimit config u = getConsolidationChurnLimit config s := by
  have total := total_of_prefix kept records
  exact ⟨by simp only [exitChurnLimit, getExitChurnLimit, getActivationExitChurnLimit,
      getBalanceChurnLimit, total],
    by simp only [getConsolidationChurnLimit, getActivationExitChurnLimit, getBalanceChurnLimit,
      total]⟩

/-- Coverage holds for any list that contains the calls. -/
private theorem DepartureCoverage.of_subset {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {calls more : List (IndexedDepartureCall preset config)}
    (covered : DepartureCoverage s t calls) (sub : calls ⊆ more) : DepartureCoverage s t more := by
  intro i old next before after unset assigned
  obtain ⟨called, member, paired⟩ := covered i old next before after unset assigned
  exact ⟨called, sub member, paired⟩

/-- From `s` to `t` the registry, activity, attester records and consolidation queue are kept.

The exit calls read the exit churn of `s`. -/
private structure PqExitSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop where
  lifecycle : RegistryLifecycle s t
  kept : SitePrefix s t
  records : t.attesterRecords = s.attesterRecords
  epoch : t.earliestConsolidationEpoch electra = s.earliestConsolidationEpoch electra
  balance : t.consolidationBalanceToConsume electra = s.consolidationBalanceToConsume electra
  calls : ∃ calls : List (IndexedDepartureCall preset config),
    DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
      (calls.map (·.call)) (t.earliestExitEpoch electra) (t.exitBalanceToConsume electra) ∧
    DepartureCoverage s t calls ∧ ∀ called ∈ calls, exitChurnLimit config s = .ok called.call.rate

private theorem PqExitSites.of_queues {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (life : RegistryLifecycle s t) (kept : SitePrefix s t)
    (records : t.attesterRecords = s.attesterRecords)
    (coverage : DepartureCoverage (config := config) s t [])
    (queues : departureQueues electra t = departureQueues electra s) :
    PqExitSites config electra s t := by
  refine ⟨life, kept, records, congrArg (·.2.2.1) queues, congrArg (·.2.2.2.1) queues, [], ?_,
    coverage, by simp⟩
  have epoch := congrArg Prod.fst queues
  have balance := congrArg (·.2.1) queues
  change t.earliestExitEpoch electra = s.earliestExitEpoch electra at epoch
  change t.exitBalanceToConsume electra = s.exitBalanceToConsume electra at balance
  rw [epoch, balance]
  exact .nil _ _

private theorem PqExitSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : PqExitSites config electra s s :=
  .of_queues (.refl s) (.refl s) rfl (.of_data rfl) rfl

/-- The second part's calls read the churn of its input, which the first part keeps. -/
private theorem PqExitSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork}
    (one : PqExitSites config electra s t) (two : PqExitSites config electra t u) :
    PqExitSites config electra s u := by
  obtain ⟨first, firstTrace, firstCoverage, firstRates⟩ := one.calls
  obtain ⟨later, laterTrace, laterCoverage, laterRates⟩ := two.calls
  have churn := (churns_of_prefix (config := config) one.kept one.records).1
  refine ⟨one.lifecycle.trans two.lifecycle, one.kept.trans two.kept,
    two.records.trans one.records, two.epoch.trans one.epoch, two.balance.trans one.balance,
    first ++ later, ?_, firstCoverage.append_of_effectiveKept laterCoverage one.lifecycle
      two.lifecycle one.kept.effective, ?_⟩
  · simpa only [List.map_append] using firstTrace.append laterTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact firstRates called member
    · rw [← churn]
      exact laterRates called member

private theorem PqExitSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable) {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    PqExitSites config electra s t := by
  obtain ⟨calls, trace, coverage, -, read⟩ := slashing_exit_site electra indexable ok
  have frame := slashing_consolidationFrame electra ok
  exact ⟨registryLifecycle_slashValidator ok,
    ⟨(frame_slashValidator ok).registryGrows, activeStep_slashValidator ok,
      effectiveKept_slash ok⟩, records_slashValidator ok, congrArg (·.1) frame,
    congrArg (·.2.1) frame, calls, trace, coverage, fun called member => (read called member).1⟩

private theorem PqExitSites.exit {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (indexable : s.RegistryIndexable) {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : PqExitSites config electra s t := by
  obtain ⟨calls, trace, -, read, coverage⟩ := initiate_exit_site electra ok
  have frame := initiateExit_consolidationFrame electra ok
  exact ⟨registryLifecycle_initiateValidatorExit ok,
    ⟨(frame_initiateValidatorExit ok).registryGrows, activeStep_initiateValidatorExit ok,
      effectiveKept_exit ok⟩, records_initiateValidatorExit ok, congrArg (·.1) frame,
    congrArg (·.2.1) frame, calls, trace, .of_accessor indexable coverage,
    fun called member => (read called member).1⟩

/-- If each registry position of `s` fits a 64-bit index, `s` to `t` records its exit calls.

Each registry position of `t` then fits one too. -/
private def IndexedPqExitSites (config : Config) {fork : Fork} (electra : .pectra ≤ fork)
    (s t : BeaconState preset fork) : Prop :=
  s.RegistryIndexable → PqExitSites config electra s t ∧ t.RegistryIndexable

private theorem IndexedPqExitSites.of_sites {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (sites : PqExitSites config electra s t)
    (kept : s.RegistryIndexable → t.RegistryIndexable) : IndexedPqExitSites config electra s t :=
  fun indexable => ⟨sites, kept indexable⟩

private theorem IndexedPqExitSites.refl {fork : Fork} {electra : .pectra ≤ fork}
    (s : BeaconState preset fork) : IndexedPqExitSites config electra s s :=
  .of_sites (.refl s) id

private theorem IndexedPqExitSites.trans {fork : Fork} {electra : .pectra ≤ fork}
    {s t u : BeaconState preset fork} (one : IndexedPqExitSites config electra s t)
    (two : IndexedPqExitSites config electra t u) : IndexedPqExitSites config electra s u :=
  fun indexable =>
    let first := one indexable
    let second := two first.2
    ⟨first.1.trans second.1, second.2⟩

private theorem IndexedPqExitSites.slash {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) :
    IndexedPqExitSites config electra s t :=
  fun indexable => ⟨PqExitSites.slash electra indexable ok,
    (frame_slashValidator ok).registryIndexable indexable⟩

/-- A step that keeps the registry, the slot, the queues and the records makes no call. -/
private theorem IndexedPqExitSites.of_same {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (validators : t.validators = s.validators)
    (slot : t.slot = s.slot) (queues : departureQueues electra t = departureQueues electra s)
    (records : t.attesterRecords = s.attesterRecords) : IndexedPqExitSites config electra s t :=
  .of_sites (.of_queues (.of_data (congrArg (·.data) validators))
      ⟨Nat.le_of_eq (congrArg (·.data.size) validators).symm,
        ActiveStep.of_validators (congrArg (·.data) validators) slot,
        effectiveKept_data (congrArg (·.data) validators)⟩
      records (.of_data (congrArg (·.data) validators)) queues)
    fun indexable => by
      unfold BeaconState.RegistryIndexable
      rw [validators]
      exact indexable

/-- Each step of a fold keeps the relation, so the fold keeps it. -/
private theorem IndexedPqExitSites.fold {fork : Fork} {α : Type} {electra : .pectra ≤ fork}
    {operation : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, operation s a = .ok t → IndexedPqExitSites config electra s t)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM operation s = .ok t) :
    IndexedPqExitSites config electra s t :=
  foldlM_ok_rel (IndexedPqExitSites config electra) IndexedPqExitSites.refl
    (fun one two => one.trans two) each ok

/-- From PQ, slashings and exits record calls, and each other operation keeps both queues. -/
private theorem pqExitSitesLaws {fork : Fork} (pq : .pq ≤ fork) (electra : .pectra ≤ fork) :
    BlockPreRequestLaws (preset := preset) config checks (IndexedPqExitSites config electra) := by
  let sites := sitePrefixPreRequestLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)
  let life := (registryLifecycleBlockLaws (preset := preset) (config := config)
    (checks := checks) (fork := fork)).toBlockPreRequestLaws
  exact {
    refl := IndexedPqExitSites.refl
    trans := fun one two => one.trans two
    proposerSlashing := fun ok =>
      IndexedPqExitSites.slash electra (slashValidator_of_processProposerSlashing ok)
    attesterSlashing := fun ok =>
      foldlM_slashIfSlashable_rel (IndexedPqExitSites config electra) IndexedPqExitSites.refl
        (fun one two => one.trans two)
        (fun _ _ slashed => IndexedPqExitSites.slash electra slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
    attestation := fun ok =>
      .of_sites (.of_queues (registryLifecycle_processAttestation ok) (sites.attestation ok)
        (attesterRecords_processAttestation ok)
        (.of_data (congrArg (·.data) (processAttestation_registry ok).1))
        (attestation_departureQueues electra ok)) (frame_processAttestation ok).registryIndexable
    -- From Heze a block holds no deposit.
    deposit := fun {_ _ before} _ =>
      absurd before (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
    initiateValidatorExit := fun ok indexable =>
      ⟨PqExitSites.exit electra indexable ok,
        (frame_initiateValidatorExit ok).registryIndexable indexable⟩
    setValidatorAt := fun found written bls credentials =>
      .of_sites (.of_queues (life.setValidatorAt found written bls credentials)
        (sites.setValidatorAt found written bls credentials)
        (by obtain ⟨_, rfl⟩ := setValidatorAt_ok written; rfl)
        (.setValidatorAt found written (by rw [credentials]))
        (departureQueues_setValidatorAt electra written))
        fun indexable => (sameSizes_setValidatorAt written).1.trans_le indexable }

private theorem IndexedPqExitSites.depositRequest {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) :
    IndexedPqExitSites config electra s t := by
  have validators := (processDepositRequest_registry_balances ok).1
  exact .of_sites (.of_queues (registryLifecycle_processDepositRequest ok)
      ⟨(frame_processDepositRequest ok).registryGrows, activeStep_processDepositRequest ok,
        effectiveKept_depositRequest ok⟩
      (records_processDepositRequest ok) (.of_data (congrArg (·.data) validators))
      (depositRequest_departureQueues electra ok))
    fun indexable => by
      unfold BeaconState.RegistryIndexable
      rw [validators]
      exact indexable

private theorem IndexedPqExitSites.withdrawalRequest {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    IndexedPqExitSites config electra s t := fun indexable => by
  obtain ⟨calls, trace, coverage, -, read⟩ := withdrawal_request_exit_site electra indexable ok
  have frame := withdrawalRequest_consolidationFrame electra ok
  exact ⟨⟨registryLifecycle_processWithdrawalRequest_atFork ok,
    ⟨(frame_processWithdrawalRequest ok).registryGrows, activeStep_processWithdrawalRequest ok,
      effectiveKept_withdrawalRequest ok⟩, records_processWithdrawalRequest ok,
    congrArg Prod.fst frame, congrArg Prod.snd frame, calls, trace, coverage,
    fun called member => (read called member).1⟩,
    (sameSizes_processWithdrawalRequest ok).1.trans_le indexable⟩

/-- From PQ a late registration writes one eligibility epoch and a registration.

Activity, effective balances, exits and the queues stay. -/
private theorem IndexedPqExitSites.lateRegistration {fork : Fork} {pq : .pq ≤ fork}
    (electra : .pectra ≤ fork) {s t : BeaconState preset fork}
    {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequestPq s pq request = .ok t) :
    IndexedPqExitSites config electra s t := by
  have grows := (frame_processValidatorPqRegistrationRequestPq ok).registryGrows
  have life := registryLifecycle_lateRegistration ok
  rcases processValidatorPqRegistrationRequestPq_eq ok with rfl |
    ⟨position, inside, index, eligibility, -, -, -, rfl⟩
  · exact .refl _
  -- Each position reads the same validator, up to its eligibility epoch.
  have read : ∀ i, (writeLateRegistration s pq position inside index eligibility
      request.pqData).validators.data[i]? = (s.validators.data[i]?).map fun v =>
        if i = position then { v with activationEligibilityEpoch := eligibility } else v := by
    intro i
    simp only [writeLateRegistration, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
    by_cases same : position = i
    · subst same
      simp [inside]
    · simp [same, Ne.symm same]
  refine .of_sites (.of_queues life ⟨grows, ⟨rfl, fun epoch _ i => ?_⟩, fun i _ => ?_⟩ rfl
    (fun i old next found found' far notFar => ?_) rfl) fun indexable => ?_
  · simp only [isActiveAt, read]
    cases s.validators.data[i]? <;> simp only [Option.map_none, Option.map_some]
    split <;> rfl
  · simp only [effectiveAt, read]
    cases s.validators.data[i]? <;> simp only [Option.map_none, Option.map_some]
    split <;> rfl
  · rw [read, found] at found'
    simp only [Option.map_some, Option.some.injEq] at found'
    subst found'
    split at notFar <;> exact absurd far notFar
  · unfold BeaconState.RegistryIndexable at indexable ⊢
    simpa [writeLateRegistration, BeaconState.putValidator] using indexable

/-- A voluntary exit request of a parent payload keeps the state or initiates an exit. -/
private theorem IndexedPqExitSites.exitRequest {fork : Fork} (pq : .pq ≤ fork)
    (electra : .pectra ≤ fork) {s t : BeaconState preset fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) :
    IndexedPqExitSites config electra s t := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact fun indexable => ⟨PqExitSites.exit electra indexable exited,
      (frame_initiateValidatorExit exited).registryIndexable indexable⟩

/-- The inputs of queued consolidations keep the prefix and the records of the first state. -/
private theorem consolidationRequestsSites_records {fork : Fork}
    {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {sites : List (ForkedBeaconState preset)} {requests : List ConsolidationRequest}
    (ok : consolidationRequestsSites config electra s requests = .ok (t, sites))
    (site : ForkedBeaconState preset) (member : site ∈ sites) :
    ∃ u : BeaconState preset fork, site = ⟨fork, u⟩ ∧ SitePrefix s u ∧
      u.attesterRecords = s.attesterRecords := by
  induction requests generalizing s sites with
  | nil => cases ok; simp at member
  | cons request rest ih =>
    simp only [consolidationRequestsSites, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨next, stepped, ⟨last, later⟩, replayed, rfl, rfl⟩ := ok
    rcases List.mem_append.mp member with first | tail
    · exact ⟨s, consolidationRequestSites_input site first, .refl s, rfl⟩
    · obtain ⟨u, same, kept, records⟩ := ih replayed tail
      exact ⟨u, same, (SitePrefix.mk (frame_processConsolidationRequest stepped).registryGrows
        (activeStep_processConsolidationRequest stepped)
        (effectiveKept_consolidationRequest stepped)).trans kept,
        records.trans (records_processConsolidationRequest stepped)⟩

/-- Consolidation requests trace the consolidation queue, at the churn of their first state. -/
private theorem consolidationRequests_calls {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (indexable : s.RegistryIndexable)
    {requests : List ConsolidationRequest}
    (folded : requests.foldlM (processConsolidationRequest config · electra ·) s = .ok t) :
    ∃ calls : List (IndexedDepartureCall preset config),
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (calls.map (·.call))
        (t.earliestConsolidationEpoch electra) (t.consolidationBalanceToConsume electra) ∧
      DepartureCoverage s t calls ∧
      ∀ called ∈ calls, getConsolidationChurnLimit config s = .ok called.call.rate := by
  obtain ⟨sites, replayed⟩ := consolidationRequestsSites_result folded
  obtain ⟨calls, trace, coverage, callSites, -⟩ :=
    consolidationRequestsSites_indexedTrace_sites electra indexable replayed folded
  refine ⟨calls, trace, coverage, fun called member => ?_⟩
  obtain ⟨site, present, -, rate⟩ := callSites called member
  obtain ⟨u, rfl, kept, records⟩ := consolidationRequestsSites_records replayed site present
  rw [← (churns_of_prefix (config := config) kept records).2]
  exact rate

/-- From PQ, the parent payload records its exit and consolidation calls in queue order.

Each call reads the churn of the state before the payload. -/
private theorem parentPayload_calls_pq {fork : Fork} (pq : .pq ≤ fork)
    (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork) {s parented : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} (indexable : s.RegistryIndexable)
    (ok : processParentExecutionPayload config checks s gloas body = .ok parented) :
    ∃ exits cons : List (IndexedDepartureCall preset config),
      RegistryLifecycle s parented ∧
      DepartureCoverage s parented (exits ++ cons) ∧
      DepartureQueueTrace (s.earliestExitEpoch electra) (s.exitBalanceToConsume electra)
        (exits.map (·.call)) (parented.earliestExitEpoch electra)
        (parented.exitBalanceToConsume electra) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) (cons.map (·.call))
        (parented.earliestConsolidationEpoch electra)
        (parented.consolidationBalanceToConsume electra) ∧
      (∀ called ∈ exits, exitChurnLimit config s = .ok called.call.rate) ∧
      (∀ called ∈ cons, getConsolidationChurnLimit config s = .ok called.call.rate) := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ | ⟨-, early, -⟩ | ⟨-, -, applied⟩
  -- An empty parent runs no request.
  · exact ⟨[], [], .refl _, .of_data rfl, .nil _ _, .nil _ _, by simp, by simp⟩
  -- The arm before PQ does not occur.
  · exact absurd pq (Nat.not_le_of_lt early)
  obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, registered,
    preregistered, requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
    buildersOk, exitsOk, registeredOk, preregisteredOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq pq applied
  -- The payment, the deposit requests and the withdrawal requests.
  have settledSites : IndexedPqExitSites config electra s settled := by
    obtain ⟨kept, validators, queues⟩ := settle_sitePrefix electra settledOk
    exact .of_same electra validators kept.active.1 queues
      (by rw [settleParentPayment_eq settledOk])
  have depositedSites : IndexedPqExitSites config electra settled deposited :=
    .fold (fun _ _ _ step => .depositRequest electra step) depositsOk
  have withdrawnSites : IndexedPqExitSites config electra deposited withdrawn :=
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
  have consRecords : consolidated.attesterRecords = withdrawn.attesterRecords :=
    foldlM_ok_rel (fun (a b : BeaconState preset fork) => b.attesterRecords = a.attesterRecords)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step => records_processConsolidationRequest step) consolidationsOk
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
  -- The builder requests, the late registrations, the preregistrations, the exit requests and
  -- the payload record.
  have builderSites : IndexedPqExitSites config electra consolidated builderDeposited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
      exact .of_same electra rfl rfl rfl rfl) buildersOk
  have builderExitSites : IndexedPqExitSites config electra builderDeposited exited :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders step
      exact .of_same electra rfl rfl rfl rfl) exitsOk
  have registeredSites : IndexedPqExitSites config electra exited registered :=
    .fold (fun _ _ _ step => .lateRegistration electra step) registeredOk
  have preregisteredSites : IndexedPqExitSites config electra registered preregistered :=
    .fold (fun _ _ _ step => by
      obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq step
      exact .of_same electra rfl rfl rfl rfl) preregisteredOk
  have requestedSites : IndexedPqExitSites config electra preregistered requested :=
    .fold (fun _ _ _ step => .exitRequest pq electra step) requestedOk
  have recordedSites : IndexedPqExitSites config electra requested { requested with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } :=
    .of_same electra rfl rfl rfl rfl
  obtain ⟨second, -⟩ := (builderSites.trans (builderExitSites.trans (registeredSites.trans
    (preregisteredSites.trans (requestedSites.trans recordedSites))))) consIndexable
  obtain ⟨early, earlyTrace, earlyCoverage, earlyRates⟩ := first.calls
  obtain ⟨late, lateTrace, lateCoverage, lateRates⟩ := second.calls
  have toConsolidated := first.kept.trans consPrefix
  refine ⟨early ++ late, cons, first.lifecycle.trans (consLife.trans second.lifecycle), ?_, ?_,
    ?_, ?_, ?_⟩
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
    · rw [← (churns_of_prefix (config := config) toConsolidated
        (consRecords.trans first.records)).1]
      exact lateRates called member
  · intro called member
    rw [← (churns_of_prefix (config := config) first.kept first.records).2]
    exact consRates called member

/-- From PQ, a block traces both departure queues with calls at the churn of its input.

Every exit goes through the exit queue, and the block keeps the attester records. -/
private theorem block_seats_pq {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork} (indexable : s.RegistryIndexable)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      DepartureCoverage s t (exits ++ consolidations) ∧
      HandoverCover (effectiveAtIndex s) s t consolidations ∧
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (s.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (t.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      (∀ called ∈ exits, exitChurnLimit config s = .ok called.call.rate) ∧
      (∀ called ∈ consolidations, getConsolidationChurnLimit config s = .ok called.call.rate) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have records := attesterRecords_processBlock ok
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  -- From PQ no sync aggregate runs, so the block ends with its operations.
  rw [dite_eq_right (fun during : .altair ≤ fork ∧ fork < .pq => Nat.not_le_of_lt during.2 pq)]
    at synced
  simp only [pure, Except.pure, Except.ok.injEq] at synced
  subst synced
  have inputRecords := attesterRecords_operationsInput started
  obtain ⟨run, rfl⟩ := started.exists_run
  have parentedOk := run.parentedOk gloas
  obtain ⟨parentExits, cons, parentLife, parentCoverage, parentExitTrace, parentConsTrace,
    parentExitRates, parentConsRates⟩ :=
    parentPayload_calls_pq pq gloas electra indexable parentedOk
  have parentPrefix := parentPayload_sitePrefix parentedOk
  have headPrefix := blockHead_sitePrefix (Nat.le_trans (by decide) electra) run
  obtain ⟨headData, headQueues⟩ := blockHead_queues electra run
  have resultIndexable : run.result.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [headData, (effectiveKept_parentPayload parentedOk).2]
    exact indexable
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas operated
  obtain ⟨opsSites, -⟩ :=
    operationsGloas_rel (pqExitSitesLaws (checks := checks) pq electra) opsRun resultIndexable
  obtain ⟨opExits, opTrace, opCoverage, opRates⟩ := opsSites.calls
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
  have churn := (churns_of_prefix (config := config) (parentPrefix.trans headPrefix)
    inputRecords).1
  refine ⟨parentExits ++ opExits, cons, ?_, ?_, ?_, ?_, ?_, parentConsRates⟩
  · refine (parentCoverage.append_of_effectiveKept
      (opCoverage.of_eq_data (congrArg (·.data) headData.symm) rfl) parentLife opLife
      parentPrefix.effective).of_subset ?_
    intro called member
    simp only [List.mem_append] at member ⊢
    tauto
  · -- The block writes no attester record, so no handover happens.
    refine HandoverCover.mono (HandoverCover.of_records (effectiveAtIndex s)
      fun sPq tPq v => ?_) (fun _ => rfl) (List.nil_subset _)
    unfold getAttesterRecord?
    rw [records]
  · rw [headKept.1, headKept.2.1] at opTrace
    rw [List.map_append]
    exact parentExitTrace.append opTrace
  · rw [opsSites.epoch, opsSites.balance, headKept.2.2.1, headKept.2.2.2]
    exact parentConsTrace
  · intro called member
    rcases List.mem_append.mp member with member | member
    · exact parentExitRates called member
    · rw [← churn]
      exact opRates called member

end EthLib.Consensus.DirectSafety
