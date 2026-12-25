module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
-- The proofs use the private PQ queue lemmas of a step.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PqQueues
-- The proofs use the private bound of the entries of a queue over distinct indices.
import all EthLib.Consensus.Proofs.DirectSafety.DepartureQueue.PartialFunding
-- The proofs use the private window bound of a queue trace.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Branch

/-!
# Proofs: from PQ, a run pays partial withdrawals only from the entries it removes

`Run.partialQueue_pq` ties the queue of partial withdrawals to a run from PQ.

Take the entries the run removes, then the queue at its end.

They are the queue at its start, then the entries of its exit calls.

This file adds that the run's recorded partial payments are at most the removed amounts.

`Run.partials_le_exitChurn_pq` prices them by the exit churn.

A block pays from the queue only in its withdrawals event, after its header.

That event reads the entries the block removes, and pays each at most its amount.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A fold of passes that each record one event of `source` appends only events of `source`. -/
private theorem recordFold_sources {α : Type} {fork : Fork} (source : BalanceSource)
    (limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : α → BeaconState preset fork → Except TransitionError (BeaconState preset fork)) :
    ∀ {items : List α} {pre post : BalanceReplay preset fork},
      items.foldlM (fun pre a => recordBalance source (limits a) (action a) pre) pre =
        .ok post →
      ∃ added, post.2 = pre.2 ++ added ∧ ∀ e ∈ added, e.source = source
  | [], pre, post, ok => by
    cases ok
    exact ⟨[], by simp, by simp⟩
  | a :: items, pre, post, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, rest⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨limit, -, after, -, rfl⟩ := first
    obtain ⟨added, eq, sources⟩ := recordFold_sources source limits action rest
    refine ⟨⟨source, ⟨fork, pre.1⟩, ⟨fork, after⟩, limit.1, limit.2⟩ :: added,
      by rw [eq]; simp, ?_⟩
    intro e member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · exact sources e member

/-- Events with no withdrawals event pay no partial withdrawal. -/
private theorem partials_eq_zero {i : Nat} {events : List (BalanceEvent preset)}
    (none : ∀ e ∈ events, e.source ≠ .withdrawals) : StakeFall.partials i events = 0 := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [StakeFall.partials, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih fun e' member => none e' (.tail _ member)]
    simp [StakeFall.partialPaid, none e (.head _)]

/-- From PQ, a block pays from the queue only in its withdrawals event, after its header.

That event reads the state after the parent payload and the header. -/
private theorem gloasBlock_partials_pq {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {s : BeaconState preset fork}
    {block : BeaconBlock preset fork} {post : BalanceReplay preset fork}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok post) :
    ∃ parented headed : BeaconState preset fork,
      processParentExecutionPayload config checks s (Nat.le_trans (by decide) pq) block.body =
        .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      ∀ i, StakeFall.partials i post.2 = queuePaidOf headed (UInt64.ofNat i) := by
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have notHeze : ¬ fork < .hegota := Nat.not_lt_of_le heze
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  have notIzar : ¬ fork < .izar := fun izar => notBefore (Nat.lt_trans izar (by decide))
  unfold gloasBlockBalanceReplay at replayed
  simp only [bind_ok_iff, notHeze, notIzar, ↓reduceDIte] at replayed
  obtain ⟨p1, p1ok, p2, p2ok, p3, p3ok, p4, p4ok, p5, p5ok, p6, p6ok, p7, p7ok, p8, p8ok,
    lastOk⟩ := replayed
  simp only [pure, Except.pure, Except.ok.injEq] at p5ok lastOk
  subst p5ok lastOk
  have parentOk := parentBalanceReplay_parent p1ok
  have parentSources := parentBalanceReplay_sources p1ok
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at p2ok p4ok
  obtain ⟨headed, headedOk, rfl⟩ := p2ok
  obtain ⟨_, -, rfl⟩ := p4ok
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at p3ok
  obtain ⟨limit, -, executed, -, rfl⟩ := p3ok
  obtain ⟨proposers, proposersEq, proposersSources⟩ := recordFold_sources _ _ _ p6ok
  obtain ⟨attesters, attestersEq, attestersSources⟩ := recordFold_sources _ _ _ p7ok
  obtain ⟨attested, attestedEq, attestedSources⟩ := recordFold_sources _ _ _ p8ok
  refine ⟨p1.1, headed, parentOk, headedOk, fun i => ?_⟩
  rw [attestedEq, attestersEq, proposersEq]
  dsimp only
  have early : StakeFall.partials i p1.2 = 0 := partials_eq_zero fun e member => by
    rcases parentSources e member with old | excess
    · cases old
    · rw [excess]; decide
  have late : StakeFall.partials i (proposers ++ attesters ++ attested) = 0 :=
    partials_eq_zero fun e member => by
      simp only [List.mem_append] at member
      rcases member with (member | member) | member
      · rw [proposersSources e member]; decide
      · rw [attestersSources e member]; decide
      · rw [attestedSources e member]; decide
  simp only [StakeFall.partials, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at early late ⊢
  simp only [StakeFall.partialPaid, ↓reduceIte]
  omega

/-- From PQ, a slot pays no partial withdrawal: it records only the epoch replay. -/
private theorem slot_partials_zero_pq {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (i : Nat) : StakeFall.partials i events = 0 := by
  rcases slot_events_pq ok pq replayed with rfl | ⟨cached, post, -, replayOk, rfl, -⟩
  · rfl
  obtain ⟨_, _, rewarded, later, -, -, -, split, laterSources, rewardSources⟩ :=
    Apriori.Internal.epochReplay_events (Nat.le_trans (by decide) pq)
      (epochBalanceReplay_trace replayOk)
  rw [split]
  apply partials_eq_zero
  intro e member
  rcases List.mem_append.mp member with early | late
  · rcases rewardSources e early with s | s | s <;> rw [s] <;> decide
  · rcases laterSources e late with s | s | s | ⟨_, s⟩ <;> rw [s] <;> decide

/-- From PQ, a step pays each validator from the queue at most its entries that it removes. -/
private theorem step_partials_paid_pq {x y : ForkedBeaconState preset}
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
      (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch x.state) ∧
      -- The queue pays each position in the step at most the sum of its removed entries.
      ∀ events, step.balanceEvents = .ok events → ∀ i, StakeFall.partials i events ≤
        ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)).sum := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    obtain ⟨calls, trace, appended, sites⟩ := slot_partials electra indexable advancedOk
    refine ⟨calls, [], trace, sites, appended, by simp, fun events replayed i => ?_⟩
    rw [slot_partials_zero_pq ok pq replayed i]
    exact Nat.zero_le _
  | block engine signed due ok =>
    obtain ⟨run, afterEq⟩ := applySignedBlock_steps ok
    have processed := run.processedOk
    change processBlock config checks engine _ signed.message = .ok run.result at processed
    rw [← afterEq] at processed
    obtain ⟨exits, removed, trace, sites, queue, due, paid⟩ :=
      block_partials_pq (Nat.le_trans (by decide) pq) indexable processed
    refine ⟨exits, removed, trace, sites, queue, due, fun events replayed i => ?_⟩
    have postOk := Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) replayed
    obtain ⟨parented, headed, parentOk, headerOk, partials⟩ := gloasBlock_partials_pq pq postOk
    rw [partials i]
    exact paid parented headed parentOk headerOk _

/-- **From PQ, a run pays partial withdrawals only from the entries it removes.**

The run ties the queue of partial withdrawals to its exit calls, as `Run.partialQueue_pq` states.

Its recorded events pay the positions `P` partial withdrawals.

Those payments are at most the amounts of the entries it removes.

Each position of `P` fits a 64-bit index.

Any set of positions of a registry within `VALIDATOR_REGISTRY_LIMIT`, 2^40 on mainnet, meets it. -/
theorem Run.partialQueue_paid_pq {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The fork of `x` is PQ or later, and `exitCap` is a bound on the exit churn.
    (pq : .pq ≤ x.fork) (exitCap : Nat)
    -- The registry positions of the input of each step fit 64-bit indices.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each exit churn limit read at the input of a step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The steps of the run that start by epoch `high + 1` record the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The set `P` holds positions below `2 ^ 64`.
    (P : Finset Nat) (small : ∀ i ∈ P, i < 2 ^ 64) :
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
      (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
      -- The queue pays the positions of `P` in `events` at most the sum of the removed entries.
      ∑ i ∈ P, StakeFall.partials i events ≤ (removed.map (·.amount.toNat)).sum := by
  -- Each position is paid at most its own removed entries.
  suffices each : ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y)
      (targetElectra : .pectra ≤ y.fork),
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
        tail.Contains step → u.state.RegistryIndexable) →
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
        tail.Contains step → ∀ rate : Gwei,
          exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap) →
      ∀ {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
      ∃ (removed : List PendingPartialWithdrawal)
        (exits : List (IndexedDepartureCall preset config)),
        removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
          (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
            exits.filterMap (·.entry) ∧
        (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch y.state) ∧
        DepartureQueueTrace (x.state.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.state.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (y.state.earliestExitEpoch targetElectra)
          (y.state.exitBalanceToConsume targetElectra) ∧
        DepartureCallsFrom
          ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) exits ∧
        (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
        ∀ i, StakeFall.partials i events ≤
          ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)).sum by
    obtain ⟨removed, exits, queue, due, trace, firsts, rates, paid⟩ :=
      each tail _ indexable exitRates replayed
    exact ⟨removed, exits, queue, due, trace, firsts, rates,
      (Finset.sum_le_sum fun i _ => paid i).trans
        (indexed_partial_amounts_le removed P small)⟩
  intro y tail
  induction tail with
  | nil =>
    intro _ _ _ events replayed
    cases replayed
    exact ⟨[], [], by simp, by simp, .nil _ _, by simp [DepartureCallsFrom], by simp,
      fun i => by simp [StakeFall.partials]⟩
  | @snoc middle last pre step ih =>
    intro targetElectra indexable exitRates events replayed
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans (Nat.le_trans (show Fork.pectra ≤ Fork.pq by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    obtain ⟨firstRemoved, firstExits, firstQueue, firstDue, firstTrace, firstFrom, firstRates,
      firstPaid⟩ :=
      ih middleElectra (fun step' contained => indexable step' (.earlier contained step))
        (fun step' contained => exitRates step' (.earlier contained step)) priorOk
    obtain ⟨lastExits, lastRemoved, lastTrace, lastSites, lastQueue, lastDue, lastPaid⟩ :=
      step_partials_paid_pq step middlePq middleElectra targetElectra
        (indexable step (.last pre step))
    have toLast := step.chainStep.currentEpoch_le
    refine ⟨firstRemoved ++ lastRemoved, firstExits ++ lastExits, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, lastQueue, ← List.append_assoc, firstQueue, List.filterMap_append,
        List.append_assoc]
    · intro entry member
      rcases List.mem_append.mp member with member | member
      · exact UInt64.le_trans (firstDue entry member) toLast
      · exact UInt64.le_trans (lastDue entry member) toLast
    · simpa only [List.map_append] using firstTrace.append lastTrace
    · have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstFrom called member
      · have bound := (computeActivationExitEpoch_ok_iff.mp (lastSites called member).2).2
        omega
    · intro called member
      rcases List.mem_append.mp member with member | member
      · exact firstRates called member
      · exact exitRates step (.last pre step) _ (lastSites called member).1
    · intro i
      have split : ((firstRemoved ++ lastRemoved).filter
          (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat) =
          ((firstRemoved.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)) ++
            ((lastRemoved.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)) := by
        simp only [List.filter_append, List.map_append]
      rw [split, List.sum_append]
      split at rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
        obtain ⟨added, addedOk, rfl⟩ := rest
        have one := firstPaid i
        have two := lastPaid added addedOk i
        simp only [StakeFall.partials, List.map_append, List.sum_append] at one two ⊢
        omega
      · cases rest
        exact (firstPaid i).trans (Nat.le_add_right _ _)

/-- A filter with a weaker test keeps at least the sum of a filter with a stronger one. -/
private theorem sum_filter_mono {α : Type} (l : List α) (f : α → Nat) {p q : α → Bool}
    (weaker : ∀ a ∈ l, p a = true → q a = true) :
    ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have tail := ih fun b member => weaker b (.tail _ member)
    by_cases hp : p a = true
    · simp [hp, weaker a (.head _) hp]
      omega
    · by_cases hq : q a = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        omega

/-- **From PQ, the partial withdrawals a run pays are priced by the exit churn.**

The run pays the positions `P` partial withdrawals, each position fitting a 64-bit index.

Take a cutoff `C` at or after the epoch of `y`.

Let `D` be `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

The payments are at most three terms:

- the entries of the queue at `x` due by `C`;
- the exit carry at `x`, if its epoch is at most `C − D`;
- `exitCap` for each epoch through `C − D`, from the first exit epoch after `x` or later.

That start is the earliest exit epoch at `x`, when it is later.

An entry that the run queues is due `D` epochs after its exit-churn epoch. -/
theorem Run.partials_le_exitChurn_pq {x y : ForkedBeaconState preset}
    -- A run leads from `x`, at PQ or later, to `y`, and `exitCap` is a bound on the exit churn.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (exitCap : Nat)
    -- The registry positions of the input of each step fit 64-bit indices.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- Each exit churn limit read at the input of a step is at most `exitCap`.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The steps of the run that start by epoch `high + 1` record the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The set `P` holds positions below `2 ^ 64`.
    (P : Finset Nat) (small : ∀ i ∈ P, i < 2 ^ 64)
    -- The current epoch of `y` is at most `C`.
    (C : Nat) (endpoint : (getCurrentEpoch y.state).toNat ≤ C) :
    -- The queue pays the positions of `P` in `events` at most the sum of three terms.
    ∑ i ∈ P, StakeFall.partials i events ≤
      -- The first term is the sum of the entries queued at `x` that are withdrawable by epoch `C`.
      (((x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
          fun entry => entry.withdrawableEpoch.toNat ≤ C).map (·.amount.toNat)).sum +
        -- The second is the exit balance left at `x`, if its epoch is at most `C` less the delay.
        (if (x.state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤
            C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat then
          (x.state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat else 0) +
        -- The third is `exitCap` for each epoch from the first open one to `C` less the delay.
        (C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 -
          max ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
            (x.state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat) * exitCap := by
  obtain ⟨removed, exits, queue, due, trace, firsts, rates, paid⟩ :=
    tail.partialQueue_paid_pq pq exitCap indexable exitRates replayed P small
  -- The removed entries are due by the cutoff, so they fit the due entries at `x` and queued.
  have telescope := partial_queue_telescope_due removed _ _ _ C queue
    (fun entry member => (UInt64.le_iff_toNat_le.mp (due entry member)).trans endpoint)
  rw [partials_entries_due_sum] at telescope
  -- A queued entry due by the cutoff has a call whose epoch is at most `C − D`.
  have entries := sum_filter_mono exits (·.call.amount.toNat)
    (p := fun called => called.index.isNone && decide (called.call.epoch.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ C))
    (q := fun called => decide (called.call.epoch.toNat ≤
      C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    (fun called _ held => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at held
      exact decide_eq_true (by omega))
  have window := trace.window_le_from
    ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    (C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) exitCap
    (by
      intro call member
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact rates called present)
    (by
      intro call member
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact firsts called present)
  rw [List.filter_map, List.map_map] at window
  have same : ((exits.filter fun called => decide (called.call.epoch.toNat ≤
      C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)).map (·.call.amount.toNat)) =
      (List.filter ((fun call => decide (call.epoch.toNat ≤
        C - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) ∘ (·.call)) exits).map
          ((fun call => call.amount.toNat) ∘ (·.call)) := rfl
  rw [← same] at window
  omega

end EthLib.Consensus
