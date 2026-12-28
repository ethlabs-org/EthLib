module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqDepartures
-- The proofs reuse the private window bounds of the departure traces.
import all EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PqDepartures
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
public import EthLib.Consensus.Proofs.AccountableSafetyPq.PqPartialQueue
import all EthLib.Consensus.Proofs.AccountableSafetyPq.PqPartialQueue

/-!
# Proofs: the window bound on bookings and partials, with the partials tied to the run

`Run.windowExitsPartials_le_of_two` (pq-orbit-swarm task 483) bounds a tail's bookings.

It also bounds the partial calls of an exit trace, which its statement does not tie to the run.

Here the same bound holds for an exit trace whose partial calls are the run's own.

Take the entries the tail removes from the queue of partial withdrawals, then the queue at `u`.

They are the queue at `x`, then the entries of that trace's calls (pq-orbit-swarm task 495).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The departure calls of a run from PQ, with the partial withdrawals it pays -/

/-- From PQ, a step's calls cover its departures, trace both queues and tie its partials.

It pays each validator from the queue at most its entries that it removes. -/
private theorem step_departures_paid_pq {x y : ForkedBeaconState preset}
    -- The step goes from `x` to `y`, and `x` is from PQ, so from Electra too.
    (step : Step config checks x y) (pq : .pq ≤ x.fork) (electra : .pectra ≤ x.fork)
    -- The state `y` is from Electra, and each registry position of `x` fits a 64-bit index.
    (targetElectra : .pectra ≤ y.fork) (indexable : x.state.RegistryIndexable) :
    -- There are exit calls, consolidation calls and removed partial withdrawals.
    ∃ (exits consolidations : List (IndexedDepartureCall preset config))
      (removed : List PendingPartialWithdrawal),
      -- Each departure has its call, or exits at the Izar fork epoch, at most the epoch of `y`.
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
      -- Each exit call has the exit churn limit of `x` as its rate.
      (∀ called ∈ exits, exitChurnLimitAtFork config x.state = .ok called.call.rate ∧
        -- It starts at the activation exit epoch of the current epoch of `x`.
        computeActivationExitEpoch preset (getCurrentEpoch x.state) = .ok called.call.first) ∧
      -- Each consolidation call has the consolidation churn limit of `x` as its rate.
      (∀ called ∈ consolidations,
        getConsolidationChurnLimit config x.state = .ok called.call.rate) ∧
      -- The removed entries, then the queue of `y`, are that of `x`, then the entries of the calls.
      removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals electra).data.toList ++ exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the current epoch of `x`.
      (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch x.state) ∧
      -- Each validator is paid from the queue at most the sum of its removed entries.
      ∀ events, step.balanceEvents = .ok events → ∀ i, StakeFall.partials i events ≤
        ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)).sum := by
  cases step with
  | slot ok =>
    obtain ⟨exits, consolidations, removed, covered, exitTrace, consTrace, exitRates, consRates,
      queue, due⟩ := step_departures_partials_pq (.slot ok) pq electra targetElectra indexable
    refine ⟨exits, consolidations, removed, covered, exitTrace, consTrace, exitRates, consRates,
      queue, due, fun events replayed i => ?_⟩
    rw [slot_partials_zero_pq ok pq replayed i]
    exact Nat.zero_le _
  | block engine signed due ok =>
    obtain ⟨run, afterEq⟩ := applySignedBlock_steps ok
    have processed := run.processedOk
    change processBlock config checks engine _ signed.message = .ok run.result at processed
    rw [← afterEq] at processed
    obtain ⟨exits, consolidations, covered, exitTrace, consTrace, exitRates, consRates,
      removed, queue, removedDue, paid⟩ := block_departures_partials_pq pq indexable processed
    refine ⟨exits, consolidations, removed,
      charges_of_covers _ (PqCoverage.of_coverage covered _), exitTrace, consTrace, exitRates,
      consRates, queue, removedDue, fun events replayed i => ?_⟩
    have postOk := Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) replayed
    obtain ⟨parented, headed, parentOk, headerOk, partials⟩ := gloasBlock_partials_pq pq postOk
    rw [partials i]
    exact paid parented headed parentOk headerOk _

/-- From PQ, a run's calls cover its departures, trace both queues and tie its partials.

Each recorded payment from the queue is at most the removed entries of its validator. -/
private theorem run_departures_paid_pq {x : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    -- The run `tail` goes from `x` to `y`.
    (cap exitCap : Nat) {y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The state `y` is from Electra.
    (targetElectra : .pectra ≤ y.fork)
    -- At the start of each step, each registry position fits a 64-bit index.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- At the start of each step, the exit churn limit is at most `exitCap` when it computes.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- At the start of each step, the consolidation churn limit is at most `cap` when it computes.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- There are exit calls, consolidation calls and removed partial withdrawals.
    ∃ (exits consolidations : List (IndexedDepartureCall preset config))
      (removed : List PendingPartialWithdrawal),
      -- Each departure has its call, or exits at the Izar fork epoch, at most the epoch of `y`.
      ChargesCovered tail.departureCharges (exits ++ consolidations)
        (getCurrentEpoch y.state).toNat ∧
      -- The exit calls trace the exit queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (x.state.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (y.state.earliestExitEpoch targetElectra) (y.state.exitBalanceToConsume targetElectra) ∧
      -- The consolidation calls trace the consolidation queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch targetElectra)
        (y.state.consolidationBalanceToConsume targetElectra) ∧
      -- Each exit call has a rate of at most `exitCap`.
      (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
      -- Each exit call starts no earlier than the epoch past the seed lookahead of `x`.
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        exits ∧
      -- Each consolidation call has a rate of at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) ∧
      -- The removed entries, then the queue of `y`, are that of `x`, then the entries of the calls.
      removed ++ (y.state.pendingPartialWithdrawals targetElectra).data.toList =
        (x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
          exits.filterMap (·.entry) ∧
      -- Each removed entry is withdrawable by the current epoch of `y`.
      (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch y.state) ∧
      -- Each validator is paid from the queue at most the sum of its removed entries.
      ∀ (high : Nat) (events : List (BalanceEvent preset)), tail.balanceEvents high = .ok events →
        ∀ i, StakeFall.partials i events ≤
          ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)).sum := by
  induction tail with
  | nil =>
    exact ⟨[], [], [], by simp [ChargesCovered, Run.departureCharges], .nil _ _, .nil _ _,
      by simp, by simp [DepartureCallsFrom], by simp, by simp, by simp,
      fun _ _ replayed i => by cases replayed; simp [StakeFall.partials]⟩
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have middleElectra := Nat.le_trans (Nat.le_trans (show Fork.pectra ≤ Fork.pq by decide) pq)
      (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨firstExits, firstCons, firstRemoved, firstCovered, firstExitTrace, firstConsTrace,
      firstExitRates, firstFrom, firstConsRates, firstQueue, firstDue, firstPaid⟩ :=
      ih middleElectra (fun step' contained => indexable step' (.earlier contained step))
        (fun step' contained => exitRates step' (.earlier contained step))
        (fun step' contained => rates step' (.earlier contained step))
    obtain ⟨lastExits, lastCons, lastRemoved, lastCovered, lastExitTrace, lastConsTrace,
      lastExitSites, lastConsSites, lastQueue, lastDue, lastPaid⟩ :=
      step_departures_paid_pq step middlePq middleElectra targetElectra
        (indexable step (.last pre step))
    have toLast := step.chainStep.currentEpoch_le
    refine ⟨firstExits ++ lastExits, firstCons ++ lastCons, firstRemoved ++ lastRemoved,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro high events replayed i
      simp only [Run.balanceEvents, bind_ok_iff] at replayed
      obtain ⟨prior, priorOk, rest⟩ := replayed
      have split : ((firstRemoved ++ lastRemoved).filter
          (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat) =
          ((firstRemoved.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)) ++
            ((lastRemoved.filter (·.validatorIndex = UInt64.ofNat i)).map (·.amount.toNat)) := by
        simp only [List.filter_append, List.map_append]
      rw [split, List.sum_append]
      split at rest
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
        obtain ⟨added, addedOk, rfl⟩ := rest
        have one := firstPaid high prior priorOk i
        have two := lastPaid added addedOk i
        simp only [StakeFall.partials, List.map_append, List.sum_append] at one two ⊢
        omega
      · cases rest
        exact (firstPaid high _ priorOk i).trans (Nat.le_add_right _ _)

/-- `Run.windowExitsPartials_le_open_carry` with the exit trace tied to the run. -/
private theorem Run.windowExitsPartials_le_open_carry_tied {g : ForkedBeaconState preset}
    {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (exitCap consolidationCap : ℕ)
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    (c : ℕ) (start : (getCurrentEpoch x).toNat ≤ c)
    (H : ℕ) (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      c < charge.epoch ∧ charge.epoch ≤ H)
    -- Each queue that opens after `c` carries at most its churn and `XE` or `XC`.
    (XE XC : ℕ)
    (exitOpen : c < (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat →
      (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤ exitCap + XE)
    (consolidationOpen : c < (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat →
      (x.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤
        consolidationCap + XC) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        (∃ removed : List PendingPartialWithdrawal,
          removed ++ (u.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList =
            (x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
              exits.filterMap (·.entry) ∧
          (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch u) ∧
          ∀ (high : ℕ) (events : List (BalanceEvent preset)),
            tail.balanceEvents high = .ok events → ∀ i, StakeFall.partials i events ≤
              ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map
                (·.amount.toNat)).sum) ∧
        DepartureCallsFrom
          ((getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) exits ∧
        let openExit := max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        let openConsolidation :=
          max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H + 1 - openExit) * exitCap + (H + 1 - openConsolidation) * consolidationCap +
            (XE + XC) := by
  classical
  -- Each queue takes its churn per epoch, one overshoot and its carry at `x` above the PQ churn.
  set M := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp
      (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  -- From PQ one list of exit calls covers the departures and ties the queue of partials.
  obtain ⟨exitsBefore, consolidations, removed, matched, exitTrace, consolidationTrace,
      exitCallRates, firsts, consolidationCallRates, queue, due, paid⟩ :=
    run_departures_paid_pq pq consolidationCap exitCap tail electra
      (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact (Run.invariant genesis.invariant (shared.append pre)).registryIndexable)
      exitRates (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact consolidationRates step member
          (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)))
  -- Each key has a call of its own, which its charge matches.
  have pick : ∀ v ∈ post, ∃ y ∈ exitsBefore ++ consolidations,
      y.index = some v.toNat ∧ c < y.call.epoch.toNat ∧ y.call.epoch.toNat ≤ H ∧
      y.call.amount.toNat ≤ M ∧
      ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        charge.amount = y.call.amount.toNat := by
    intro v member
    obtain ⟨charge, inTail, index, landed, due⟩ := charged v member
    have amount : charge.amount ≤ M := by
      have bound := charge_amount_le genesis caps (shared.append tail)
          (fun _ => raised (Nat.le_trans (by decide) pq)) charge
        (by rw [Run.departureCharges_append]; exact List.mem_append_right _ inTail)
      simpa [capMaxAt_of_pq pq] using bound
    rcases matched charge inTail with ⟨y, yIn, yIndex, yEpoch, yAmount⟩ | ⟨-, atFork⟩
    · exact ⟨y, yIn, by rw [yIndex, index], by omega, by omega, by omega,
        charge, inTail, index, yAmount.symm⟩
    · omega
  let partials := exitsBefore.filter fun p =>
    p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
  let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
  have largestLe : ∀ p ∈ partials, p.call.amount.toNat ≤ largest := fun p member =>
    le_foldr_max _ _ (List.mem_map.mpr ⟨p, member, rfl⟩)
  have inPartials : ∀ p ∈ exitsBefore, p.index.isNone = true → c < p.call.epoch.toNat →
      p.call.epoch.toNat ≤ H → p ∈ partials := fun p member none after within =>
    List.mem_filter.mpr ⟨member, by simp [none, after, within]⟩
  -- A list's sum splits by any test.
  have splitSum : ∀ (l : List (IndexedDepartureCall preset config))
      (t : IndexedDepartureCall preset config → Bool),
      (l.map fun p => p.call.amount.toNat).sum =
        ((l.filter t).map fun p => p.call.amount.toNat).sum +
          ((l.filter fun p => !t p).map fun p => p.call.amount.toNat).sum := by
    intro l t
    induction l with
    | nil => simp
    | cons a rest ih =>
      cases h : t a <;> simp [h, ih] <;> omega
  by_cases emptyPost : post = ∅
  · -- With no booking from the post set, only the partials remain, in the exit queue.
    refine ⟨fun _ => 0, by simp [emptyPost, PinPostBooked], exitsBefore, exitTrace,
      ⟨removed, queue, due, paid⟩, firsts, ?_⟩
    have bound := trace_window_selected_open_le (·.call) exitsBefore exitTrace
      (fun p => p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H) c H
      exitCap (max M largest) XE exitCallRates
      (fun p inExits chosen => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
        exact (largestLe p (inPartials p inExits chosen.1.1 chosen.1.2 chosen.2)).trans
          (le_max_right _ _))
      exitOpen
    have same : (exitsBefore.filter fun p =>
        (p.index.isNone && decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)) &&
          decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)) = partials := by
      apply List.filter_congr
      intro p _
      cases p.index.isNone <;> cases decide (c < p.call.epoch.toNat) <;>
        cases decide (p.call.epoch.toNat ≤ H) <;> rfl
    rw [same] at bound
    show Models.stake (fun _ => 0) post + (partials.map fun p => p.call.amount.toNat).sum ≤
      max M largest + M + (H + 1 - max (x.earliestExitEpoch electra).toNat (c + 1)) * exitCap +
      (H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1)) * consolidationCap +
        (XE + XC)
    simp only [emptyPost, Models.stake, Finset.sum_empty, Nat.zero_add]
    omega
  obtain ⟨v0, inPost0⟩ := Finset.ne_empty_iff_nonempty.mp emptyPost
  obtain ⟨y0, -⟩ := pick v0 inPost0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨y0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => ?_, exitsBefore, exitTrace,
    ⟨removed, queue, due, paid⟩, firsts, ?_⟩
  · obtain ⟨charge, inTail, index, amount⟩ := callCharge v member
    exact ⟨charge, inTail, index, amount⟩
  have injective : ∀ a ∈ post, ∀ b ∈ post, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  let inExit := fun v => call v ∈ exitsBefore
  set S1 := post.filter inExit
  set S2 := post.filter fun v => ¬ inExit v
  -- The exit queue: the post set's exit calls and the window's partials, selected together.
  let exitSel := fun p : IndexedDepartureCall preset config =>
    decide (p ∈ S1.image call) || (p.index.isNone && c < p.call.epoch.toNat &&
      p.call.epoch.toNat ≤ H)
  have exitBound := trace_window_selected_open_le (·.call) exitsBefore exitTrace exitSel c H
    exitCap (max M largest) XE exitCallRates
    (fun p inExits chosen => by
      simp only [exitSel, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at chosen
      rcases chosen with inImage | ⟨⟨none, after⟩, within⟩
      · obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp inImage
        exact (callAmount v (Finset.mem_filter.mp inS1).1).trans (le_max_left _ _)
      · exact (largestLe p (inPartials p inExits none after within)).trans (le_max_right _ _))
    exitOpen
  set L := exitsBefore.filter fun p =>
    exitSel p && decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)
  have splitL := splitSum L fun p => p.index.isSome
  -- The index-less selected calls are the partials.
  have partialsEq : (L.filter fun p => !p.index.isSome) = partials := by
    simp only [L, List.filter_filter]
    apply List.filter_congr
    intro p _
    cases h : p.index with
    | none =>
      simp only [h, Option.isSome_none, Bool.not_false, Option.isNone_none, Bool.true_and,
        exitSel]
      have notImage : p ∉ S1.image call := fun inImage => by
        obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp inImage
        rw [callIndex v (Finset.mem_filter.mp inS1).1] at h
        cases h
      simp only [notImage, decide_false, Bool.false_or]
      cases decide (c < p.call.epoch.toNat) <;> cases decide (p.call.epoch.toNat ≤ H) <;> rfl
    | some i => simp
  -- The post set's exit calls are among the indexed selected calls.
  have exitPart : ∑ v ∈ S1, (call v).call.amount.toNat ≤
      ((L.filter fun p => p.index.isSome).map fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, inExits⟩ := Finset.mem_filter.mp inS1
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inExits, ?_⟩, by simp [callIndex v inPost]⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by simp only [exitSel, Bool.or_eq_true, decide_eq_true_eq]; exact .inl member,
      callAfter v inPost⟩, callWithin v inPost⟩
  -- The consolidation queue: the post set's consolidation calls, as in `Run.pinPostBookings_le`.
  have consolidationBound := trace_window_selected_open_le (·.call) consolidations
    consolidationTrace (fun p => decide (p ∈ S2.image call)) c H
    consolidationCap M XC consolidationCallRates
    (fun p _ chosen => by
      obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v (Finset.mem_filter.mp inS2).1)
    consolidationOpen
  have consolidationPart : ∑ v ∈ S2, (call v).call.amount.toNat ≤
      ((consolidations.filter fun p => decide (p ∈ S2.image call) &&
        decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)).map
          fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, notExit⟩ := Finset.mem_filter.mp inS2
    have inConsolidations : call v ∈ consolidations := by
      rcases List.mem_append.mp (callIn v inPost) with inExits | inC
      · exact absurd inExits notExit
      · exact inC
    refine List.mem_filter.mpr ⟨inConsolidations, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨member, callAfter v inPost⟩, callWithin v inPost⟩
  have two : Models.stake (fun v => (call v).call.amount.toNat) post =
      ∑ v ∈ S1, (call v).call.amount.toNat + ∑ v ∈ S2, (call v).call.amount.toNat :=
    (Finset.sum_filter_add_sum_filter_not post inExit _).symm
  rw [partialsEq] at splitL
  show Models.stake (fun v => (call v).call.amount.toNat) post +
      (partials.map fun p => p.call.amount.toNat).sum ≤
    max M largest + M + (H + 1 - max (x.earliestExitEpoch electra).toNat (c + 1)) * exitCap +
      (H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1)) * consolidationCap +
      (XE + XC)
  omega

/-- `Run.windowExitsPartials_le_open_post` with the exit trace tied to the run. -/
private theorem Run.windowExitsPartials_le_open_post_tied {g : ForkedBeaconState preset}
    {fork : Fork}
    -- The state `g` is a genesis state, and the effective-balance caps are in order.
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- From Izar, the cap of Electra is at most the cap of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    -- The shared run leads from `g` to `x`, and the tail leads from `x` to `u`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (exitCap consolidationCap : ℕ)
    -- At the start of each step, the exit churn limit is at most `exitCap` when it computes.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit is at most `consolidationCap` when it computes.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- The epoch of `x` plus the longest seed lookahead is at most `c`.
    (c : ℕ) (start : (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c)
    (H : ℕ) (post : Finset ValidatorIndex)
    -- Each key of `post` has a departure charge with an epoch after `c` and at most `H`.
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      c < charge.epoch ∧ charge.epoch ≤ H) :
    -- Each key of `post` has a booked price, the amount of one of its departure charges.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      -- There are exit calls that trace the exit queue from `x` to `u`.
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        -- There are removed partial withdrawals with the three properties below.
        (∃ removed : List PendingPartialWithdrawal,
          -- The removed entries, then the queue of `u`, are that of `x`, then the entries of calls.
          removed ++ (u.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList =
            (x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
              exits.filterMap (·.entry) ∧
          -- Each removed entry is withdrawable by the current epoch of `u`.
          (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch u) ∧
          -- Each validator is paid from the queue at most the sum of its removed entries.
          ∀ (high : ℕ) (events : List (BalanceEvent preset)),
            tail.balanceEvents high = .ok events → ∀ i, StakeFall.partials i events ≤
              ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map
                (·.amount.toNat)).sum) ∧
        -- Each exit call starts no earlier than the epoch past the seed lookahead of `x`.
        DepartureCallsFrom
          ((getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) exits ∧
        -- The open exit epoch is the later of the exit queue's epoch at `x` and `c + 1`.
        let openExit := max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        -- The open consolidation epoch is the same for the consolidation queue.
        let openConsolidation :=
          max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        -- The partials are the calls with no index and an epoch after `c` and at most `H`.
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        -- The largest amount of a partial is `largest`, or 0 without a partial.
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        -- The booked prices of `post` plus the amounts of the partials are at most the sum below.
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          -- It has the larger of the Izar cap and `largest`, and one more Izar cap.
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            -- It has the capped churn of each open epoch up to `H`, for both queues.
            (H + 1 - openExit) * exitCap + (H + 1 - openConsolidation) * consolidationCap +
            -- It has what the queues of `x` carry above the two churn caps.
            queueCarryExcess exitCap consolidationCap x := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Where `x`'s queues count, they carry a churn and their excess above it.
  have exitOpen : c < (x.earliestExitEpoch electra).toNat →
      (x.exitBalanceToConsume electra).toNat ≤ exitCap + exitCarryExcess exitCap x := fun late => by
    have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (x.earliestExitEpoch electra).toNat := by omega
    simp only [exitCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
    omega
  have consolidationOpen : c < (x.earliestConsolidationEpoch electra).toNat →
      (x.consolidationBalanceToConsume electra).toNat ≤
        consolidationCap + consolidationCarryExcess consolidationCap x := fun late => by
    have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (x.earliestConsolidationEpoch electra).toNat := by omega
    simp only [consolidationCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
    omega
  obtain ⟨booked, priced, exits, trace, tied, firsts, ineq⟩ :=
    Run.windowExitsPartials_le_open_carry_tied genesis caps raised pq shared tail exitCap
      consolidationCap
      exitRates consolidationRates c (by omega) H post charged _ _ exitOpen consolidationOpen
  exact ⟨booked, priced, exits, trace, tied, firsts, ineq⟩

/-- `Run.windowExitsPartials_le_of_charges` with the exit trace tied to the run. -/
theorem Run.windowExitsPartials_le_of_charges_tied {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        (∃ removed : List PendingPartialWithdrawal,
          removed ++ (u.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList =
            (x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
              exits.filterMap (·.entry) ∧
          (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch u) ∧
          ∀ (high : ℕ) (events : List (BalanceEvent preset)),
            tail.balanceEvents high = .ok events → ∀ i, StakeFall.partials i events ≤
              ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map
                (·.amount.toNat)).sum) ∧
        DepartureCallsFrom
          ((getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) exits ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨exitRates, consolidationRates⟩ :=
    Run.pinChurnRates genesis caps raised order fits pq shared tail
  obtain ⟨booked, priced, exits, trace, tied, firsts, bound⟩ :=
    Run.windowExitsPartials_le_open_post_tied genesis caps raised pq shared tail
      (pinExitChurn config preset) (pinConsolidationChurn config preset) exitRates
      consolidationRates _ (Nat.le_refl _) (getCurrentEpoch u).toNat post charged
  refine ⟨booked, priced, exits, trace, tied, firsts, ?_⟩
  -- Each queue opens no earlier than the first landing epoch, so it counts at most `H - c`.
  have exitLe := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show (getCurrentEpoch u).toNat + 1 - max (x.earliestExitEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch u).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have consolidationLe := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch u).toNat + 1 - max (x.earliestConsolidationEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch u).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have carry : queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset)
      x = pinCarryExcess (config := config) x := rfl
  dsimp only at bound ⊢
  rw [Nat.mul_add]
  omega

/-- **Two disjoint booked sets share one window bound, with the partials tied to the run.**

It is `Run.windowExitsPartials_le_of_two` with its exit trace tied to the run.

Take the entries the tail removes from the queue of partial withdrawals, then the queue at `u`.

They are the queue at `x`, then the entries of the trace's calls.

Each removed entry is due by the epoch of `u`. -/
theorem Run.windowExitsPartials_le_of_two_tied {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (one two : Finset ValidatorIndex) (apart : Disjoint one two)
    (charged : ∀ v ∈ one ∪ two, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail one booked ∧
      PinPostBooked config checks tail two booked ∧
      Models.stake booked one + Models.stake booked two = Models.stake booked (one ∪ two) ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        (∃ removed : List PendingPartialWithdrawal,
          removed ++ (u.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList =
            (x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList ++
              exits.filterMap (·.entry) ∧
          (∀ entry ∈ removed, entry.withdrawableEpoch ≤ getCurrentEpoch u) ∧
          ∀ (high : ℕ) (events : List (BalanceEvent preset)),
            tail.balanceEvents high = .ok events → ∀ i, StakeFall.partials i events ≤
              ((removed.filter (·.validatorIndex = UInt64.ofNat i)).map
                (·.amount.toNat)).sum) ∧
        DepartureCallsFrom
          ((getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) exits ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked (one ∪ two) + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  obtain ⟨booked, priced, bound⟩ :=
    Run.windowExitsPartials_le_of_charges_tied genesis caps raised order fits pq shared tail (one ∪
      two)
      charged
  refine ⟨booked, fun v member => priced v (Finset.mem_union_left _ member),
    fun v member => priced v (Finset.mem_union_right _ member), ?_, bound⟩
  unfold Models.stake
  exact (Finset.sum_union apart).symm

/-- **The partials a tail pays and its post set's bookings share one exit-churn budget.**

Partial withdrawals and exits book against the same exit counter, so they are bounded together.

Take what the tail's events pay the positions `P` from the queue, plus the stake the post set books.

It is at most the entries of the queue at `x` due by `u`'s epoch, plus a second term.

That term is the bound of `Run.windowExitsPartials_le_of_charges` for the post set and the window.

Each position of `P` fits a 64-bit index. -/
theorem Run.bookingsPartials_le_joint {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat)
    {high : ℕ} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (P : Finset ℕ) (small : ∀ i ∈ P, i < 2 ^ 64) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + ∑ i ∈ P, StakeFall.partials i events ≤
          (((x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
              fun entry => entry.withdrawableEpoch.toNat ≤ H).map (·.amount.toNat)).sum +
            max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  obtain ⟨booked, priced, exits, trace, ⟨removed, queue, due, paid⟩, firsts, bound⟩ :=
    Run.windowExitsPartials_le_of_charges_tied genesis caps raised order fits pq shared tail post
      charged
  refine ⟨booked, priced, exits, trace, ?_⟩
  dsimp only at bound ⊢
  -- The payments are at most the removed entries, which are due by `u`'s epoch.
  have toRemoved := (Finset.sum_le_sum fun i _ => paid high events replayed i).trans
    (indexed_partial_amounts_le removed P small)
  have telescope := partial_queue_telescope_due removed _ _ _ (getCurrentEpoch u).toNat queue
    (fun entry member => UInt64.le_iff_toNat_le.mp (due entry member))
  rw [partials_entries_due_sum] at telescope
  -- A queued entry due by `u`'s epoch has a call in the window.
  have entries := sum_filter_mono exits (·.call.amount.toNat)
    (p := fun called => called.index.isNone && decide (called.call.epoch.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch u).toNat))
    (q := fun p => p.index.isNone &&
      decide ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < p.call.epoch.toNat) &&
      decide (p.call.epoch.toNat ≤ (getCurrentEpoch u).toNat))
    (fun called member held => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at held ⊢
      have first := firsts called member
      have spent := called.call.epoch_ge.2
      exact ⟨⟨held.1, by omega⟩, by omega⟩)
  omega

/-- **A tail's bookings and the partials it pays share one exit-churn budget, with no overshoot.**

Each tail call lands from `x`'s epoch plus one and the lookahead on, and spends churn exactly.

So the exit queue fits its churn from its opening, with no per-call overshoot.

The consolidation queue keeps one overshoot of a maximal balance, the cap of each booked call. -/
theorem Run.bookingsPartials_le_jointFrom {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat)
    {high : ℕ} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (P : Finset ℕ) (small : ∀ i ∈ P, i < 2 ^ 64) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
      let H := (getCurrentEpoch u).toNat
      Models.stake booked post + ∑ i ∈ P, StakeFall.partials i events ≤
        (((x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
            fun entry => entry.withdrawableEpoch.toNat ≤ H).map (·.amount.toNat)).sum +
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          (H + 1 - c) * pinExitChurn config preset + (H - c) * pinConsolidationChurn config preset +
          pinCarryExcess (config := config) x := by
  classical
  set c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat with hc
  set H := (getCurrentEpoch u).toNat with hH
  set M := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  set e := pinExitChurn config preset
  set k := pinConsolidationChurn config preset
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp
      (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  obtain ⟨exitRates, consolidationRates⟩ :=
    Run.pinChurnRates genesis caps raised order fits pq shared tail
  -- From PQ one list of exit calls covers the departures and ties the queue of partials.
  obtain ⟨exitsBefore, consolidations, removed, matched, exitTrace, consolidationTrace,
      exitCallRates, firsts, consolidationCallRates, queue, due, paid⟩ :=
    run_departures_paid_pq pq k e tail electra
      (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact (Run.invariant genesis.invariant (shared.append pre)).registryIndexable)
      exitRates (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact consolidationRates step member
          (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)))
  -- A list's sum over a test splits by a second test.
  have split2 : ∀ (l : List (IndexedDepartureCall preset config))
      (a b : IndexedDepartureCall preset config → Bool),
      ((l.filter a).map fun p => p.call.amount.toNat).sum =
        ((l.filter fun p => a p && b p).map fun p => p.call.amount.toNat).sum +
          ((l.filter fun p => a p && !b p).map fun p => p.call.amount.toNat).sum := by
    intro l a b
    induction l with
    | nil => simp
    | cons p rest ih =>
      cases ha : a p <;> cases hb : b p <;> simp [ha, hb, ih] <;> omega
  -- The partials paid are the due entries at `x` and the index-less calls landing by `H`.
  have toRemoved := (Finset.sum_le_sum fun i _ => paid high events replayed i).trans
    (indexed_partial_amounts_le removed P small)
  have telescope : (removed.map (·.amount.toNat)).sum ≤
      (((x.pendingPartialWithdrawals electra).data.toList.filter
          fun entry => entry.withdrawableEpoch.toNat ≤ H).map (·.amount.toNat)).sum +
        ((exitsBefore.filter fun called => called.index.isNone &&
          decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            H)).map (·.call.amount.toNat)).sum := by
    have t := partial_queue_telescope_due removed _ _ _ H queue
      (fun entry member => UInt64.le_iff_toNat_le.mp (due entry member))
    rw [partials_entries_due_sum] at t
    exact (Nat.le_add_right _ _).trans t
  have entries := sum_filter_mono exitsBefore (·.call.amount.toNat)
    (p := fun called => called.index.isNone && decide (called.call.epoch.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ H))
    (q := fun p => decide (p.call.epoch.toNat ≤ H) && !p.index.isSome)
    (fun called _ held => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at held
      cases h : called.index <;> simp_all
      omega)
  -- Every exit call landing by `H` fits the exit churn from the queue's opening.
  have window : ((exitsBefore.filter fun p => decide (p.call.epoch.toNat ≤ H)).map
      fun p => p.call.amount.toNat).sum ≤
      (if c + 1 ≤ (x.earliestExitEpoch electra).toNat ∧
        (x.earliestExitEpoch electra).toNat ≤ H then (x.exitBalanceToConsume electra).toNat
          else 0) + (H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat) * e := by
    have w := exitTrace.window_le_opened (c + 1) H e
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact exitCallRates called present)
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        have first := firsts called present
        dsimp only at first
        omega)
    rw [List.filter_map, List.map_map] at w
    exact w
  have total := split2 exitsBefore (fun p => decide (p.call.epoch.toNat ≤ H)) (·.index.isSome)
  -- The stored exit balance counts only when the queue opens after `c`, as a churn and its carry.
  set XE := exitCarryExcess e x
  set XC := consolidationCarryExcess k x
  have carryEq : pinCarryExcess (config := config) x = XE + XC := rfl
  have exitStored : (if c + 1 ≤ (x.earliestExitEpoch electra).toNat ∧
      (x.earliestExitEpoch electra).toNat ≤ H then (x.exitBalanceToConsume electra).toNat
        else 0) + (H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat) * e ≤
      (H + 1 - c) * e + XE := by
    split
    · rename_i opened
      have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          (x.earliestExitEpoch electra).toNat := by omega
      have stored : (x.exitBalanceToConsume electra).toNat ≤ e + XE := by
        simp only [XE, exitCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
        omega
      have count := Nat.mul_le_mul_right e
        (show H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat ≤ H - c by omega)
      have open1 : (H + 1 - c) * e = (H - c) * e + e := by
        rw [show H + 1 - c = (H - c) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · have count := Nat.mul_le_mul_right e
        (show H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat ≤ H + 1 - c by omega)
      omega
  have consolidationOpen : c < (x.earliestConsolidationEpoch electra).toNat →
      (x.consolidationBalanceToConsume electra).toNat ≤ k + XC := fun late => by
    have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (x.earliestConsolidationEpoch electra).toNat := by omega
    simp only [XC, consolidationCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
    omega
  have consolidationCount := Nat.mul_le_mul_right k
    (show H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1) ≤ H - c by omega)
  by_cases emptyPost : post = ∅
  · refine ⟨fun _ => 0, by simp [emptyPost, PinPostBooked], ?_⟩
    show Models.stake (fun _ => 0) post + ∑ i ∈ P, StakeFall.partials i events ≤
      _ + M + (H + 1 - c) * e + (H - c) * k + pinCarryExcess (config := config) x
    simp only [emptyPost, Models.stake, Finset.sum_empty, Nat.zero_add]
    omega
  -- Each key has a call of its own, which its charge matches.
  have pick : ∀ v ∈ post, ∃ y ∈ exitsBefore ++ consolidations,
      y.index = some v.toNat ∧ c < y.call.epoch.toNat ∧ y.call.epoch.toNat ≤ H ∧
      y.call.amount.toNat ≤ M ∧
      ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        charge.amount = y.call.amount.toNat := by
    intro v member
    obtain ⟨charge, inTail, index, landed, dueBy⟩ := charged v member
    have amount : charge.amount ≤ M := by
      have bound := charge_amount_le genesis caps (shared.append tail)
          (fun _ => raised (Nat.le_trans (by decide) pq)) charge
        (by rw [Run.departureCharges_append]; exact List.mem_append_right _ inTail)
      simpa [capMaxAt_of_pq pq] using bound
    rcases matched charge inTail with ⟨y, yIn, yIndex, yEpoch, yAmount⟩ | ⟨-, atFork⟩
    · exact ⟨y, yIn, by rw [yIndex, index], by omega, by omega, by omega,
        charge, inTail, index, yAmount.symm⟩
    · omega
  obtain ⟨v0, inPost0⟩ := Finset.ne_empty_iff_nonempty.mp emptyPost
  obtain ⟨y0, -⟩ := pick v0 inPost0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨y0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => ?_, ?_⟩
  · obtain ⟨charge, inTail, index, amount⟩ := callCharge v member
    exact ⟨charge, inTail, index, amount⟩
  have injective : ∀ a ∈ post, ∀ b ∈ post, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  let inExit := fun v => call v ∈ exitsBefore
  set S1 := post.filter inExit
  set S2 := post.filter fun v => ¬ inExit v
  -- The post set's exit calls are indexed exit calls landing by `H`.
  have exitPart : ∑ v ∈ S1, (call v).call.amount.toNat ≤
      ((exitsBefore.filter fun p => decide (p.call.epoch.toNat ≤ H) && p.index.isSome).map
        fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, inExits⟩ := Finset.mem_filter.mp inS1
    refine List.mem_filter.mpr ⟨inExits, ?_⟩
    simp [callIndex v inPost, callWithin v inPost]
  -- The consolidation queue: the post set's consolidation calls, with one overshoot.
  have consolidationBound := trace_window_selected_open_le (·.call) consolidations
    consolidationTrace (fun p => decide (p ∈ S2.image call)) c H k M XC consolidationCallRates
    (fun p _ chosen => by
      obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v (Finset.mem_filter.mp inS2).1)
    consolidationOpen
  have consolidationPart : ∑ v ∈ S2, (call v).call.amount.toNat ≤
      ((consolidations.filter fun p => decide (p ∈ S2.image call) &&
        decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)).map
          fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, notExit⟩ := Finset.mem_filter.mp inS2
    have inConsolidations : call v ∈ consolidations := by
      rcases List.mem_append.mp (callIn v inPost) with inExits | inC
      · exact absurd inExits notExit
      · exact inC
    refine List.mem_filter.mpr ⟨inConsolidations, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨member, callAfter v inPost⟩, callWithin v inPost⟩
  have two : Models.stake (fun v => (call v).call.amount.toNat) post =
      ∑ v ∈ S1, (call v).call.amount.toNat + ∑ v ∈ S2, (call v).call.amount.toNat :=
    (Finset.sum_filter_add_sum_filter_not post inExit _).symm
  show Models.stake (fun v => (call v).call.amount.toNat) post +
      ∑ i ∈ P, StakeFall.partials i events ≤
    _ + M + (H + 1 - c) * e + (H - c) * k + pinCarryExcess (config := config) x
  omega

end EthLib.Consensus.DirectSafety
