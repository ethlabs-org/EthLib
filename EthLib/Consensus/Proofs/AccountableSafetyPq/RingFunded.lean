module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCredits
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.DirectSafety.ConsolidationPool
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqConsolidations
-- The proofs use the private facts on one pass of the pending consolidations.
import all EthLib.Consensus.Proofs.DirectSafety.ConsolidationPool
-- The proofs use the private lemmas on the events of a replayed block.
import all EthLib.Consensus.Proofs.DirectSafety.IntervalBounds

/-!
# Proofs: what consolidations pass on to a later attesting set

These are the first steps toward `Funded`.

- A ceiling on the earlier totals bounds the total at the start of each step.
- So the consolidations booked in the window that move in it cost at most `movedWithin`.
- From PQ each consolidation event credits exactly what it debits.
- So keys that pay nothing gain at most what the sources lose, less what the sources receive.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The booked price of the consolidations that move -/

/-- A ceiling on the earlier totals bounds the total at the start of each step of the run. -/
theorem EarlierCeiling.total_le {x y u w : ForkedBeaconState preset}
    {tail : Run config checks x y} {A : Gwei} (ceiling : EarlierCeiling tail A)
    (step : Step config checks u w) (member : tail.Contains step) {total : Gwei}
    (computed : getTotalActiveBalance u.state = .ok total) : total.toNat ≤ A.toNat := by
  cases tail with
  | nil => cases member
  | snoc pre last =>
    have held := ceiling pre last rfl
    cases member with
    | last => exact held.1 pre .nil rfl total computed
    | earlier member =>
      -- The step lies in the run before the last step.
      obtain ⟨before, after, same⟩ := pre.contains_split step member
      exact held.1 before ((Run.nil.snoc step).append after)
        (by rw [same, Run.append_assoc]; rfl) total computed

/-- **The consolidations booked in the window that move in it cost at most `movedWithin`.**

Take the entries that the tail removes, then the queue at `y`.

They are the queue at `x`, then the entries that the tail appends.

The calls book those appended entries, in order. A call's epoch is the exit epoch of its source.

The source can move once the withdrawal delay after that epoch has passed. -/
theorem _root_.EthLib.Consensus.Run.consolidationsMoved_le
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) {A : Gwei} (ceiling : EarlierCeiling tail A) (W : Nat) :
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      removed ++ (y.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      DepartureCallsFrom ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
        cons ∧
      (((cons.map (·.call)).filter fun call =>
          call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            (getCurrentEpoch x.state).toNat + W).map fun call => call.amount.toNat).sum ≤
        movedWithin config x pq W A := by
  obtain ⟨removed, added, cons, queue, index, trace, firsts, bounded⟩ :=
    tail.consolidationQueue_pq pq (consolidationChurnAt config preset A)
      fun {u w} step member rate computed => by
        obtain ⟨before, -, -⟩ := tail.contains_split step member
        have pqU : .pq ≤ u.fork := Nat.le_trans pq (fork_le_of_chainSteps before.chainSteps)
        exact getConsolidationChurnLimit_le_consolidationChurnAt (Nat.le_trans (by decide) pqU)
          (fun _ ok => ceiling.total_le step member ok) computed
  refine ⟨removed, added, cons, queue, index, firsts, ?_⟩
  by_cases reach : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      (getCurrentEpoch x.state).toNat + W
  · -- The calls that count exit the withdrawal delay before the end of the window.
    have bound := trace.window_le_opened
      ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      ((getCurrentEpoch x.state).toNat + W - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
      (consolidationChurnAt config preset A)
      (fun call member => by
        obtain ⟨called, inCons, rfl⟩ := List.mem_map.mp member
        exact bounded called inCons)
      (fun call member => by
        obtain ⟨called, inCons, rfl⟩ := List.mem_map.mp member
        exact firsts called inCons)
    have same : ((cons.map (·.call)).filter fun call =>
          decide (call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            (getCurrentEpoch x.state).toNat + W)) =
        (cons.map (·.call)).filter fun call => decide (call.epoch.toNat ≤
          (getCurrentEpoch x.state).toNat + W - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :=
      List.filter_congr fun call _ => decide_eq_decide.mpr (by omega)
    rw [same]
    refine bound.trans ?_
    unfold movedWithin movingEpochs
    refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (by omega))
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · -- No withdrawal delay ends in the window, so no call counts.
    have none : ((cons.map (·.call)).filter fun call =>
        decide (call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          (getCurrentEpoch x.state).toNat + W)) = [] :=
      List.filter_eq_nil_iff.mpr fun call _ => by
        simp only [decide_eq_true_eq]
        omega
    rw [none]
    exact Nat.zero_le _

/-! ## Consolidation events as transfers, from PQ -/

/-- The Gloas replay of a block records no consolidation event. -/
private theorem gloasBlockBalanceReplay_no_consolidations {fork : Fork}
    {s : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {post : BalanceReplay preset fork}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine
      s block = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .consolidations := by
  let P : BalanceEvent preset → Prop := fun e => e.source ≠ .consolidations
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at replayed
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, revealed, revealedOk, voted,
    votedOk, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, rest⟩ := replayed
  -- Each recorded source differs from the consolidations.
  have record {source : BalanceSource}
      {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      {pre post : BalanceReplay preset fork} (kept : source ≠ .consolidations)
      (prior : ∀ e ∈ pre.2, P e) (ok : recordBalance source limits action pre = .ok post) :
      ∀ e ∈ post.2, P e :=
    intervalLoss_record_event P prior (fun _ _ _ _ _ => kept) ok
  have fold {α : Type} {source : BalanceSource} (kept : source ≠ .consolidations)
      {limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat)}
      {action : α → BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      {xs : List α} {pre post : BalanceReplay preset fork} (prior : ∀ e ∈ pre.2, P e)
      (ok : xs.foldlM (fun pre x => recordBalance source (limits x) (action x) pre) pre =
        .ok post) : ∀ e ∈ post.2, P e :=
    foldlM_ok_invariant (fun pre => ∀ e ∈ pre.2, P e)
      (fun _ _ _ prior ok => record kept prior ok) prior ok
  -- The payload of the parent records only events of the excess source.
  have paidFree : ∀ e ∈ paid.2, P e := fun e member =>
    (parentBalanceReplay_sources paidOk e member).elim (by simp) fun excess => by
      simp only [P, excess]
      decide
  have one := intervalLoss_carry_event P paidFree headedOk
  have two := intervalLoss_carry_event P (record (by decide) one executedOk) revealedOk
  -- The vote runs only before Heze.
  have votedFree : ∀ e ∈ voted.2, P e := by
    split at votedOk
    · exact intervalLoss_carry_event P two votedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at votedOk
      exact votedOk ▸ two
  have three := fold (by decide) (fold (by decide) votedFree proposedOk) slashedOk
  have attestedFree := fold (by decide) three attestedOk
  -- From PQ the block ends with its attestations.
  split at rest
  case isFalse =>
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    exact rest ▸ attestedFree
  simp only [bind_ok_iff] at rest
  obtain ⟨exited, exitedOk, changed, changedOk, payloads, payloadsOk, syncOk⟩ := rest
  have four := intervalLoss_carry_event P (intervalLoss_carry_event P attestedFree exitedOk)
    changedOk
  exact record (by decide) (intervalLoss_carry_event P four payloadsOk) syncOk

/-- **From PQ, each consolidation event of a run credits exactly what it debits.** -/
theorem _root_.EthLib.Consensus.Run.consolidation_transfers_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    ∀ e ∈ events, e.source = .consolidations → e.credits = e.debits := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      intro e member source
      rcases List.mem_append.mp member with old | new
      · exact ih priorOk e old source
      cases step with
      | block engine signed due ok =>
        have gloas : Fork.glamsterdam ≤ _ := Nat.le_trans (by decide) pqM
        exact absurd source (gloasBlockBalanceReplay_no_consolidations
          (Step.balanceEvents_block_gloas gloas addedOk) e new)
      | slot ok =>
        rcases slot_events_pq ok pqM addedOk with rfl | ⟨cached, post, -, replayOk, rfl, -⟩
        · cases new
        · exact exact_epoch replayOk e new source
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact ih priorOk

/-- The consolidation events of a list. -/
abbrev consolidationEvents (events : List (BalanceEvent preset)) : List (BalanceEvent preset) :=
  events.filter fun e => e.source = .consolidations

/-- **Keys that pay no consolidation gain at most the net payments of the sources.**

`P` holds each key that a consolidation event lowers, and `S` holds none of them.

What a source received from another source counts against what it paid. -/
theorem consolidation_credits_add_le (events : List (BalanceEvent preset)) (S P : Finset Nat)
    (apart : Disjoint S P)
    (transfers : ∀ e ∈ events, e.source = .consolidations → e.credits = e.debits)
    (sources : ∀ e ∈ events, e.source = .consolidations →
      ∀ i ∉ P, actualBalanceAt e.before i ≤ actualBalanceAt e.after i) :
    ∑ i ∈ S, credits i (consolidationEvents events) +
        ∑ i ∈ P, credits i (consolidationEvents events) ≤
      ∑ i ∈ P, debits i (consolidationEvents events) := by
  induction events with
  | nil => simp [consolidationEvents, credits, debits]
  | cons e rest ih =>
    have later := ih (fun e' member => transfers e' (.tail _ member))
      (fun e' member => sources e' (.tail _ member))
    by_cases source : e.source = .consolidations
    · -- The event credits both sets at most what it debits, and it debits only keys of `P`.
      have inside {s : ForkedBeaconState preset} {i : Nat} (nonzero : actualBalanceAt s i ≠ 0) :
          i ∈ Finset.range s.state.balances.data.size := by
        rw [Finset.mem_range]
        by_contra outside
        exact nonzero
          (by simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside)])
      have event : ∑ i ∈ S, creditAt i e + ∑ i ∈ P, creditAt i e ≤ ∑ i ∈ P, debitAt i e := by
        rw [← Finset.sum_union apart]
        calc ∑ i ∈ S ∪ P, creditAt i e
          _ ≤ ∑ i ∈ Finset.range e.after.state.balances.data.size, creditAt i e :=
              Finset.sum_le_sum_of_ne_zero fun i _ nonzero => inside fun zero => nonzero (by
                unfold creditAt
                omega)
          _ = ∑ i ∈ Finset.range e.before.state.balances.data.size, debitAt i e :=
              transfers e (.head _) source
          _ ≤ ∑ i ∈ P, debitAt i e :=
              Finset.sum_le_sum_of_ne_zero fun i _ nonzero => by
                by_contra outside
                have := sources e (.head _) source i outside
                unfold debitAt at nonzero
                omega
      have split : consolidationEvents (e :: rest) = e :: consolidationEvents rest := by
        simp [consolidationEvents, source]
      rw [split]
      simp only [credits, debits, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        at later ⊢
      omega
    · have split : consolidationEvents (e :: rest) = consolidationEvents rest := by
        simp [consolidationEvents, source]
      rw [split]
      exact later

end EthLib.Consensus.DirectSafety
