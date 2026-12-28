module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveLanding
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveSlashed
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.DirectSafety.IntervalBounds
-- The private rules for the events that one block records.
import all EthLib.Consensus.Proofs.DirectSafety.IntervalBounds

/-!
# The credits that can go to any validator

A slot pays deposits and landings, and a block pays its proposer.

`stepShared_le` splits a shared credit into these sources.

The other theorems bound what each source pays any set of validators along a run from `fin`.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What the deposits of a step credit validator `i`. A block credits none. -/
def stepDeposit (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot ok => depositCredits i (stepEvents (Step.slot (checks := checks) ok))
  | .block (fork := _fork) .. => 0

/-- What the votes in a block pay validator `i` as the proposer. A slot pays none. -/
def stepReward (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot _ => 0
  | .block (fork := _fork) engine signed due ok =>
    credits i ((stepEvents (Step.block (checks := checks) engine signed due ok)).filter
      fun e => decide (e.source = .rewards))

/-- What the slashings in a block pay validator `i` as the proposer. A slot pays none. -/
def stepWhistle (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot _ => 0
  | .block (fork := _fork) engine signed due ok =>
    credits i ((stepEvents (Step.block (checks := checks) engine signed due ok)).filter
      fun e => decide (e.source = .slashings))

/-- From Gloas, a block records no consolidation event. -/
private theorem block_no_landing {fork : Fork} {s : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {post : BalanceReplay preset fork}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine
      s block = .ok post) :
    ∀ e ∈ post.2, e.source ≠ .consolidations := by
  let P : BalanceEvent preset → Prop := fun e => e.source ≠ .consolidations
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at replayed
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, revealed, revealedOk, voted,
    votedOk, proposed, proposedOk, slashed, slashedOk, attested, attestedOk, rest⟩ := replayed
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
  have paidFree : ∀ e ∈ paid.2, P e := fun e member =>
    (parentBalanceReplay_sources paidOk e member).elim (by simp) fun excess => by
      simp only [P, excess]
      decide
  have one := intervalLoss_carry_event P paidFree headedOk
  have two := intervalLoss_carry_event P (record (by decide) one executedOk) revealedOk
  have votedFree : ∀ e ∈ voted.2, P e := by
    split at votedOk
    · exact intervalLoss_carry_event P two votedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at votedOk
      exact votedOk ▸ two
  have three := fold (by decide) (fold (by decide) votedFree proposedOk) slashedOk
  have attestedFree := fold (by decide) three attestedOk
  split at rest
  case isFalse =>
    simp only [pure, Except.pure, Except.ok.injEq] at rest
    exact rest ▸ attestedFree
  simp only [bind_ok_iff] at rest
  obtain ⟨exited, exitedOk, changed, changedOk, payloads, payloadsOk, syncOk⟩ := rest
  have four := intervalLoss_carry_event P (intervalLoss_carry_event P attestedFree exitedOk)
    changedOk
  exact record (by decide) (intervalLoss_carry_event P four payloadsOk) syncOk

/-- A list of events with two paying sources credits a validator what those sources do. -/
private theorem credits_two (i : ℕ) (a b : BalanceSource) (apart : a ≠ b)
    (events : List (BalanceEvent preset))
    (only : ∀ e ∈ events, creditAt i e = 0 ∨ e.source = a ∨ e.source = b) :
    credits i events ≤ credits i (events.filter fun e => decide (e.source = a)) +
      credits i (events.filter fun e => decide (e.source = b)) := by
  induction events with
  | nil => simp [credits]
  | cons e rest ih =>
    have ih := ih fun e member => only e (.tail _ member)
    simp only [credits, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    rcases only e (.head _) with zero | one | two
    · rw [zero, Nat.zero_add]
      refine ih.trans (Nat.add_le_add ?_ ?_) <;> split <;> simp
    · simp only [one, decide_true, ↓reduceIte, apart, decide_false, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega
    · simp only [two, decide_true, ↓reduceIte, apart.symm, decide_false, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega

/-- An event credits a validator at most its credit limit. -/
private theorem creditAt_le_limit {i : ℕ} {e : BalanceEvent preset}
    (bounded : e.credits ≤ e.creditLimit) : creditAt i e ≤ e.creditLimit := by
  have := sum_creditAt_le_credits {i} e
  rw [Finset.sum_singleton] at this
  exact this.trans bounded

/-- **From PQ, a shared credit is a deposit, a landing, a vote's reward or a slashing's reward.** -/
theorem stepShared_le {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (step : Step config checks x y) (pq : .pq ≤ x.fork)
    (i : ℕ) : stepShared i step ≤
      stepDeposit i step + stepLanded i step + stepReward i step + stepWhistle i step := by
  obtain ⟨events, eventsOk⟩ := step.balanceEvents_ok_any_fork
  have same : stepEvents step = events := by simp [stepEvents, eventsOk]
  have replayed : (Run.nil.snoc step).balanceEvents (getCurrentEpoch x.state).toNat =
      .ok events := by
    simp [Run.balanceEvents, eventsOk, bind, Except.bind, pure, Except.pure]
  obtain ⟨found, foundOk, bounded⟩ :=
    history.balanceEvents_bounded (Run.nil.snoc step) genesis (getCurrentEpoch x.state).toNat
  rw [replayed, Except.ok.injEq] at foundOk
  subst foundOk
  have sources := Run.creditSources_pq genesis history (Run.nil.snoc step) pq replayed
  have paying : ∀ e ∈ events, creditAt i e = 0 ∨ e.source = .rewards ∨ e.source = .slashings ∨
      e.source = .deposits ∨ e.source = .consolidations := fun e member => by
    have limit := creditAt_le_limit (i := i) (bounded e member).1
    rcases Nat.eq_zero_or_pos e.creditLimit with zero | positive
    · exact .inl (by omega)
    · exact .inr (sources e member positive)
  cases step with
  | @block f s t engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have replay := Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) eventsOk
    have level := block_level pq i replay
    have noLanding := block_no_landing replay
    have noDeposit := Step.block_balanceEvents_no_deposits_gloas
      (Nat.le_trans (by decide) pq) eventsOk
    have two := credits_two i .rewards .slashings (by decide) events fun e member => by
      rcases paying e member with zero | s | s | s | s
      · exact .inl zero
      · exact .inr (.inl s)
      · exact .inr (.inr s)
      · exact absurd s (noDeposit e member)
      · exact absurd s (noLanding e member)
    simp only [stepShared, stepDeposit, stepLanded, stepReward, stepWhistle, same]
    dsimp only at level
    omega
  | slot ok =>
    simp only [stepShared, stepDeposit, stepLanded, stepReward, stepWhistle, same, Nat.add_zero]
    -- The slashings pass of an epoch credits nobody.
    have quiet : ∀ e ∈ events, e.source = .slashings → creditAt i e = 0 := by
      intro e member source
      rcases slot_events_pq_before ok pq eventsOk with rfl | ⟨cached, middle, cachedOk, replayOk,
        beforeOk⟩
      · cases member
      obtain ⟨reset, deposited, epoch, -, -, split⟩ := funding_epoch_site beforeOk replayOk
      have recorded := replayRewards_sources (by simp) epoch.replay
      have limit := creditAt_le_limit (i := i) (bounded e member).1
      rw [split] at member
      have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
      simp only [electra, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with (early | rfl) | rfl | rfl
      · rcases recorded e early with s | s | s <;> rw [s] at source <;> cases source
      · simpa using limit
      · cases source
      · cases source
    have two := credits_two i .deposits .consolidations (by decide)
      (events.filter fun e => decide (e.source ≠ .rewards)) fun e member => by
        obtain ⟨inside, other⟩ := List.mem_filter.mp member
        rcases paying e inside with zero | s | s | s | s
        · exact .inl zero
        · simp [s] at other
        · exact .inl (quiet e inside s)
        · exact .inr (.inl s)
        · exact .inr (.inr s)
    refine two.trans (le_of_eq ?_)
    unfold depositCredits consolidationCreditsAt credits
    simp only [List.filter_filter]
    congr 4
    · funext e
      by_cases s : e.source = .deposits <;> simp [s]
    · funext e
      by_cases s : e.source = .consolidations <;> simp [s]

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- No validator of `S` can withdraw at any state from `fin` to `y`. -/
def Unwithdrawn (fin : BeaconState preset .pq) (S : Finset ℕ) (config : Config)
    (checks : SignatureChecks) (y : ForkedBeaconState preset) : Prop :=
  ∀ i ∈ S, ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, fin⟩ m →
    Run config checks m y → ∀ v, m.state.validators.data[i]? = some v →
      (getCurrentEpoch m.state).toNat < v.withdrawableEpoch.toNat

/-- **The deposits of a run credit such validators at most the carry and the churn.** -/
theorem deposits_le (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) (S : Finset ℕ)
    (held : Unwithdrawn fin S config checks y) :
    ∑ i ∈ S, runSum (stepDeposit i) run ≤ pinDepositCarry fin +
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat) *
        config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat := by
  suffices strong : ∀ {z : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ z),
      Run config checks z y → ∀ electra : .pectra ≤ z.fork,
      ∑ i ∈ S, runSum (stepDeposit i) run + (z.state.depositBalanceToConsume electra).toNat ≤
        pinDepositCarry fin + ((getCurrentEpoch z.state).toNat - (getCurrentEpoch fin).toNat) *
          config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat by
    exact (Nat.le_add_right _ _).trans
      (strong run .nil (Nat.le_trans (by decide) (Setup.pq run)))
  intro z run
  induction run with
  | nil =>
    intro _ electra
    have carry : pinDepositCarry fin = (fin.depositBalanceToConsume electra).toNat :=
      dite_eq_left electra
    simp [runSum, carry]
  | @snoc m z pre step ih =>
    intro rest electra
    have pqM := Setup.pq pre
    have electraM : .pectra ≤ m.fork := Nat.le_trans (by decide) pqM
    have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    dsimp only at fm
    have prior := ih ((Run.nil.snoc step).append rest) electraM
    simp only [runSum, Finset.sum_add_distrib]
    cases step with
    | @block f s t engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have carry : blockRun.result.depositBalanceToConsume = s.depositBalanceToConsume := by
        simpa [ApplySignedBlockRun.result] using depositCarry_processBlock blockRun.processedOk
      have sameEpoch : getCurrentEpoch blockRun.result = getCurrentEpoch s := by
        simp only [getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      simp only [stepDeposit, Finset.sum_const_zero, Nat.add_zero, carry, sameEpoch]
      exact prior
    | slot ok =>
      obtain ⟨events, eventsOk⟩ :=
        (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
      have same : stepEvents (Step.slot (checks := checks) ok) = events := by
        simp [stepEvents, eventsOk]
      have delay := setup.delay
      obtain ⟨final, rfl, bound⟩ := slot_depositCredits_le_of_unwithdrawn setup.genesis
        (history.append pre) ok pqM eventsOk (by omega) S (fun i member cross v found => by
          have := held i member (pre.snoc (.slot ok)) rest v found
          omega) electraM
      have cap : depositChurnCap config m.fork =
          config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat := by
        rw [depositChurnCap, ite_eq_left (show Fork.glamsterdam ≤ m.fork from
          Nat.le_trans (by decide) pqM)]
      rw [cap] at bound
      simp only [stepDeposit, same]
      dsimp only at bound mz ⊢
      have split : ((getCurrentEpoch final).toNat - (getCurrentEpoch fin).toNat) *
            config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat =
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch fin).toNat) *
              config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat +
            ((getCurrentEpoch final).toNat - (getCurrentEpoch m.state).toNat) *
              config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega

/-- The votes in a run's blocks pay some validators what `Run.blockRewardCredits` counts. -/
theorem rewards_eq (S : Finset ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    ∑ i ∈ S, runSum (stepReward i) run = Run.blockRewardCredits S run := by
  induction run with
  | nil => simp [runSum, Run.blockRewardCredits, Run.stepSum]
  | @snoc a z pre step ih =>
    have next : Run.blockRewardCredits S (pre.snoc step) =
        Run.blockRewardCredits S pre + Step.blockRewardCredits S step := rfl
    rw [next, ← ih]
    simp only [runSum, Finset.sum_add_distrib]
    congr 1
    cases step with
    | slot => simp [stepReward, Step.blockRewardCredits]
    | block engine signed due ok =>
      obtain ⟨events, eventsOk⟩ :=
        (Step.block engine signed due ok : Step config checks _ _).balanceEvents_ok_any_fork
      have same : stepEvents (Step.block (checks := checks) engine signed due ok) = events := by
        simp [stepEvents, eventsOk]
      simp only [stepReward, Step.blockRewardCredits, same, eventsOk, Except.toOption,
        Option.getD_some, credits]
      generalize events.filter (fun e => decide (e.source = .rewards)) = paid
      induction paid with
      | nil => simp
      | cons e rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

end EthLib.Consensus.PinMove
