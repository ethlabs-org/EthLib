module

public import EthLib.Consensus.Proofs.CoreEntryProgress
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Branch
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
public import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBalancesPq
public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.Transition.BlockCredits
public import EthLib.Consensus.Proofs.StakeFall.Ledger
public import EthLib.Consensus.Proofs.Transition.StoredBound
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized

/-!
# Proofs: the a priori price of the core balance charges from PQ

pq-orbit-swarm task 459 prices the charges of task 381's `CoreBalanceLaw` over a window.

This module holds the run-level bounds that the per-pass laws need along the window.

From PQ the inactivity scores grow by at most the score bias per epoch crossed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-- Every inactivity score of a state from Altair is at most `bound`. -/
def ScoresAtMost (bound : Nat) (forked : ForkedBeaconState preset) : Prop :=
  ∀ altair : .altair ≤ forked.fork, ∀ score ∈ (forked.state.inactivityScores altair).data,
    score.toNat ≤ bound

/-- A block keeps a bound on the scores: each score is kept or written as zero. -/
theorem ScoresAtMost.of_blockKept {fork : Fork} {s t : BeaconState preset fork} {bound : Nat}
    (kept : BlockKept s t) (scored : ScoresAtMost bound ⟨fork, s⟩) :
    ScoresAtMost bound ⟨fork, t⟩ := by
  intro altair score member
  obtain ⟨i, found⟩ := Array.getElem?_of_mem member
  rcases kept.scores altair i with same | zero
  · rw [same] at found
    exact scored altair score (Array.mem_of_getElem? found)
  · rw [zero, Option.some.injEq] at found
    subst found
    exact Nat.zero_le _

/-- **From PQ the inactivity scores grow by at most the score bias per epoch crossed.**

Every score at the end is at most a bound on the scores at the start.

The bound grows by the bias for each epoch the run crosses. -/
theorem Run.scoresAtMost {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (run : Run config checks x y) {bound : Nat}
    (scored : ScoresAtMost bound x) :
    .pq ≤ y.fork ∧ epochAt x ≤ epochAt y ∧
      ScoresAtMost (bound + config.INACTIVITY_SCORE_BIAS.toNat * (epochAt y - epochAt x)) y := by
  induction run with
  | nil => exact ⟨pq, Nat.le_refl _, by simpa using scored⟩
  | @snoc middle last pre step ih =>
    obtain ⟨pqM, mono, held⟩ := ih
    cases step with
    | @block f s t engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have same : epochAt ⟨f, blockRun.processed⟩ = epochAt ⟨f, s⟩ := by
        simp only [epochAt, getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      refine ⟨pqM, same ▸ mono, ?_⟩
      rw [same]
      exact ScoresAtMost.of_blockKept (processBlock_blockKept blockRun.processedOk) held
    | slot ok =>
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM ok
      have most := (Step.slot ok).chainStep.epoch_le_succ
      have up : epochAt middle ≤ epochAt ⟨middle.fork, after⟩ := by
        simp only [epochAt, getCurrentEpoch_toNat, advanceSlot_slot afterOk]
        exact Nat.div_le_div_right (Nat.le_succ _)
      obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cached : ScoresAtMost (bound + config.INACTIVITY_SCORE_BIAS.toNat *
          (epochAt middle - epochAt x)) ⟨middle.fork, run.cached⟩ := by
        intro altair
        rw [cachedEq]
        exact held altair
      refine ⟨pqM, Nat.le_trans mono up, ?_⟩
      intro altair score member
      obtain ⟨first, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
      · -- An epoch raises each score by at most the bias, and the epoch count by one.
        have raised := processEpoch_scoreBound altair (cached altair) epochedOk score member
        have count : epochAt middle + 1 ≤ epochAt ⟨middle.fork, run.result⟩ ∨
            epochAt ⟨middle.fork, run.result⟩ = epochAt middle := by omega
        have grow : config.INACTIVITY_SCORE_BIAS.toNat * (epochAt middle - epochAt x) +
            config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_BIAS.toNat *
              (epochAt ⟨middle.fork, run.result⟩ - epochAt x) ∨
            epochAt ⟨middle.fork, run.result⟩ = epochAt middle := by
          rcases count with step | equal
          · refine .inl ?_
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left _ (by omega)
          · exact .inr equal
        rcases grow with grow | equal
        · omega
        · -- The epoch boundary moves the slot into the next epoch.
          exfalso
          have sum := run.next_toNat
          have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
            simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat first
          have eq : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat =
              middle.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
            simpa only [epochAt, getCurrentEpoch_toNat] using equal
          have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
            rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with z | p
            · rw [z, Nat.mod_zero] at zero
              omega
            · exact p
          have := Nat.mod_add_div run.next.toNat preset.SLOTS_PER_EPOCH.toNat
          have := Nat.mod_add_div middle.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          have := Nat.mod_lt middle.state.slot.toNat positive
          rw [eq, zero] at *
          omega
      · have kept := cached altair score (same ▸ member)
        have : config.INACTIVITY_SCORE_BIAS.toNat * (epochAt middle - epochAt x) ≤
            config.INACTIVITY_SCORE_BIAS.toNat * (epochAt ⟨middle.fork, run.result⟩ - epochAt x) :=
          Nat.mul_le_mul_left _ (by omega)
        omega

/-! ## Deposits: the churn telescopes -/

/-- **An epoch's churned deposits and its carry are at most its carry in plus its churn.**

The churned deposits are those it credits inside the churn. -/
theorem processPendingDeposits_processed_add_carry_le {fork : Fork} {checks : SignatureChecks}
    -- The states share one fork, which is Electra or later.
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    -- The function `applyOne` applies one deposit to a state, and may fail.
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    -- Processing the pending deposits of `state` succeeds with `after`.
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    -- The deposit churn limit of `state` is some amount `churn`.
    ∃ (churn processed : Gwei), depositChurnLimitAtFork config state = .ok churn ∧
      -- The amount `processed` and the balance left at `after` fit that of `state` plus `churn`.
      processed.toNat + (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨_, churn, available, _, pass, _, carried, _, churnOk, availableOk, _, passOk, rfl, _,
    carriedEq⟩ := processPendingDeposits_pass_writes computed
  have value := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  have within := UInt64.le_iff_toNat_le.mp
    (passPendingDeposits_processed_le passOk UInt64.zero_le)
  refine ⟨churn, pass.1.processed, churnOk, ?_⟩
  show pass.1.processed.toNat + carried.toNat ≤ _
  rw [carriedEq]
  split <;> omega

/-- **A validator active at the end of a run from PQ was withdrawn at no earlier state.**

A deposit credited outside the churn goes to a withdrawn validator.

So it reaches no validator active at the end. -/
theorem Run.unwithdrawn_of_active_end {checks : SignatureChecks} {s y : ForkedBeaconState preset}
    (run : Run config checks s y) (pq : .pq ≤ s.fork) (orderedS : ExitsOrdered s.state)
    (orderedY : ExitsOrdered y.state)
    (mono : (getCurrentEpoch s.state).toNat ≤ (getCurrentEpoch y.state).toNat) {i : Nat}
    (active : ∀ w, y.state.validators.data[i]? = some w →
      isActiveValidator w (getCurrentEpoch y.state) = true)
    {w : Validator} (found : s.state.validators.data[i]? = some w) :
    ¬ w.withdrawableEpoch < getCurrentEpoch s.state + 1 := by
  -- Active at the end, it is unwithdrawn there: its exit is later, and its withdrawal no earlier.
  have unwithdrawn : ∀ v, y.state.validators.data[i]? = some v →
      getCurrentEpoch y.state < v.withdrawableEpoch ∧
        (v.slashed = true → getCurrentEpoch y.state < v.exitEpoch) := by
    intro v read
    have live := active v read
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
    have order := orderedY v (Array.mem_of_getElem? read)
    exact ⟨UInt64.lt_of_lt_of_le live.2 order, fun _ => live.2⟩
  have earlier := (StakeFall.unwithdrawn_after run pq orderedS unwithdrawn found).1
  intro early
  have lt := UInt64.lt_iff_toNat_lt.mp earlier
  have le := UInt64.lt_iff_toNat_lt.mp early
  have small : (getCurrentEpoch s.state).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch y.state).toNat_lt
    have := w.withdrawableEpoch.toNat_lt
    omega
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt small] at le
  omega

open DirectSafety in
/-- From PQ, an epoch replay's penalties are those of its rewards pass plus its slashing events.

Its rewards pass records rewards, penalty and inactivity events, whose penalties are its debits.

Its later events are slashing, deposit, consolidation and reserve events.

Of those only the slashing events count as penalties. -/
theorem epochReplay_penalties {f : Fork} (altair : .altair ≤ f)
    {cached : BeaconState preset f} {post : BalanceReplay preset f}
    (trace : EpochTrace (epochReplayAction (config := config) (checks := checks))
      EpochStage.prefixStages (cached, []) post) :
    ∃ just pass rewarded later, EpochStage.Edge config checks .justification cached just ∧
      EpochStage.Edge config checks .inactivity just pass ∧
      replayRewards (config := config) (pass, []) = .ok rewarded ∧
      post.2 = rewarded.2 ++ later ∧
      ∀ j, StakeFall.penalties j post.2 =
        (rewarded.2.map (DirectSafety.Apriori.Internal.penaltyDebit j)).sum +
          ((later.filter fun e => e.source = .slashings).map (StakeFall.penaltyFall j)).sum := by
  obtain ⟨just, pass, rewarded, later, justOk, passOk, replayed, split, laterSources,
    rewardSources⟩ := DirectSafety.Apriori.Internal.epochReplay_events altair trace
  refine ⟨just, pass, rewarded, later, justOk, passOk, replayed, split, fun j => ?_⟩
  have first : (rewarded.2.map (StakeFall.penaltyFall j)).sum =
      (rewarded.2.map (DirectSafety.Apriori.Internal.penaltyDebit j)).sum := by
    congr 1
    refine List.map_congr_left fun e member => ?_
    simp only [StakeFall.penaltyFall, DirectSafety.Apriori.Internal.penaltyDebit]
    rcases rewardSources e member with s | s | s <;> simp [s]
  have second : (later.map (StakeFall.penaltyFall j)).sum =
      ((later.filter fun e => e.source = .slashings).map (StakeFall.penaltyFall j)).sum := by
    clear split
    induction later with
    | nil => rfl
    | cons e rest ih =>
      have restSources : ∀ e ∈ rest, _ := fun e member => laterSources e (.tail _ member)
      rw [List.map_cons, List.sum_cons, ih restSources, List.filter_cons]
      by_cases slashing : e.source = .slashings
      · simp [slashing]
      · have zero : StakeFall.penaltyFall j e = 0 := by
          simp only [StakeFall.penaltyFall]
          rcases laterSources e (.head _) with s | s | s | ⟨_, s⟩ <;> simp_all
        simp [slashing, zero]
  simp only [StakeFall.penalties, split, List.map_append, List.sum_append, first, second]

open DirectSafety in
/-- From PQ, a slot records nothing, or the epoch replay of its cached state, across an epoch.

The replay runs only at the last slot of an epoch, so the slot then enters the next epoch. -/
theorem slot_events_pq {checks : SignatureChecks} {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    events = [] ∨ ∃ (cached : BeaconState preset z.fork) (post : BalanceReplay preset z.fork),
      processSlot z.state = .ok cached ∧
      epochBalanceReplay (config := config) (checks := checks) cached = .ok post ∧
      events = post.2 ∧ epochAt z + 1 = epochAt y := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have yEq : y = ⟨z.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  have crossed := StakeFall.upgradeBalanceReplay_of_pq (config := config) (checks := checks)
    (s := ⟨z.fork, advanced⟩) pq
  subst yEq
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, _⟩
  · obtain ⟨middle, -, recorded, replayOk, -⟩ :=
      epochBalanceReplay_result_before run.cached run.epoched epochOk
    have stepEvents := Step.balanceEvents_epoch_slot ok run.cachedOk run.liftedNextOk last replayOk
      advancedOk crossed
    have eventsEq := Except.ok.inj (replayed.symm.trans stepEvents)
    subst eventsEq
    refine .inr ⟨run.cached, (middle, recorded), run.cachedOk, replayOk, List.append_nil _, ?_⟩
    -- The next slot is a multiple of the epoch length, one past the slot of `z`.
    have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat last
    have dvd : preset.SLOTS_PER_EPOCH.toNat ∣ z.state.slot.toNat + 1 := by
      rw [← run.next_toNat]
      exact Nat.dvd_of_mod_eq_zero zero
    simp only [epochAt, getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    simp only [Nat.succ_div, dvd, ↓reduceIte]
  · left
    have stepEvents : (Step.slot ok).balanceEvents = .ok [] := by
      simp [Step.balanceEvents, run.cachedOk, run.liftedNextOk, inside, advancedOk, crossed,
        pure, Except.pure, bind, Except.bind]
    exact Except.ok.inj (replayed.symm.trans stepEvents)

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a run's penalty debits over any positions `S` are at most `B n` per epoch crossed.**

`B t` bounds the debits over `S` of an epoch replay that ends the `t`-th epoch after `x`.

`B` is monotone, and `n` is the count of epochs the run crosses.

Blocks record no penalty or inactivity event, and a slot records at most one epoch replay. -/
theorem Run.penaltyDebits_le {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) {B : Nat → Nat} (monotone : Monotone B)
    (pass : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∀ {cached : BeaconState preset m.fork} {post : BalanceReplay preset m.fork},
        processSlot m.state = .ok cached →
        epochBalanceReplay (config := config) (checks := checks) cached = .ok post →
        ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤ B (epochAt m + 1 - epochAt x)) :
    ∑ j ∈ S, (events.map (penaltyDebit j)).sum ≤
      (epochAt y - epochAt x) * B (epochAt y - epochAt x) := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have prior := ih earlierOk (fun pre' rest' same => pass pre' (rest'.snoc step)
      (by rw [same]; rfl))
    have grow : (epochAt m - epochAt x) * B (epochAt m - epochAt x) ≤
        (epochAt z - epochAt x) * B (epochAt z - epochAt x) :=
      Nat.mul_le_mul (by simp only [epochAt]; omega) (monotone (by simp only [epochAt]; omega))
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      simp only [List.map_append, List.sum_append, Finset.sum_add_distrib]
      cases step with
      | block engine signed due ok =>
        have free := Step.block_balanceEvents_no_penalties addedOk
        have zero : ∀ j, (added.map (penaltyDebit j)).sum = 0 := fun j =>
          List.sum_eq_zero fun _ member => by
            obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
            simp [penaltyDebit, (free e inside).1, (free e inside).2]
        simp only [zero, Finset.sum_const_zero, Nat.add_zero]
        omega
      | slot ok =>
        rcases slot_events_pq ok forkM addedOk with
          rfl | ⟨cached, post, cachedOk, replayOk, rfl, next⟩
        · simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, Nat.add_zero]
          omega
        · have one := pass pre (Run.nil.snoc (.slot ok)) rfl cachedOk replayOk
          have index : epochAt m + 1 - epochAt x = epochAt z - epochAt x := by
            rw [← next]
          have up : (epochAt m - epochAt x) * B (epochAt m - epochAt x) ≤
              (epochAt m - epochAt x) * B (epochAt z - epochAt x) :=
            Nat.mul_le_mul_left _ (monotone (by simp only [epochAt] at xm ⊢; omega))
          have more : (epochAt m - epochAt x) * B (epochAt z - epochAt x) +
              B (epochAt z - epochAt x) = (epochAt z - epochAt x) * B (epochAt z - epochAt x) := by
            rw [← Nat.succ_mul]
            congr 1
            rw [← next]
            simp only [epochAt] at xm ⊢
            omega
          rw [index] at one
          omega
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      omega

/-- The eligible weight of the positions of `S` in an attesting set's orbit. -/
def orbitWeight {f : Fork} (state : BeaconState preset f) (set : AttestingSet preset)
    (S : Finset Nat) : Nat :=
  ∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
    DirectSafety.Apriori.Internal.eligibleWeight state j else 0

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, one rewards pass's penalty debits over `S`, priced by `E`, `O`, `T` and `U`.**

`E` bounds the eligible weight of `S`, and `O` that of its members in the previous epoch's orbit.

`T` floors the base-reward total, `U` bounds the orbit's candidates per seat.

`maxScore` bounds the inactivity scores of `S`.

Every member pays its flag penalties once, and an orbit member `U - 1` more times.

The scaling of `get_flag_index_deltas` reaches only the orbit, and never the inactivity penalty. -/
theorem passPenalties_le_priced {f : Fork} (pq : .pq ≤ f) {state : BeaconState preset f}
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) {total : Gwei}
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    (inside : ∀ j ∈ S, j < state.validators.data.size) {maxScore : Nat}
    (capped : ∀ j ∈ S, ∀ score : UInt64,
      (state.inactivityScores (Nat.le_trans (by decide) pq)).data[j]? = some score →
        score.toNat ≤ maxScore)
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight state j ≤ E)
    (orbitLe : orbitWeight state set S ≤ O) (floor : T ≤ total.toNat)
    (positive : 0 < T) (uplift : set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      ((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt) +
        (U - 1) * (((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) +
        E * maxScore / (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  have kernel := passPenalties_le_pq pq indexable wellFormed read replayed active S inside capped
  -- Each flag price at the pass is at most the price of its bound at `T`.
  have rootLe : T.sqrt ≤ total.toNat.sqrt := Nat.sqrt_le_sqrt floor
  have rootPos : 0 < T.sqrt := Nat.sqrt_pos.mpr positive
  have denomPos : 0 < WEIGHT_DENOMINATOR.toNat * T.sqrt :=
    Nat.mul_pos (by decide) rootPos
  have price : ∀ {w W : Nat}, w ≤ W → ∀ c : Nat,
      c * w / (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) ≤
        c * W / (WEIGHT_DENOMINATOR.toNat * T.sqrt) := fun le c =>
    (Nat.div_le_div_right (Nat.mul_le_mul_left c le)).trans
      (Nat.div_le_div_left (Nat.mul_le_mul_left _ rootLe) denomPos)
  set c := ((participationFlagWeight f ⟨0, by decide⟩).toNat +
    (participationFlagWeight f ⟨1, by decide⟩).toNat) * preset.BASE_REWARD_FACTOR.toNat
  have flag := price weight c
  have orbitFlag := price orbitLe c
  unfold orbitWeight at orbitFlag
  -- The orbit's uplift is at most `U - 1` times the price of `O`.
  have scaled : (set.orbitCandidateCount.toNat - set.orbit.data.size) *
      (c * (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
          eligibleWeight state j else 0) /
        (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size ≤
      (U - 1) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) := by
    rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | seats
    · rw [empty, Nat.div_zero]
      exact Nat.zero_le _
    · refine Nat.div_le_of_le_mul ?_
      calc (set.orbitCandidateCount.toNat - set.orbit.data.size) * _
          ≤ ((U - 1) * set.orbit.data.size) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) := by
            refine Nat.mul_le_mul ?_ orbitFlag
            rw [Nat.sub_mul, Nat.one_mul]
            omega
        _ = set.orbit.data.size * ((U - 1) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt))) := by
            ring
  have inactivity : (∑ j ∈ S, eligibleWeight state j) * maxScore /
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) ≤
      E * maxScore / (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ weight)
  omega

open DirectSafety DirectSafety.Apriori.Internal in
/-- From PQ, a rewards pass records no penalty debit, or it read the previous epoch's set.

At genesis it records nothing; otherwise its orbit scaling reads that set first. -/
theorem replayRewards_read_pq {f : Fork} (pq : .pq ≤ f) {state : BeaconState preset f}
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) :
    (∀ j, (rewarded.2.map (penaltyDebit j)).sum = 0) ∨
      ∃ set, getAttestingSet state pq (getPreviousEpoch state) = .ok set := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · left
    simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at replayed
    subst replayed
    intro j
    rfl
  right
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sourceScaled, -⟩ :=
    replayRewards_passes_orbit (Nat.le_trans (by decide) pq) genesis replayed
  simp only [OrbitScaled, pq, ↓reduceDIte] at sourceScaled
  unfold scaleOrbitDeltas at sourceScaled
  obtain ⟨set, setOk, -⟩ := bind_ok_iff.mp sourceScaled
  exact ⟨set, liftAccessor_ok.mp setOk⟩

/-- The stages before an epoch's rewards keep the validators, the slot and the attesting sets.

So the rewards pass reads the registry and the sets of the slot's start `u`.

Well-formed sets and an indexable registry at `u` hold at the pass. -/
theorem epochPass_kept {f : Fork} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached just pass : BeaconState preset f} (cachedOk : processSlot u = .ok cached)
    (justified : EpochStage.Edge config checks .justification cached just)
    (scored : EpochStage.Edge config checks .inactivity just pass) :
    pass.validators = u.validators ∧ pass.slot = u.slot ∧ SetsKept u pass ∧
      (AttestingSetsWellFormed u → AttestingSetsWellFormed pass) ∧
      (u.RegistryIndexable → pass.RegistryIndexable) := by
  have one := justified.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have two := scored.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have cachedSets : SetsKept u cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact .of_eq
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  have validators : pass.validators = u.validators := two.1.trans one.1
  have slot : pass.slot = u.slot := two.2.2.2.2.trans one.2.2.2.2
  have sets : SetsKept u pass := cachedSets.trans
    ((setsKept_epochStage (by decide) (EpochStage.action_cases.mpr justified)).trans
      (setsKept_epochStage (by decide) (EpochStage.action_cases.mpr scored)))
  refine ⟨validators, slot, sets, fun wellFormed => ?_, fun indexable => ?_⟩
  · exact wellFormed.of_kept lookahead sets (by rw [validators])
      (UInt64.le_of_eq (by simp only [getCurrentEpoch, slot]))
      (fun _ _ _ => by simp only [isActiveAt, validators])
  · unfold BeaconState.RegistryIndexable at indexable ⊢
    rw [validators]
    exact indexable

/-- At an epoch's rewards pass, each score is at most a bound at the slot's start plus the bias.

The justification keeps the scores, and the inactivity update raises each by at most the bias. -/
theorem ScoresAtMost.pass {f : Fork} {checks : SignatureChecks} (altair : .altair ≤ f)
    {u cached just pass : BeaconState preset f} {bound : Nat}
    (scored : ScoresAtMost bound ⟨f, u⟩) (cachedOk : processSlot u = .ok cached)
    (justified : EpochStage.Edge config checks .justification cached just)
    (updated : EpochStage.Edge config checks .inactivity just pass) (j : Nat) (score : UInt64)
    (found : (pass.inactivityScores altair).data[j]? = some score) :
    score.toNat ≤ bound + config.INACTIVITY_SCORE_BIAS.toNat := by
  have justOk : processJustificationAndFinalization cached = .ok just := justified
  have updateOk : processInactivityUpdates config just altair = .ok pass := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using updated
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  have below : DirectSafety.Apriori.Internal.ScoresBelow (j + 1) bound ⟨f, just⟩ := by
    intro altair' i _ score' found'
    rw [processJustificationAndFinalization_inactivityScores justOk] at found'
    exact scored altair' score' (Array.mem_of_getElem? found')
  exact (DirectSafety.Apriori.Internal.ScoresBelow.inactivity altair updateOk below) altair j
    (Nat.lt_succ_self j) score found

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, one epoch replay's penalty debits over `S`, priced at the slot's start `u`.**

`E`, `O`, `T` and `U` are read at `u`: the pass reads the same validators, slot and attesting sets.

The scores at `u` are at most `bound`, so those at the pass are at most `bound` plus the bias. -/
theorem epochReplay_penaltyDebits_priced {f : Fork} {checks : SignatureChecks} (pq : .pq ≤ f)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached : BeaconState preset f} {post : BalanceReplay preset f}
    (cachedOk : processSlot u = .ok cached)
    (replayOk : epochBalanceReplay (config := config) (checks := checks) cached = .ok post)
    (wellFormed : AttestingSetsWellFormed u) (indexable : u.RegistryIndexable)
    {bound : Nat} (scored : ScoresAtMost bound ⟨f, u⟩)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < u.validators.data.size)
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight u j ≤ E)
    (orbitLe : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      orbitWeight u set S ≤ O)
    (floor : ∀ total, getBaseRewardTotal config u = .ok total → T ≤ total.toNat)
    (positive : 0 < T)
    (uplift : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤
      ((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt) +
        (U - 1) * (((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) +
        E * (bound + config.INACTIVITY_SCORE_BIAS.toNat) /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  obtain ⟨just, pass, rewarded, later, justified, updated, rewardedOk, split, laterSources,
    -⟩ := epochReplay_events altair (epochBalanceReplay_trace replayOk)
  obtain ⟨validators, slot, sets, wellKept, indexKept⟩ :=
    epochPass_kept lookahead cachedOk justified updated
  -- The later events record no penalty debit.
  have laterZero : ∀ j, (later.map (penaltyDebit j)).sum = 0 := fun j =>
    List.sum_eq_zero fun _ member => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      simp only [penaltyDebit]
      rcases laterSources e inside with s | s | s | ⟨_, s⟩ <;> simp [s]
  have total : ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum =
      ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [split, List.map_append, List.sum_append, laterZero, Nat.add_zero]
  rw [total]
  -- The pass reads the previous epoch's set, or records no debit.
  have passInside : ∀ j ∈ S, j < pass.validators.data.size := fun j member => by
    rw [validators]
    exact inside j member
  rcases replayRewards_read_pq pq rewardedOk with quiet | ⟨set, read⟩
  · rw [Finset.sum_eq_zero fun j _ => quiet j]
    exact Nat.zero_le _
  rcases replayRewards_penalty_scalar_cases altair (indexKept indexable) rewardedOk S passInside
    with ⟨totalGwei, -, totalOk, -⟩ | quiet
  swap
  · rw [quiet]
    exact Nat.zero_le _
  -- The pass reads the validators and the slot of `u`, so its reads are those at `u`.
  have previous : getPreviousEpoch pass = getPreviousEpoch u := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have totalAtU : getBaseRewardTotal config u = .ok totalGwei := by
    rw [← totalOk]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot]
  have readAtU : getAttestingSet u pq (getPreviousEpoch u) = .ok set := by
    rw [← previous, ← sets.getAttestingSet_eq pq]
    exact read
  have weightAtPass : ∑ j ∈ S, eligibleWeight pass j ≤ E := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) weight
    simp only [eligibleWeight, previous, validators]
  have orbitAtPass : orbitWeight pass set S ≤ O := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (orbitLe set readAtU)
    simp only [eligibleWeight, previous, validators]
  exact passPenalties_le_priced pq (indexKept indexable) (wellKept wellFormed) read rewardedOk
    totalOk S passInside
    (fun j _ score found => ScoresAtMost.pass altair scored cachedOk justified updated j score
      found)
    weightAtPass orbitAtPass (floor totalGwei totalAtU) positive (uplift set readAtU)

/-- The price of the flag penalties of eligible weight `E` at base-reward total `T`, unscaled. -/
def flagPenaltyPrice (preset : Preset) (E T : Nat) : Nat :=
  ((participationFlagWeight .pq ⟨0, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨1, by decide⟩).toNat) *
    preset.BASE_REWARD_FACTOR.toNat * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt)

/-- The price of one epoch's penalty debits, `t` epochs after a start with scores at most `bound`.

Every position pays its flag penalties once, at weight `E`.

The previous epoch's orbit members, at weight `O`, pay them `U - 1` more times, for its scaling.

The inactivity penalties read the scores, at most `bound` plus the bias per epoch. -/
def epochPenaltyPrice (preset : Preset) (config : Config) (E O T U bound t : Nat) : Nat :=
  flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
    E * (bound + config.INACTIVITY_SCORE_BIAS.toNat * t) /
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)

theorem epochPenaltyPrice_monotone (E O T U bound : Nat) :
    Monotone (epochPenaltyPrice preset config E O T U bound) := fun s t le => by
  unfold epochPenaltyPrice
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _))) _

/-- From PQ every fork is PQ, the last one. -/
theorem fork_eq_pq_of_le {f : Fork} (late : .pq ≤ f) : f = .pq := by
  cases f <;> first | rfl | exact absurd late (by decide)

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a run's penalty and inactivity debits over any positions `S`, priced a priori.**

They are at most `n` epoch prices, for the `n` epochs the run crosses, each read at `t = n`.

The positions of `S` are in the registry at `x`, and the sets at `x` are well formed.

The scores at `x` are at most `bound`.

At each state that splits the run the registry is indexable, and `S` weighs at most `E`.

There the members of `S` in the previous epoch's orbit weigh at most `O`.

There the base-reward total is at least `T`, and the previous set has at most `U` candidates a seat.
-/
theorem Run.penaltyDebits_priced {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    (wellFormed : AttestingSetsWellFormed x.state) {bound : Nat} (scored : ScoresAtMost bound x)
    {E O T U : Nat} (positive : 0 < T)
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → m.state.RegistryIndexable)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (events.map (penaltyDebit j)).sum ≤
      (epochAt y - epochAt x) *
        epochPenaltyPrice preset config E O T U bound (epochAt y - epochAt x) := by
  refine run.penaltyDebits_le pq replayed S (epochPenaltyPrice_monotone E O T U bound) ?_
  intro m toM rest same cached post cachedOk replayOk
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps toM.chainSteps)
  have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toM.chainSteps)
  have sizes := registryGrows_of_chainSteps toM.chainSteps
  obtain ⟨-, -, scoredM⟩ := toM.scoresAtMost pq scored
  have wellM := toM.attestingSetsWellFormed lookahead wellFormed
  have indexM := indexable toM rest same
  have weightM := weight toM rest same
  have floorM := floor toM rest same
  have upliftM := uplift toM rest same pqM
  have orbitM := orbitLe toM rest same pqM
  obtain ⟨mf, ms⟩ := m
  obtain rfl : mf = .pq := fork_eq_pq_of_le pqM
  have priced := epochReplay_penaltyDebits_priced (checks := checks) pqM lookahead cachedOk
    replayOk wellM indexM scoredM S (fun j member => Nat.lt_of_lt_of_le (inside j member) sizes)
    weightM orbitM floorM positive upliftM
  -- The pass's score cap is the start's bound plus the bias per epoch through `m`'s next epoch.
  have key : bound + config.INACTIVITY_SCORE_BIAS.toNat *
        ((getCurrentEpoch ms).toNat - (getCurrentEpoch x.state).toNat) +
        config.INACTIVITY_SCORE_BIAS.toNat =
      bound + config.INACTIVITY_SCORE_BIAS.toNat *
        ((getCurrentEpoch ms).toNat + 1 - (getCurrentEpoch x.state).toNat) := by
    have before : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch ms).toNat := xm
    rw [Nat.add_assoc, ← Nat.mul_succ]
    congr 2
    omega
  refine priced.trans (le_of_eq ?_)
  simp only [epochPenaltyPrice, flagPenaltyPrice, epochAt]
  rw [key]

/-! ## Slashings: no charge to a position unslashed at the end -/

/-- An increase of a balance lowers no balance. -/
theorem increaseBalance_actual_le {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {amount : Gwei} (ok : increaseBalance s index amount = .ok t)
    (i : Nat) : actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  cases found : s.balances.data[i]? with
  | none => simp [actualBalanceAt, found]
  | some balance =>
    obtain ⟨raised, located, value⟩ := balance_increaseBalance ok found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some]
    omega

open DirectSafety in
/-- At every fork, a slashing lowers no balance but the slashed validator's.

From Gloas it also cancels the builder payments of its blocks, which keeps the balances. -/
theorem slashValidator_other_le {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) {i : Nat} (other : index.toNat ≠ i) :
    actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  obtain ⟨run, final⟩ := slashValidator_ok ok
  have first : run.marked.balances = s.balances := by
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    simpa only [marked, BeaconState.putValidator] using coverage_exit run.exitedOk
  have debit : actualBalanceAt ⟨f, run.lowered⟩ i = actualBalanceAt ⟨f, s⟩ i := by
    obtain ⟨inside, lowered⟩ := decreaseBalance_eq_ok_iff.mp run.loweredOk
    simp [lowered, actualBalanceAt, BeaconState.putBalance, other, first]
  have one := increaseBalance_actual_le run.raisedOk i
  have two := increaseBalance_actual_le run.whistleblowerPaidOk i
  have last : actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, run.whistleblowerPaid⟩ i := by
    rw [final]
    simp only [actualBalanceAt, run.balances_result]
  omega

/-- Position `i` keeps its balance or gains from `s` to `t`, unless it is slashed at `t`.

A slashed flag at `i` persists from `s` to `t`. -/
def KeptUnlessSlashed {f : Fork} (i : Nat) (s t : BeaconState preset f) : Prop :=
  (slashedFlagAt t i ≠ some true → actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i) ∧
    (slashedFlagAt s i = some true → slashedFlagAt t i = some true)

theorem KeptUnlessSlashed.refl {f : Fork} (i : Nat) (s : BeaconState preset f) :
    KeptUnlessSlashed i s s :=
  ⟨fun _ => Nat.le_refl _, id⟩

theorem KeptUnlessSlashed.trans {f : Fork} {i : Nat} {s m t : BeaconState preset f}
    (first : KeptUnlessSlashed i s m) (second : KeptUnlessSlashed i m t) :
    KeptUnlessSlashed i s t :=
  ⟨fun open' => Nat.le_trans (first.1 fun slashed => open' (second.2 slashed)) (second.1 open'),
    fun slashed => second.2 (first.2 slashed)⟩

open DirectSafety in
/-- A slashing keeps every position unless it slashes it. -/
theorem KeptUnlessSlashed.of_slashValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) (i : Nat) :
    KeptUnlessSlashed i s t := by
  obtain ⟨marked, others⟩ := slashValidator_slashedFlag ok
  by_cases same : index.toNat = i
  · subst same
    have flagged : slashedFlagAt t index.toNat = some true := by
      simp only [slashedFlag, Except.map] at marked
      split at marked
      · cases marked
      · rename_i v found
        simp only [Except.ok.injEq] at marked
        simp [slashedFlagAt, getValidator_eq_ok_iff.mp found, marked]
    exact ⟨fun open' => absurd flagged open', fun _ => flagged⟩
  · rw [KeptUnlessSlashed, others i (Ne.symm same)]
    exact ⟨fun _ => slashValidator_other_le ok same, id⟩

/-- An attester slashing keeps every position unless it slashes it. -/
theorem KeptUnlessSlashed.of_processAttesterSlashing {f : Fork} {checks : SignatureChecks}
    {s t : BeaconState preset f} {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) (i : Nat) :
    KeptUnlessSlashed i s t :=
  foldlM_slashIfSlashable_rel (KeptUnlessSlashed i) (KeptUnlessSlashed.refl i)
    (fun one two => one.trans two) (fun _ _ slashed => .of_slashValidator slashed i)
    (foldlM_slashIfSlashable_of_processAttesterSlashing ok)

/-- A proposer slashing keeps every position unless it slashes it. -/
theorem KeptUnlessSlashed.of_processProposerSlashing {f : Fork} {checks : SignatureChecks}
    {s t : BeaconState preset f} {slashing : ProposerSlashing f}
    (ok : processProposerSlashing config checks s slashing = .ok t) (i : Nat) :
    KeptUnlessSlashed i s t :=
  .of_slashValidator (slashValidator_of_processProposerSlashing ok) i

/-- One Electra slashing penalty keeps the registry, and every balance but a slashed one's. -/
theorem applySlashingPenaltyElectra_keeps {f : Fork} {s t : BeaconState preset f}
    {perIncrement : Gwei} {k : Nat} (ok : applySlashingPenaltyElectra s perIncrement k = .ok t) :
    t.validators = s.validators ∧ ∀ i, slashedFlagAt s i ≠ some true →
      actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, s⟩ i := by
  unfold applySlashingPenaltyElectra at ok
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp ok
  split at rest
  · rename_i slashed
    obtain ⟨due, -, rest⟩ := bind_ok_iff.mp rest
    split at rest
    · obtain ⟨penalty, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨index, indexOk, rest⟩ := bind_ok_iff.mp rest
      have converted := Uint64.ofNatChecked_ok_iff.mp
        (mapError_ok_iff.mp (liftAccessor_ok.mp indexOk))
      obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp rest)
      refine ⟨rfl, fun i open' => ?_⟩
      -- The penalty writes position `k`, whose validator is slashed.
      have readK : s.validators.data[k]? = some v := by
        have read := liftAccessor_ok.mp found
        unfold getValidatorAt at read
        split at read
        · rename_i w located
          cases read
          exact located
        · simp only [bind_ok_iff] at read
          obtain ⟨_, _, read⟩ := read
          cases read
      have other : index.toNat ≠ i := by
        intro same
        apply open'
        rw [← same, converted.2]
        simp [slashedFlagAt, readK, slashed]
      simp [actualBalanceAt, BeaconState.putBalance, other]
    · cases rest
      exact ⟨rfl, fun _ _ => rfl⟩
  · cases rest
    exact ⟨rfl, fun _ _ => rfl⟩

/-- A fold of Electra slashing penalties keeps the registry, and every unslashed balance. -/
theorem foldlM_applySlashingPenaltyElectra_keeps {f : Fork} {perIncrement : Gwei} :
    ∀ {indices : List Nat} {s t : BeaconState preset f},
      indices.foldlM (applySlashingPenaltyElectra · perIncrement ·) s = .ok t →
      t.validators = s.validators ∧ ∀ i, slashedFlagAt s i ≠ some true →
        actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, s⟩ i
  | [], _, _, ok => by
    cases ok
    exact ⟨rfl, fun _ _ => rfl⟩
  | k :: rest, s, t, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    obtain ⟨sameOne, keepOne⟩ := applySlashingPenaltyElectra_keeps first
    obtain ⟨sameTwo, keepTwo⟩ := foldlM_applySlashingPenaltyElectra_keeps tail
    refine ⟨sameTwo.trans sameOne, fun i open' => ?_⟩
    have open'' : slashedFlagAt middle i ≠ some true := by
      simpa only [slashedFlagAt, sameOne] using open'
    rw [keepTwo i open'', keepOne i open']

/-- From Electra, the epoch slashings pass keeps every position unless it is slashed.

Each penalty returns the state at once for an unslashed validator, and writes only balances.

So it keeps every slashed flag, at any registry size. -/
theorem KeptUnlessSlashed.of_processSlashings {f : Fork} (electra : .pectra ≤ f)
    {s t : BeaconState preset f} (ok : processSlashings s = .ok t) (i : Nat) :
    KeptUnlessSlashed i s t := by
  simp only [processSlashings, electra, ↓reduceIte, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, fold⟩ := ok
  obtain ⟨validators, kept⟩ := foldlM_applySlashingPenaltyElectra_keeps fold
  have flags : slashedFlagAt t i = slashedFlagAt s i := by
    simp only [slashedFlagAt, validators]
  refine ⟨fun open' => ?_, fun slashed => flags ▸ slashed⟩
  rw [kept i (flags ▸ open')]

/-- A position unslashed at a later state was unslashed at an earlier one, since flags persist. -/
theorem slashedFlagAt_open_of_persistence {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (persists : SlashedPersistence s t) {i : Nat}
    (open' : slashedFlagAt t i ≠ some true) : slashedFlagAt s i ≠ some true := by
  intro slashed
  cases found : s.validators.data[i]? with
  | none => simp [slashedFlagAt, found] at slashed
  | some v =>
    simp only [slashedFlagAt, found, Option.map_some, Option.some.injEq] at slashed
    obtain ⟨w, located, flagged⟩ := persists i v found slashed
    exact open' (by simp [slashedFlagAt, located, flagged])

open DirectSafety in
/-- **From PQ, no slashing event of a run lowers a position unslashed at the run's end.**

The run starts from a state that holds the invariant of the transition. -/
theorem Run.slashings_kept {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (holds : Invariant x.state) (run : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    ∀ e ∈ events, e.source = .slashings → ∀ i, slashedFlagAt y.state i ≠ some true →
      actualBalanceAt e.before i ≤ actualBalanceAt e.after i := by
  induction run generalizing events with
  | nil =>
    cases replayed
    intro e member
    cases member
  | @snoc m z pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have back := step.slashedPersistence
    have prior : ∀ e ∈ earlier, e.source = .slashings → ∀ i, slashedFlagAt z.state i ≠ some true →
        actualBalanceAt e.before i ≤ actualBalanceAt e.after i := fun e member source i open' =>
      ih earlierOk e member source i (slashedFlagAt_open_of_persistence back open')
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      intro e member source i open'
      rcases List.mem_append.mp member with old | new
      · exact prior e old source i open'
      obtain ⟨⟨fork, s, t, later, before, after, operation⟩, persists⟩ :=
        step.balanceEvents_slashings_any_fork (pre.invariant holds) addedOk e new source
      have electra : .pectra ≤ fork :=
        Nat.le_trans (by decide) (Nat.le_trans pq
          (Nat.le_trans (fork_le_of_chainSteps pre.chainSteps) later))
      have kept : KeptUnlessSlashed i s t := by
        rcases operation with ok | ⟨_, ok⟩ | ⟨_, ok⟩
        · exact .of_processSlashings electra ok i
        · exact .of_processProposerSlashing ok i
        · exact .of_processAttesterSlashing ok i
      rw [after] at persists
      rw [before, after]
      exact kept.1 (slashedFlagAt_open_of_persistence persists open')
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact prior

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a position unslashed at a run's end pays only penalty and inactivity debits.**

The slashing events of the run lower it by nothing, so its `StakeFall.penalties` are those debits.
-/
theorem Run.penalties_eq_debits_of_unslashed {checks : SignatureChecks}
    {x y : ForkedBeaconState preset} (holds : Invariant x.state) (run : Run config checks x y)
    (pq : .pq ≤ x.fork) {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events) {j : Nat}
    (open' : slashedFlagAt y.state j ≠ some true) :
    StakeFall.penalties j events = (events.map (penaltyDebit j)).sum := by
  have kept := run.slashings_kept holds pq replayed
  unfold StakeFall.penalties
  congr 1
  refine List.map_congr_left fun e member => ?_
  by_cases slashing : e.source = .slashings
  · have le := kept e member slashing j open'
    simp only [StakeFall.penaltyFall, penaltyDebit, slashing]
    simp only [reduceCtorEq, or_true, ↓reduceIte, or_self]
    omega
  · simp only [StakeFall.penaltyFall, penaltyDebit, slashing, or_false]

/-- The positions unslashed at `x` and slashed at `y`. -/
def newlySlashed (x y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range y.state.validators.data.size).filter fun i =>
    (!(x.state.validators.data[i]?.map (·.slashed)).getD false &&
      (y.state.validators.data[i]?.map (·.slashed)).getD false) = true

/-- A slashed flag that persists stays set at the later state. -/
theorem SlashedPersistence.flag {f h : Fork} {s : BeaconState preset f} {t : BeaconState preset h}
    (kept : SlashedPersistence s t) (i : Nat)
    (flag : (s.validators.data[i]?.map (·.slashed)).getD false = true) :
    (t.validators.data[i]?.map (·.slashed)).getD false = true := by
  cases read : s.validators.data[i]? with
  | none => simp [read] at flag
  | some v =>
    obtain ⟨w, found, marked⟩ := kept i v read (by simpa [read] using flag)
    simp [found, marked]

/-- Counts of newly slashed events along two pieces of a run add to at most one, as flags persist.
-/
theorem slashCount_append (a b c : Bool) {p q : Nat} (mono : a = true → b = true)
    (next : b = true → c = true) (first : p ≤ if (!a && b) = true then 1 else 0)
    (second : q ≤ if (!b && c) = true then 1 else 0) :
    p + q ≤ if (!a && c) = true then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> simp_all

open DirectSafety in
/-- From PQ, a run's slashing events pay one whistleblower reward per position they newly slash.

A slashing event's credit limit is at most `c` per position it newly slashes.

Here `c` is `MAX_EFFECTIVE_BALANCE_IZAR / WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA`.

Each position is newly slashed by at most one event of the run.

It is so only if it is unslashed at `x` and slashed at `y`. -/
theorem Run.whistleblower_sites {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    (∀ e ∈ events, e.source = .slashings → e.creditLimit ≤
      ∑ i ∈ Finset.range e.before.state.validators.data.size,
        if !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
            (e.after.state.validators.data[i]?.map (·.slashed)).getD false then
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat
        else 0) ∧
    ∀ i : Nat, (events.countP fun e =>
      !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
        (e.after.state.validators.data[i]?.map (·.slashed)).getD false) ≤
      if !(x.state.validators.data[i]?.map (·.slashed)).getD false &&
          (y.state.validators.data[i]?.map (·.slashed)).getD false then 1 else 0 := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc middle last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    obtain ⟨support, counted⟩ := ih priorOk
    have early := (pre.slashedPersistence).flag
    have late := (step.slashedPersistence).flag
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      have reach := history.append pre
      obtain ⟨credit, once⟩ :=
        step.balanceEvents_whistleblower_any_fork (reach.invariant genesis.invariant) addedOk
      have pqM : .pq ≤ middle.fork :=
        Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have quotient :
          (EthLib.Consensus.parameters preset middle.fork).WHISTLEBLOWER_REWARD_QUOTIENT =
            preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA := by
        have electra : Fork.pectra ≤ middle.fork := Nat.le_trans (by decide) pqM
        simp [EthLib.Consensus.parameters, electra]
      have capped (i : Nat) :
          effectiveAt middle i ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        unfold effectiveAt
        cases found : middle.state.validators.data[i]? with
        | none => simp
        | some v =>
          have le := reach.effectiveBalance_capped genesis caps
            (fun _ => raised (Nat.le_trans (by decide) pq)) v (Array.mem_of_getElem? found)
          rw [capMaxAt_of_pq pqM] at le
          simpa using UInt64.le_iff_toNat_le.mp le
      refine ⟨fun e member source => ?_, fun i => ?_⟩
      · rcases List.mem_append.mp member with old | new
        · exact support e old source
        · refine (credit e new source).trans (Finset.sum_le_sum fun i _ => ?_)
          split
          · rw [quotient]
            exact Nat.div_le_div_right (capped i)
          · exact Nat.le_refl _
      · rw [List.countP_append]
        exact slashCount_append _ _ _ (early i) (late i) (counted i) (once i)
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact ⟨support, fun i => by
        simpa using slashCount_append _ _ _ (early i) (late i) (counted i) (q := 0) (Nat.zero_le _)⟩

open DirectSafety in
/-- **From PQ, the slashing events of a tail pay one whistleblower reward per newly slashed.**

Their credits over the tail's replay are at most `newlySlashed x y` counted, times one reward `c`.

Here `c` is `MAX_EFFECTIVE_BALANCE_IZAR / WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA`.

The credits are those of the reporter and the proposer, both paid from the slashing operation. -/
theorem Run.whistleblowerCredits_le {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    (events.map fun e => if e.source = .slashings then e.credits else 0).sum ≤
      (newlySlashed x y).card *
        (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
          preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) := by
  obtain ⟨support, once⟩ := history.whistleblower_sites genesis tail pq caps raised replayed
  obtain ⟨found, foundOk, bounded⟩ := history.balanceEvents_bounded tail genesis high
  rw [replayed, Except.ok.injEq] at foundOk
  subst foundOk
  set c := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat
  let newly (e : BalanceEvent preset) (i : Nat) : Bool :=
    !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
      (e.after.state.validators.data[i]?.map (·.slashed)).getD false
  -- Every event's registry fits one range.
  set B := (events.map fun e => e.before.state.validators.data.size).sum
  have each : ∀ e ∈ events, (if e.source = .slashings then e.credits else 0) ≤
      ∑ i ∈ Finset.range B, if newly e i then c else 0 := by
    intro e member
    split
    · rename_i source
      refine (bounded e member).1.trans ((support e member source).trans ?_)
      apply Finset.sum_le_sum_of_subset
      exact Finset.range_mono (List.le_sum_of_mem (List.mem_map_of_mem member))
    · exact Nat.zero_le _
  clear_value B
  -- Exchange the sums, then count each position once.
  have exchange (l : List (BalanceEvent preset)) :
      (l.map fun e => ∑ i ∈ Finset.range B, if newly e i then c else 0).sum =
        ∑ i ∈ Finset.range B, (l.countP fun e => newly e i) * c := by
    induction l with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, Nat.add_mul,
        Finset.sum_add_distrib]
      rw [ih, Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      cases newly e i <;> simp
  calc (events.map fun e => if e.source = .slashings then e.credits else 0).sum
      ≤ (events.map fun e => ∑ i ∈ Finset.range B, if newly e i then c else 0).sum :=
        List.sum_le_sum each
    _ = ∑ i ∈ Finset.range B, (events.countP fun e => newly e i) * c := exchange events
    _ ≤ ∑ i ∈ Finset.range B,
        if !(x.state.validators.data[i]?.map (·.slashed)).getD false &&
          (y.state.validators.data[i]?.map (·.slashed)).getD false then c else 0 :=
        Finset.sum_le_sum fun i _ => by
          have one : (events.countP fun e => newly e i) ≤ _ := once i
          split
          · rename_i fresh
            simp only [fresh, ↓reduceIte] at one
            simpa using Nat.mul_le_mul_right c one
          · rename_i old
            simp only [old] at one
            rw [Nat.le_zero.mp one, Nat.zero_mul]
    _ = ((Finset.range B).filter fun i =>
          (!(x.state.validators.data[i]?.map (·.slashed)).getD false &&
            (y.state.validators.data[i]?.map (·.slashed)).getD false) = true).card * c := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (newlySlashed x y).card * c := by
        apply Nat.mul_le_mul_right
        apply Finset.card_le_card
        intro i member
        obtain ⟨-, flags⟩ := Finset.mem_filter.mp member
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, flags⟩
        by_contra outside
        simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at flags

/-- A sum over validator indices is the sum over their positions. -/
theorem sum_toNat_image (S : Finset ValidatorIndex) (g : Nat → Nat) :
    ∑ v ∈ S, g v.toNat = ∑ j ∈ S.image UInt64.toNat, g j :=
  (Finset.sum_image fun _ _ _ _ same => UInt64.toNat_inj.mp same).symm

open DirectSafety DirectSafety.Apriori.Internal in
/-- **(2), unslashed form: from PQ, the penalties of members of `S` unslashed at the tail's end.**

The tail runs from `x`, on a run from genesis, to `y`, crossing `n = epochAt y − epochAt x` epochs.

Its penalties over `S` are at most `n` epoch prices, each read at `n`.

At `x` the members are in the registry and the scores are at most `bound`.

At each state that splits the tail the registry is indexable, and `S` weighs at most `E`.

There the base-reward total is at least `T`, and the previous set has at most `U` candidates a seat.
-/
theorem Run.penalties_sum_le {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.state.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt y.state v.toNat ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x)
    {E O T U : Nat} (positive : 0 < T)
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → m.state.RegistryIndexable)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∑ v ∈ S, eligibleWeight m.state v.toNat ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (S.image UInt64.toNat) ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ v ∈ S, StakeFall.penalties v.toNat events ≤
      (epochAt y - epochAt x) *
        epochPenaltyPrice preset config E O T U bound (epochAt y - epochAt x) := by
  have holds := history.invariant genesis.invariant
  have wellFormed : AttestingSetsWellFormed x.state :=
    history.attestingSetsWellFormed lookahead
      (.of_lt (by rw [genesis.phase0]; decide) _)
  have each : ∀ v ∈ S, StakeFall.penalties v.toNat events =
      (events.map (penaltyDebit v.toNat)).sum := fun v member =>
    tail.penalties_eq_debits_of_unslashed holds pq replayed (unslashed v member)
  rw [Finset.sum_congr rfl each, sum_toNat_image S (fun j => (events.map (penaltyDebit j)).sum)]
  refine tail.penaltyDebits_priced pq lookahead replayed (S.image UInt64.toNat) ?_ wellFormed
    scored positive indexable ?_ orbitLe floor uplift
  · intro j member
    obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
    exact inside v chosen
  · intro m toM rest same
    rw [← sum_toNat_image S (eligibleWeight m.state)]
    exact weight toM rest same

open DirectSafety DirectSafety.Apriori.Internal in
/-- **(2), unslashed form within a horizon: `Run.penalties_sum_le` with `x`'s registry room.**

The tail from `x` ends by `horizon`, and `x`'s registry leaves room for the deposits up to it.

So every state that splits the tail has its registry within the limit, and so indexable. -/
theorem Run.penalties_sum_le_of_room {checks : SignatureChecks} {g : ForkedBeaconState preset}
    {x y : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, y⟩)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : getCurrentEpoch y ≤ horizon)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt y v.toNat ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩)
    {E O T U : Nat} (positive : 0 < T)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest →
      ∑ v ∈ S, eligibleWeight m.state v.toNat ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (S.image UInt64.toNat) ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ v ∈ S, StakeFall.penalties v.toNat events ≤
      (epochAt (⟨.pq, y⟩ : ForkedBeaconState preset) -
          epochAt (⟨.pq, x⟩ : ForkedBeaconState preset)) *
        epochPenaltyPrice preset config E O T U bound
          (epochAt (⟨.pq, y⟩ : ForkedBeaconState preset) -
            epochAt (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  refine Run.penalties_sum_le genesis history tail (Nat.le_refl _) lookahead replayed S inside
    unslashed scored positive ?_ weight orbitLe floor uplift
  intro m pre rest _
  obtain ⟨mf, ms⟩ := m
  obtain rfl : mf = .pq :=
    fork_eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
  have epochs := currentEpoch_le_of_chainSteps rest.chainSteps
  exact (pre.registryWithinLimit_of_room (UInt64.le_trans epochs inHorizon)
    fun _ => room).indexable

open DirectSafety.Apriori.Internal in
/-- From PQ, on a run from genesis, each eligible weight is at most `MAX_EFFECTIVE_BALANCE_IZAR`.
-/
theorem eligibleWeight_le_max {checks : SignatureChecks} {g m : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g m) (caps : CapOrder preset)
    (raised : .izar ≤ m.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ m.fork) (j : Nat) :
    eligibleWeight m.state j ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  unfold eligibleWeight
  split
  · rename_i v found
    split
    · have capped := run.effectiveBalance_capped genesis caps raised v
        (Array.mem_of_getElem? found)
      rw [capMaxAt_of_pq pq] at capped
      exact UInt64.le_iff_toNat_le.mp capped
    · exact Nat.zero_le _
  · exact Nat.zero_le _

open DirectSafety DirectSafety.Apriori.Internal in
/-- **(2), unslashed `_card` form: `E` is `S.card · MAX_EFFECTIVE_BALANCE_IZAR`.**

It is `Run.penalties_sum_le_of_room` with the eligible weight bounded by the caps. -/
theorem Run.penalties_sum_le_card {checks : SignatureChecks} {g : ForkedBeaconState preset}
    {x y : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, y⟩) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : getCurrentEpoch y ≤ horizon)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt y v.toNat ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ v ∈ S, StakeFall.penalties v.toNat events ≤
      (epochAt (⟨.pq, y⟩ : ForkedBeaconState preset) -
          epochAt (⟨.pq, x⟩ : ForkedBeaconState preset)) *
        epochPenaltyPrice preset config (S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
          (S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U bound
          (epochAt (⟨.pq, y⟩ : ForkedBeaconState preset) -
            epochAt (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  -- Every eligible weight is at most the cap, so `S` and its orbit members weigh at most `K` caps.
  have capped : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∑ v ∈ S, eligibleWeight m.state v.toNat ≤
        S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
    intro m pre
    have late : .pq ≤ m.fork := fork_le_of_chainSteps pre.chainSteps
    calc ∑ v ∈ S, eligibleWeight m.state v.toNat
        ≤ ∑ _v ∈ S, preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
          Finset.sum_le_sum fun v _ =>
            eligibleWeight_le_max genesis (history.append pre) caps (fun _ => raised) late v.toNat
      _ = S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
          rw [Finset.sum_const, smul_eq_mul]
  refine Run.penalties_sum_le_of_room genesis history tail lookahead room inHorizon replayed S
    inside unslashed scored positive ?_ ?_ floor uplift
  · intro m pre _ _
    exact capped pre
  · intro m pre _ _ _ set _
    refine le_trans ?_ (capped pre)
    rw [sum_toNat_image S (eligibleWeight m.state)]
    exact Finset.sum_le_sum fun j _ => by split <;> omega

/-- From PQ, on a run from genesis, the members of `S` in an orbit weigh at most `ORBIT_SIZE` caps.

The orbit holds at most `ORBIT_SIZE` positions (`Run.attestingSetsSized_of_lt`).

Each has an eligible weight of at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem orbitWeight_le_orbitSize {checks : SignatureChecks} {g m : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g m) (caps : CapOrder preset)
    (raised : .izar ≤ m.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (late : .pq ≤ m.fork) {epoch : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet m.state late epoch = .ok set) (S : Finset Nat) :
    orbitWeight m.state set S ≤
      config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  have sized := (run.attestingSetsSized_of_lt (config := config)
    (by rw [genesis.phase0]; decide)) late epoch set read
  let O := set.orbit.data.toList.map (·.toNat)
  unfold orbitWeight
  rw [← Finset.sum_filter]
  have sub : S.filter (· ∈ O) ⊆ O.toFinset := fun j member =>
    List.mem_toFinset.mpr (Finset.mem_filter.mp member).2
  have card : (S.filter (· ∈ O)).card ≤ config.ORBIT_SIZE.toNat :=
    (Finset.card_le_card sub).trans ((List.toFinset_card_le O).trans
      (by simpa [O] using sized.2))
  calc ∑ j ∈ S.filter (· ∈ O), DirectSafety.Apriori.Internal.eligibleWeight m.state j
      ≤ (S.filter (· ∈ O)).card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        rw [← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun j _ =>
          eligibleWeight_le_max genesis run caps raised late j
    _ ≤ config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
        Nat.mul_le_mul_right _ card

open DirectSafety DirectSafety.Apriori.Internal in
/-- **(2), unslashed `_card` form with the orbit's size: `O` is `ORBIT_SIZE` caps.**

`E` is `S.card · MAX_EFFECTIVE_BALANCE_IZAR`, and `O` is `ORBIT_SIZE` of the same caps.

At most `ORBIT_SIZE` members of `S` sit in the previous epoch's orbit.

It adds no premise on the tail's states beyond `floor` and `uplift`. -/
theorem Run.penalties_sum_le_card_orbit {checks : SignatureChecks} {g : ForkedBeaconState preset}
    {x y : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, y⟩) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : getCurrentEpoch y ≤ horizon)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt y v.toNat ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, x⟩ m)
      (rest : Run config checks m ⟨.pq, y⟩), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ v ∈ S, StakeFall.penalties v.toNat events ≤
      (epochAt (⟨.pq, y⟩ : ForkedBeaconState preset) -
          epochAt (⟨.pq, x⟩ : ForkedBeaconState preset)) *
        epochPenaltyPrice preset config (S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U bound
          (epochAt (⟨.pq, y⟩ : ForkedBeaconState preset) -
            epochAt (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  refine Run.penalties_sum_le_of_room genesis history tail lookahead room inHorizon replayed S
    inside unslashed scored positive ?_ ?_ floor uplift
  · intro m pre _ _
    have late : .pq ≤ m.fork := fork_le_of_chainSteps pre.chainSteps
    calc ∑ v ∈ S, eligibleWeight m.state v.toNat
        ≤ ∑ _v ∈ S, preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
          Finset.sum_le_sum fun v _ =>
            eligibleWeight_le_max genesis (history.append pre) caps (fun _ => raised) late v.toNat
      _ = S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
          rw [Finset.sum_const, smul_eq_mul]
  · intro m pre _ _ late set read
    exact orbitWeight_le_orbitSize genesis (history.append pre) caps (fun _ => raised) late read _

/-! ## Proposer credits: each attestation's credit is paid by the flags it sets -/

/-- **From Altair, an attestation's rises over positions `S`, times 448, are paid by its flags.**

An attestation raises only its proposer's balance, by its credit (`attestation_credit`).

So the rises over `S` are at most that credit, and 448 times it is at most the flag growth.

The positions of `S` fit a validator index. -/
theorem attestation_rises_le_flags {f : Fork} (altair : .altair ≤ f)
    {checks : SignatureChecks} {s t : BeaconState preset f} {att : Attestation preset f}
    {parent : Slot} (ok : processAttestation config checks s parent att = .ok t)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) (base : Nat → Nat) {count : Nat}
    (big : 2 ^ 64 ≤ count) (members : BlockCredits.MembersActive s)
    (reads : ∀ (index : ValidatorIndex) (total reward : Gwei) (target : Epoch),
      (target = getPreviousEpoch s ∨ target = getCurrentEpoch s) →
      isActiveAt s target index.toNat = true →
      (∃ config : Config, getBaseRewardTotal config s = .ok total) →
      attesterRewardAt s total index target = .ok reward → reward.toNat ≤ base index.toNat) :
    (∑ i ∈ S, (actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i)) * 448 +
        recentFlagSum s altair base count ≤ recentFlagSum t altair base count := by
  obtain ⟨proposer, credit, -, ledger, flags⟩ := BlockCredits.attestation_credit altair ok
  have paid := flags base big members reads
  have denominator : (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) *
      WEIGHT_DENOMINATOR.toNat / PROPOSER_WEIGHT.toNat = 448 := by decide
  rw [denominator] at paid
  -- Only the proposer's position rises, by at most the credit.
  have each : ∀ i ∈ S, actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i ≤
      if i = proposer.toNat then credit else 0 := by
    intro i member
    have same : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (fits i member)
    have up : actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i +
        if UInt64.ofNat i = proposer then credit else 0 := by
      have raw := ledger.up (UInt64.ofNat i)
      simp only [Pi.zero_apply, Nat.add_zero, same] at raw
      exact raw
    by_cases here : i = proposer.toNat
    · have back : UInt64.ofNat i = proposer := by
        rw [here]
        exact UInt64.ofNat_toNat
      simp only [back, ↓reduceIte] at up
      split <;> omega
    · have other : UInt64.ofNat i ≠ proposer := fun eq => here (eq ▸ same.symm)
      simp only [other, ↓reduceIte, Nat.add_zero] at up
      split <;> omega
  have total : ∑ i ∈ S, (actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i) ≤ credit :=
    (Finset.sum_le_sum each).trans (by
      rw [Finset.sum_ite_eq']
      split <;> omega)
  calc (∑ i ∈ S, (actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i)) * 448 +
        recentFlagSum s altair base count
      ≤ credit * 448 + recentFlagSum s altair base count :=
        Nat.add_le_add_right (Nat.mul_le_mul_right 448 total) _
    _ ≤ recentFlagSum t altair base count := paid

/-- From PQ, two states with the same validators, slot and attesting sets read the same rewards.

So a weight of the attester rewards read at one bounds those read at the other. -/
theorem reads_of_same {f : Fork} (pq : .pq ≤ f) {s t : BeaconState preset f}
    (validators : t.validators = s.validators) (slot : t.slot = s.slot) (sets : SetsKept s t)
    {base : Nat → Nat} (reads : BlockCredits.Reads s base) : BlockCredits.Reads t base := by
  intro index total reward target recent active totalOk rewardOk
  have current : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch t = getPreviousEpoch s := by
    simp only [getPreviousEpoch, current]
  rw [previous, current] at recent
  have activeS : isActiveAt s target index.toNat = true := by
    simpa only [isActiveAt, validators] using active
  have totalS : ∃ config : Config, getBaseRewardTotal config s = .ok total := by
    obtain ⟨config, ok⟩ := totalOk
    refine ⟨config, ?_⟩
    rw [← ok]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot]
  have base' : getBaseReward t total index = getBaseReward s total index := by
    unfold getBaseReward getValidator
    rw [validators]
  rw [BlockCredits.attesterRewardAt_congr sets base'] at rewardOk
  exact reads index total reward target recent activeS totalS rewardOk

/-- From PQ, two states with the same validators, slot and attesting sets keep members active. -/
theorem membersActive_of_same {f : Fork} {s t : BeaconState preset f}
    (validators : t.validators = s.validators) (slot : t.slot = s.slot) (sets : SetsKept s t)
    (held : BlockCredits.MembersActive s) : BlockCredits.MembersActive t := by
  intro pq epoch set le read member listed
  have current : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  rw [current] at le
  rw [sets.getAttestingSet_eq] at read
  simpa only [isActiveAt, validators] using held pq epoch set le read member listed

open DirectSafety in
/-- **From PQ, a block's attestation events credit `S` at most the flag growth over 448.**

The events are those of the fold of `recordBalance .rewards` over the block's attestations.

It keeps the validators, the slot and the attesting sets, so the weights read at its start hold.
-/
theorem attestations_rises_le_flags {f : Fork} (pq : .pq ≤ f) {checks : SignatureChecks}
    (parent : Slot)
    (limits : Attestation preset f → BeaconState preset f → Except TransitionError (Nat × Nat))
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) (base : Nat → Nat) {count : Nat}
    (big : 2 ^ 64 ≤ count) :
    ∀ (atts : List (Attestation preset f)) {pre post : BalanceReplay preset f},
      atts.foldlM (fun pre att => recordBalance .rewards (limits att)
        (processAttestation config checks · parent att) pre) pre = .ok post →
      BlockCredits.MembersActive pre.1 → BlockCredits.Reads pre.1 base →
      ∃ added, post.2 = pre.2 ++ added ∧
        (added.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum * 448 +
            recentFlagSum pre.1 (Nat.le_trans (by decide) pq) base count ≤
          recentFlagSum post.1 (Nat.le_trans (by decide) pq) base count ∧
        post.1.validators = pre.1.validators ∧ post.1.slot = pre.1.slot ∧ SetsKept pre.1 post.1
  | [], pre, post, ok, _, _ => by
    cases ok
    exact ⟨[], by simp, by simp, rfl, rfl, SetsKept.refl _⟩
  | att :: rest, pre, post, ok, members, reads => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨⟨credit, debit⟩, -, after, computed, rfl⟩ := first
    have validators := (processAttestation_registry computed).1
    have slot := (frame_processAttestation computed).slot
    have sets := setsKept_processAttestation computed
    have step := attestation_rises_le_flags (Nat.le_trans (by decide) pq) computed S fits base big
      members reads
    obtain ⟨added, split, flags, validators', slot', sets'⟩ :=
      attestations_rises_le_flags pq parent limits S fits base big rest tail
        (membersActive_of_same validators slot sets members)
        (reads_of_same pq validators slot sets reads)
    refine ⟨⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ :: added, ?_, ?_,
      validators'.trans validators, slot'.trans slot, sets.trans sets'⟩
    · rw [split]
      simp
    · have head : (∑ i ∈ S, StakeFall.creditAt i
          (⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ : BalanceEvent preset)) =
          ∑ i ∈ S, (actualBalanceAt ⟨f, after⟩ i - actualBalanceAt ⟨f, pre.1⟩ i) := rfl
      simp only [List.map_cons, List.sum_cons]
      rw [head, Nat.add_mul]
      generalize ∑ i ∈ S, (actualBalanceAt ⟨f, after⟩ i - actualBalanceAt ⟨f, pre.1⟩ i) = A
        at step ⊢
      generalize (added.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = B at flags ⊢
      generalize recentFlagSum pre.1 (Nat.le_trans (by decide) pq) base count = R0 at step ⊢
      generalize recentFlagSum after (Nat.le_trans (by decide) pq) base count = R1 at step flags
      generalize recentFlagSum post.1 (Nat.le_trans (by decide) pq) base count = R2 at flags ⊢
      calc A * 448 + B * 448 + R0 = B * 448 + (A * 448 + R0) := by ring
        _ ≤ B * 448 + R1 := Nat.add_le_add_left step _
        _ ≤ R2 := flags

/-! ## The rise charge, at the cap or below it

`DirectSafety.riseChargesAt` (task 381) charges every key four terms.

They are its credits, the window term, its opening surplus and its cap's rise.

A key of `x` at its cap there need not pay its credits.

Its effective balance at the end is at most its cap there.

So it rises from its least price by at most its cap's rise and its fall to that price.

The fall's charges bound that fall.

This bounds the net rise between the least price and the end only.

A caller that charges each hop of a run, such as a per-hop `moves`, cannot read it. -/

section RiseTight

open DirectSafety Cryptography.Bls

/-- The rise charge of position `i`, for a key held at `u`.

Below its cap at `x`, or absent at `x`, it is the term of `riseChargesAt`.

At its cap at `x`, it is the smaller of that term and its cap's rise plus its charged fall.

The charged fall is its penalties, its partials, the window term and its opening deficit at `x`.

Its cap's rise is `if .izar ≤ x.fork then 0 else min (capAt u i - capAt x i) (effectiveAt u i)`.

That is the guarded term of `riseChargesAt`; from Izar the surplus covers a rise at the cap.

Before the guard, the term was `min (capAt u i - capAt x i) (effectiveAt u i)` at every fork.

With `x` at PQ, take a key at a position absent at `x`, at 32 ETH and at its stored maximum at `u`.

The unguarded charge then exceeds the term of `riseChargesAt` by 32 ETH, against the lemma below. -/
noncomputable def riseTightAt (x u : ForkedBeaconState preset) (i : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if i < x.state.validators.data.size ∧ StakeFall.capAt x i ≤ effectiveAt x i then
    min (StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i +
        (if .izar ≤ x.fork then 0 else
          min (StakeFall.capAt u i - StakeFall.capAt x i) (effectiveAt u i)))
      ((if .izar ≤ x.fork then 0 else
          min (StakeFall.capAt u i - StakeFall.capAt x i) (effectiveAt u i)) +
        StakeFall.penalties i events + StakeFall.partials i events + StakeFall.windowTerm preset +
          openingDeficitAt x i)
  else
    StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i +
      (if .izar ≤ x.fork then 0 else
        min (StakeFall.capAt u i - StakeFall.capAt x i) (effectiveAt u i))

/-- The rise charges of the keys `S` held at `u`, each at its first position at `u`. -/
noncomputable def riseChargesTight (x u : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, riseTightAt x u (keyPosition u.state k) events

/-- The tight rise charges are at most those of `riseChargesAt`. -/
theorem riseChargesTight_le (x u : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) :
    riseChargesTight x u S events ≤ riseChargesAt x u S events := by
  unfold riseChargesTight riseChargesAt
  refine Finset.sum_le_sum fun k _ => ?_
  unfold riseTightAt
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

/-- **From PQ, a key held at `u` rises from its least held price by at most its tight charge.**

Below its cap at `x` this is `key_rise`.

At its cap at `x`, its effective balance at `u` is at most its cap there.

That cap exceeds its cap at `x` by the cap's rise.

Its cap at `x` is at most its effective balance there.

That falls to its least price by at most its charged fall (`key_fall_of_run`). -/
theorem key_rise_tight {checks : SignatureChecks} {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delays fit the upgrade.
    (fits : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The keys of `x` and of its deposit queue are distinct.
    (unique : KeysDistinct pq x.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed)
    {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    -- The current epoch of `u` is at most the horizon, and a core held at `u` has `k`.
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The rise of `k` from its least held weight is at most its tight charge at `u`.
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      riseTightAt x u (keyPosition u.state k) events := by
  have wide := key_rise genesis history tail pq caps bands unique held cover replayed
  have izarX : .izar ≤ x.fork := Nat.le_trans (by decide) pq
  unfold riseTightAt
  simp only [izarX, ↓reduceIte]
  split
  swap
  · exact wide
  rename_i atCap
  obtain ⟨inside, capped⟩ := atCap
  refine le_min wide ?_
  -- The key sits at its position at `x`.
  set j := keyPosition u.state k
  obtain ⟨vx, foundX⟩ : ∃ vx, x.state.validators.data[j]? = some vx :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨kept, -⟩ := validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps
    (.of_izar_le (Nat.le_trans (by decide) pq))
  obtain ⟨vu, foundU, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix kept foundX
  obtain ⟨i', v', found', key'⟩ := present_of_held held
  obtain ⟨vk, readK, keyK⟩ := keyPosition_spec (s := u.state) (k := k)
    ⟨v', by simpa using Array.mem_of_getElem? found', key'⟩
  have keyX : vx.pubkey = k := by
    rw [foundU, Option.some.injEq] at readK
    rw [← sameKey, readK, keyK]
  obtain ⟨w, least⟩ := minWeight_isSome_of_held_end tail held
  have fall := key_fall_of_run genesis history tail pq caps bands fits withdrawDelay twoSlots
    lookahead unique possessed room inHorizon foundX (keyX ▸ least) cover replayed
    (d := openingDeficitAt x j) (by unfold openingDeficitAt; omega)
  have atX := effectiveWeight_eq_effectiveAt_of_run pq (Run.nil : Run config checks x x) unique
    foundX
  have atU := effectiveWeight_eq_effectiveAt_of_run pq tail unique foundX
  rw [keyX] at fall atX atU
  rw [least, Option.getD_some, atU]
  rw [atX] at fall
  -- From Izar the cap is the stored maximum, which bounds the effective balance.
  have izarU : .izar ≤ u.fork := Nat.le_trans izarX (fork_le_of_chainSteps tail.chainSteps)
  have capU : effectiveAt u j ≤ StakeFall.capAt u j := by
    cases foundJ : u.state.validators.data[j]? with
    | none => simp [effectiveAt, foundJ]
    | some vj =>
      have bound := (history.append tail).effectiveBalance_le_maxEffectiveBalance genesis caps
        izarU vj (Array.mem_of_getElem? foundJ)
      simpa [effectiveAt, StakeFall.capAt, capAt, foundJ, maxEffectiveBalanceAtFork, izarU]
        using UInt64.le_iff_toNat_le.mp bound
  -- The run keeps the stored maximum of a validator already at `x`, so the cap does not rise.
  have capSame : StakeFall.capAt u j = StakeFall.capAt x j := by
    obtain ⟨wj, foundJ, same⟩ := tail.maxEffectiveBalance_eq izarX foundX
    simp [StakeFall.capAt, capAt, foundJ, foundX, maxEffectiveBalanceAtFork, izarU, izarX,
      same]
  -- The history from genesis bounds the effective balance at `x` by its cap too.
  have capX : effectiveAt x j ≤ StakeFall.capAt x j := by
    have bound := history.effectiveBalance_le_maxEffectiveBalance genesis caps izarX vx
      (Array.mem_of_getElem? foundX)
    simpa [effectiveAt, StakeFall.capAt, capAt, foundX, maxEffectiveBalanceAtFork, izarX]
      using UInt64.le_iff_toNat_le.mp bound
  -- So `x` has no opening sweep excess at `j`.
  have noExcess : StakeFall.openingSweepExcessAt x j = 0 := by
    unfold StakeFall.openingSweepExcessAt
    split
    · rename_i over
      exact absurd over.2 (Nat.not_lt.mpr capX)
    · rfl
  have noExcess' : StakeFall.openingSweepExcessAt
      (⟨x.fork, x.state⟩ : ForkedBeaconState preset) j = 0 := noExcess
  have eta : effectiveAt (⟨x.fork, x.state⟩ : ForkedBeaconState preset) j = effectiveAt x j := rfl
  rw [eta] at fall
  omega

/-- **From PQ, keys held at `u` rise from their least held prices by at most their tight charges.**

It is `heldKeys_rise_le` with `riseChargesTight`, which is at most `riseChargesAt`. -/
theorem heldKeys_rise_le_tight {checks : SignatureChecks} {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delays fit the upgrade.
    (fits : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The keys of `x` and of its deposit queue are distinct.
    (unique : KeysDistinct pq x.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed)
    {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    -- The current epoch of `u` is at most the horizon.
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    -- The cores held at `u` hold the keys of `S`.
    (S : Finset BLSPubkey) (sub : S ⊆ heldRefKeys u.state)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The rises of the keys of `S` from their least held weights are at most their tight charges.
    ∑ k ∈ S, (effectiveWeight u.state k - (minWeight tail k).getD 0) ≤
      riseChargesTight x u S events :=
  Finset.sum_le_sum fun _ member =>
    key_rise_tight genesis history tail pq caps bands fits withdrawDelay twoSlots lookahead unique
      possessed room inHorizon (sub member) cover replayed

end RiseTight

open DirectSafety in
/-- A replay fold of one recorded action carries a step relation, and adds events of its source. -/
theorem recordFold_rel {f : Fork} {α : Type} (source : BalanceSource)
    (limits : α → BeaconState preset f → Except TransitionError (Nat × Nat))
    (action : α → BeaconState preset f → Except TransitionError (BeaconState preset f))
    (P : BeaconState preset f → BeaconState preset f → Prop) (refl : ∀ s, P s s)
    (trans : ∀ {a b c}, P a b → P b c → P a c)
    (each : ∀ x s t, action x s = .ok t → P s t) :
    ∀ (items : List α) {pre post : BalanceReplay preset f},
      items.foldlM (fun pre x => recordBalance source (limits x) (action x) pre) pre = .ok post →
      P pre.1 post.1 ∧ ∃ added, post.2 = pre.2 ++ added ∧ ∀ e ∈ added, e.source = source
  | [], pre, post, ok => by
    cases ok
    exact ⟨refl _, [], by simp, by simp⟩
  | x :: rest, pre, post, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨⟨credit, debit⟩, -, after, computed, rfl⟩ := first
    obtain ⟨later, added, split, sources⟩ :=
      recordFold_rel source limits action P refl trans each rest tail
    refine ⟨trans (each x _ _ computed) later,
      ⟨source, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ :: added, ?_, ?_⟩
    · rw [split]
      simp
    · intro e member
      rcases List.mem_cons.mp member with rfl | inside
      · rfl
      · exact sources e inside

/-- A sum over the members of a list that pass a test is at most the sum over the whole list. -/
theorem sum_filter_le {α : Type} (l : List α) (p : α → Bool) (g : α → Nat) :
    ((l.filter p).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · omega

/-! ## The flags across an epoch boundary -/

/-- The flags `0` weigh nothing, and any flags weigh nothing at a zero base reward. -/
theorem flagValue_zero_flags (fork : Fork) (base : Nat) : flagValue fork 0 base = 0 := by
  have empty : ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      hasFlag 0 flag.val.toUInt64 = false := by decide
  simp [flagValue, empty]

theorem flagValue_zero_base (fork : Fork) (flags : ParticipationFlags) :
    flagValue fork flags 0 = 0 := by
  simp [flagValue]

/-- **From Altair, an epoch moves the current flags to the previous list and empties the current.**

Take any weight zero past the registry.

The previous list after the epoch weighs at most the current list before it.

The current list after it weighs nothing. -/
theorem processEpoch_flagSum {fork : Fork} {state after : BeaconState preset fork}
    (altair : .altair ≤ fork) (computed : processEpoch config checks state = .ok after)
    (base : Nat → Nat) (count : Nat) (support : ∀ j, after.validators.data.size ≤ j → base j = 0) :
    flagSumOf base count (after.previousEpochParticipation altair) ≤
        flagSumOf base count (state.currentEpochParticipation altair) ∧
      flagSumOf base count (after.currentEpochParticipation altair) = 0 := by
  -- Each position weighs at most its old current flags, and nothing in the new current list.
  have each : ∀ j, ((after.previousEpochParticipation altair).data[j]?.map
        (flagValue fork · (base j))).getD 0 ≤
        ((state.currentEpochParticipation altair).data[j]?.map (flagValue fork · (base j))).getD 0 ∧
      ((after.currentEpochParticipation altair).data[j]?.map
        (flagValue fork · (base j))).getD 0 = 0 := by
    intro j
    by_cases inside : j < after.validators.data.size
    · constructor
      · cases found : (after.previousEpochParticipation altair).data[j]? with
        | none => simp
        | some flags =>
          by_cases zero : flags = 0
          · subst zero
            simp [flagValue_zero_flags]
          · have moved := ((processEpoch_flags altair computed zero inside).1 found).1
            simp [moved]
      · cases found : (after.currentEpochParticipation altair).data[j]? with
        | none => simp
        | some flags =>
          by_cases zero : flags = 0
          · subst zero
            simp [flagValue_zero_flags]
          · exact absurd found (processEpoch_flags altair computed zero inside).2
    · have zero := support j (Nat.le_of_not_lt inside)
      constructor
      · cases (after.previousEpochParticipation altair).data[j]? <;>
          simp [zero, flagValue_zero_base]
      · cases (after.currentEpochParticipation altair).data[j]? <;>
          simp [zero, flagValue_zero_base]
  unfold flagSumOf
  refine ⟨List.sum_le_sum fun j _ => (each j).1, ?_⟩
  exact List.sum_eq_zero fun x member => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp member
    exact (each j).2

/-- With one flag entry per validator, a step that keeps each flag raises the flags' weight.

Past the registry the earlier state has no flag entry, so it weighs nothing there. -/
theorem recentFlagSum_mono_of_matches {fork : Fork} {s t : BeaconState preset fork}
    (grow : BlockCredits.FlagKeeps s t) (sized : ParticipationMatches s)
    (altair : .altair ≤ fork) (base : Nat → Nat) (count : Nat) :
    recentFlagSum s altair base count ≤ recentFlagSum t altair base count := by
  unfold recentFlagSum flagSumOf
  obtain ⟨prevSize, curSize⟩ := sized altair
  refine Nat.add_le_add (List.sum_le_sum fun i _ => ?_) (List.sum_le_sum fun i _ => ?_)
  · rw [BlockCredits.flagTerm, BlockCredits.flagTerm]
    by_cases inside : i < s.validators.data.size
    · exact BlockCredits.flagValue_mono _ fun flag => by
        simpa [recentParticipation] using grow.2 altair false i flag inside
    · have none : (s.previousEpochParticipation altair).data[i]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [none, Option.getD_none, flagValue_zero_flags]
      exact Nat.zero_le _
  · rw [BlockCredits.flagTerm, BlockCredits.flagTerm]
    by_cases inside : i < s.validators.data.size
    · exact BlockCredits.flagValue_mono _ fun flag => by
        simpa [recentParticipation] using grow.2 altair true i flag inside
    · have none : (s.currentEpochParticipation altair).data[i]? = none :=
        Array.getElem?_eq_none (by omega)
      rw [none, Option.getD_none, flagValue_zero_flags]
      exact Nat.zero_le _

/-- `processEpoch_flagSum` with one flag entry per validator after the epoch, at any weight. -/
theorem processEpoch_flagSum_of_matches {fork : Fork} {state after : BeaconState preset fork}
    (altair : .altair ≤ fork) (computed : processEpoch config checks state = .ok after)
    (sized : ParticipationMatches after) (base : Nat → Nat) (count : Nat) :
    flagSumOf base count (after.previousEpochParticipation altair) ≤
        flagSumOf base count (state.currentEpochParticipation altair) ∧
      flagSumOf base count (after.currentEpochParticipation altair) = 0 := by
  -- Past the registry after the epoch no list has an entry, so a zero weight there changes nothing.
  let cut := fun j => if j < after.validators.data.size then base j else 0
  obtain ⟨prevSize, curSize⟩ := sized altair
  have same : ∀ (p : EpochParticipation preset fork), p.data.size = after.validators.data.size →
      flagSumOf cut count p = flagSumOf base count p := by
    intro p size
    unfold flagSumOf
    congr 1
    refine List.map_congr_left fun j _ => ?_
    by_cases inside : j < after.validators.data.size
    · simp [cut, inside]
    · have none : p.data[j]? = none := Array.getElem?_eq_none (by omega)
      simp [none]
  obtain ⟨prev, cur⟩ := processEpoch_flagSum altair computed cut count
    (fun j outside => by simp [cut, Nat.not_lt.mpr outside])
  refine ⟨?_, by rw [← same _ curSize]; exact cur⟩
  rw [← same _ prevSize]
  refine prev.trans ?_
  unfold flagSumOf
  refine List.sum_le_sum fun j _ => ?_
  cases (state.currentEpochParticipation altair).data[j]? with
  | none => simp
  | some flags =>
    simp only [Option.map_some, Option.getD_some, cut]
    split
    · exact Nat.le_refl _
    · rw [flagValue_zero_base]
      exact Nat.zero_le _

open DirectSafety in
/-- **From PQ, a block's reward events credit `S` at most the growth of the flags over 448.**

The replay of a PQ block records rewards only in its attestation fold, which ends the block.

Its parent payload, header, execution, reveal and slashings keep the reads and every flag. -/
theorem block_rewards_le_flags {f : Fork} (pq : .pq ≤ f) {checks : SignatureChecks}
    (gloas : .glamsterdam ≤ f) (engine : ExecutionEngine preset f) {s : BeaconState preset f}
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s block =
      .ok post)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) (base : Nat → Nat) {count : Nat}
    (big : 2 ^ 64 ≤ count) (reads : BlockCredits.Reads s base)
    (members : BlockCredits.MembersActive s) (sized : ParticipationMatches s) :
    ((post.2.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum * 448 +
        recentFlagSum s (Nat.le_trans (by decide) pq) base count ≤
      recentFlagSum post.1 (Nat.le_trans (by decide) pq) base count := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ f := Nat.le_trans (by decide) gloas
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted,
    votedOk, proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, rest⟩ := ok
  -- From PQ the block ends with its attestations.
  have notEarly : ¬ f < .izar := fun izar => Nat.not_lt_of_le pq (Nat.lt_trans izar (by decide))
  simp only [notEarly, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  -- The steps before the operations.
  have parent := parentBalanceReplay_parent paidOk
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headedOk randaoOk
  obtain ⟨headedState, headerOk, rfl⟩ := headedOk
  obtain ⟨randaoState, revealOk, rfl⟩ := randaoOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executedOk
  obtain ⟨⟨wCredit, wDebit⟩, -, executedState, executionOk, rfl⟩ := executedOk
  have notHeze : ¬ f < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  simp only [notHeze, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at votedOk
  subst votedOk
  have started : OperationsInput config checks engine s block randaoState :=
    ⟨paid.1, headedState, executedState, randaoState,
      by simp only [gloas, ↓reduceDIte]; exact parent, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, revealOk,
      by simp only [notHeze, ↓reduceDIte, pure, Except.pure]⟩
  obtain ⟨readsV, membersV, flagsV⟩ := BlockCredits.operationsInput_kept started reads members
  -- The slashings keep the reads, the members and every flag, and record slashing events.
  let KF := fun a b : BeaconState preset f => BlockCredits.Kept a b ∧ BlockCredits.FlagKeeps a b
  have keptProposed := recordFold_rel .slashings _ _ KF
    (fun a => ⟨BlockCredits.Kept.refl a, BlockCredits.FlagKeeps.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ computed => ⟨BlockCredits.kept_processProposerSlashing computed, by
      obtain ⟨_, _, _, _, _, credited⟩ := BlockCredits.credited_processProposerSlashing computed
      exact credited.grow⟩) _ proposedOk
  have keptAttested := recordFold_rel .slashings _ _ KF
    (fun a => ⟨BlockCredits.Kept.refl a, BlockCredits.FlagKeeps.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ computed => ⟨BlockCredits.kept_processAttesterSlashing computed, by
      obtain ⟨_, _, _, _, _, credited⟩ := BlockCredits.credited_processAttesterSlashing computed
      exact credited.grow⟩) _ attestedOk
  obtain ⟨⟨keptP, flagsP⟩, addedP, splitP, sourcesP⟩ := keptProposed
  obtain ⟨⟨keptA, flagsA⟩, addedA, splitA, sourcesA⟩ := keptAttested
  have readsA := keptA.reads (keptP.reads readsV)
  have membersA := keptA.membersActive (keptP.membersActive membersV)
  -- The attestations.
  obtain ⟨addedR, splitR, paidFlags, -, -, -⟩ :=
    attestations_rises_le_flags pq _ _ S fits base big _ rewardedOk membersA readsA
  -- The flags at the start of the attestations are at least those at the block's start.
  have grow := recentFlagSum_mono_of_matches ((flagsV.trans flagsP).trans flagsA) sized altair
    base count
  -- No event before the attestations is a reward.
  have quiet : ∀ e ∈ attested.2, e.source ≠ .rewards := by
    intro e member
    rw [splitA, splitP] at member
    simp only [List.mem_append] at member
    rcases member with ((parentEv | withdrawal) | slashing) | slashing
    · rcases parentBalanceReplay_sources paidOk e parentEv with none | excess
      · cases none
      · rw [excess]; decide
    · simp only [List.mem_singleton] at withdrawal
      subst withdrawal
      simp
    · rw [sourcesP e slashing]; decide
    · rw [sourcesA e slashing]; decide
  have none : attested.2.filter (fun e => decide (e.source = .rewards)) = [] :=
    List.filter_eq_nil_iff.mpr fun e member => by simpa using quiet e member
  rw [splitR, List.filter_append, none, List.nil_append]
  have sub := sum_filter_le addedR (fun e => decide (e.source = .rewards))
    (fun e => ∑ i ∈ S, StakeFall.creditAt i e)
  generalize ((addedR.filter fun e => decide (e.source = .rewards)).map
    fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = A at sub ⊢
  generalize (addedR.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = B at sub paidFlags
  generalize recentFlagSum s altair base count = R0 at grow ⊢
  generalize recentFlagSum attested.1 altair base count = R1 at grow paidFlags
  generalize recentFlagSum rewarded.1 altair base count = R2 at paidFlags ⊢
  calc A * 448 + R0 ≤ B * 448 + R1 := Nat.add_le_add (Nat.mul_le_mul_right _ sub) grow
    _ ≤ R2 := paidFlags

/-- **From Altair, an epoch keeps each current flag of the registry in its new previous list.**

Take one flag entry per validator before the epoch, and any weight.

Then the current list before it weighs at most the previous list after it.

The stages before the rotation keep each flag (`flagKeepsLaws`), and the rotation moves the list. -/
theorem processEpoch_flagSum_ge {fork : Fork} {state after : BeaconState preset fork}
    (altair : .altair ≤ fork) (computed : processEpoch config checks state = .ok after)
    (sized : ParticipationMatches state) (base : Nat → Nat) (count : Nat) :
    flagSumOf base count (state.currentEpochParticipation altair) ≤
      flagSumOf base count (after.previousEpochParticipation altair) := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    BlockCredits.flagKeepsLaws.processEpochAltair_rotationSplit (fun _ ok => by
      rw [processBuilderPendingPayments_eq ok]
      exact BlockCredits.FlagKeeps.refl _) computed
  have keeps := processJustificationAndFinalization_keeps justifiedOk
  have justSize : justified.validators.data.size = state.validators.data.size := by
    rw [keeps.2.2.2.2.2.1]
  obtain ⟨-, curSize⟩ := sized altair
  unfold flagSumOf
  refine List.sum_le_sum fun j _ => ?_
  rw [BlockCredits.flagTerm, BlockCredits.flagTerm]
  by_cases inside : j < state.validators.data.size
  · refine BlockCredits.flagValue_mono _ fun flag set => ?_
    -- The flag sits in the justified state's current list, then in the rotated previous list.
    have atJust : hasFlag (((justified.currentEpochParticipation altair).data[j]?).getD 0)
        flag.val.toUInt64 = true := by
      rw [keeps.2.2.2.2.2.2.2.2.2]
      exact set
    have atRooted := head.2 altair true j flag (by rw [justSize]; exact inside)
      (by simpa [recentParticipation] using atJust)
    have insideRooted : j < rooted.validators.data.size :=
      Nat.lt_of_lt_of_le (by rw [justSize]; exact inside) head.1
    have atAfter := tail.2 altair false j flag insideRooted (by
      simpa [recentParticipation, processParticipationFlagUpdates_previous] using atRooted)
    simpa [recentParticipation] using atAfter
  · have none : (state.currentEpochParticipation altair).data[j]? = none :=
      Array.getElem?_eq_none (by omega)
    rw [none, Option.getD_none, flagValue_zero_flags]
    exact Nat.zero_le _

/-- **From PQ, a slot drops at most the previous list of flags, and only when it ends an epoch.**

The weight of the flags at the slot's start is at most the weight after it, plus `d`.

`d` is at most the weight of the previous list at the start, and `0` inside an epoch.

The state before the slot has one flag entry per validator. -/
theorem slot_flagSum {checks : SignatureChecks} {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    (sizedZ : ParticipationMatches z.state) (base : Nat → Nat) (count : Nat) :
    ∃ (late : .pq ≤ y.fork) (d : Nat),
      recentFlagSum z.state (Nat.le_trans (by decide) pq) base count ≤
        recentFlagSum y.state (Nat.le_trans (by decide) late) base count + d ∧
      d ≤ flagSumOf base count (z.state.previousEpochParticipation (Nat.le_trans (by decide) pq)) ∧
      (epochAt y = epochAt z → d = 0) := by
  obtain ⟨fork, zs⟩ := z
  obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pq ok
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  refine ⟨pq, ?_⟩
  obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedFlags :
      (run.cached.previousEpochParticipation altair = zs.previousEpochParticipation altair) ∧
        run.cached.currentEpochParticipation altair = zs.currentEpochParticipation altair := by
    rw [cachedEq]
    exact ⟨rfl, rfl⟩
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, same⟩
  · -- The epoch moves the current list to the previous one and empties the current list.
    have sizedC : ParticipationMatches run.cached := by
      intro a
      rw [cachedEq]
      exact sizedZ a
    have prev := processEpoch_flagSum_ge altair epochOk sizedC base count
    refine ⟨flagSumOf base count (zs.previousEpochParticipation altair), ?_, Nat.le_refl _, ?_⟩
    · show flagSumOf base count (zs.previousEpochParticipation altair) +
          flagSumOf base count (zs.currentEpochParticipation altair) ≤
        flagSumOf base count (run.epoched.previousEpochParticipation altair) +
          flagSumOf base count (run.epoched.currentEpochParticipation altair) +
          flagSumOf base count (zs.previousEpochParticipation altair)
      rw [cachedFlags.2] at prev
      omega
    · -- The epoch's last slot moves the state into the next epoch.
      intro sameEpoch
      exfalso
      have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat last
      have dvd : preset.SLOTS_PER_EPOCH.toNat ∣ zs.slot.toNat + 1 := by
        rw [← run.next_toNat]
        exact Nat.dvd_of_mod_eq_zero zero
      have step := sameEpoch
      simp only [epochAt, getCurrentEpoch_toNat, AdvanceSlotRun.result, run.next_toNat,
        Nat.succ_div, dvd, ↓reduceIte] at step
      omega
  · -- Inside an epoch the flags stay.
    refine ⟨0, ?_, Nat.zero_le _, fun _ => rfl⟩
    show flagSumOf base count (zs.previousEpochParticipation altair) +
        flagSumOf base count (zs.currentEpochParticipation altair) ≤
      flagSumOf base count (run.epoched.previousEpochParticipation altair) +
        flagSumOf base count (run.epoched.currentEpochParticipation altair) + 0
    rw [same, cachedFlags.1, cachedFlags.2]
    omega

/-! ## Proposer credits over a run -/

/-- The weight of a state's two lists of flags, and zero before Altair. -/
def flagsAt (m : ForkedBeaconState preset) (base : Nat → Nat) (count : Nat) : Nat :=
  if h : .altair ≤ m.fork then recentFlagSum m.state h base count else 0

/-- The weight of a state's previous list of flags, and zero before Altair. -/
def previousFlagsAt (m : ForkedBeaconState preset) (base : Nat → Nat) (count : Nat) : Nat :=
  if h : .altair ≤ m.fork then flagSumOf base count (m.state.previousEpochParticipation h) else 0

open DirectSafety in
/-- What a step's reward events credit the positions `S`: those of a block, and none of a slot.

An epoch's reward events pay the attesters, not a proposer, so a slot counts none. -/
noncomputable def Step.blockRewardCredits {checks : SignatureChecks} (S : Finset Nat)
    {z y : ForkedBeaconState preset} (step : Step config checks z y) : Nat :=
  match step with
  | .block engine signed due ok =>
    ((((Step.block engine signed due ok).balanceEvents.toOption.getD []).filter
      fun e => decide (e.source = .rewards)).map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum
  | .slot _ => 0

/-- The sum of a quantity over the steps of a run. -/
noncomputable def Run.stepSum {checks : SignatureChecks}
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc (middle := z) pre step => Run.stepSum q pre + q z _ step

/-- What a run's blocks' reward events credit the positions `S`. -/
noncomputable def Run.blockRewardCredits {checks : SignatureChecks} (S : Finset Nat)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) : Nat :=
  Run.stepSum (fun _ _ step => Step.blockRewardCredits S step) run

/-- The two recent flag lists, weighed by a weight that may read the state and the target epoch. -/
def flagPotential (base : ForkedBeaconState preset → Epoch → Nat → Nat)
    (m : ForkedBeaconState preset) (count : Nat) : Nat :=
  if altair : .altair ≤ m.fork then
    flagSumOf (base m (getPreviousEpoch m.state)) count
        (m.state.previousEpochParticipation altair) +
      flagSumOf (base m (getCurrentEpoch m.state)) count
        (m.state.currentEpochParticipation altair)
  else 0

/-- The previous flag list, weighed by such a weight. -/
def previousFlagPotential (base : ForkedBeaconState preset → Epoch → Nat → Nat)
    (m : ForkedBeaconState preset) (count : Nat) : Nat :=
  if altair : .altair ≤ m.fork then
    flagSumOf (base m (getPreviousEpoch m.state)) count
      (m.state.previousEpochParticipation altair)
  else 0

/-- **From PQ, a step quantity paid by a block's flags telescopes over a run.**

The weight may read the state and the target epoch.

`q` is zero on a slot.

On a block from `s` to `t`, `q · 448 + potential s ≤ potential t` given `reads s`.

A slot drops at most the previous list, and nothing inside an epoch. -/
theorem Run.stepSum_le_flags_of {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (base : ForkedBeaconState preset → Epoch → Nat → Nat) (count : Nat) {L : Nat}
    (slotZero : ∀ {z w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok w),
      q z w (Step.slot ok) = 0)
    (reads : ForkedBeaconState preset → Prop)
    (paid : ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
      {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, s⟩ = false}
      {ok : applySignedBlock config checks engine s signed true = .ok t} (_pqF : .pq ≤ f),
      reads ⟨f, s⟩ →
      q ⟨f, s⟩ ⟨f, t⟩ (Step.block engine signed due ok) * 448 +
          flagPotential base ⟨f, s⟩ count ≤ flagPotential base ⟨f, t⟩ count)
    (slot : ∀ {z w : ForkedBeaconState preset}
      (_ok : advanceSlotAcross config checks z = .ok w) (_pqZ : .pq ≤ z.fork),
      reads z → ParticipationMatches z.state →
      ∃ d, flagPotential base z count ≤ flagPotential base w count + d ∧
        d ≤ previousFlagPotential base z count ∧ (epochAt w = epochAt z → d = 0))
    (held : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      reads m ∧ ParticipationMatches m.state ∧ previousFlagPotential base m count ≤ L) :
    Run.stepSum q run * 448 + flagPotential base x count ≤
      flagPotential base y count + (epochAt y - epochAt x) * L := by
  induction run with
  | nil => simp [Run.stepSum]
  | @snoc z w pre step ih =>
    have prior := ih (fun pre' rest' same => held pre' (rest'.snoc step) (by rw [same]; rfl))
    have pqZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨readsZ, sizedZ, boundZ⟩ := held pre (Run.nil.snoc step) rfl
    have xz := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have zw := (Run.nil.snoc step).chainSteps
    have zwEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps zw)
    simp only [Run.stepSum]
    cases step with
    | @block f s t engine signed due ok =>
      have paidStep := @paid f s t engine signed due ok pqZ readsZ
      have same : epochAt (⟨f, t⟩ : ForkedBeaconState preset) = epochAt ⟨f, s⟩ := by
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        simp only [epochAt, getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      rw [same]
      generalize q _ _ (Step.block engine signed due ok) = A at paidStep ⊢
      generalize flagPotential base (⟨f, s⟩ : ForkedBeaconState preset) count = R0 at paidStep prior
      generalize flagPotential base (⟨f, t⟩ : ForkedBeaconState preset) count = R1 at paidStep ⊢
      generalize Run.stepSum q pre = B at prior ⊢
      generalize (epochAt (⟨f, s⟩ : ForkedBeaconState preset) - epochAt x) * L = E at prior ⊢
      generalize flagPotential base x count = F at prior ⊢
      calc (B + A) * 448 + F = (B * 448 + F) + A * 448 := by ring
        _ ≤ (R0 + E) + A * 448 := Nat.add_le_add_right prior _
        _ = (A * 448 + R0) + E := by ring
        _ ≤ R1 + E := Nat.add_le_add_right paidStep _
    | slot ok =>
      obtain ⟨d, drop, small, zero⟩ := slot ok pqZ readsZ sizedZ
      have succ := (Step.slot ok).chainStep.epoch_le_succ
      rw [slotZero ok, Nat.add_zero]
      by_cases moved : epochAt w = epochAt z
      · rw [zero moved] at drop
        rw [moved]
        omega
      · have next : epochAt w = epochAt z + 1 := by simp only [epochAt] at moved ⊢; omega
        have more : (epochAt z - epochAt x) * L + L = (epochAt w - epochAt x) * L := by
          rw [next, ← Nat.succ_mul]
          congr 1
          simp only [epochAt] at xz ⊢
          omega
        omega

/-- **From PQ, any step quantity that a block's flags pay, times 448, telescopes over a run.**

`q` is zero on a slot.

On a block from `s` to `t`, `q · 448 + recentFlagSum s ≤ recentFlagSum t` given facts at `s`.

Those facts are the reads of `base`, active attesting members, and one flag entry per validator.

Each epoch boundary crossed drops one previous list, at most `L`. -/
theorem Run.stepSum_le_flags {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (base : Nat → Nat) (count : Nat) {L : Nat}
    (slotZero : ∀ {z w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok w),
      q z w (Step.slot ok) = 0)
    (paid : ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
      {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, s⟩ = false}
      {ok : applySignedBlock config checks engine s signed true = .ok t} (pqF : .pq ≤ f),
      BlockCredits.Reads s base → BlockCredits.MembersActive s → ParticipationMatches s →
      q ⟨f, s⟩ ⟨f, t⟩ (Step.block engine signed due ok) * 448 +
          recentFlagSum s (Nat.le_trans (by decide) pqF) base count ≤
        recentFlagSum t (Nat.le_trans (by decide) pqF) base count)
    (held : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      BlockCredits.Reads m.state base ∧ BlockCredits.MembersActive m.state ∧
        ParticipationMatches m.state ∧ previousFlagsAt m base count ≤ L) :
    Run.stepSum q run * 448 + flagsAt x base count ≤
      flagsAt y base count + (epochAt y - epochAt x) * L := by
  have main := Run.stepSum_le_flags_of run pq q (fun _ _ => base) count slotZero
    (fun m => BlockCredits.Reads m.state base ∧ BlockCredits.MembersActive m.state ∧
      ParticipationMatches m.state)
    (fun {f s t engine signed due ok} pqF reads => by
      have altairF : Fork.altair ≤ f := Nat.le_trans (by decide) pqF
      have := @paid f s t engine signed due ok pqF reads.1 reads.2.1 reads.2.2
      simpa only [flagPotential, flagsAt, recentFlagSum, dite_eq_left altairF] using this)
    (fun ok pqZ reads sized => by
      obtain ⟨late, d, drop, small, zero⟩ := slot_flagSum ok pqZ reads.2.2 base count
      have altairZ : Fork.altair ≤ _ := Nat.le_trans (by decide) pqZ
      have altairW : Fork.altair ≤ _ := Nat.le_trans (by decide) late
      refine ⟨d, ?_, ?_, zero⟩
      · simpa only [flagPotential, flagsAt, recentFlagSum,
          dite_eq_left altairZ, dite_eq_left altairW] using drop
      · simpa only [previousFlagPotential, previousFlagsAt,
          dite_eq_left altairZ] using small)
    (fun pre rest split => by
      obtain ⟨reads, members, sized, bound⟩ := held pre rest split
      exact ⟨⟨reads, members, sized⟩, sized,
        by simpa only [previousFlagPotential, previousFlagsAt] using bound⟩)
  have pqY : .pq ≤ y.fork := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  have altairX : Fork.altair ≤ x.fork := Nat.le_trans (by decide) pq
  have altairY : Fork.altair ≤ y.fork := Nat.le_trans (by decide) pqY
  simpa only [flagPotential, previousFlagPotential, flagsAt, previousFlagsAt,
    recentFlagSum, dite_eq_left altairX, dite_eq_left altairY] using main

open DirectSafety in
/-- From PQ, a block's reward credits to `S`, times 448, are paid by the flags it sets.

This is the `paid` premise of `Run.stepSum_le_flags` for `Step.blockRewardCredits`, at any weight.
-/
theorem Step.blockRewardCredits_paid {checks : SignatureChecks} (S : Finset Nat)
    (fits : ∀ i ∈ S, i < 2 ^ 64) (base : Nat → Nat) {count : Nat} (big : 2 ^ 64 ≤ count)
    {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t} (pqF : .pq ≤ f)
    (reads : BlockCredits.Reads s base) (members : BlockCredits.MembersActive s)
    (sized : ParticipationMatches s) :
    Step.blockRewardCredits S (Step.block engine signed due ok) * 448 +
        recentFlagSum s (Nat.le_trans (by decide) pqF) base count ≤
      recentFlagSum t (Nat.le_trans (by decide) pqF) base count := by
  have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) pqF
  obtain ⟨events, replayed⟩ := (Step.block engine signed due ok).balanceEvents_ok_any_fork
  have replay := Step.balanceEvents_block_gloas gloas replayed
  have credit : Step.blockRewardCredits S (Step.block engine signed due ok) =
      (((events.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum) := by
    simp only [Step.blockRewardCredits, replayed, Except.toOption, Option.getD_some]
  rw [credit]
  exact block_rewards_le_flags pqF gloas engine signed.message replay S fits base big reads
    members sized

/-- **From PQ, a run's block reward credits to `S`, times 448, are paid by the flags they set.**

It is `Run.stepSum_le_flags` for the reward events of blocks, paid by `block_rewards_le_flags`. -/
theorem Run.blockRewardCredits_le {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (S : Finset Nat)
    (fits : ∀ i ∈ S, i < 2 ^ 64) (base : Nat → Nat) {count : Nat} (big : 2 ^ 64 ≤ count)
    {L : Nat}
    (held : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      BlockCredits.Reads m.state base ∧ BlockCredits.MembersActive m.state ∧
        ParticipationMatches m.state ∧ previousFlagsAt m base count ≤ L) :
    Run.blockRewardCredits S run * 448 + flagsAt x base count ≤
      flagsAt y base count + (epochAt y - epochAt x) * L :=
  run.stepSum_le_flags pq _ base count (fun _ => rfl)
    (fun pqF reads members sized =>
      Step.blockRewardCredits_paid S fits base big pqF reads members sized) held

/-- The base reward per increment at a total of at least `T` is at most its value at `T`. -/
theorem perIncrement_le_floor {total perIncrement : Gwei} {T : Nat} (positive : 0 < T)
    (floor : T ≤ total.toNat)
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement) :
    perIncrement.toNat ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt := by
  unfold getBaseRewardPerIncrement liftArith at per
  simp only [mapError_ok_iff, bind_ok_iff] at per
  obtain ⟨product, productOk, quotient⟩ := per
  obtain ⟨-, productValue⟩ := Uint64.mulChecked_ok_iff.mp productOk
  obtain ⟨-, value⟩ := Uint64.divChecked_ok_iff.mp quotient
  rw [value, Uint64.toNat_integerSquareroot, productValue]
  exact Nat.div_le_div_left (Nat.sqrt_le_sqrt floor) (Nat.sqrt_pos.mpr positive)

/-- The base reward of `MAX_EFFECTIVE_BALANCE_IZAR` at the floor `T`. -/
def capRewardAt (preset : Preset) (T : Nat) : Nat :=
  preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt)

/-- A weight `w0` below position `N` and zero past it, raised by `k · w0` where `inOrb` marks. -/
def splitWeight (N w0 k : Nat) (inOrb : Nat → Bool) (j : Nat) : Nat :=
  if j < N then w0 + (if inOrb j then k * w0 else 0) else 0

/-- `max U 1` weights are one weight and `max U 1 − 1` more. -/
theorem max_one_mul_eq (U W : Nat) : max U 1 * W = W + (max U 1 - 1) * W := by
  obtain ⟨k, hk⟩ : ∃ k, max U 1 = k + 1 := ⟨max U 1 - 1, by have := Nat.le_max_right U 1; omega⟩
  rw [hk, Nat.add_sub_cancel]
  ring

/-- **From PQ, a split weight bounds the attester rewards a state reads.**

The weight is the base reward `w0` of the cap at the floor `T` below position `N`.

It is raised by `(max U 1 − 1) · w0` at the positions `inOrb` marks.

The registry has at most `N` positions, and each effective balance is at most the cap.

The base-reward total is at least `T`.

The sets of the previous and current epochs have at most `U` candidates a seat.

`inOrb` marks every member of their orbits. -/
theorem reads_split {f : Fork} (pq : .pq ≤ f) {m : BeaconState preset f} {T U N : Nat}
    (positive : 0 < T) (sizeN : m.validators.data.size ≤ N)
    (capped : ∀ v ∈ m.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (floor : ∀ (config : Config) total, getBaseRewardTotal config m = .ok total →
      T ≤ total.toNat)
    (uplift : ∀ epoch set, (epoch = getPreviousEpoch m ∨ epoch = getCurrentEpoch m) →
      getAttestingSet m pq epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (inOrb : Nat → Bool)
    (orbit : ∀ epoch set, (epoch = getPreviousEpoch m ∨ epoch = getCurrentEpoch m) →
      getAttestingSet m pq epoch = .ok set →
        ∀ index : ValidatorIndex, set.orbit.data.contains index = true →
          inOrb index.toNat = true) :
    BlockCredits.Reads m (splitWeight N (capRewardAt preset T) (max U 1 - 1) inOrb) := by
  intro index total reward target recent active ⟨config, totalOk⟩ rewardOk
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  have inside : index.toNat < m.validators.data.size := by
    rcases recent with rfl | rfl
    · exact BlockCredits.lt_size_of_isActiveAt_recent (.inl active)
    · exact BlockCredits.lt_size_of_isActiveAt_recent (.inr active)
  simp only [splitWeight, show index.toNat < N from Nat.lt_of_lt_of_le inside sizeN, ↓reduceIte]
  simp only [attesterRewardAt, pq, ↓reduceDIte] at rewardOk
  unfold getAttesterBaseReward at rewardOk
  obtain ⟨baseReward, baseOk, rewardOk⟩ := bind_ok_iff.mp rewardOk
  obtain ⟨set, setOk, rewardOk⟩ := bind_ok_iff.mp rewardOk
  -- The base reward is the effective balance in increments, at the floor's reward per increment.
  obtain ⟨v, per, found, perOk, baseValue⟩ := getBaseReward_eq_mul_of_altair altair baseOk
  have perLe := perIncrement_le_floor positive (floor config total totalOk) perOk
  have ebLe := capped v (Array.mem_of_getElem? found)
  have baseLe : baseReward.toNat ≤ capRewardAt preset T := by
    rw [baseValue, capRewardAt]
    exact Nat.mul_le_mul (Nat.div_le_div_right ebLe) perLe
  set W := capRewardAt preset T
  split at rewardOk
  · -- Outside the orbit the reward is the base reward.
    simp only [pure, Except.pure, Except.ok.injEq] at rewardOk
    subst rewardOk
    exact baseLe.trans (Nat.le_add_right _ _)
  · -- In the orbit it is scaled by candidates over seats, at most `U`.
    rename_i member
    have marked := orbit target set recent setOk index (by simpa using member)
    simp only [marked, ↓reduceIte]
    simp only [liftArith, mapError_ok_iff, bind_ok_iff] at rewardOk
    obtain ⟨product, productOk, seats, seatsOk, quotient⟩ := rewardOk
    obtain ⟨-, productValue⟩ := Uint64.mulChecked_ok_iff.mp productOk
    obtain ⟨nonzero, value⟩ := Uint64.divChecked_ok_iff.mp quotient
    obtain ⟨-, seatsValue⟩ := Uint64.ofNatChecked_ok_iff.mp seatsOk
    have count := uplift target set recent setOk
    have seatsPos : 0 < set.orbit.data.size := by
      rcases Nat.eq_zero_or_pos set.orbit.data.size with zero | pos
      · exact absurd (UInt64.toNat_inj.mp (by rw [seatsValue, zero]; rfl)) nonzero
      · exact pos
    rw [value, productValue, seatsValue]
    calc baseReward.toNat * set.orbitCandidateCount.toNat / set.orbit.data.size
        ≤ baseReward.toNat * (U * set.orbit.data.size) / set.orbit.data.size :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ count)
      _ = baseReward.toNat * U := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel _ seatsPos]
      _ ≤ W * max U 1 := Nat.mul_le_mul baseLe (Nat.le_max_left _ _)
      _ = W + (max U 1 - 1) * W := by rw [Nat.mul_comm, max_one_mul_eq]

/-- **From PQ, a weight bounds the attester rewards a state reads, from its floor, cap and uplift.**

The weight is `max U 1` times the base reward of the cap at the floor `T`, below position `N`.

It is `reads_split` with every position raised.

The registry has at most `N` positions, and each effective balance is at most the cap.

The base-reward total is at least `T`.

The sets of the previous and current epochs have at most `U` candidates a seat. -/
theorem reads_window {f : Fork} (pq : .pq ≤ f) {m : BeaconState preset f} {T U N : Nat}
    (positive : 0 < T) (sizeN : m.validators.data.size ≤ N)
    (capped : ∀ v ∈ m.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (floor : ∀ (config : Config) total, getBaseRewardTotal config m = .ok total →
      T ≤ total.toNat)
    (uplift : ∀ epoch set, (epoch = getPreviousEpoch m ∨ epoch = getCurrentEpoch m) →
      getAttestingSet m pq epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    BlockCredits.Reads m fun j => if j < N then
      max U 1 * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt))
      else 0 := by
  have split := reads_split pq positive sizeN capped floor uplift (fun _ => true)
    fun _ _ _ _ _ _ => rfl
  have same : splitWeight N (capRewardAt preset T) (max U 1 - 1) (fun _ => true) =
      fun j => if j < N then max U 1 * capRewardAt preset T else 0 := by
    funext j
    simp only [splitWeight, ↓reduceIte, max_one_mul_eq U]
  rw [same] at split
  exact split

/-- At a weight `W` below position `N` and zero past it, a list of flags weighs `N · W` weights. -/
theorem flagSumOf_window_le {fork : Fork} (W N : Nat) {count : Nat} (wide : N ≤ count)
    (p : EpochParticipation preset fork) :
    flagSumOf (fun j => if j < N then W else 0) count p ≤ N * W * flagWeightTotal fork := by
  refine (flagSumOf_le _ count p).trans (Nat.mul_le_mul_right _ (le_of_eq ?_))
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le wide
  rw [List.range_add, List.map_append, List.sum_append]
  have low : ((List.range N).map fun j => if j < N then W else 0).sum = N * W := by
    rw [List.map_congr_left (g := fun _ => W) fun j member => by
      simp [List.mem_range.mp member]]
    simp
  have high : ((List.map (fun j => N + j) (List.range extra)).map
      fun j => if j < N then W else 0).sum = 0 :=
    List.sum_eq_zero fun x member => by
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at member
      obtain ⟨j, -, rfl⟩ := member
      simp
  rw [low, high, Nat.add_zero]

/-- At that weight the two recent lists weigh at most twice one list's bound. -/
theorem flagsAt_window_le (m : ForkedBeaconState preset) (W N : Nat) {count : Nat}
    (wide : N ≤ count) :
    flagsAt m (fun j => if j < N then W else 0) count ≤ 2 * (N * W * flagWeightTotal m.fork) := by
  unfold flagsAt
  split
  · rename_i altair
    unfold recentFlagSum
    have one := flagSumOf_window_le W N wide (m.state.previousEpochParticipation altair)
    have two := flagSumOf_window_le W N wide (m.state.currentEpochParticipation altair)
    omega
  · exact Nat.zero_le _

theorem previousFlagsAt_window_le (m : ForkedBeaconState preset) (W N : Nat) {count : Nat}
    (wide : N ≤ count) :
    previousFlagsAt m (fun j => if j < N then W else 0) count ≤ N * W * flagWeightTotal m.fork := by
  unfold previousFlagsAt
  split
  · exact flagSumOf_window_le W N wide _
  · exact Nat.zero_le _

/-- At a split weight, a list of flags weighs `N · w0` plus `k · w0` per marked position below `N`.
-/
theorem flagSumOf_split_le {fork : Fork} (N w0 k : Nat) (inOrb : Nat → Bool) {count : Nat}
    (wide : N ≤ count) (p : EpochParticipation preset fork) :
    flagSumOf (splitWeight N w0 k inOrb) count p ≤
      (N * w0 + ((Finset.range N).filter fun j => inOrb j = true).card * (k * w0)) *
        flagWeightTotal fork := by
  refine (flagSumOf_le _ count p).trans (Nat.mul_le_mul_right _ (le_of_eq ?_))
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le wide
  rw [List.range_add, List.map_append, List.sum_append]
  have finset (g : Nat → Nat) : ((List.range N).map g).sum = ∑ j ∈ Finset.range N, g j := by
    simp [Finset.sum, Finset.range, Multiset.range]
  have low : ((List.range N).map (splitWeight N w0 k inOrb)).sum =
      N * w0 + ((Finset.range N).filter fun j => inOrb j = true).card * (k * w0) := by
    rw [List.map_congr_left (g := fun j => w0 + if inOrb j then k * w0 else 0) fun j member => by
      simp [splitWeight, List.mem_range.mp member]]
    rw [finset, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, Finset.card_range]
  have high : ((List.map (fun j => N + j) (List.range extra)).map
      (splitWeight N w0 k inOrb)).sum = 0 :=
    List.sum_eq_zero fun x member => by
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply] at member
      obtain ⟨j, -, rfl⟩ := member
      simp [splitWeight]
  rw [low, high, Nat.add_zero]

/-- At a split weight the two recent lists weigh at most twice one list's bound. -/
theorem flagsAt_split_le (m : ForkedBeaconState preset) (N w0 k : Nat) (inOrb : Nat → Bool)
    {count : Nat} (wide : N ≤ count) :
    flagsAt m (splitWeight N w0 k inOrb) count ≤
      2 * ((N * w0 + ((Finset.range N).filter fun j => inOrb j = true).card * (k * w0)) *
        flagWeightTotal m.fork) := by
  unfold flagsAt
  split
  · rename_i altair
    unfold recentFlagSum
    have one := flagSumOf_split_le N w0 k inOrb wide (m.state.previousEpochParticipation altair)
    have two := flagSumOf_split_le N w0 k inOrb wide (m.state.currentEpochParticipation altair)
    omega
  · exact Nat.zero_le _

/-- At a split weight the previous list weighs at most one list's bound. -/
theorem previousFlagsAt_split_le (m : ForkedBeaconState preset) (N w0 k : Nat)
    (inOrb : Nat → Bool) {count : Nat} (wide : N ≤ count) :
    previousFlagsAt m (splitWeight N w0 k inOrb) count ≤
      (N * w0 + ((Finset.range N).filter fun j => inOrb j = true).card * (k * w0)) *
        flagWeightTotal m.fork := by
  unfold previousFlagsAt
  split
  · exact flagSumOf_split_le N w0 k inOrb wide _
  · exact Nat.zero_le _

/-- The base reward of `MAX_EFFECTIVE_BALANCE_IZAR` at the floor `T`, times `max U 1`. -/
def windowRewardWeight (preset : Preset) (T U : Nat) : Nat :=
  max U 1 * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt))

/-- From PQ, a block's flags pay `q` at every weight: the `paid` premise of `Run.stepSum_le_flags`.

On a block from `s` to `t`, `q · 448 + recentFlagSum s ≤ recentFlagSum t` given facts at `s`.

Those facts are the reads of the weight, active attesting members, and one flag entry per validator.
-/
def StepFlagPaid {checks : SignatureChecks}
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat) : Prop :=
  ∀ (base : Nat → Nat) (count : Nat), 2 ^ 64 ≤ count →
    ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
      {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, s⟩ = false}
      {ok : applySignedBlock config checks engine s signed true = .ok t} (pqF : .pq ≤ f),
      BlockCredits.Reads s base → BlockCredits.MembersActive s → ParticipationMatches s →
      q ⟨f, s⟩ ⟨f, t⟩ (Step.block engine signed due ok) * 448 +
          recentFlagSum s (Nat.le_trans (by decide) pqF) base count ≤
        recentFlagSum t (Nat.le_trans (by decide) pqF) base count

/-- A block's reward credits to positions below `2^64` are paid by its flags at every weight. -/
theorem Step.blockRewardCredits_flagPaid {checks : SignatureChecks} (S : Finset Nat)
    (fits : ∀ i ∈ S, i < 2 ^ 64) :
    @StepFlagPaid preset config checks fun _ _ step => Step.blockRewardCredits S step :=
  fun base _ big _ _ _ _ _ _ _ pqF reads members sized =>
    Step.blockRewardCredits_paid S fits base big pqF reads members sized

/-- The sum of a step quantity over two appended runs is the sum over each. -/
theorem Run.stepSum_append {checks : SignatureChecks}
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y) :
    Run.stepSum q (pre.append rest) = Run.stepSum q pre + Run.stepSum q rest := by
  induction rest with
  | nil => rfl
  | snoc rest step ih =>
    show Run.stepSum q (pre.append rest) + _ = _ + (Run.stepSum q rest + _)
    rw [ih, Nat.add_assoc]

/-- **From PQ, a quantity paid by a block's flags, priced a priori at a split window weight.**

`q` is zero on a slot and paid by the flags of each block, at every weight.

The tail runs from `x`, on a run from genesis, to `y`, and `n` counts the epochs it crosses.

Then `q` summed over the tail, times 448, is at most `(2 + n)` lists of weight `M` each.

`M` is `(N · w0 + K · (max U 1 − 1) · w0) · flagWeightTotal`.

Here `w0` is the base reward of the cap at the floor `T`, and `K` counts marked positions below `N`.

The registry at `y` has at most `N` positions.

At each state that splits the tail, the base-reward total is at least `T`.

There the sets of the previous and current epochs have at most `U` candidates a seat.

There `inOrb` marks each member of their orbits. -/
theorem Run.stepSum_le_window {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (slotZero : ∀ {z w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok w),
      q z w (Step.slot ok) = 0)
    (paid : StepFlagPaid q) {T U N : Nat} (positive : 0 < T)
    (sizeY : y.state.validators.data.size ≤ N)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (inOrb : Nat → Bool)
    (orbit : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        ∀ index : ValidatorIndex, set.orbit.data.contains index = true →
          inOrb index.toNat = true) :
    Run.stepSum q tail * 448 ≤
      (2 + (epochAt y - epochAt x)) * ((N * capRewardAt preset T +
        ((Finset.range N).filter fun j => inOrb j = true).card *
          ((max U 1 - 1) * capRewardAt preset T)) * flagWeightTotal Fork.pq) := by
  set w0 := capRewardAt preset T
  set k := max U 1 - 1
  set count := max (2 ^ 64) N
  have big : 2 ^ 64 ≤ count := Nat.le_max_left _ _
  have wide : N ≤ count := Nat.le_max_right _ _
  have forkY : y.fork = .pq := fork_eq_pq_of_le (Nat.le_trans pq (fork_le_of_chainSteps
    tail.chainSteps))
  have main := tail.stepSum_le_flags pq q (splitWeight N w0 k inOrb) count slotZero
    (fun pqF reads members sized => paid _ count big pqF reads members sized)
    (L := (N * w0 + ((Finset.range N).filter fun j => inOrb j = true).card * (k * w0)) *
      flagWeightTotal Fork.pq) fun {m} pre rest split => by
      have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have reach := history.append pre
      have sizeN : m.state.validators.data.size ≤ N :=
        (registryGrows_of_chainSteps rest.chainSteps).trans sizeY
      have capped : ∀ v ∈ m.state.validators.data,
          v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        intro v member
        have le := reach.effectiveBalance_capped genesis caps
          (fun _ => raised (Nat.le_trans (by decide) pq)) v member
        rw [capMaxAt_of_pq pqM] at le
        exact UInt64.le_iff_toNat_le.mp le
      refine ⟨reads_split pqM positive sizeN capped (floor pre rest split)
        (uplift pre rest split pqM) inOrb (orbit pre rest split pqM),
        BlockCredits.MembersActive.of_wellFormed
          (reach.attestingSetsWellFormed lookahead (.of_lt (by rw [genesis.phase0]; decide) _)),
        (reach.shaped genesis caps (fun _ => raised (Nat.le_trans (by decide) pq))
          ).participationMatches, ?_⟩
      have le := previousFlagsAt_split_le m N w0 k inOrb wide
      rw [fork_eq_pq_of_le pqM] at le
      exact le
  have endLe := flagsAt_split_le y N w0 k inOrb wide
  rw [forkY] at endLe
  generalize flagsAt x _ count = F at main
  generalize flagsAt y _ count = F' at main endLe
  generalize (N * w0 + ((Finset.range N).filter fun j => inOrb j = true).card * (k * w0)) *
    flagWeightTotal Fork.pq = L at main endLe ⊢
  generalize epochAt y - epochAt x = e at main ⊢
  generalize Run.stepSum q tail = C at main ⊢
  calc C * 448 ≤ C * 448 + F := Nat.le_add_right _ _
    _ ≤ F' + e * L := main
    _ ≤ 2 * L + e * L := Nat.add_le_add_right endLe _
    _ = (2 + e) * L := (Nat.add_mul _ _ _).symm

/-- **From PQ, `Run.stepSum_le_window` with the raised positions a set `Orb` of positions.**

Each list then weighs at most `(N · w0 + Orb.card · (max U 1 − 1) · w0) · flagWeightTotal`.

Over a short tail, `Orb` is the union of the orbits of its epochs. -/
theorem Run.stepSum_le_window_orbit {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (slotZero : ∀ {z w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok w),
      q z w (Step.slot ok) = 0)
    (paid : StepFlagPaid q) {T U N : Nat} (positive : 0 < T)
    (sizeY : y.state.validators.data.size ≤ N)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (Orb : Finset Nat)
    (orbit : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        ∀ index : ValidatorIndex, set.orbit.data.contains index = true → index.toNat ∈ Orb) :
    Run.stepSum q tail * 448 ≤
      (2 + (epochAt y - epochAt x)) * ((N * capRewardAt preset T +
        Orb.card * ((max U 1 - 1) * capRewardAt preset T)) * flagWeightTotal Fork.pq) := by
  refine (Run.stepSum_le_window genesis history tail pq caps raised lookahead q slotZero paid
    positive
    sizeY floor uplift (fun j => decide (j ∈ Orb)) fun pre rest split late epoch set recent setOk
      index member =>
        decide_eq_true (orbit pre rest split late epoch set recent setOk index member)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Finset.card_le_card fun j inside => ?_)) _)))
  simpa using (Finset.mem_filter.mp inside).2

/-- **From PQ, the window price summed over two-epoch segments, each with its own orbits.**

`q`, the tail and the premises are those of `Run.stepSum_le_window`.

`orbitOf e` holds the orbit of each attesting set of target epoch `e` read in the tail.

Each has at most `R` positions.

The tail is cut at every second epoch from `x`.

Each segment crosses at most two epochs and reads the orbits of at most four.

So each costs at most four lists of weight `(N · w0 + 4 · R · k · w0) · flagWeightTotal`.

Here `k` is `max U 1 − 1`.

The price is linear in the count of epochs crossed. -/
theorem Run.stepSum_le_segments {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (slotZero : ∀ {z w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok w),
      q z w (Step.slot ok) = 0)
    (paid : StepFlagPaid q) {T U N R : Nat} (positive : 0 < T)
    (sizeY : y.state.validators.data.size ≤ N)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (orbitOf : Nat → Finset Nat) (sized : ∀ e, (orbitOf e).card ≤ R)
    (orbit : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        ∀ index : ValidatorIndex, set.orbit.data.contains index = true →
          index.toNat ∈ orbitOf epoch.toNat) :
    Run.stepSum q tail * 448 ≤
      ((epochAt y - epochAt x) / 2 + 1) * (4 * ((N * capRewardAt preset T +
        4 * R * ((max U 1 - 1) * capRewardAt preset T)) * flagWeightTotal Fork.pq)) := by
  set P := 4 * ((N * capRewardAt preset T + 4 * R * ((max U 1 - 1) * capRewardAt preset T)) *
    flagWeightTotal Fork.pq)
  -- A split of a piece of the tail is a split of the tail.
  have inner {a b m : ForkedBeaconState preset} {A : Run config checks x a}
      {mid : Run config checks a b} {B : Run config checks b y}
      (whole : tail = A.append (mid.append B)) {p : Run config checks a m}
      {r : Run config checks m b} (split : mid = p.append r) :
      tail = (A.append p).append (r.append B) := by
    rw [whole, split, ← Run.append_assoc, Run.append_assoc]
  -- A piece crossing at most two epochs costs one segment.
  have segment : ∀ {a b : ForkedBeaconState preset} (A : Run config checks x a)
      (mid : Run config checks a b) (B : Run config checks b y),
      tail = A.append (mid.append B) → epochAt b - epochAt a ≤ 2 →
      Run.stepSum q mid * 448 ≤ P := by
    intro a b A mid B whole short
    have pqA : .pq ≤ a.fork := Nat.le_trans pq (fork_le_of_chainSteps A.chainSteps)
    have ab := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps mid.chainSteps)
    let Orb := (Finset.Icc (epochAt a - 1) (epochAt b)).biUnion orbitOf
    have window := Run.stepSum_le_window_orbit genesis (history.append A) mid pqA caps
      (fun _ => raised (Nat.le_trans (by decide) pq)) lookahead q
      slotZero paid positive ((registryGrows_of_chainSteps B.chainSteps).trans sizeY)
      (fun p r split => floor _ _ (inner whole split))
      (fun p r split => uplift _ _ (inner whole split)) Orb
      fun {m} p r split late epoch set recent setOk index member => by
        have am := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps p.chainSteps)
        have mb := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r.chainSteps)
        have previous := getPreviousEpoch_toNat m.state
        refine Finset.mem_biUnion.mpr ⟨epoch.toNat, Finset.mem_Icc.mpr ?_,
          orbit _ _ (inner whole split) late epoch set recent setOk index member⟩
        simp only [epochAt] at ab ⊢
        rcases recent with rfl | rfl <;> omega
    have cardLe : Orb.card ≤ 4 * R := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ R
        fun e _ => sized e).trans ?_)
      rw [smul_eq_mul, Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by simp only [epochAt] at ab short ⊢; omega)
    refine window.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ cardLe) _)))
  -- Cut every second epoch: `j + 1` segments cover a piece crossing at most `2 · j + 2` epochs.
  have pieces : ∀ (j : Nat) {a : ForkedBeaconState preset} (A : Run config checks x a)
      (mid : Run config checks a y), tail = A.append (mid.append .nil) →
      epochAt y - epochAt a ≤ 2 * j + 2 → Run.stepSum q mid * 448 ≤ (j + 1) * P := by
    intro j
    induction j with
    | zero =>
      intro a A mid whole short
      simpa using segment A mid .nil whole (by omega)
    | succ j ih =>
      intro a A mid whole span
      have ay := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps mid.chainSteps)
      by_cases short : epochAt y - epochAt a ≤ 2
      · exact (segment A mid .nil whole short).trans (Nat.le_mul_of_pos_left _ (by omega))
      · obtain ⟨z, p, r, at2, split⟩ := mid.exists_epoch_split (epochAt a + 2) (by simp)
          (by simp only [epochAt] at short ⊢; omega)
        have first := segment A p r (by rw [whole, split]; rfl)
          (by simp only [epochAt] at at2 ⊢; omega)
        have rest := ih (A.append p) r (by rw [inner whole split])
          (by simp only [epochAt] at at2 span ⊢; omega)
        rw [split, Run.stepSum_append, Nat.add_mul]
        calc Run.stepSum q p * 448 + Run.stepSum q r * 448 ≤ P + (j + 1) * P :=
              Nat.add_le_add first rest
          _ = (j + 1 + 1) * P := by ring
  have all := pieces ((epochAt y - epochAt x) / 2) .nil tail (by rw [Run.nil_append]; rfl)
    (by omega)
  exact all

/-- **From PQ, the proposer credits of a run's blocks, priced a priori.**

The tail runs from `x`, on a run from genesis, to `y`.

Its blocks' reward events credit any `S` at most `(2 + n) · N · w · flagWeightTotal / 448`.

Here `n` is the count of epochs crossed, and `N` the registry's size at `y`.

`w` is the base reward of the cap at the floor `T`, times `max U 1`.

It is `Run.stepSum_le_window` for `Step.blockRewardCredits`, with every position raised.

At each state that splits the tail, the base-reward total is at least `T`.

There the sets of the previous and current epochs have at most `U` candidates a seat. -/
theorem Run.proposerCredits_le {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    Run.blockRewardCredits S tail * 448 ≤
      (2 + (epochAt y - epochAt x)) * (y.state.validators.data.size *
        windowRewardWeight preset T U * flagWeightTotal Fork.pq) := by
  have window := Run.stepSum_le_window genesis history tail pq caps raised lookahead _
    (fun _ => rfl)
    (Step.blockRewardCredits_flagPaid S fits) positive (Nat.le_refl _) floor uplift
    (fun _ => true) fun _ _ _ _ _ _ _ _ _ _ => rfl
  have all : ((Finset.range y.state.validators.data.size).filter fun _ => true = true).card =
      y.state.validators.data.size := by simp
  rw [all] at window
  refine window.trans (le_of_eq ?_)
  congr 2
  rw [windowRewardWeight, ← capRewardAt, max_one_mul_eq U, Nat.mul_add]

/-- One list's weight in the window price at mainnet, for `orbits` uplifted orbits.

The floor `T` is 34,000,000 ETH, `U` is 1,036 candidates a seat, and `N` is 1,060,864 positions. -/
def proposerListMainnet (orbits : Nat) : Nat :=
  (1060864 * capRewardAt Preset.mainnet (34000000 * 10 ^ 9) +
    orbits * Config.mainnet.ORBIT_SIZE.toNat *
      ((max 1036 1 - 1) * capRewardAt Preset.mainnet (34000000 * 10 ^ 9))) *
    flagWeightTotal Fork.pq

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The proposer credits a priori: 7,533 ETH over two epochs, linear beyond.**

The rows are in Gwei, at a floor of 34,000,000 ETH, 1,036 candidates a seat and 1,060,864 positions.

Over two epochs, `Run.stepSum_le_window_orbit` with the union of four orbits gives 7,533.27 ETH.

Over 860 and 967 epochs, `Run.stepSum_le_segments` gives 3,246,840 ETH and 3,646,104 ETH.

That is 431 and 484 segments of 7,533.27 ETH.

A price with one list per epoch and its two orbits would be 1,130.14 ETH an epoch. -/
theorem proposerWindow_mainnet :
    (2 + 2) * proposerListMainnet 4 / 448 = 7533271973888 ∧
      (860 / 2 + 1) * (4 * proposerListMainnet 4) / 448 = 3246840220745728 ∧
      (967 / 2 + 1) * (4 * proposerListMainnet 4) / 448 = 3646103635361792 ∧
      proposerListMainnet 2 / 448 = 1130136338432 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have w0 : capRewardAt Preset.mainnet (34000000 * 10 ^ 9) = 2842624 := by
    rw [capRewardAt, root]
    decide
  simp only [proposerListMainnet, w0]
  decide

end EthLib.Consensus
