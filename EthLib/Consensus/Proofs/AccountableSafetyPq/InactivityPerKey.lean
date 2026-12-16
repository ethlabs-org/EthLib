module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing

/-!
# Proofs: the tail's inactivity penalties per key, with recovery

pq-orbit-swarm task 499 charges the tail's inactivity penalties per key.

A key that meets the target in an epoch pays no inactivity penalty there.

Its score falls by a point, or by the recovery rate as well outside a leak.

A key that misses gains the score bias, and outside a leak then loses the recovery rate.

So outside a leak an eligible key's score falls by at least the recovery rate less the bias.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-! ## A recovery-aware bound on one key's score -/

section ScoreBound

open DirectSafety DirectSafety.Apriori.Internal

/-- A slot step lowers a position's bound when its epoch's update reads no leak and lists it.

The step crosses into a new epoch, after genesis, and the position is eligible there. -/
def Step.recovers {checks : SignatureChecks} {z y : ForkedBeaconState preset} (j : Nat)
    (step : Step config checks z y) : Prop :=
  match step with
  | .block .. => False
  | .slot _ => ∃ (cached just : BeaconState preset z.fork) (eligible : List ValidatorIndex),
      processSlot z.state = .ok cached ∧
      processJustificationAndFinalization cached = .ok just ∧
      getCurrentEpoch just ≠ GENESIS_EPOCH ∧
      isInInactivityLeak just = .ok false ∧
      getEligibleValidatorIndices just = .ok eligible ∧
      (∃ index ∈ eligible, index.toNat = j) ∧
      epochAt y = epochAt z + 1

/-- **The inactivity update at one position: at most the bias up, and down outside a leak.**

Outside a leak the score does not rise.

Outside a leak, after genesis, an eligible position loses the recovery rate less the bias. -/
theorem processInactivityUpdates_scoreAt {f : Fork} {state after : BeaconState preset f}
    {altair : .altair ≤ f} (computed : processInactivityUpdates config state altair = .ok after)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    {j b : Nat}
    (scored : ∀ s, (state.inactivityScores altair).data[j]? = some s → s.toNat ≤ b) :
    ∀ s, (after.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ b + config.INACTIVITY_SCORE_BIAS.toNat ∧
        (isInInactivityLeak state ≠ .ok true → s.toNat ≤ b) ∧
        (∀ eligible : List ValidatorIndex, getCurrentEpoch state ≠ GENESIS_EPOCH →
          isInInactivityLeak state = .ok false → getEligibleValidatorIndices state = .ok eligible →
          (∃ index ∈ eligible, index.toNat = j) →
            s.toNat ≤ b - (config.INACTIVITY_SCORE_RECOVERY_RATE.toNat -
              config.INACTIVITY_SCORE_BIAS.toNat)) := by
  intro s found
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processInactivityUpdates_genesis altair genesis, Except.ok.injEq] at computed
    subst computed
    have := scored s found
    exact ⟨by omega, fun _ => this, fun _ later => absurd genesis later⟩
  obtain ⟨eligible, listed, others, each⟩ := processInactivityUpdates_scores genesis computed
  by_cases named : ∃ index ∈ eligible, index.toNat = j
  · obtain ⟨index, member, rfl⟩ := named
    obtain ⟨hitters, leak, old, new, -, leakOk, foundOld, foundNew, value⟩ := each index member
    rw [found, Option.some.injEq] at foundNew
    subst foundNew
    have oldLe := scored old foundOld
    refine ⟨?_, fun quiet => ?_, fun _ _ noLeak _ _ => ?_⟩
    · split at value <;> split at value <;> omega
    · have : leak = false := by
        cases leak
        · rfl
        · exact absurd leakOk quiet
      subst this
      simp only [Bool.false_eq_true, ↓reduceIte] at value
      split at value <;> omega
    · rw [leakOk, Except.ok.injEq] at noLeak
      subst noLeak
      simp only [Bool.false_eq_true, ↓reduceIte] at value
      split at value <;> omega
  · have kept := others j fun index listed same => named ⟨index, listed, same⟩
    rw [found] at kept
    have := scored s kept.symm
    refine ⟨by omega, fun _ => this, fun eligible' _ _ eligibleOk' some' => ?_⟩
    rw [listed, Except.ok.injEq] at eligibleOk'
    subst eligibleOk'
    exact absurd some' named

noncomputable instance {checks : SignatureChecks} {z y : ForkedBeaconState preset} (j : Nat)
    (step : Step config checks z y) : Decidable (Step.recovers j step) :=
  Classical.propDecidable _

/-- **A recovery-aware bound on the score at position `j` along a run, from `start` at its start.**

A leak epoch adds the score bias.

An epoch without a leak in which `j` is eligible takes off the recovery rate less the bias.

Any other step keeps the bound. -/
noncomputable def Run.scoreBound {checks : SignatureChecks} {x : ForkedBeaconState preset}
    (j start : Nat) : {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => start
  | _, .snoc pre step =>
    if Step.leakEpoch step = 1 then
      Run.scoreBound j start pre + config.INACTIVITY_SCORE_BIAS.toNat
    else if Step.recovers j step then
      Run.scoreBound j start pre -
        (config.INACTIVITY_SCORE_RECOVERY_RATE.toNat - config.INACTIVITY_SCORE_BIAS.toNat)
    else Run.scoreBound j start pre

/-- A slot that does not run an epoch stays in its epoch. -/
theorem epochAt_eq_of_not_last {s : Nat} {S : Nat} (positive : 0 < S)
    (inside : (s + 1) % S ≠ 0) : (s + 1) / S = s / S := by
  have split := Nat.div_add_mod s S
  have small := Nat.mod_lt s positive
  have lt : s % S + 1 < S := by
    refine Nat.lt_of_le_of_ne small fun full => inside ?_
    have : s + 1 = S * (s / S + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul, Nat.mul_comm]; omega

/-- **From PQ, the score at position `j` is at most its recovery-aware bound along a run.**

The recovery rate is at least the bias, as on mainnet (16 against 4).

A validator added on the run starts at score 0 (`add_validator_to_registry`), within the bound. -/
theorem Run.scoreAt_le_scoreBound {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) (j : Nat) {start : Nat}
    (scored : ∀ (altair : .altair ≤ x.fork) score,
      (x.state.inactivityScores altair).data[j]? = some score → score.toNat ≤ start) :
    ∀ (altair : .altair ≤ y.fork) score,
      (y.state.inactivityScores altair).data[j]? = some score →
        score.toNat ≤ run.scoreBound j start := by
  induction run with
  | nil => exact scored
  | @snoc middle last pre step ih =>
    have pqM : .pq ≤ middle.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    -- The bound after the step is at least the bound before, unless the step recovers.
    have unfoldBound : (pre.snoc step).scoreBound j start =
        if Step.leakEpoch step = 1 then pre.scoreBound j start + config.INACTIVITY_SCORE_BIAS.toNat
        else if Step.recovers j step then pre.scoreBound j start -
          (config.INACTIVITY_SCORE_RECOVERY_RATE.toNat - config.INACTIVITY_SCORE_BIAS.toNat)
        else pre.scoreBound j start := by
      simp only [Run.scoreBound]
    cases step with
    | @block f s t engine signed due ok =>
      have quiet : ¬ Step.recovers j (Step.block engine signed due ok) := fun h => h
      have noLeak : Step.leakEpoch (Step.block engine signed due ok) = 0 := rfl
      rw [unfoldBound]
      simp only [noLeak, Nat.zero_ne_one, ↓reduceIte, quiet]
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      intro altair score found
      rcases (processBlock_blockKept blockRun.processedOk).scores altair j with same | zero
      · rw [same] at found
        exact ih altair score found
      · rw [zero, Option.some.injEq] at found
        subst found
        exact Nat.zero_le _
    | slot ok =>
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM ok
      obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cached : ∀ (altair : .altair ≤ middle.fork) score,
          (run.cached.inactivityScores altair).data[j]? = some score →
            score.toNat ≤ pre.scoreBound j start := by
        intro altair
        rw [cachedEq]
        exact ih altair
      have slotNat := advanceSlot_slot afterOk
      have altair : .altair ≤ middle.fork := Nat.le_trans (by decide) pqM
      rw [unfoldBound]
      obtain ⟨first, epochedOk⟩ | ⟨notLast, same⟩ := epochIfLast_cases run.epochedOk
      swap
      · -- No epoch runs: the scores stay, and so does the epoch, so the step does not recover.
        have sameEpoch : epochAt ⟨middle.fork, run.result⟩ = epochAt middle := by
          simp only [epochAt, getCurrentEpoch_toNat, slotNat]
          rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
          · rw [zero, Nat.div_zero, Nat.div_zero]
          · refine epochAt_eq_of_not_last positive fun divides => notLast ?_
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_mod, run.next_toNat]
            exact divides
        have quiet : ¬ Step.recovers j (Step.slot ok) := by
          rintro ⟨-, -, -, -, -, -, -, -, -, next⟩
          omega
        intro altair' score found
        have kept := cached altair' score (by simpa [AdvanceSlotRun.result, same] using found)
        repeat' split
        all_goals omega
      -- An epoch runs: the slot enters the next epoch.
      have succ : epochAt ⟨middle.fork, run.result⟩ = epochAt middle + 1 := by
        have up : epochAt middle ≤ epochAt ⟨middle.fork, run.result⟩ := by
          simp only [epochAt, getCurrentEpoch_toNat, slotNat]
          exact Nat.div_le_div_right (Nat.le_succ _)
        have most := (Step.slot ok).chainStep.epoch_le_succ
        rcases Nat.lt_or_ge (epochAt middle) (epochAt ⟨middle.fork, run.result⟩) with lt | ge
        · simp only [epochAt] at lt ⊢
          dsimp only at most lt ⊢
          omega
        exfalso
        have equal : epochAt ⟨middle.fork, run.result⟩ = epochAt middle := by omega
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
      intro altair' score found
      have result : (run.result.inactivityScores altair').data[j]? =
          (run.epoched.inactivityScores altair').data[j]? := rfl
      rw [result] at found
      refine processEpoch_scoreAt_of_update altair' epochedOk
        (bound := if Step.leakEpoch (Step.slot ok) = 1 then
            pre.scoreBound j start + config.INACTIVITY_SCORE_BIAS.toNat
          else if Step.recovers j (Step.slot ok) then pre.scoreBound j start -
            (config.INACTIVITY_SCORE_RECOVERY_RATE.toNat - config.INACTIVITY_SCORE_BIAS.toNat)
          else pre.scoreBound j start)
        (fun just mid justOk updateOk s' found' => ?_) score found
      have update := processInactivityUpdates_scoreAt updateOk recovers
        (b := pre.scoreBound j start)
        (fun s inside => by
          rw [processJustificationAndFinalization_inactivityScores justOk] at inside
          exact cached altair' s inside) s' found'
      split
      · exact update.1
      rename_i noLeak
      have quietLeak : isInInactivityLeak just ≠ .ok true := fun leak =>
        noLeak (by
          simp only [Step.leakEpoch]
          split
          · rfl
          · rename_i no
            exact absurd ⟨run.cached, just, run.cachedOk, justOk, leak, succ⟩ no)
      split
      · rename_i recovering
        obtain ⟨cached', just', eligible, cachedOk', justOk', later, leakOk, eligibleOk, member,
          -⟩ := recovering
        rw [run.cachedOk, Except.ok.injEq] at cachedOk'
        subst cachedOk'
        rw [justOk, Except.ok.injEq] at justOk'
        subst justOk'
        exact update.2.2 eligible later leakOk eligibleOk member
      · exact update.2.1 quietLeak

end ScoreBound

/-! ## The inactivity penalties of a run, per key

`get_inactivity_penalty_deltas` charges a key nothing in an epoch where it is not eligible.

Nor does it charge one among the unslashed participants with the target flag.

Otherwise it charges the key's effective balance times its score after that epoch's update. -/

section Penalties

open DirectSafety DirectSafety.Apriori.Internal

/-- The inactivity penalty that the epoch run from `cached` charges position `j`.

It reads `get_inactivity_penalty_deltas` at the state after the justification and the update.

It is 0 if any of those fails, or before Altair. -/
def inactivityEntryAt {f : Fork} (config : Config) (cached : BeaconState preset f) (j : Nat) :
    Nat :=
  if altair : .altair ≤ f then
    match processJustificationAndFinalization cached with
    | .ok just =>
      match processInactivityUpdates config just altair with
      | .ok pass =>
        match getInactivityPenaltyDeltas config pass with
        | .ok deltas => (deltas.2.getD j 0).toNat
        | .error _ => 0
      | .error _ => 0
    | .error _ => 0
  else 0

/-- The inactivity penalty a step charges position `j`: that of its epoch, if it runs one. -/
def Step.inactivityPenalty {checks : SignatureChecks} {z y : ForkedBeaconState preset} (j : Nat)
    (step : Step config checks z y) : Nat :=
  match step with
  | .block .. => 0
  | .slot _ =>
    if epochAt y = epochAt z + 1 then
      match processSlot z.state with
      | .ok cached => inactivityEntryAt config cached j
      | .error _ => 0
    else 0

/-- **The inactivity penalties a run charges the positions `S`** (`get_inactivity_penalty_deltas`).
-/
noncomputable def Run.inactivityPenalties {checks : SignatureChecks}
    {x y : ForkedBeaconState preset}
    (S : Finset Nat) (run : Run config checks x y) : Nat :=
  Run.stepSum (fun _ _ step => ∑ j ∈ S, Step.inactivityPenalty j step) run

/-- **From PQ, a rewards pass's penalty debits over `S`, with each key's inactivity entry.**

It is `passPenalties_le_priced` with the inactivity penalties left as their entries. -/
theorem passPenalties_le_priced_entries {f : Fork} (pq : .pq ≤ f) {state : BeaconState preset f}
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) {total : Gwei}
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    (inside : ∀ j ∈ S, j < state.validators.data.size) {deltas : Array Gwei × Array Gwei}
    (inactive : getInactivityPenaltyDeltas config state = .ok deltas)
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
        ∑ j ∈ S, (deltas.2.getD j 0).toNat := by
  have kernel := passPenalties_le_pq_entries pq indexable wellFormed read replayed active S inside
    inactive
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
  omega

/-- **`epochReplay_penaltyDebits_priced_cap` with each key's own inactivity penalty.** -/
theorem epochReplay_penaltyDebits_entries {f : Fork} {checks : SignatureChecks} (pq : .pq ≤ f)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached : BeaconState preset f} {post : BalanceReplay preset f}
    (cachedOk : processSlot u = .ok cached)
    (replayOk : epochBalanceReplay (config := config) (checks := checks) cached = .ok post)
    (wellFormed : AttestingSetsWellFormed u) (indexable : u.RegistryIndexable)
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
        ∑ j ∈ S, inactivityEntryAt config cached j := by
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
  -- The pass reads the inactivity deltas, after genesis; at genesis it records nothing.
  by_cases genesis : getCurrentEpoch pass = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at rewardedOk
    subst rewardedOk
    simp
  obtain ⟨-, -, -, -, -, -, inactivity, -, -, -, -, -, -, -, -, -, inactiveOk, -⟩ :=
    replayRewards_passes_orbit altair genesis rewardedOk
  have justOk : processJustificationAndFinalization cached = .ok just := justified
  have updateOk : processInactivityUpdates config just altair = .ok pass := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using updated
  have entries : ∀ j, inactivityEntryAt config cached j = (inactivity.2.getD j 0).toNat :=
    fun j => by simp [inactivityEntryAt, altair, justOk, updateOk, inactiveOk]
  simp only [entries]
  exact passPenalties_le_priced_entries pq (indexKept indexable) (wellKept wellFormed) read
    rewardedOk totalOk S passInside inactiveOk weightAtPass orbitAtPass (floor totalGwei totalAtU)
    positive (uplift set readAtU)

/-- **From PQ, a run's penalty debits over `S`: a flag price per epoch, and its own inactivity.**

The inactivity part is the run's inactivity penalties, `Run.inactivityPenalties`.

The premises are those of `Run.penaltyDebits_priced`, without a bound on the scores. -/
theorem Run.penaltyDebits_inactivity {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    (wellFormed : AttestingSetsWellFormed x.state)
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
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
        run.inactivityPenalties S := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have prior := ih earlierOk (fun pre' rest' same => indexable pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => weight pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => orbitLe pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => floor pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => uplift pre' (rest'.snoc step)
      (by rw [same]; rfl))
    have sumSnoc : (pre.snoc step).inactivityPenalties S =
        pre.inactivityPenalties S + ∑ j ∈ S, Step.inactivityPenalty j step := rfl
    rw [sumSnoc]
    have grow : (epochAt m - epochAt x) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) ≤
        (epochAt z - epochAt x) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) :=
      Nat.mul_le_mul_right _ (by simp only [epochAt]; omega)
    split at last
    swap
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      omega
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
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
      have split : pre.snoc (Step.slot ok) = pre.append (Run.nil.snoc (Step.slot ok)) := rfl
      have sizes := registryGrows_of_chainSteps pre.chainSteps
      have wellM := pre.attestingSetsWellFormed lookahead wellFormed
      have priced := epochReplay_penaltyDebits_entries (checks := checks) forkM lookahead
        cachedOk replayOk wellM (indexable pre _ split) S
        (fun j member => Nat.lt_of_lt_of_le (inside j member) sizes)
        (weight pre _ split) (orbitLe pre _ split forkM) (floor pre _ split) positive
        (uplift pre _ split forkM)
      obtain ⟨weights, -⟩ := pq_penalty_constants (preset := preset) (config := config) forkM
      simp only [weights] at priced
      have key : ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤
          flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
            ∑ j ∈ S, inactivityEntryAt config cached j := priced
      have entries : ∑ j ∈ S, Step.inactivityPenalty j (Step.slot ok) =
          ∑ j ∈ S, inactivityEntryAt config cached j := by
        simp [Step.inactivityPenalty, ← next, cachedOk]
      have more : (epochAt m - epochAt x) *
            (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
            (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) =
          (epochAt z - epochAt x) *
            (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) := by
        rw [← Nat.succ_mul]
        congr 1
        rw [← next]
        simp only [epochAt] at xm ⊢
        omega
      omega

end Penalties

end EthLib.Consensus
