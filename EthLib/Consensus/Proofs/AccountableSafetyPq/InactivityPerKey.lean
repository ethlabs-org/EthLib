module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing

/-!
# Proofs: the tail's inactivity penalties per key, with recovery

The per-key inactivity bound charges the tail's inactivity penalties per key.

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
  | .block (fork := _fork) .. => False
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

A validator added on the run starts at score 0, within the bound.

`add_validator_to_registry` sets it, at PQ draft ca2ef0242 `pq/beacon-chain.md` line 2613. -/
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
      obtain ⟨first, epochedOk⟩ | ⟨notLast, same⟩ := processEpochIfLastSlot_cases run.epochedOk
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
        | .ok deltas => (deltas.penalties.getD j 0).toNat
        | .error _ => 0
      | .error _ => 0
    | .error _ => 0
  else 0

/-- The inactivity penalty a step charges position `j`: that of its epoch, if it runs one. -/
def Step.inactivityPenalty {checks : SignatureChecks} {z y : ForkedBeaconState preset} (j : Nat)
    (step : Step config checks z y) : Nat :=
  match step with
  | .block (fork := _fork) .. => 0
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
    -- Each registry position fits a 64-bit index, and the attesting sets are well formed.
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset f}
    -- The replay of the rewards pass from `state`, with no event before it, gives `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) {total : Gwei}
    -- The base-reward total is `total`.
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    -- Each position of `S` is in the registry.
    (inside : ∀ j ∈ S, j < state.validators.data.size) {deltas : RewardsAndPenalties}
    -- The inactivity penalty deltas are `deltas`.
    (inactive : getInactivityPenaltyDeltas config state = .ok deltas)
    -- The eligible weight of `S` is at most `E`.
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight state j ≤ E)
    -- The eligible weight of `S` in the orbit is at most `O`, and `T` is at most the total.
    (orbitLe : orbitWeight state set S ≤ O) (floor : T ≤ total.toNat)
    -- `T` is positive, and the orbit was drawn from at most `U` candidates per seat.
    (positive : 0 < T) (uplift : set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    -- The penalty debits of `S` in the pass are at most the sum of three parts.
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      -- The first part prices the first two flags on the weight `E`.
      ((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt) +
        -- The second part prices the same two flags on the orbit weight `O`, times `U - 1`.
        (U - 1) * (((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) +
        -- The third part is the inactivity penalties of `S`.
        ∑ j ∈ S, (deltas.penalties.getD j 0).toNat := by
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
  have entries : ∀ j, inactivityEntryAt config cached j = (inactivity.penalties.getD j 0).toNat :=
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

/-- **The score at position `j` at an epoch's rewards pass is within the bound after that step.**

The pass reads the scores after the epoch's update.

`processInactivityUpdates_scoreAt` bounds those from the scores at the slot's start. -/
theorem Run.passScore_le_scoreBound {checks : SignatureChecks} {x m z : ForkedBeaconState preset}
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (pre : Run config checks x m) (ok : advanceSlotAcross config checks m = .ok z)
    (succ : epochAt z = epochAt m + 1) (j start : Nat)
    {cached just pass : BeaconState preset m.fork}
    (cachedOk : processSlot m.state = .ok cached)
    (justOk : processJustificationAndFinalization cached = .ok just) (altair : .altair ≤ m.fork)
    (updateOk : processInactivityUpdates config just altair = .ok pass)
    (scored : ∀ s, (m.state.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ pre.scoreBound j start) :
    ∀ s, (pass.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ (pre.snoc (Step.slot ok)).scoreBound j start := by
  intro s' found'
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have update := processInactivityUpdates_scoreAt updateOk recovers (b := pre.scoreBound j start)
    (fun s inside => by
      rw [processJustificationAndFinalization_inactivityScores justOk, cachedEq] at inside
      exact scored s inside) s' found'
  simp only [Run.scoreBound]
  split
  · exact update.1
  rename_i noLeak
  have quietLeak : isInInactivityLeak just ≠ .ok true := fun leak =>
    noLeak (by
      simp only [Step.leakEpoch]
      split
      · rfl
      · rename_i no
        exact absurd ⟨cached, just, cachedOk, justOk, leak, succ⟩ no)
  split
  · rename_i recovering
    obtain ⟨cached', just', eligible, cachedOk', justOk', later, leakOk, eligibleOk, member,
      -⟩ := recovering
    rw [cachedOk, Except.ok.injEq] at cachedOk'
    subst cachedOk'
    rw [justOk, Except.ok.injEq] at justOk'
    subst justOk'
    exact update.2.2 eligible later leakOk eligibleOk member
  · exact update.2.1 quietLeak

/-- A slot step whose epoch counts position `j` among the unslashed target participants. -/
def Step.hits {checks : SignatureChecks} {z y : ForkedBeaconState preset} (j : Nat)
    (step : Step config checks z y) : Prop :=
  match step with
  | .block (fork := _fork) .. => False
  | .slot _ => ∃ (altair : .altair ≤ z.fork) (cached just pass : BeaconState preset z.fork)
      (matching : List ValidatorIndex),
      processSlot z.state = .ok cached ∧ processJustificationAndFinalization cached = .ok just ∧
      processInactivityUpdates config just altair = .ok pass ∧
      getUnslashedParticipatingIndices pass altair TIMELY_TARGET_FLAG_INDEX
        (getPreviousEpoch pass) = .ok matching ∧ j.toUInt64 ∈ matching

/-- **From PQ, a slot's inactivity penalty at a registry position, per key.**

It is 0 when the position hits the target in that epoch.

Otherwise it is at most the cap times the score bound after the step, over `inactivityQuotient`.
-/
theorem Step.inactivityPenalty_le {checks : SignatureChecks} {g x m z : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (pre : Run config checks x m) (ok : advanceSlotAcross config checks m = .ok z) {j start : Nat}
    (inside : j < m.state.validators.data.size)
    (scored : ∀ (altair : .altair ≤ x.fork) score,
      (x.state.inactivityScores altair).data[j]? = some score → score.toNat ≤ start) :
    Step.inactivityPenalty j (Step.slot ok) ≤
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * (pre.snoc (Step.slot ok)).scoreBound j start /
          inactivityQuotient preset config ∧
      (Step.hits j (Step.slot ok) → Step.inactivityPenalty j (Step.slot ok) = 0) := by
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have altair : .altair ≤ m.fork := Nat.le_trans (by decide) pqM
  have holds := (history.append pre).invariant genesis.invariant
  -- The cases where the step charges nothing.
  by_cases succ : epochAt z = epochAt m + 1
  swap
  · simp [Step.inactivityPenalty, succ]
  cases cachedOk : processSlot m.state with
  | error _ => simp [Step.inactivityPenalty, succ, cachedOk]
  | ok cached =>
  cases justOk : processJustificationAndFinalization cached with
  | error _ => simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk]
  | ok just =>
  cases updateOk : processInactivityUpdates config just altair with
  | error _ =>
    simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk, updateOk]
  | ok pass =>
  cases deltasOk : getInactivityPenaltyDeltas config pass with
  | error _ =>
    simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk, updateOk,
      deltasOk]
  | ok deltas =>
  obtain ⟨rewards, penalties⟩ := deltas
  have entry : Step.inactivityPenalty j (Step.slot ok) = (penalties.getD j 0).toNat := by
    simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk, updateOk,
      deltasOk]
  rw [entry]
  -- The pass reads the registry of the slot's start.
  have justified : EpochStage.Edge config checks .justification cached just := justOk
  have updated : EpochStage.Edge config checks .inactivity just pass := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using updateOk
  obtain ⟨validators, -, -, -, indexKept⟩ := epochPass_kept lookahead cachedOk justified updated
  have insidePass : j < pass.validators.data.size := by rw [validators]; exact inside
  obtain ⟨matching, matchingOk, perPosition⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair (indexKept holds.registryIndexable) deltasOk
  obtain ⟨eligible, -, -, free, charged⟩ := perPosition j insidePass
  refine ⟨?_, fun hits => ?_⟩
  · by_cases pays : eligible = true ∧ j.toUInt64 ∉ matching
    · obtain ⟨score, found, value⟩ := charged pays.1 pays.2
      rw [value, (pq_penalty_constants (preset := preset) (config := config) pqM).2]
      -- The effective balance is at most the cap, and the score at most its bound.
      have capped : (pass.validators.data[j]'insidePass).effectiveBalance.toNat ≤
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have read : m.state.validators.data[j]? = some (pass.validators.data[j]'insidePass) := by
          rw [← validators]
          exact Array.getElem?_eq_getElem insidePass
        have le := (history.append pre).effectiveBalance_capped genesis caps
          (fun _ => raised (Nat.le_trans (by decide) pq)) _
          (Array.mem_of_getElem? read)
        rw [capMaxAt_of_pq pqM] at le
        exact UInt64.le_iff_toNat_le.mp le
      have scoreLe := Run.passScore_le_scoreBound recovers pre ok succ j start cachedOk justOk
        altair updateOk (pre.scoreAt_le_scoreBound pq recovers j scored altair) score found
      exact Nat.div_le_div_right (Nat.mul_le_mul capped scoreLe)
    · have zero := free (by
        by_cases e : eligible = true
        · exact .inr (Classical.not_not.mp fun no => pays ⟨e, no⟩)
        · exact .inl (by simpa using e))
      rw [zero]
      exact Nat.zero_le _
  · obtain ⟨altair', cached', just', pass', matching', cachedOk', justOk', updateOk', matchingOk',
      member⟩ := hits
    rw [cachedOk, Except.ok.injEq] at cachedOk'
    subst cachedOk'
    rw [justOk, Except.ok.injEq] at justOk'
    subst justOk'
    rw [updateOk, Except.ok.injEq] at updateOk'
    subst updateOk'
    rw [matchingOk, Except.ok.injEq] at matchingOk'
    subst matchingOk'
    rw [free (.inr member)]
    rfl

/-! ## A leak at the tail's start: the schedule a row assumes -/

/-- The score bound after `t` epochs of a tail whose leak lasts its first `L` epochs.

It starts at `start` and adds the bias in each leak epoch.

After the leak it takes off the recovery rate less the bias in each epoch, down to 0. -/
def leakScheduleScore (config : Config) (start L : Nat) : Nat → Nat
  | 0 => start
  | t + 1 => if t < L then leakScheduleScore config start L t + config.INACTIVITY_SCORE_BIAS.toNat
      else leakScheduleScore config start L t -
        (config.INACTIVITY_SCORE_RECOVERY_RATE.toNat - config.INACTIVITY_SCORE_BIAS.toNat)

/-- **A key's score bound follows the schedule of a leak at the tail's start.**

Each leak epoch is among the tail's first `L` epochs.

From epoch `L` on, each epoch the tail crosses without a leak lists the key as eligible. -/
theorem Run.scoreBound_le_schedule {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (j start L : Nat)
    (leaks : ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → Step.leakEpoch step = 1 → epochAt m - epochAt x < L)
    (recovering : ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → epochAt z = epochAt m + 1 →
        L ≤ epochAt m - epochAt x → Step.leakEpoch step ≠ 1 → Step.recovers j step) :
    run.scoreBound j start ≤ leakScheduleScore config start L (epochAt y - epochAt x) := by
  induction run with
  | nil => simp [Run.scoreBound, leakScheduleScore]
  | @snoc m z pre step ih =>
    have prior := ih (fun pre' step' rest' same => leaks pre' step' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' step' rest' same => recovering pre' step' (rest'.snoc step)
      (by rw [same]; rfl))
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have most := step.chainStep.epoch_le_succ
    simp only [epochAt] at xm mz most prior ⊢
    set t := (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat with ht
    -- A leak or a recovery happens only at a step into the next epoch.
    have leakCross : Step.leakEpoch step = 1 →
        (getCurrentEpoch z.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
      intro one
      cases step with
      | block => simp [Step.leakEpoch] at one
      | slot ok =>
        simp only [Step.leakEpoch] at one
        split at one
        · rename_i leaking
          obtain ⟨-, -, -, -, -, next⟩ := leaking
          simpa only [epochAt] using next
        · cases one
    have recoverCross : Step.recovers j step →
        (getCurrentEpoch z.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
      intro recovering
      cases step with
      | block => exact recovering.elim
      | slot ok =>
        obtain ⟨-, -, -, -, -, -, -, -, -, next⟩ := recovering
        simpa only [epochAt] using next
    simp only [Run.scoreBound]
    split
    · rename_i leaking
      have crossed := leakCross leaking
      have early := leaks pre step .nil rfl leaking
      simp only [epochAt] at early
      rw [show (getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat = t + 1 by omega]
      simp only [leakScheduleScore, show t < L by omega, ↓reduceIte]
      omega
    split
    · rename_i noLeak recovered
      have crossed := recoverCross recovered
      rw [show (getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat = t + 1 by omega]
      simp only [leakScheduleScore]
      split <;> omega
    · rename_i noLeak quiet
      rcases Nat.lt_or_ge (getCurrentEpoch m.state).toNat (getCurrentEpoch z.state).toNat with
        lt | ge
      · have crossed : (getCurrentEpoch z.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by
          omega
        rw [show (getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat = t + 1 by
          omega]
        simp only [leakScheduleScore]
        split
        · omega
        · rename_i late
          exact absurd (recovering pre step .nil rfl (by simpa only [epochAt] using crossed)
            (by simp only [epochAt]; omega) noLeak) quiet
      · rw [show (getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat = t by omega]
        exact prior

/-- **From PQ, a key's inactivity penalties over a tail with a leak at its start.**

The schedule is that of `Run.scoreBound_le_schedule`.

The tail's epoch `t + 1` charges the key at most the cap times `leakScheduleScore` after it.

That product is over the inactivity quotient. -/
theorem Run.inactivityPenalty_le_schedule {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) (j start L : Nat) (inside : j < x.state.validators.data.size)
    (scored : ∀ (altair : .altair ≤ x.fork) score,
      (x.state.inactivityScores altair).data[j]? = some score → score.toNat ≤ start)
    (leaks : ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → Step.leakEpoch step = 1 → epochAt m - epochAt x < L)
    (recovering : ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → epochAt z = epochAt m + 1 →
        L ≤ epochAt m - epochAt x → Step.leakEpoch step ≠ 1 → Step.recovers j step) :
    Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) run ≤
      ∑ t ∈ Finset.range (epochAt y - epochAt x),
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * leakScheduleScore config start L (t + 1) /
          inactivityQuotient preset config := by
  induction run with
  | nil => simp [Run.stepSum]
  | @snoc m z pre step ih =>
    have prior := ih (fun pre' step' rest' same => leaks pre' step' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' step' rest' same => recovering pre' step' (rest'.snoc step)
      (by rw [same]; rfl))
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have sumSnoc : Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) (pre.snoc step) =
        Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) pre +
          Step.inactivityPenalty j step := rfl
    rw [sumSnoc]
    have grows : ∑ t ∈ Finset.range (epochAt m - epochAt x),
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * leakScheduleScore config start L (t + 1) /
            inactivityQuotient preset config ≤
        ∑ t ∈ Finset.range (epochAt z - epochAt x),
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * leakScheduleScore config start L (t + 1) /
            inactivityQuotient preset config :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by simp only [epochAt]; omega))
    cases step with
    | block engine signed due ok =>
      have zero : Step.inactivityPenalty j (Step.block engine signed due ok) = 0 := rfl
      rw [zero, Nat.add_zero]
      exact prior.trans grows
    | slot ok =>
      by_cases crossed : epochAt z = epochAt m + 1
      swap
      · have zero : Step.inactivityPenalty j (Step.slot ok) = 0 := by
          simp [Step.inactivityPenalty, crossed]
        rw [zero, Nat.add_zero]
        exact prior.trans grows
      have charge :=
        (Step.inactivityPenalty_le genesis history caps raised pq lookahead recovers pre ok
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)) scored).1
      have scheduled := (pre.snoc (Step.slot ok)).scoreBound_le_schedule j start L leaks recovering
      have count : epochAt z - epochAt x = (epochAt m - epochAt x) + 1 := by
        simp only [epochAt] at xm crossed ⊢
        omega
      rw [count] at scheduled ⊢
      rw [Finset.sum_range_succ]
      exact Nat.add_le_add prior (charge.trans (Nat.div_le_div_right
        (Nat.mul_le_mul_left _ scheduled)))

/-- **From PQ, a key that hits the target in every epoch of a run pays no inactivity penalty.** -/
theorem Run.inactivityPenalty_eq_zero_of_hits {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) (j : Nat) (inside : j < x.state.validators.data.size)
    (hits : ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → epochAt z = epochAt m + 1 → Step.hits j step) :
    Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) run = 0 := by
  induction run with
  | nil => rfl
  | @snoc m z pre step ih =>
    have prior := ih fun pre' step' rest' same => hits pre' step' (rest'.snoc step)
      (by rw [same]; rfl)
    show Run.stepSum _ pre + Step.inactivityPenalty j step = 0
    rw [prior, Nat.zero_add]
    cases step with
    | block => rfl
    | slot ok =>
      by_cases crossed : epochAt z = epochAt m + 1
      · exact (Step.inactivityPenalty_le genesis history caps raised pq lookahead recovers pre ok
          (start := (((x.state.inactivityScores (Nat.le_trans (by decide) pq)).data[j]?).map
            UInt64.toNat).getD 0)
          (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))
          (fun altair score found => by simp [found])).2 (hits pre (Step.slot ok) .nil rfl crossed)
      · simp [Step.inactivityPenalty, crossed]

open Internal in
/-- **`Run.penalties_sum_le_slashed` charging inactivity per key.**

The debits are priced by `Run.penaltyDebits_inactivity`: per-epoch flags, plus each key's penalties.

The slashing charges are as in `Run.penalties_sum_le_slashed_leak`. -/
theorem Run.penalties_sum_le_slashed_inactivity {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.state.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt x.state v.toNat ≠ some true)
    {E O T U : Nat} (positive : 0 < T)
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
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
        tail.inactivityPenalties (S.image UInt64.toNat) +
        (S.image UInt64.toNat ∩ newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  have indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → m.state.RegistryIndexable :=
    fun pre _ _ => ((history.append pre).invariant genesis.invariant).registryIndexable
  set c := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat
  have wellFormed : AttestingSetsWellFormed x.state :=
    history.attestingSetsWellFormed lookahead
      (.of_lt (by rw [genesis.phase0]; decide) _)
  simp only [penalties_eq_debits_add_slashingFalls, Finset.sum_add_distrib]
  apply Nat.add_le_add
  · rw [sum_toNat_image S (fun j => (events.map (penaltyDebit j)).sum)]
    refine tail.penaltyDebits_inactivity pq lookahead replayed (S.image UInt64.toNat) ?_
      wellFormed positive indexable ?_ orbitLe floor uplift
    · intro j member
      obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
      exact inside v chosen
    · intro m toM rest same
      rw [← sum_toNat_image S (eligibleWeight m.state)]
      exact weight toM rest same
  · rw [sum_toNat_image S (fun j => slashingFalls j events)]
    obtain ⟨-, once⟩ := history.whistleblower_sites genesis tail pq caps raised replayed
    -- Each position pays at most one charge, and only if the tail newly slashes it.
    have each : ∀ j ∈ S.image UInt64.toNat,
        slashingFalls j events ≤ if j ∈ newlySlashed x y then c else 0 := by
      intro j member
      obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨w, found⟩ : ∃ w, x.state.validators.data[v.toNat]? = some w :=
        ⟨_, Array.getElem?_eq_getElem (inside v chosen)⟩
      have open' : w.slashed = false := by
        have := unslashed v chosen
        simp only [slashedFlagAt, found, Option.map_some, ne_eq, Option.some.injEq] at this
        simpa using this
      have falls := Run.slashingFalls_le_countP genesis history tail pq caps raised delay short
        replayed
        found open' v.toNat_lt
      have counted : events.countP (newlySlashedBy v.toNat) ≤
          if v.toNat ∈ newlySlashed x y then 1 else 0 := by
        have one := once v.toNat
        split
        · rename_i fresh
          exact one.trans (by split <;> omega)
        · rename_i old
          have unmarked : (!(x.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
              (y.state.validators.data[v.toNat]?.map (·.slashed)).getD false) = false := by
            cases marked : (!(x.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
                (y.state.validators.data[v.toNat]?.map (·.slashed)).getD false)
            · rfl
            · exfalso
              apply old
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, marked⟩
              by_contra outside
              simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at marked
          simp only [unmarked, Bool.false_eq_true, ↓reduceIte] at one
          exact one
      refine falls.trans ?_
      split
      · rename_i fresh
        simp only [fresh, ↓reduceIte] at counted
        simpa using Nat.mul_le_mul_right c counted
      · rename_i old
        simp only [old, ↓reduceIte, Nat.le_zero] at counted
        rw [counted, Nat.zero_mul]
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter]

/-- **The flag price of a tail for `n` keys:** per epoch, their flags and the orbit uplift.

It is the first term of `Run.penaltyDebits_inactivity` at `n` keys of at most the maximum balance.
-/
def Run.flagsPrice {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (_tail : Run config checks x y) (n T U : Nat) : Nat :=
  (epochAt y - epochAt x) *
    (flagPenaltyPrice preset (n * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
      (U - 1) * flagPenaltyPrice preset
        (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)

open DirectSafety.Apriori.Internal in
/-- **`Run.penalties_positions_le` charging inactivity per key:** the penalties of positions `P`.

They are inside `x` and unslashed there. -/
theorem Run.penalties_positions_le_inactivity {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (P : Finset Nat)
    (inside : ∀ j ∈ P, j < x.state.validators.data.size)
    (unslashed : ∀ j ∈ P, slashedFlagAt x.state j ≠ some true)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ P, StakeFall.penalties j events ≤
      tail.flagsPrice P.card T U + tail.inactivityPenalties P +
        (newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  have indexX : x.state.RegistryIndexable := (history.invariant genesis.invariant).registryIndexable
  set S := P.image Nat.toUInt64
  have back : S.image UInt64.toNat = P := by
    ext j
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, member, rfl⟩, rfl⟩
      rw [toNat_toUInt64_of_indexable indexX (inside i member)]
      exact member
    · intro member
      exact ⟨_, ⟨j, member, rfl⟩, toNat_toUInt64_of_indexable indexX (inside j member)⟩
  have card : S.card = P.card := by
    refine le_antisymm Finset.card_image_le ?_
    calc P.card = (S.image UInt64.toNat).card := by rw [back]
      _ ≤ S.card := Finset.card_image_le
  have main := Run.penalties_sum_le_slashed_inactivity genesis history tail pq caps raised
    lookahead delay
    short replayed S (fun v member => by
      have := inside v.toNat (back ▸ Finset.mem_image_of_mem _ member)
      exact this)
    (fun v member => unslashed v.toNat (back ▸ Finset.mem_image_of_mem _ member))
    (E := S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) positive
    (fun pre _ _ => by
      have late : Fork.pq ≤ _ := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      calc ∑ v ∈ S, eligibleWeight _ v.toNat
          ≤ ∑ _v ∈ S, preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
            Finset.sum_le_sum fun v _ =>
              eligibleWeight_le_max genesis (history.append pre) caps
                (fun _ => raised (Nat.le_trans (by decide) pq)) late v.toNat
        _ = S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
            rw [Finset.sum_const, smul_eq_mul])
    (fun pre _ _ late _ read => orbitWeight_le_orbitSize genesis (history.append pre) caps
      (fun _ => raised (Nat.le_trans (by decide) pq)) late
      read _) floor uplift
  rw [sum_toNat_image S (fun j => StakeFall.penalties j events), back, card] at main
  have fewer : (P ∩ newlySlashed x y).card ≤ (newlySlashed x y).card :=
    Finset.card_le_card Finset.inter_subset_right
  unfold Run.flagsPrice
  have := Nat.mul_le_mul_right (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) fewer
  omega

open DirectSafety.Apriori.Internal Cryptography.Bls in
/-- **`Run.penalties_keys_le` charging inactivity per key**, at the flag price of `n ≥` keys. -/
theorem Run.penalties_keys_le_inactivity {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    {fork : Fork} {s : BeaconState preset fork}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (K : Finset BLSPubkey) {n : Nat}
    (few : K.card ≤ n) (present : ∀ k ∈ K, ∃ v ∈ s.validators.data.toList, v.pubkey = k)
    (inside : ∀ k ∈ K, keyPosition s k < x.state.validators.data.size)
    (unslashed : ∀ k ∈ K, slashedFlagAt x.state (keyPosition s k) ≠ some true)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ k ∈ K, StakeFall.penalties (keyPosition s k) events ≤
      tail.flagsPrice n T U + tail.inactivityPenalties (K.image (keyPosition s)) +
        (newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  rw [sum_keyPosition_eq K present (fun j => StakeFall.penalties j events)]
  have main := Run.penalties_positions_le_inactivity genesis history tail pq caps raised lookahead
    delay
    short replayed (K.image (keyPosition s))
    (fun j member => by
      obtain ⟨k, mem, rfl⟩ := Finset.mem_image.mp member
      exact inside k mem)
    (fun j member => by
      obtain ⟨k, mem, rfl⟩ := Finset.mem_image.mp member
      exact unslashed k mem) positive floor uplift
  have card : (K.image (keyPosition s)).card ≤ n := Finset.card_image_le.trans few
  have mono := Nat.mul_le_mul_left (epochAt y - epochAt x)
    (Nat.add_le_add (flagPenaltyPrice_mono (preset := preset) T
      (Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat card))
      (Nat.le_refl ((U - 1) * flagPenaltyPrice preset
        (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)))
  unfold Run.flagsPrice at main ⊢
  omega

open DirectSafety.Apriori.Internal Cryptography.Bls in
/-- **The headline, from PQ, charging inactivity per key: a tail's balance charges by headroom.**

It is `Run.balanceChargesCap_le_priced` with the flag price per epoch and each key's own penalties.

Those cover `refKeys x` and the recent keys inside `x`, and need no score bound at `x`. -/
theorem Run.balanceChargesCap_le_perKey {checks : SignatureChecks}
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    balanceChargesCap tail high ≤
      2 * (tail.flagsPrice (refKeys x.state).card T U +
          tail.inactivityPenalties ((refKeys x.state).image (keyPosition x.state)) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (tail.flagsPrice (recentRefKeys u.state).card T U +
          tail.inactivityPenalties (((recentRefKeys u.state).filter
            (fun k => keyPosition u.state k < x.state.validators.data.size)).image
              (keyPosition u.state)) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state) events +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state) + deficitOf x u (recentRefKeys u.state)) := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  -- The falls: the penalties of `refKeys x` at their positions there, and their partials.
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have fallPen := Run.penalties_keys_le_inactivity genesis history tail pq caps raised lookahead
    delay
    short
    replayed (refKeys x.state) (Nat.le_refl _) presentX
    (fun k member => keyPosition_lt (presentX k member))
    (fun k member flagged => by
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentX k member)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      simp only [refKeys, Finset.mem_filter] at member
      exact member.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    positive floor uplift
  have fallEq : fallChargesAt x events =
      ∑ k ∈ refKeys x.state, StakeFall.penalties (keyPosition x.state k) events +
        partialsOf x (refKeys x.state) events := by
    simp only [fallChargesAt, partialsOf, Finset.sum_add_distrib]
  -- The rises: the boundary keys are among the recent keys.
  have boundary : riseChargesCap x u ((recentRefKeys u.state) \ refKeys u.state) events ≤
      riseChargesCap x u (recentRefKeys u.state) events :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  -- Each recent key pays at most its headroom form.
  have each : ∀ k ∈ (recentRefKeys u.state), riseCapAt x u (keyPosition u.state k) events ≤
      (if keyPosition u.state k < x.state.validators.data.size then
          StakeFall.penalties (keyPosition u.state k) events else 0) +
        StakeFall.partials (keyPosition u.state k) events + StakeFall.windowTerm preset +
        (if keyPosition u.state k < x.state.validators.data.size then
            StakeFall.capAt u (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
          else effectiveAt u (keyPosition u.state k)) +
        (openingDeficitAt x (keyPosition u.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition u.state k)) := by
    intro k _
    refine (Nat.min_le_right _ _).trans ?_
    by_cases here : keyPosition u.state k < x.state.validators.data.size
    · simp only [here, ↓reduceIte]
      omega
    · simp only [here, ↓reduceIte]
      omega
  have riseSum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at riseSum
  rw [← Finset.sum_filter] at riseSum
  have presentU : ∀ k ∈ (recentRefKeys u.state),
      ∃ v ∈ u.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys member
  have risePen := Run.penalties_keys_le_inactivity genesis history tail pq caps raised lookahead
    delay
    short
    replayed ((recentRefKeys u.state).filter
      (fun k => keyPosition u.state k < x.state.validators.data.size))
    ((Finset.card_filter_le _ _).trans (Nat.le_refl (recentRefKeys u.state).card))
    (fun k member => presentU k (Finset.mem_filter.mp member).1)
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member flagged => by
      obtain ⟨inR, -⟩ := Finset.mem_filter.mp member
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentU k inR)
      cases readX : x.state.validators.data[keyPosition u.state k]? with
      | none => simp [slashedFlagAt, readX] at flagged
      | some w =>
        simp only [slashedFlagAt, readX, Option.map_some, Option.some.injEq] at flagged
        obtain ⟨w', readU, marked⟩ := tail.slashedPersistence _ w readX flagged
        rw [read, Option.some.injEq] at readU
        subst readU
        simp only [recentRefKeys, Finset.mem_filter] at inR
        exact inR.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, marked⟩)
    positive floor uplift
  have windowSum : ∑ k ∈ (recentRefKeys u.state), StakeFall.windowTerm preset =
      (recentRefKeys u.state).card * StakeFall.windowTerm preset := by
    rw [Finset.sum_const, smul_eq_mul]
  unfold balanceChargesCap
  rw [tailEv]
  unfold riseChargesCap at boundary ⊢
  simp only [partialsOf, headroomOf, deficitOf, Finset.sum_add_distrib] at fallEq riseSum ⊢
  omega

/-- **From PQ, the inactivity penalties of positions `S` inside `x`, of which those in `M` miss.**

Those in `M` start at most at `start` and follow the leak-at-start schedule.

The others hit the target in every epoch the run crosses.

So the run charges `S` at most `M.card` times one key's price on that schedule. -/
theorem Run.inactivityPenalties_le_missing {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) (S M : Finset Nat) (sub : M ⊆ S) (start L : Nat)
    (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    (scored : ∀ j ∈ M, ∀ (altair : .altair ≤ x.fork) score,
      (x.state.inactivityScores altair).data[j]? = some score → score.toNat ≤ start)
    (leaks : ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → Step.leakEpoch step = 1 → epochAt m - epochAt x < L)
    (recovering : ∀ j ∈ M, ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → epochAt z = epochAt m + 1 →
        L ≤ epochAt m - epochAt x → Step.leakEpoch step ≠ 1 → Step.recovers j step)
    (hits : ∀ j ∈ S \ M, ∀ {m z : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m z) (rest : Run config checks z y),
      run = (pre.snoc step).append rest → epochAt z = epochAt m + 1 → Step.hits j step) :
    run.inactivityPenalties S ≤
      M.card * ∑ t ∈ Finset.range (epochAt y - epochAt x),
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * leakScheduleScore config start L (t + 1) /
          inactivityQuotient preset config := by
  have swap : ∀ {z : ForkedBeaconState preset} (r : Run config checks x z),
      r.inactivityPenalties S =
        ∑ j ∈ S, Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) r := by
    intro z r
    induction r with
    | nil => simp [Run.inactivityPenalties, Run.stepSum]
    | snoc pre step ih =>
      simp only [Run.inactivityPenalties, Run.stepSum] at ih ⊢
      rw [ih, Finset.sum_add_distrib]
  rw [swap, ← Finset.sum_sdiff sub]
  have paid : ∑ j ∈ S \ M, Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) run = 0 :=
    Finset.sum_eq_zero fun j member =>
      Run.inactivityPenalty_eq_zero_of_hits genesis history caps raised pq lookahead recovers run j
        (inside j (Finset.mem_sdiff.mp member).1) (hits j member)
  rw [paid, Nat.zero_add, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j member =>
    Run.inactivityPenalty_le_schedule genesis history caps raised pq lookahead recovers run j start
      L
      (inside j (sub member)) (scored j member) leaks (recovering j member)

end Penalties

/-! ## The mainnet rows, charging inactivity per key

They price the capped ring of `tailChargesRow_mainnet` at W = 860, charging only missing keys.

Each row is conditional on `floor` and `uplift` at each split state, and on no newly slashed key. -/

section Rows

-- The reference state has 7,168 reference keys, 14,336 recent keys, a floor of 34M ETH and U = 10.

-- Its scores are 0, and it has no partials, headroom or deficit.

-- The leak lasts the tail's first `L` epochs (`leakScheduleScore`); that schedule is assumed.

-- A key that misses the target misses it in every epoch; the others hit it in every epoch.

-- Each missing key pays one key's schedule price (`Run.inactivityPenalties_le_missing`).

-- The rise side keeps the headroom form, so the tolerance stays short of the per-key rise bound.

/-- One key's price on the leak-at-start schedule over `n` epochs, from epoch `e` at score `s`.

It is the recursion the kernel evaluates. -/
def leakScheduleRec (preset : Preset) (config : Config) (L : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, e, s =>
    let next := if e < L then s + config.INACTIVITY_SCORE_BIAS.toNat
      else s - (config.INACTIVITY_SCORE_RECOVERY_RATE.toNat - config.INACTIVITY_SCORE_BIAS.toNat)
    preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * next / inactivityQuotient preset config +
      leakScheduleRec preset config L n (e + 1) next

theorem leakSchedule_sum_eq_rec (preset : Preset) (config : Config) (start L n e : Nat) :
    ∑ t ∈ Finset.range n, preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat *
        leakScheduleScore config start L (e + t + 1) / inactivityQuotient preset config =
      leakScheduleRec preset config L n e (leakScheduleScore config start L e) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ', leakScheduleRec]
    have shift : ∀ t, e + (t + 1) + 1 = (e + 1) + t + 1 := fun t => by omega
    simp only [shift, Nat.add_zero, ih (e + 1)]
    rw [Nat.add_comm]
    rfl

/-- One capped key's price over `n` epochs on mainnet, its leak the first `L`, from score 0. -/
def leakKeyMainnet (n L : Nat) : Nat :=
  leakScheduleRec Preset.mainnet Config.mainnet L n 0 0

theorem leakKeyMainnet_eq (n L : Nat) :
    ∑ t ∈ Finset.range n, Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat *
        leakScheduleScore Config.mainnet 0 L (t + 1) / inactivityQuotient Preset.mainnet
          Config.mainnet =
      leakKeyMainnet n L := by
  simpa [leakKeyMainnet, leakScheduleScore] using
    leakSchedule_sum_eq_rec Preset.mainnet Config.mainnet 0 L n 0

/-- **The per-key headline's price on mainnet over `n` epochs.**

Twice the falls of 7,168 keys, `fall` of them missing.

Three times the rises of 14,336 keys, `rise` of them missing, with their window term.

The orbit is priced at the cap with `U` candidates a seat. -/
def perKeyRowMainnet (U n L fall rise : Nat) : Nat :=
  2 * (n * flagRowMainnet U 7168 + fall * leakKeyMainnet n L) +
    3 * (n * flagRowMainnet U 14336 + rise * leakKeyMainnet n L +
      14336 * StakeFall.windowTerm Preset.mainnet)

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The per-key rows: no leak, and the leak each share of missing keys tolerates.**

Twice the price fits the W = 860 room of 3,368,139 ETH at 453,053 ETH with no leak.

With every key, a half, a quarter or a tenth missing, it fits up to 279, 395, 558 and 860 epochs.

One more epoch exceeds it, except at a tenth, where 860 epochs are the whole window. -/
theorem perKeyRow_mainnet :
    2 * perKeyRowMainnet 10 860 0 7168 14336 = 453053178261880 ∧
      2 * perKeyRowMainnet 10 860 279 7168 14336 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * perKeyRowMainnet 10 860 280 7168 14336 ∧
      2 * perKeyRowMainnet 10 860 395 3584 7168 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * perKeyRowMainnet 10 860 396 3584 7168 ∧
      2 * perKeyRowMainnet 10 860 558 1792 3584 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * perKeyRowMainnet 10 860 559 1792 3584 ∧
      2 * perKeyRowMainnet 10 860 860 717 1434 ≤ 3368139 * 10 ^ 9 := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [perKeyRowMainnet, one, two, leakKeyMainnet]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The share of missing keys a window-long leak tolerates: about 14.1%.**

Let 2,015 of the 14,336 recent keys and 1,008 of the 7,168 reference keys miss.

Then twice the price fits the room through 860 leak epochs.

With 2,016 and 1,008 it does not. -/
theorem perKeyCrossover_mainnet :
    2 * perKeyRowMainnet 10 860 860 1008 2015 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * perKeyRowMainnet 10 860 860 1008 2016 := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [perKeyRowMainnet, one, two, leakKeyMainnet]
  decide +kernel

end Rows

end EthLib.Consensus
