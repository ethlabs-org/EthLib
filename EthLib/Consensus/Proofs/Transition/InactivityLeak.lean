module

public import EthLib.Consensus.Proofs.Transition.EpochParticipation
import EthLib.Base.Proofs.Nat

/-!
# Proofs: one epoch of an inactivity leak, from Altair

The chain leaks when the finalized epoch is over four epochs behind the previous one, on mainnet.

The Phase 0 beacon chain specification sets that delay of four, §Presets, Time parameters.

In such an epoch the update of the inactivity scores runs, and then the rewards and penalties.

These proofs state what the two steps do to each validator in such an epoch.

Each step changes one field: the scores, then the balances.

In a leak no flag earns a reward, so no balance rises in these two steps.

Proposers and sync committees still earn rewards in the blocks.

A validator pays the weight of each of the source and target flags that it did not set.

That weight is a share of its base reward, 14/64 for the source and 26/64 for the target.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights.

A validator that did not set the target flag also pays an inactivity penalty.

That penalty is its effective balance times its new score, over the score bias times a quotient.

The Altair beacon chain specification sets the bias 4 on mainnet, §Configs, Inactivity penalties.

The quotient is `3 * 2^24` at Altair and `2^24` from Bellatrix, on mainnet.

The Altair beacon chain specification sets `3 * 2^24`, §Presets, Rewards and penalties.

The Bellatrix beacon chain specification sets `2^24` in the same section.

So the divisor is `3 * 2^26` at Altair and `2^26` from Bellatrix.

A validator that set the source and target flags thus keeps its balance.

This is the discrete rule behind the model of [Pavloff et al.][pat].

Its Section 4.1, Equation 1, gives the score, and its Section 4.2, Equation 2, the penalty.

That model differs from the rule in several ways:

- It ignores the penalties of the flags, and the rounding of each quotient.
- It uses the stake where the rule uses the effective balance.
- Its Equation 2 charges every validator with a score, where the rule spares those with the target.
- Its divisor `2^26` is that from Bellatrix.
- Its leak starts after four epochs without finality, where the rule asks for a delay above four.
- Its active validator votes for the right target.

The rule asks for the timely target flag, from an unslashed active validator.

So a slashed validator that is still eligible always counts as absent.

The update at the end of an epoch reads the flags of the epoch before it.

In the rule the penalty uses the score already raised in the same epoch.

[pat]: https://arxiv.org/abs/2404.16363v2
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state scored after : BeaconState preset fork}

/-- On mainnet the divisor of the inactivity penalty is `3 * 2^26` at Altair.

From Bellatrix it is `2^26`.

The divisor is the score bias times the penalty quotient of the fork.

The Altair beacon chain specification sets `3 * 2^24`, §Presets, Rewards and penalties.

The Bellatrix beacon chain specification sets `2^24` in the same section.

The Altair beacon chain specification sets the bias 4 on mainnet, §Configs, Inactivity penalties. -/
theorem scoreBias_mul_inactivityPenaltyQuotient_mainnet (altair : .altair ≤ fork) :
    Config.mainnet.INACTIVITY_SCORE_BIAS.toNat *
        (parameters Preset.mainnet fork).INACTIVITY_PENALTY_QUOTIENT.toNat =
      if .bellatrix ≤ fork then 2 ^ 26 else 3 * 2 ^ 26 := by
  -- The quotient is `3 * 2^24` at Altair and `2^24` from Bellatrix, on mainnet.
  --
  -- The score bias is 4 on mainnet.
  unfold parameters
  by_cases bellatrix : .bellatrix ≤ fork <;> simp [bellatrix, altair] <;> decide

/-- From Altair and after the first epoch, a successful step finds a balance for each validator.

The registry is that of the state before the step. -/
theorem balances_present_of_altair {config : Config} (altair : .altair ≤ fork)
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    (computed : processRewardsAndPenalties config state = .ok after) :
    ∀ j < state.validators.data.size, ∃ balance, state.balances.data[j]? = some balance := by
  intro j inside
  obtain ⟨-, flagDeltas, inactivityDeltas, -, -, -, -, applied⟩ :=
    processRewardsAndPenalties_altair_steps altair later computed
  obtain ⟨⟨rewards, penalties⟩, rest, split⟩ :
      ∃ first rest, flagDeltas ++ [inactivityDeltas] = first :: rest := by
    cases flagDeltas with
    | nil => exact ⟨_, _, rfl⟩
    | cons first rest => exact ⟨_, _, rfl⟩
  rw [split, List.foldlM_cons, bind_ok_iff] at applied
  obtain ⟨_, first, _⟩ := applied
  obtain ⟨balance, found, -⟩ := (applyAllDeltas_balances first j).1 inside
  exact ⟨balance, found⟩

/-- A leak never holds in the first epoch. -/
theorem getCurrentEpoch_ne_genesis_of_leak (leak : isInInactivityLeak state = .ok true) :
    getCurrentEpoch state ≠ GENESIS_EPOCH := by
  intro genesis
  obtain ⟨delay, delayOk, big⟩ := isInInactivityLeak_ok_iff.mp leak
  obtain ⟨le, eq⟩ := getFinalityDelay_ok_iff.mp delayOk
  have lt := big.mp rfl
  have prev : getPreviousEpoch state = 0 := by unfold getPreviousEpoch; rw [genesis]; decide
  rw [prev] at eq
  have zero : delay = 0 := UInt64.toNat_inj.mp (by simpa using eq)
  subst zero
  exact absurd lt (by simp [UInt64.lt_iff_toNat_lt])

/-- From PQ: what the orbit of the previous epoch does to a flag delta `x` at position `j`.

Each occurrence of `j` in the orbit maps `x` to `x * C / K`, rounded down.

A slashed validator keeps `x`.

`C` is the orbit's candidate count and `K` its size, as in `scaleOrbitDeltas`.

Before PQ, or when the attesting set of the previous epoch cannot be read, `x` stays. -/
def orbitScaleAt (state : BeaconState preset fork) (j x : Nat) : Nat :=
  if pq : .pq ≤ fork then
    if (state.validators.data[j]?).any (·.slashed) then x
    else match getAttestingSet state pq (getPreviousEpoch state) with
    | .ok set =>
      Nat.repeat (fun y => y * set.orbitCandidateCount.toNat / set.orbit.data.size)
        (set.orbit.data.toList.countP (·.toNat == j)) x
    | .error _ => x
  else x

/-- Before PQ the orbit scales nothing. -/
theorem orbitScaleAt_of_lt (before : fork < .pq) (j x : Nat) : orbitScaleAt state j x = x := by
  unfold orbitScaleAt
  split
  · rename_i pq
    exact absurd pq (Nat.not_le_of_lt before)
  · rfl

/-- The orbit scales nothing at a slashed validator. -/
theorem orbitScaleAt_of_slashed {j : Nat}
    (slashed : (state.validators.data[j]?).any (·.slashed) = true) (x : Nat) :
    orbitScaleAt state j x = x := by
  unfold orbitScaleAt
  simp only [slashed, ↓reduceIte, dite_eq_ite, ite_self]

/-- The orbit scaling keeps zero. -/
theorem orbitScaleAt_zero (j : Nat) : orbitScaleAt state j 0 = 0 := by
  by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
  · exact orbitScaleAt_of_slashed slashed 0
  unfold orbitScaleAt
  by_cases pq : .pq ≤ fork
  · rw [dite_eq_left_of_eq_true (eq_true pq), ite_eq_right slashed]
    cases getAttestingSet state pq (getPreviousEpoch state) with
    | error => rfl
    | ok set =>
      dsimp only
      generalize set.orbit.data.toList.countP (·.toNat == j) = n
      induction n with
      | zero => rfl
      | succ n ih => simp only [Nat.repeat, ih, Nat.zero_mul, Nat.zero_div]
  · rw [dite_eq_right_of_eq_false (eq_false pq)]

/-- A position that the orbit does not name keeps its delta. -/
theorem orbitScaleAt_of_not_mem {pq : .pq ≤ fork} {set : AttestingSet preset} {j : Nat}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (absent : ∀ index ∈ set.orbit.data, index.toNat ≠ j) (x : Nat) :
    orbitScaleAt state j x = x := by
  have none : set.orbit.data.toList.countP (·.toNat == j) = 0 :=
    List.countP_eq_zero.mpr fun index member => by
      simpa using absent index (Array.mem_toList_iff.mp member)
  by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
  · exact orbitScaleAt_of_slashed slashed x
  unfold orbitScaleAt
  rw [dite_eq_left_of_eq_true (eq_true pq), ite_eq_right slashed, read]
  dsimp only
  rw [none]
  rfl

/-- When the orbit is no larger than its candidate count, its scaling never decreases a delta. -/
theorem le_orbitScaleAt {pq : .pq ≤ fork} {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (fits : set.orbit.data.size ≤ set.orbitCandidateCount.toNat) (j x : Nat) :
    x ≤ orbitScaleAt state j x := by
  by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
  · exact Nat.le_of_eq (orbitScaleAt_of_slashed slashed x).symm
  unfold orbitScaleAt
  rw [dite_eq_left_of_eq_true (eq_true pq), ite_eq_right slashed, read]
  dsimp only
  by_cases empty : set.orbit.data.size = 0
  · -- An empty orbit names no position.
    have nil : set.orbit.data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact empty)
    simp only [nil, List.countP_nil]
    exact Nat.le_refl _
  -- Each step `y ↦ y * C / K` never lowers `y`, since `K ≤ C` and `K > 0`.
  have step : ∀ y, y ≤ y * set.orbitCandidateCount.toNat / set.orbit.data.size := fun y =>
    (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero empty)).mpr (Nat.mul_le_mul_left y fits)
  generalize set.orbit.data.toList.countP (·.toNat == j) = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (step _)

/-- One scaling of `scaleOrbitDeltas` changes only the named position, to `y * C / K`. -/
private theorem scaleOrbit_one {values out : Array Gwei} {index : ValidatorIndex} {C : UInt64}
    {K : Nat}
    (ok : (if inside : index.toNat < values.size then do
        let scaled ← liftAccessor (liftArith do
          divChecked (← mulChecked values[index.toNat] C) (← ofNatChecked K))
        return values.set index.toNat scaled inside
      else (throw (.accessor (.indexOutOfRange index)) :
        Except TransitionError (Array Gwei))) = .ok out) :
    out.size = values.size ∧ (out.getD index.toNat 0).toNat ≤ (2^64-1) / K ∧
      (C.toNat = K → (out.getD index.toNat 0).toNat ≤ (values.getD index.toNat 0).toNat) ∧
      ∀ j, (out.getD j 0).toNat =
        if index.toNat = j then (values.getD j 0).toNat * C.toNat / K
        else (values.getD j 0).toNat := by
  split at ok
  · rename_i inside
    simp only [bind_ok_iff, liftAccessor, liftArith, mapError_ok_iff, pure,
      Except.pure, Except.ok.injEq] at ok
    obtain ⟨scaled, computed, rfl⟩ := ok
    obtain ⟨product, multiplied, size, sized, divided⟩ := computed
    obtain ⟨-, productEq⟩ := mulChecked_ok_iff.mp multiplied
    obtain ⟨-, sizeEq⟩ := ofNatChecked_ok_iff.mp sized
    obtain ⟨-, scaledEq⟩ := divChecked_ok_iff.mp divided
    refine ⟨Array.size_set .., ?_, ?_, fun j => ?_⟩
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set_self, Option.getD_some]
      rw [scaledEq, sizeEq]
      exact Nat.div_le_div_right (by have := product.toNat_lt; omega)
    · -- With `C = K` the scaling `y * C / K` returns `y`, since `K` is not zero.
      intro same
      have positive : 0 < K := by
        have := (divChecked_ok_iff.mp divided).1
        rw [← sizeEq]
        exact Nat.pos_of_ne_zero fun zero => this (UInt64.toNat_inj.mp (by simpa using zero))
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set_self, Option.getD_some, inside,
        getElem?_pos]
      rw [scaledEq, productEq, sizeEq, same, Nat.mul_div_cancel _ positive]
      exact Nat.le_refl _
    by_cases same : index.toNat = j
    · subst same
      simp [Array.getD_eq_getD_getElem?, inside, scaledEq, productEq, sizeEq]
    · simp [Array.getD_eq_getD_getElem?, same]
  · cases ok

/-- `scaleOrbitDeltas` applies `orbitScaleAt` to the rewards and to the penalties.

So it applies `y ↦ y * C / K` once for each occurrence of an unslashed position in the orbit. -/
theorem scaleOrbitDeltas_getD {pq : .pq ≤ fork} {deltas scaled : RewardsAndPenalties}
    (ok : scaleOrbitDeltas state pq deltas = .ok scaled) (j : Nat) :
    (scaled.rewards.getD j 0).toNat = orbitScaleAt state j (deltas.rewards.getD j 0).toNat ∧
      (scaled.penalties.getD j 0).toNat =
        orbitScaleAt state j (deltas.penalties.getD j 0).toNat := by
  unfold scaleOrbitDeltas at ok
  obtain ⟨set, read, folded⟩ := bind_ok_iff.mp ok
  clear ok
  have readOk : getAttestingSet state pq (getPreviousEpoch state) = .ok set := by
    simpa [liftAccessor, mapError_ok_iff] using read
  -- The registry is that of the state at every step of the pass.
  have entry : ∀ {index : ValidatorIndex} {validator : Validator},
      liftAccessor (getValidator state index) = .ok validator → index.toNat = j →
        (state.validators.data[j]?).any (·.slashed) = validator.slashed := by
    intro index validator found same
    rw [← same, getValidator_eq_ok_iff.mp (liftAccessor_ok.mp found), Option.any_some]
  simp only [orbitScaleAt, pq, ↓reduceDIte, readOk]
  rw [← Array.foldlM_toList] at folded
  generalize set.orbitCandidateCount = C at folded ⊢
  generalize set.orbit.data.size = K at folded ⊢
  generalize set.orbit.data.toList = orbit at folded ⊢
  induction orbit generalizing deltas with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
    subst folded
    simp only [List.countP_nil, Nat.repeat, ite_self, and_self]
  | cons index rest ih =>
    rw [List.foldlM_cons] at folded
    obtain ⟨middle, first, folded⟩ := bind_ok_iff.mp folded
    obtain ⟨validator, found, first⟩ := bind_ok_iff.mp first
    obtain ⟨one, two⟩ := ih folded
    rw [one, two, List.countP_cons]
    split at first
    · -- A slashed member keeps its delta, so it changes no position.
      rename_i slashed
      cases first
      by_cases same : index.toNat = j
      · simp only [entry found same, slashed, ↓reduceIte, and_self]
      · simp [same]
    · rename_i unslashed
      obtain ⟨rewards, rewardsOk, first⟩ := bind_ok_iff.mp first
      obtain ⟨penalties, penaltiesOk, first⟩ := bind_ok_iff.mp first
      cases first
      obtain ⟨-, -, -, rewardsAt⟩ := scaleOrbit_one rewardsOk
      obtain ⟨-, -, -, penaltiesAt⟩ := scaleOrbit_one penaltiesOk
      rw [rewardsAt j, penaltiesAt j]
      by_cases same : index.toNat = j
      · simp only [entry found same, unslashed, same, ↓reduceIte, beq_self_eq_true, Nat.add_comm,
          Base.repeat_apply_eq_repeat_succ, Bool.false_eq_true, and_self]
      · simp [same]

/-- A successful scaling either retains the input component or divides a checked UInt64 product.

The divisor is the orbit size.

Repeated positions do not weaken the bound.

The bound holds when it covers the largest such quotient.

It also holds when the candidate count equals the orbit size.

Each step `y * C / K` then returns `y`. -/
theorem scaleOrbitDeltas_le_of_cap {pq : .pq ≤ fork} {set : AttestingSet preset}
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    -- Scaling the orbit deltas of `raw` succeeds with `scaled`.
    {raw scaled : RewardsAndPenalties} (ok : scaleOrbitDeltas state pq raw = .ok scaled)
    -- The reward at the position `j` is at most `limit`.
    (j limit : Nat) (r : (raw.rewards.getD j 0).toNat ≤ limit)
    -- The penalty there is at most `limit`.
    (p : (raw.penalties.getD j 0).toNat ≤ limit)
    -- Either `limit` is at least the largest 64-bit value over the size of the orbit.
    (cap : (2^64-1) / set.orbit.data.size ≤ limit ∨
      -- Or the orbit has as many members as candidates.
      set.orbitCandidateCount.toNat = set.orbit.data.size) :
    -- The scaled reward and the scaled penalty at `j` are at most `limit`.
    (scaled.rewards.getD j 0).toNat ≤ limit ∧ (scaled.penalties.getD j 0).toNat ≤ limit := by
  unfold scaleOrbitDeltas at ok
  simp only [read, liftAccessor, Except.mapError, ok_bind] at ok
  rw [← Array.foldlM_toList] at ok
  generalize set.orbit.data.toList = orbit at ok
  induction orbit generalizing raw with
  | nil => cases ok; exact ⟨r, p⟩
  | cons i rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_, first, tail⟩ := bind_ok_iff.mp ok
    obtain ⟨_, -, first⟩ := bind_ok_iff.mp first
    split at first
    · -- A slashed member keeps its delta.
      cases first
      exact ih r p tail
    obtain ⟨_, rok, first⟩ := bind_ok_iff.mp first
    obtain ⟨_, pok, first⟩ := bind_ok_iff.mp first
    cases first
    obtain ⟨-, rb, rs, re⟩ := scaleOrbit_one rok
    obtain ⟨-, pb, ps, pe⟩ := scaleOrbit_one pok
    apply ih <;> try exact tail
    all_goals by_cases eq : i.toNat = j
    · subst eq
      rcases cap with cap | same
      · exact Nat.le_trans rb cap
      · exact Nat.le_trans (rs same) r
    · simpa only [re j, eq, ↓reduceIte] using r
    · subst eq
      rcases cap with cap | same
      · exact Nat.le_trans pb cap
      · exact Nat.le_trans (ps same) p
    · simpa only [pe j, eq, ↓reduceIte] using p

/-- A successful scaling either retains the input component or divides a checked UInt64 product.

The divisor is the orbit size.

Repeated positions do not weaken the bound. -/
theorem scaleOrbitDeltas_le {pq : .pq ≤ fork} {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {raw scaled : RewardsAndPenalties} (ok : scaleOrbitDeltas state pq raw = .ok scaled)
    (j limit : Nat) (r : (raw.rewards.getD j 0).toNat ≤ limit)
    (p : (raw.penalties.getD j 0).toNat ≤ limit)
    (cap : (2^64-1) / set.orbit.data.size ≤ limit) :
    (scaled.rewards.getD j 0).toNat ≤ limit ∧ (scaled.penalties.getD j 0).toNat ≤ limit :=
  scaleOrbitDeltas_le_of_cap read ok j limit r p (Or.inl cap)

/-- One epoch of a leak from Altair: the update of the scores, then the rewards and penalties. -/
theorem processRewardsAndPenalties_of_leak {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- `state` leaks: on mainnet its finalized epoch is over four behind its previous epoch.
    --
    -- The four: Phase 0 beacon chain specification, §Presets, Time parameters.
    (leak : isInInactivityLeak state = .ok true)
    -- The score update succeeds on `state`, taken after justification and finalization.
    (updated : processInactivityUpdates config state altair = .ok scored)
    -- The rewards and penalties then succeed on the scored state.
    (computed : processRewardsAndPenalties config scored = .ok after) :
    -- The base reward total of `state` is `total`: from PQ active and reserve balances together.
    ∃ total source target, getBaseRewardTotal config state = .ok total ∧
      -- `source` holds the unslashed active validators of the previous epoch with the source flag.
      getUnslashedParticipatingIndices state altair TIMELY_SOURCE_FLAG_INDEX
        (getPreviousEpoch state) = .ok source ∧
      -- `target` holds the unslashed active validators of the previous epoch with the target flag.
      getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
        (getPreviousEpoch state) = .ok target ∧
      -- Each validator `j` of the registry has an eligibility `eligible`.
      ∀ j (inside : j < state.validators.data.size), ∃ eligible,
        -- `eligible` says whether validator `j` earns rewards and penalties for the previous epoch.
        eligibleAtPosition state state.validators.data[j] j = eligible ∧
        -- A validator that is not eligible keeps its balance and its score.
        (eligible = false → after.balances.data[j]? = state.balances.data[j]? ∧
          (after.inactivityScores altair).data[j]? = (state.inactivityScores altair).data[j]?) ∧
        -- An eligible validator has a base reward, balances and scores before and after.
        (eligible = true → ∃ base balance balance' score score',
          -- Its base reward for `total` is `base`.
          getBaseReward state total j.toUInt64 = .ok base ∧
          -- Its balance is `balance` before and `balance'` after.
          state.balances.data[j]? = some balance ∧ after.balances.data[j]? = some balance' ∧
          -- Its score is `score` before.
          (state.inactivityScores altair).data[j]? = some score ∧
          -- Its score is `score'` after.
          (after.inactivityScores altair).data[j]? = some score' ∧
          -- An eligible validator that set the target flag loses one point of score, stopping at 0.
          score'.toNat = (if j.toUInt64 ∈ target then score.toNat - 1
            -- Any other eligible validator gains the score bias, 4 on mainnet.
            --
            -- The bias: Altair beacon chain specification, §Configs, Inactivity penalties.
            else score.toNat + config.INACTIVITY_SCORE_BIAS.toNat) ∧
          -- No eligible validator earns a reward, and its balance stops at zero.
          --
          -- From PQ the orbit of the previous epoch scales the two flag weights (`orbitScaleAt`).
          --
          -- From PQ it does not scale the inactivity penalty.
          balance'.toNat = balance.toNat -
            -- A validator outside `source` pays the source weight of its base reward.
            (orbitScaleAt state j (if j.toUInt64 ∈ source then 0
                -- The source weight of the fork is over 64, and the quotient rounds down.
                --
                -- Weights: Altair beacon chain specification, §Constants, Incentivization weights.
                else base.toNat * (participationFlagWeight fork ⟨0, by decide⟩).toNat /
                  WEIGHT_DENOMINATOR.toNat) +
              -- A validator outside `target` pays the target weight of its base reward.
              (orbitScaleAt state j (if j.toUInt64 ∈ target then 0
                  -- The target weight of the fork is over 64, and the quotient rounds down.
                  else base.toNat * (participationFlagWeight fork ⟨1, by decide⟩).toNat /
                    WEIGHT_DENOMINATOR.toNat) +
                -- Such a validator also pays its effective balance times its new score.
                (if j.toUInt64 ∈ target then 0
                  else state.validators.data[j].effectiveBalance.toNat * score'.toNat /
                    -- The product is over the score bias times the penalty quotient, rounded down.
                    (config.INACTIVITY_SCORE_BIAS.toNat *
                      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat))))) := by
  -- Each step of the rule changes one field: the scores, then the balances.
  have later := getCurrentEpoch_ne_genesis_of_leak leak
  have scoresOf := processInactivityUpdates_scores later updated
  unfold processInactivityUpdates at updated
  simp only [later, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at updated
  obtain ⟨_, _, scores, _, rfl⟩ := updated
  obtain ⟨raw, flagDeltas, inactivityDeltas, flagged, scaledOk, unscaled, penalized, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair (by exact later) computed
  have finRange : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [finRange] at flagged
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at flagged
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, sourceOk, _, ⟨⟨targetRewards, targetPenalties⟩,
    targetOk, _, ⟨⟨headRewards, headPenalties⟩, headOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flagged
  -- From PQ each flag's deltas are scaled for the orbit, once per occurrence; before, they stay.
  obtain ⟨sourceScaled, targetScaled, headScaled, rfl, sourceAt, targetAt, headAt⟩ :
      ∃ a b c : RewardsAndPenalties, flagDeltas = [a, b, c] ∧
        (∀ j, (a.rewards.getD j 0).toNat = orbitScaleAt state j (sourceRewards.getD j 0).toNat ∧
          (a.penalties.getD j 0).toNat = orbitScaleAt state j (sourcePenalties.getD j 0).toNat) ∧
        (∀ j, (b.rewards.getD j 0).toNat = orbitScaleAt state j (targetRewards.getD j 0).toNat ∧
          (b.penalties.getD j 0).toNat = orbitScaleAt state j (targetPenalties.getD j 0).toNat) ∧
        (∀ j, (c.rewards.getD j 0).toNat = orbitScaleAt state j (headRewards.getD j 0).toNat ∧
          (c.penalties.getD j 0).toNat = orbitScaleAt state j (headPenalties.getD j 0).toNat) := by
    by_cases pq : .pq ≤ fork
    · have mapped := scaledOk pq
      simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at mapped
      obtain ⟨a, aOk, _, ⟨b, bOk, _, ⟨c, cOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := mapped
      exact ⟨a, b, c, rfl, scaleOrbitDeltas_getD aOk, scaleOrbitDeltas_getD bOk,
        scaleOrbitDeltas_getD cOk⟩
    · rw [unscaled pq]
      have same := orbitScaleAt_of_lt (state := state) (Nat.lt_of_not_le pq)
      exact ⟨_, _, _, rfl, fun j => by simp [same], fun j => by simp [same],
        fun j => by simp [same]⟩
  obtain ⟨inactivityRewards, inactivityPenalties⟩ := inactivityDeltas
  have keptScores := congrFun (congrArg (fun s => s.inactivityScores)
    (processRewardsAndPenalties_frame computed)) altair
  have present := balances_present_of_altair altair (by exact later) computed
  obtain ⟨source, _, _, total, sourceOk', -, -, totalOk, sourceFacts⟩ :=
    getFlagIndexDeltas_getD (by exact within.indexable) sourceOk
  obtain ⟨target, _, _, total', targetOk', -, -, totalOk', targetFacts⟩ :=
    getFlagIndexDeltas_getD (by exact within.indexable) targetOk
  obtain ⟨head, _, _, total'', -, -, -, totalOk'', headFacts⟩ :=
    getFlagIndexDeltas_getD (by exact within.indexable) headOk
  obtain rfl : total = total' := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain rfl : total = total'' := Except.ok.inj (totalOk.symm.trans totalOk'')
  obtain ⟨matching, matchingOk, inactivityFacts⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair (by exact within.indexable) penalized
  obtain rfl : target = matching :=
    (Except.ok.inj (matchingOk.symm.trans (by exact targetOk'))).symm
  obtain ⟨eligibleList, eligibleOk, unlisted, listed⟩ := scoresOf
  obtain ⟨-, decided⟩ := getEligibleValidatorIndices_ok eligibleOk
  refine ⟨total, source, target, totalOk, sourceOk', targetOk',
    fun j inside => ?_⟩
  obtain ⟨eligible, eligibleOk', sourceNo, sourceYes⟩ := sourceFacts j inside
  obtain ⟨eligible₂, eligibleOk₂, targetNo, targetYes⟩ := targetFacts j inside
  obtain ⟨eligible₃, eligibleOk₃, headNo, headYes⟩ := headFacts j inside
  obtain ⟨eligible₄, eligibleOk₄, inactivityReward, inactivityExempt, inactivityPaid⟩ :=
    inactivityFacts j inside
  have named := decided j inside
  obtain rfl : eligible = eligible₂ := eligibleOk'.symm.trans eligibleOk₂
  obtain rfl : eligible = eligible₃ := eligibleOk'.symm.trans eligibleOk₃
  obtain rfl : eligible = eligible₄ := eligibleOk'.symm.trans eligibleOk₄
  -- Eligibility reads no score, so the state with the new scores reads the same.
  have eligibleState : eligibleAtPosition state state.validators.data[j] j = eligible :=
    eligibleOk'
  rw [eligibleState] at named
  obtain ⟨balance, found⟩ := present j inside
  have after_j := (balances j).1 inside
  rw [found] at after_j
  simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    Option.map_some] at after_j
  have small := toNat_toUInt64_of_lt within inside
  -- A delta of zero stays zero when the orbit scales it.
  have stays : ∀ {x y : Array Gwei}, x.getD j 0 = 0 →
      (y.getD j 0).toNat = orbitScaleAt state j (x.getD j 0).toNat → y.getD j 0 = 0 :=
    fun zero scaledEq => UInt64.toNat_inj.mp (by
      rw [scaledEq, zero, UInt64.toNat_zero, orbitScaleAt_zero])
  have scoresAfter : after.inactivityScores altair = scores := keptScores
  refine ⟨eligible, eligibleState, fun no => ?_, fun yes => ?_⟩
  · -- A validator that is not eligible has no delta, and no index of the score update names it.
    obtain ⟨sourceReward, sourcePenalty⟩ := sourceNo no
    obtain ⟨targetReward, targetPenalty⟩ := targetNo no
    obtain ⟨headReward, headPenalty⟩ := headNo no
    have inactivityPenalty := inactivityExempt (.inl no)
    have sourceReward' := stays sourceReward (sourceAt j).1
    have sourcePenalty' := stays sourcePenalty (sourceAt j).2
    have targetReward' := stays targetReward (targetAt j).1
    have targetPenalty' := stays targetPenalty (targetAt j).2
    have headReward' := stays headReward (headAt j).1
    have headPenalty' := stays headPenalty (headAt j).2
    refine ⟨?_, ?_⟩
    · rw [after_j, show state.balances.data[j]? = some balance from found]
      simp [sourceReward', sourcePenalty', targetReward', targetPenalty', headReward',
        headPenalty', inactivityReward, inactivityPenalty]
      apply UInt64.toNat_inj.mp
      simp [toNat_saturatingSub]
    · rw [scoresAfter]
      exact unlisted j fun index member same =>
        Bool.false_ne_true (no ▸ named.mp ⟨index, member, same⟩)
  · -- The score update names the validator, and its new score follows the leak.
    obtain ⟨index, member, same⟩ := named.mpr yes
    obtain rfl : index = j.toUInt64 := UInt64.toNat_inj.mp (same.trans small.symm)
    obtain ⟨hitters, leaking, score, score', hitOk, leakOk, scoreBefore, scoreNext, scoreEq⟩ :=
      listed _ member
    obtain rfl : target = hitters :=
      (Except.ok.inj (hitOk.symm.trans (by exact targetOk'))).symm
    obtain rfl : leaking = true := Except.ok.inj (leakOk.symm.trans leak)
    rw [small] at scoreBefore scoreNext
    simp only [↓reduceIte, Nat.sub_zero] at scoreEq
    obtain ⟨base, baseOk, sourceIn, sourceOut⟩ := sourceYes yes
    obtain ⟨base₂, baseOk₂, targetIn, targetOut⟩ := targetYes yes
    obtain ⟨base₃, baseOk₃, headIn, headOut⟩ := headYes yes
    obtain rfl : base = base₂ := Except.ok.inj (baseOk.symm.trans baseOk₂)
    obtain rfl : base = base₃ := Except.ok.inj (baseOk.symm.trans baseOk₃)
    -- In a leak no flag earns a reward, and a missed source or target costs its weight.
    --
    -- So no balance rises in these two steps.
    --
    -- Proposers and sync committees still earn rewards in the blocks.
    have sourceDelta : sourceRewards.getD j 0 = 0 ∧ (sourcePenalties.getD j 0).toNat =
        if j.toUInt64 ∈ source then 0
        else base.toNat * (participationFlagWeight fork ⟨0, by decide⟩).toNat /
          WEIGHT_DENOMINATOR.toNat := by
      by_cases mem : j.toUInt64 ∈ source
      · obtain ⟨leaking, leakOk, reward, penalty⟩ := sourceIn mem
        obtain rfl : leaking = true := Except.ok.inj (leakOk.symm.trans leak)
        exact ⟨UInt64.toNat_inj.mp (by simpa using reward), by simp [mem, penalty]⟩
      · obtain ⟨reward, penalty⟩ := sourceOut mem
        exact ⟨reward, by rw [penalty, ite_eq_right mem]; rfl⟩
    have targetDelta : targetRewards.getD j 0 = 0 ∧ (targetPenalties.getD j 0).toNat =
        if j.toUInt64 ∈ target then 0
        else base.toNat * (participationFlagWeight fork ⟨1, by decide⟩).toNat /
          WEIGHT_DENOMINATOR.toNat := by
      by_cases mem : j.toUInt64 ∈ target
      · obtain ⟨leaking, leakOk, reward, penalty⟩ := targetIn (by exact mem)
        obtain rfl : leaking = true := Except.ok.inj (leakOk.symm.trans leak)
        exact ⟨UInt64.toNat_inj.mp (by simpa using reward), by simp [mem, penalty]⟩
      · obtain ⟨reward, penalty⟩ := targetOut (by exact mem)
        exact ⟨reward, by rw [penalty, ite_eq_right mem]; rfl⟩
    have headDelta : headRewards.getD j 0 = 0 ∧ (headPenalties.getD j 0).toNat = 0 := by
      by_cases mem : j.toUInt64 ∈ head
      · obtain ⟨leaking, leakOk, reward, penalty⟩ := headIn mem
        obtain rfl : leaking = true := Except.ok.inj (leakOk.symm.trans leak)
        exact ⟨UInt64.toNat_inj.mp (by simpa using reward), by simp [penalty]⟩
      · obtain ⟨reward, penalty⟩ := headOut mem
        exact ⟨reward, by rw [penalty]; rfl⟩
    -- A missed target also costs the inactivity penalty of the new score.
    --
    -- On mainnet its divisor is `3 * 2^26` at Altair and `2^26` from Bellatrix.
    --
    -- Quotients: Altair and Bellatrix beacon chain specifications, §Presets, Rewards and penalties.
    have inactivityDelta : (inactivityPenalties.getD j 0).toNat =
        if j.toUInt64 ∈ target then 0
        else state.validators.data[j].effectiveBalance.toNat * score'.toNat /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
      by_cases mem : j.toUInt64 ∈ target
      · rw [inactivityExempt (.inr mem), ite_eq_left mem]
        rfl
      · obtain ⟨score'', found'', penalty⟩ := inactivityPaid yes mem
        obtain rfl : score' = score'' := Option.some.inj (scoreNext.symm.trans found'')
        rw [penalty, ite_eq_right mem]
    refine ⟨base, balance, _, score, score', by exact baseOk, by exact found, after_j,
      scoreBefore, by rw [scoresAfter]; exact scoreNext, scoreEq, ?_⟩
    -- The orbit scales each flag delta, keeps zero, and leaves the inactivity penalty.
    rw [stays sourceDelta.1 (sourceAt j).1, stays targetDelta.1 (targetAt j).1,
      stays headDelta.1 (headAt j).1, inactivityReward]
    simp only [UInt64.add_zero, toNat_saturatingSub]
    rw [(sourceAt j).2, (targetAt j).2, (headAt j).2, sourceDelta.2, targetDelta.2,
      headDelta.2, inactivityDelta, orbitScaleAt_zero]
    split <;> omega

/-- In a leak epoch from Altair, a validator with the source and target flags keeps its balance. -/
theorem processRewardsAndPenalties_of_leak_voter {config : Config}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state is in an inactivity leak.
    (leak : isInInactivityLeak state = .ok true)
    -- The inactivity updates take `state` to `scored`.
    (updated : processInactivityUpdates config state altair = .ok scored)
    -- The rewards and penalties take `scored` to `after`.
    (computed : processRewardsAndPenalties config scored = .ok after)
    {source target : List ValidatorIndex}
    -- The unslashed active validators with the source flag of the previous epoch are `source`.
    (sourced : getUnslashedParticipatingIndices state altair TIMELY_SOURCE_FLAG_INDEX
      (getPreviousEpoch state) = .ok source)
    -- The unslashed active validators with the target flag of the previous epoch are `target`.
    (targeted : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch state) = .ok target)
    -- The position `j` is in the registry.
    {j : Nat} (inside : j < state.validators.data.size)
    -- The validator at `j` has the source flag.
    (voted : j.toUInt64 ∈ source)
    -- The validator at `j` has the target flag.
    (hit : j.toUInt64 ∈ target) :
    -- The balance at `j` after both steps is the balance before them.
    after.balances.data[j]? = state.balances.data[j]? := by
  obtain ⟨total, source', target', _, sourceOk, targetOk, facts⟩ :=
    processRewardsAndPenalties_of_leak altair within leak updated computed
  obtain rfl : source = source' := Except.ok.inj (sourced.symm.trans sourceOk)
  obtain rfl : target = target' := Except.ok.inj (targeted.symm.trans targetOk)
  obtain ⟨eligible, _, notEligible, isEligible⟩ := facts j inside
  cases eligible with
  | false => exact (notEligible rfl).1
  | true =>
    obtain ⟨base, balance, balance', score, score', _, before, later, _, _, _, paid⟩ :=
      isEligible rfl
    simp only [voted, hit, ↓reduceIte, orbitScaleAt_zero] at paid
    rw [before, later]
    exact congrArg some (UInt64.toNat_inj.mp (by omega))

end EthLib.Consensus
