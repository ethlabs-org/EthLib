module

public import EthLib.Consensus.Proofs.OrbitSeatChance
public import EthLib.Consensus.Proofs.Transition.OrbitScale

/-!
# Proofs: the average of a scaled orbit reward is close to the unscaled reward

`get_flag_index_deltas` (izar/beacon-chain.md) multiplies the flag deltas of an orbit validator.

EIP-8558 states the aim: outside the core a validator earns, in expectation, the same rewards.

These theorems fix one flag delta of an unslashed validator and average it over its seat alone.

They leave out how the draw changes who else attests, and the unscaled inactivity penalties.
-/

@[expose] public section

namespace EthLib.Consensus

open Base OracleComp OracleSpec

variable {preset : Preset} {config : Config} {set : AttestingSet preset} {delta : Gwei}
  {seed : Bytes32} {place : ℕ} {cache : (ByteArray →ₒ Bytes32).QueryCache}

/-- **The scaled reward, times the chance of a seat, is near the unscaled reward.**

`delta` is the flag delta of an unslashed core validator with the same balance and vote. -/
theorem abs_expected_scaled_sub_le
    -- The orbit is full.
    (full : set.orbit.data.size = config.ORBIT_SIZE.toNat)
    -- It has a seat.
    (some : 0 < config.ORBIT_SIZE.toNat)
    -- There were at least as many candidates as seats.
    (enough : config.ORBIT_SIZE.toNat ≤ set.orbitCandidateCount.toNat)
    -- The validator is one of the candidates.
    (inside : place < set.orbitCandidateCount.toNat)
    -- The scaling does not overflow 64 bits.
    (fit : delta.toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    -- Each round number of the shuffle fits in one byte.
    (bytes : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The oracle has not answered a call of this shuffle yet.
    (fresh : Shuffle.RoundsFresh seed preset.SHUFFLE_ROUND_COUNT.toNat cache) :
    -- The chance of a seat times the scaled delta, less the unscaled delta.
    |orbitSeatProbability preset config seed set.orbitCandidateCount.toNat place cache *
        (set.scaled delta).toNat - delta.toNat| ≤
      -- The error of the seat chance, scaled as the delta is.
      (delta.toNat : ℝ) * set.orbitCandidateCount.toNat / config.ORBIT_SIZE.toNat *
        ((1 / 2) ^ preset.SHUFFLE_ROUND_COUNT.toNat +
          (set.orbitCandidateCount.toNat : ℝ) / 2 ^ 64) +
        -- The scaling rounds down, which costs less than 1 Gwei with a seat.
        orbitSeatProbability preset config seed set.orbitCandidateCount.toNat place cache := by
  have near := abs_orbitSeatProbability_sub_le (config := config) bytes enough inside fresh
  obtain ⟨chanceLow, -⟩ := orbitSeatProbability_mem preset config seed
    set.orbitCandidateCount.toNat place cache
  set chance := orbitSeatProbability preset config seed set.orbitCandidateCount.toNat place cache
  rw [AttestingSet.toNat_scaled fit, full]
  set count := set.orbitCandidateCount.toNat
  set size := config.ORBIT_SIZE.toNat
  set pay := delta.toNat
  have sizeReal : (0 : ℝ) < size := by exact_mod_cast some
  have countReal : (0 : ℝ) < count := by exact_mod_cast some.trans_le enough
  -- Rounding down loses less than one.
  have down : ((pay * count / size : ℕ) : ℝ) ≤ (pay : ℝ) * count / size := by
    simpa using Nat.cast_div_le (α := ℝ) (m := pay * count) (n := size)
  have up : (pay : ℝ) * count / size < ((pay * count / size : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ sizeReal]
    have split := Nat.div_add_mod (pay * count) size
    have rest := Nat.mod_lt (pay * count) some
    have : pay * count < (pay * count / size + 1) * size := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (pay * count / size)]
      omega
    exact_mod_cast this
  have exact : (size : ℝ) / count * ((pay : ℝ) * count / size) = pay := by
    field_simp
  have parts : chance * ((pay * count / size : ℕ) : ℝ) - pay =
      (chance - (size : ℝ) / count) * ((pay : ℝ) * count / size) -
        chance * ((pay : ℝ) * count / size - ((pay * count / size : ℕ) : ℝ)) := by
    linear_combination exact
  have scale : (0 : ℝ) ≤ (pay : ℝ) * count / size := by positivity
  have first : |(chance - (size : ℝ) / count) * ((pay : ℝ) * count / size)| ≤
      (pay : ℝ) * count / size * ((1 / 2) ^ preset.SHUFFLE_ROUND_COUNT.toNat +
        (count : ℝ) / 2 ^ 64) := by
    rw [abs_mul, abs_of_nonneg scale, mul_comm]
    exact mul_le_mul_of_nonneg_left near scale
  have second : |chance * ((pay : ℝ) * count / size - ((pay * count / size : ℕ) : ℝ))| ≤
      chance := by
    rw [abs_of_nonneg (mul_nonneg chanceLow (by linarith))]
    exact mul_le_of_le_one_right chanceLow (by linarith)
  rw [parts]
  exact (abs_sub _ _).trans (add_le_add first second)

/-- **An orbit as long as its list of candidates leaves the reward as it is.**

This compares two lengths, and says nothing about who has a seat.

`mem_computeOrbitIndices_of_length_le` covers that separately.

It seats every candidate of a list without repeats that holds at most `ORBIT_SIZE` of them. -/
theorem scaled_eq_of_size_eq_count (full : set.orbit.data.size = set.orbitCandidateCount.toNat)
    (some : 0 < set.orbitCandidateCount.toNat)
    (fit : delta.toNat * set.orbitCandidateCount.toNat < 2 ^ 64) :
    set.scaled delta = delta := by
  apply UInt64.toNat_inj.mp
  rw [AttestingSet.toNat_scaled fit, full, Nat.mul_div_cancel _ some]

/-- **On mainnet the average is within 1 Gwei and `delta / 2^33` of the core's reward.**

This covers up to `2^20` candidates outside the core. -/
theorem abs_expected_scaled_sub_le_mainnet {set : AttestingSet .mainnet}
    -- The orbit is full.
    (full : set.orbit.data.size = Config.mainnet.ORBIT_SIZE.toNat)
    -- There were at least as many candidates as seats.
    (enough : Config.mainnet.ORBIT_SIZE.toNat ≤ set.orbitCandidateCount.toNat)
    -- There were at most `2^20` candidates.
    (most : set.orbitCandidateCount.toNat ≤ 2 ^ 20)
    -- The validator is one of the candidates.
    (inside : place < set.orbitCandidateCount.toNat)
    -- The scaling does not overflow 64 bits.
    (fit : delta.toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    -- The oracle has not answered a call of this shuffle yet.
    (fresh : Shuffle.RoundsFresh seed Preset.mainnet.SHUFFLE_ROUND_COUNT.toNat cache) :
    -- The chance of a seat times the scaled delta, less the unscaled delta.
    |orbitSeatProbability .mainnet .mainnet seed set.orbitCandidateCount.toNat place cache *
        (set.scaled delta).toNat - delta.toNat| ≤ (delta.toNat : ℝ) / 2 ^ 33 + 1 := by
  have rounds : Preset.mainnet.SHUFFLE_ROUND_COUNT.toNat = 90 := by decide
  have size : Config.mainnet.ORBIT_SIZE.toNat = 1024 := by decide
  have near := abs_expected_scaled_sub_le (preset := .mainnet) (config := .mainnet) full
    (by rw [size]; norm_num) enough inside fit (by rw [rounds]; norm_num) fresh
  refine near.trans (add_le_add ?_ (orbitSeatProbability_mem _ _ _ _ _ _).2)
  rw [rounds, size]
  have most' : (set.orbitCandidateCount.toNat : ℝ) ≤ 1048576 := by
    exact_mod_cast (show set.orbitCandidateCount.toNat ≤ 1048576 by simpa using most)
  have low : (0 : ℝ) ≤ set.orbitCandidateCount.toNat := Nat.cast_nonneg _
  have pay : (0 : ℝ) ≤ delta.toNat := Nat.cast_nonneg _
  have error : (1 / 2 : ℝ) ^ 90 + (set.orbitCandidateCount.toNat : ℝ) / 2 ^ 64 ≤
      (1 / 2) ^ 43 := by
    norm_num
    linarith
  calc (delta.toNat : ℝ) * set.orbitCandidateCount.toNat / (1024 : ℕ) *
        ((1 / 2) ^ 90 + (set.orbitCandidateCount.toNat : ℝ) / 2 ^ 64)
      ≤ (delta.toNat : ℝ) * 1048576 / 1024 * (1 / 2) ^ 43 := by
        push_cast
        gcongr
    _ = (delta.toNat : ℝ) / 2 ^ 33 := by
        norm_num
        ring

end EthLib.Consensus
