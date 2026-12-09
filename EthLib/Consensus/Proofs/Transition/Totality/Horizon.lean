module

public import EthLib.Consensus.Proofs.Transition.Totality.Rewards

/-!
# Proofs: the horizon of a run of slots

A run of slots without blocks stops finalizing, and after a few epochs the chain leaks.

From Altair, in each epoch each inactivity score grows by at most the score bias.

The inactivity penalty multiplies an effective balance by a score, and that product must fit.

So a bound on the scores holds only for a number of epochs, the horizon.

It counts the epochs before the largest cap on an effective balance times a score reaches `2^64`.

From scores of zero on mainnet, it is at least `2.25 * 10^6` epochs, about 27 years.
-/

@[expose] public section

namespace EthLib.Consensus

/-- The horizon in epochs of a run of slots whose scores start at or below a bound.

It is the room between that bound and the largest score that fits with the largest cap.

That room is divided by the score bias, which must be positive.

At a zero bias the horizon is zero.

The bound at the start must fit with the largest cap, else the horizon is zero too. -/
def Preset.horizon (preset : Preset) (config : Config) (scoreStart : Nat)
    (cap : Nat := preset.largestEffectiveBalance) : Nat :=
  -- The inactivity penalty multiplies an effective balance by a score, and that product must fit.
  --
  -- So a bound on the scores holds only for this many epochs.
  ((2 ^ 64 - 1) / cap - scoreStart) /
    config.INACTIVITY_SCORE_BIAS.toNat

/-- Within the horizon, the scores still fit with the largest cap.

The scores are the bound at the start plus the bias for each epoch.

The bound at the start must fit with the largest cap. -/
theorem Preset.largestEffectiveBalance_mul_lt_of_le_horizon {preset : Preset} {config : Config}
    {cap scoreStart epochs : Nat} (start : cap * scoreStart < 2 ^ 64)
    (within : epochs ≤ preset.horizon config scoreStart cap) :
    cap *
      (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs) < 2 ^ 64 := by
  unfold Preset.horizon at within
  rcases Nat.eq_zero_or_pos cap with zero | positive
  · rw [zero, Nat.zero_mul]
    exact Nat.two_pow_pos 64
  -- The start is at most the largest score that fits.
  have startLe : scoreStart ≤ (2 ^ 64 - 1) / cap :=
    (Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm]; omega)
  have grown : config.INACTIVITY_SCORE_BIAS.toNat * epochs ≤
      (2 ^ 64 - 1) / cap - scoreStart := by
    rcases Nat.eq_zero_or_pos config.INACTIVITY_SCORE_BIAS.toNat with none | some
    · rw [none, Nat.zero_mul]
      exact Nat.zero_le _
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le some).mp within
  have total : scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs ≤
      (2 ^ 64 - 1) / cap := by omega
  calc cap *
        (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs)
      ≤ cap * ((2 ^ 64 - 1) / cap) :=
        Nat.mul_le_mul_left _ total
    _ ≤ 2 ^ 64 - 1 := Nat.mul_div_le _ _
    _ < 2 ^ 64 := by decide

/-- Past the horizon, the scores no longer fit with the largest cap.

So the horizon is the longest run that the bound on the scores allows.

The score bias and the largest cap must be positive. -/
theorem Preset.le_largestEffectiveBalance_mul_of_horizon_lt {preset : Preset} {config : Config}
    {cap scoreStart epochs : Nat} (bias : config.INACTIVITY_SCORE_BIAS ≠ 0)
    (capPos : cap ≠ 0)
    (past : preset.horizon config scoreStart cap < epochs) :
    2 ^ 64 ≤ cap *
      (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs) := by
  unfold Preset.horizon at past
  have biasPositive : 0 < config.INACTIVITY_SCORE_BIAS.toNat := by
    have := UInt64.toNat_inj.not.mpr bias
    simp only [UInt64.toNat_zero] at this
    omega
  have capPositive : 0 < cap := Nat.pos_of_ne_zero capPos
  -- The bias for each epoch passes the room above the start.
  have grown : (2 ^ 64 - 1) / cap - scoreStart <
      config.INACTIVITY_SCORE_BIAS.toNat * epochs := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul biasPositive).mp past
  have above : (2 ^ 64 - 1) / cap <
      scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs := by omega
  have := (Nat.div_lt_iff_lt_mul capPositive).mp above
  rw [Nat.mul_comm] at this
  omega

/-- Within the horizon, the rewards fit at the bound on the scores of the next epoch.

Before an epoch the scores are at most the start bound plus the bias for each epoch so far.

After it they gain at most one more bias, so the epoch needs the fit at that larger bound. -/
theorem RewardsFit.of_lt_horizon {preset : Preset} {config : Config}
    {cap budget scoreBound scoreStart epochs : Nat}
    (fit : RewardsFit preset config cap budget scoreBound)
    (start : cap * scoreStart < 2 ^ 64)
    (within : epochs < preset.horizon config scoreStart cap) :
    RewardsFit preset config cap budget
      (scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * epochs +
        config.INACTIVITY_SCORE_BIAS.toNat) := by
  have fits := Preset.largestEffectiveBalance_mul_lt_of_le_horizon start (Nat.succ_le_of_lt within)
  rw [Nat.mul_succ, ← Nat.add_assoc] at fits
  exact { fit with scorePenalty := fits }

/-- The rewards still fit under another score bound, if it fits with the largest cap. -/
theorem RewardsFit.of_scoreBound {preset : Preset} {config : Config}
    {cap budget scoreBound other : Nat} (fit : RewardsFit preset config cap budget scoreBound)
    (fits : cap * other < 2 ^ 64) :
    RewardsFit preset config cap budget other :=
  { fit with scorePenalty := fits }

/-- The horizon does not shrink as the cap falls. -/
theorem Preset.horizon_anti (preset : Preset) (config : Config) (scoreStart : Nat)
    {low high : Nat} (positive : 0 < low) (le : low ≤ high) :
    preset.horizon config scoreStart high ≤ preset.horizon config scoreStart low := by
  unfold Preset.horizon
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.div_le_div_left le positive) _)

/-- Before PQ on mainnet, from scores of zero, the horizon is at least `2.25 * 10^6` epochs.

It is read at the largest cap of the fork.

An epoch of mainnet lasts 6.4 minutes, so that is about 27 years. -/
theorem Preset.horizon_mainnet {fork : Base.Fork} (early : fork < .pq) :
    2250000 ≤ Preset.mainnet.horizon Config.mainnet 0 (capMaxAt Preset.mainnet fork).toNat := by
  refine Nat.le_trans ?_ (Preset.mainnet.horizon_anti Config.mainnet 0 ?_
    (capMaxAt_le_electra CapOrder.mainnet early))
  · decide
  · exact Nat.lt_of_lt_of_le (by decide) (capMaxAt_ge CapOrder.mainnet fork)

/-- On mainnet, from scores of zero, the horizon is at least 562,949 epochs at every fork.

It is read at the largest cap of the fork.

From PQ that cap is `MAX_EFFECTIVE_BALANCE_PQ`, 8192 ETH.

As in the spec, that balance times a score above 2,251,799 does not fit in 64 bits.

So the horizon is about 6.9 years of a leak. -/
theorem Preset.horizon_mainnet_pq (fork : Base.Fork) :
    562949 ≤ Preset.mainnet.horizon Config.mainnet 0 (capMaxAt Preset.mainnet fork).toNat := by
  refine Nat.le_trans ?_ (Preset.mainnet.horizon_anti Config.mainnet 0 ?_
    (capMaxAt_le_pq CapOrder.mainnet fork))
  · decide
  · exact Nat.lt_of_lt_of_le (by decide) (capMaxAt_ge CapOrder.mainnet fork)

/-- Before PQ on minimal, from scores of zero, the horizon is at least `2.25 * 10^6` epochs. -/
theorem Preset.horizon_minimal {fork : Base.Fork} (early : fork < .pq) :
    2250000 ≤ Preset.minimal.horizon Config.minimal 0 (capMaxAt Preset.minimal fork).toNat := by
  refine Nat.le_trans ?_ (Preset.minimal.horizon_anti Config.minimal 0 ?_
    (capMaxAt_le_electra CapOrder.minimal early))
  · decide
  · exact Nat.lt_of_lt_of_le (by decide) (capMaxAt_ge CapOrder.minimal fork)

/-- On minimal, from scores of zero, the horizon is at least 562,949 epochs at every fork. -/
theorem Preset.horizon_minimal_pq (fork : Base.Fork) :
    562949 ≤ Preset.minimal.horizon Config.minimal 0 (capMaxAt Preset.minimal fork).toNat := by
  refine Nat.le_trans ?_ (Preset.minimal.horizon_anti Config.minimal 0 ?_
    (capMaxAt_le_pq CapOrder.minimal fork))
  · decide
  · exact Nat.lt_of_lt_of_le (by decide) (capMaxAt_ge CapOrder.minimal fork)

end EthLib.Consensus
