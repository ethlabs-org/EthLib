module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.Totality.Inactivity
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
public import EthLib.Consensus.Proofs.Transition.Totality.Reserve
public import Mathlib.Data.Nat.Sqrt

/-!
# Proofs: the rewards and penalties succeed from Altair

From Altair the step computes the deltas of each participation flag, then those of inactivity.

It then applies each list of deltas to the balances in turn.

Its checked operations are products, sums and divisions of 64-bit integers.

The bounds on the presets and configurations are named here, with mainnet and minimal as cases.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The largest cap on an effective balance before Izar, for any credentials.

From Izar the cap is larger: `Preset.largestCapAt` reads it at the fork. -/
def Preset.largestEffectiveBalance (preset : Preset) : Nat :=
  max preset.MAX_EFFECTIVE_BALANCE.toNat
    (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)

/-- The largest cap on an effective balance that the bounds of a fork read.

Before Izar it is the largest cap of all those forks, and from Izar `MAX_EFFECTIVE_BALANCE_IZAR`. -/
def Preset.largestCapAt (preset : Preset) (fork : Base.Fork) : Nat :=
  if .izar ≤ fork then preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat else preset.largestEffectiveBalance

/-- Before Izar the largest cap does not depend on the fork. -/
theorem Preset.largestCapAt_of_lt_izar (preset : Preset) {fork : Base.Fork}
    (early : fork < .izar) : preset.largestCapAt fork = preset.largestEffectiveBalance := by
  have before : ¬Fork.izar ≤ fork := Nat.not_le_of_lt early
  simp only [Preset.largestCapAt, before, ↓reduceIte]

/-- From Izar the largest cap is `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem Preset.largestCapAt_of_izar (preset : Preset) {fork : Base.Fork} (izar : .izar ≤ fork) :
    preset.largestCapAt fork = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  simp only [Preset.largestCapAt, izar, ↓reduceIte]

/-- Before Izar, the cap on the effective balance of a validator is at most the largest cap. -/
theorem maxEffectiveBalanceAtFork_le_largestEffectiveBalance (preset : Preset)
    {fork : Base.Fork} (early : fork < .izar) (validator : Validator) :
    (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
      preset.largestEffectiveBalance := by
  have before : ¬Fork.izar ≤ fork := Nat.not_le_of_lt early
  simp only [maxEffectiveBalanceAtFork, before, ↓reduceIte, getMaxEffectiveBalance,
    Preset.largestEffectiveBalance]
  split
  · split <;> omega
  · omega

/-- The cap on the effective balance of a validator is at most the largest cap at the fork.

From Izar the cap is the stored maximum, which must be at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalanceAtFork_le_largestCapAt (preset : Preset) (fork : Base.Fork)
    {validator : Validator}
    (stored : .izar ≤ fork → validator.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    (maxEffectiveBalanceAtFork preset fork validator).toNat ≤ preset.largestCapAt fork := by
  by_cases izar : Fork.izar ≤ fork
  · rw [preset.largestCapAt_of_izar izar]
    simpa only [maxEffectiveBalanceAtFork, izar, ↓reduceIte]
      using UInt64.le_iff_toNat_le.mp (stored izar)
  · have early := Nat.lt_of_not_le izar
    rw [preset.largestCapAt_of_lt_izar early]
    exact maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset early validator

/-- Before Izar, the bound of the cap law on an effective balance is at most the largest cap. -/
theorem capBoundAt_le_largestEffectiveBalance (preset : Preset) {fork : Base.Fork}
    (early : fork < .izar) (validator : Validator) :
    (capBoundAt preset fork validator).toNat ≤ preset.largestEffectiveBalance := by
  rw [capBoundAt_of_lt_izar early]
  exact maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset early validator

/-- The bound of the cap law on an effective balance is at most the largest cap at the fork. -/
theorem capBoundAt_le_largestCapAt (preset : Preset) (fork : Base.Fork) (validator : Validator) :
    (capBoundAt preset fork validator).toNat ≤ preset.largestCapAt fork := by
  by_cases izar : Fork.izar ≤ fork
  · rw [capBoundAt_of_izar izar, preset.largestCapAt_of_izar izar]
  · have early := Nat.lt_of_not_le izar
    rw [preset.largestCapAt_of_lt_izar early]
    exact capBoundAt_le_largestEffectiveBalance preset early validator

/-- From Altair, a bound on the base reward of a validator.

It counts the whole increments of the largest cap.

Each of them earns the reward of one increment at the smallest total active balance.

That total is one increment. -/
def Preset.baseRewardCeiling (preset : Preset) (cap : Nat := preset.largestEffectiveBalance) :
    Nat :=
  -- A base reward is the whole increments of an effective balance, times the reward of each.
  --
  -- That reward is the increment times a factor, over the square root of the total active balance.
  --
  -- The total is at least one increment, so the reward of one increment is at most its value there.
  cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)

/-- From Altair, the bound on the base reward of a validator at the largest cap of a fork. -/
def Preset.baseRewardCeilingAt (preset : Preset) (fork : Base.Fork) : Nat :=
  preset.baseRewardCeiling (preset.largestCapAt fork)

/-- Before Izar the bound on a base reward at a fork is the bound of every earlier fork. -/
theorem Preset.baseRewardCeilingAt_of_lt_izar (preset : Preset) {fork : Base.Fork}
    (early : fork < .izar) : preset.baseRewardCeilingAt fork = preset.baseRewardCeiling := by
  rw [Preset.baseRewardCeilingAt, preset.largestCapAt_of_lt_izar early]

/-- The whole increments of a budget, or of one increment if the budget is smaller.

A total balance of the step is at most one increment or the budget, so it has at most these. -/
def Preset.budgetIncrements (preset : Preset) (budget : Nat) : Nat :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- From Altair, a ceiling on the balances after the rewards of one epoch.

It is the budget plus a bound on the rewards of the three flags for one validator.

The inactivity deltas carry no rewards, so they add nothing. -/
def Preset.rewardsCeiling (preset : Preset) (budget : Nat)
    (cap : Nat := preset.largestEffectiveBalance) : Nat :=
  -- The reward of a flag multiplies the base reward by the weight of the flag.
  --
  -- It also multiplies by the increments that set the flag, which the budget bounds.
  --
  -- These increments are those of the previous epoch, while the total is that of the current one.
  --
  -- So the first can exceed the second, and the bound does not use the square root of the total.
  --
  -- Each flag earns at most the base reward bound, times its weight.
  --
  -- That product is multiplied by the increments of the budget.
  --
  -- The sum of these products over the three flags is then divided by the weight denominator, 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  budget + preset.baseRewardCeiling cap * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum *
    preset.budgetIncrements budget / WEIGHT_DENOMINATOR.toNat

/-- From PQ, a ceiling on the balances after the rewards of one epoch, under the orbit scaling.

An orbit validator's flag reward is at most `b * w / 64`, scaled by at most `scale = C / K`.

So the budget increments of `rewardsCeiling` become the larger of them and `scale`. -/
def Preset.rewardsCeilingPq (preset : Preset) (budget scale : Nat)
    (cap : Nat := preset.largestEffectiveBalance) : Nat :=
  budget + preset.baseRewardCeiling cap * 56 *
    max (preset.budgetIncrements budget) scale / WEIGHT_DENOMINATOR.toNat

/-- With room for scaling, the PQ weights sum to 56 and the budget bounds the multiplier. -/
theorem Preset.rewardsCeilingPq_of_le (preset : Preset) {budget scale cap : Nat}
    (room : scale ≤ preset.budgetIncrements budget) :
    preset.rewardsCeilingPq budget scale cap = budget + preset.baseRewardCeiling cap * 56 * preset.budgetIncrements budget / WEIGHT_DENOMINATOR.toNat := by
  unfold Preset.rewardsCeilingPq
  rw [Nat.max_eq_left room]

/-- The PQ ceiling is at least the old one. -/
theorem Preset.rewardsCeiling_le_rewardsCeilingPq (preset : Preset) (budget scale cap : Nat) :
    preset.rewardsCeiling budget cap ≤ preset.rewardsCeilingPq budget scale cap := by
  unfold Preset.rewardsCeilingPq Preset.rewardsCeiling
  exact Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide)) (Nat.le_max_left _ _))) _

/-- Control for the scaled ceiling: on mainnet the old ceiling misses the scaled orbit reward.

At a budget of 1024 ETH and `C / K = 2^15`, the PQ ceiling exceeds the old one and fits 64 bits.

This compares two ceilings; it does not assert that a replay reaches either one. -/
theorem rewardsCeiling_lt_rewardsCeilingPq_mainnet :
    Preset.mainnet.rewardsCeiling (2 ^ 10 * 10 ^ 9) (2 ^ 13 * 10 ^ 9) <
        Preset.mainnet.rewardsCeilingPq (2 ^ 10 * 10 ^ 9) (2 ^ 15) (2 ^ 13 * 10 ^ 9) ∧
      Preset.mainnet.rewardsCeilingPq (2 ^ 10 * 10 ^ 9) (2 ^ 15) (2 ^ 13 * 10 ^ 9) < 2 ^ 64 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.rewardsCeiling, Preset.rewardsCeilingPq, Preset.budgetIncrements,
    Preset.baseRewardCeiling, root]
  decide

/-- On mainnet, at the largest cap, the scaled flag deltas fit: `b * 26 < 2^38 * 64`.

The base reward bound is 16 579 846 144 Gwei, so `b * 26 / 64` is 6 735 562 496 Gwei. -/
theorem orbitDeltaFit_mainnet :
    Preset.mainnet.baseRewardCeiling (2 ^ 13 * 10 ^ 9) * 26 < 2 ^ 38 * 64 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.baseRewardCeiling, root]
  decide

/-- On the mainnet preset, at the largest cap of each fork, the scaled flag deltas fit. -/
theorem orbitDeltaFit_capMaxAt_mainnet (fork : Base.Fork) :
    Preset.mainnet.baseRewardCeiling (capMaxAt Preset.mainnet fork).toNat * 26 < 2 ^ 38 * 64 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.baseRewardCeiling, root]
  cases fork <;> decide

/-- On the minimal preset, at the largest cap of each fork, the scaled flag deltas fit. -/
theorem orbitDeltaFit_capMaxAt_minimal (fork : Base.Fork) :
    Preset.minimal.baseRewardCeiling (capMaxAt Preset.minimal fork).toNat * 26 < 2 ^ 38 * 64 := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.baseRewardCeiling, root]
  cases fork <;> decide

/-- Each flag weight is at most 26, the weight of the target flag. -/
private theorem flag_weight_le (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat ≤ 26 := by
  revert flagIndex
  decide

/-- From Altair, the bounds under which the rewards and penalties fit in 64 bits.

The cap bounds each effective balance; a step at a fork uses `capMaxAt` of that fork.

The budget bounds the balances and the sum of the effective balances.

The score bound bounds the inactivity scores. -/
structure RewardsFit (preset : Preset) (config : Config) (cap budget scoreBound : Nat) : Prop where
  -- The increment times the base reward factor must fit.
  perIncrement :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  -- So must the increments of the budget times the weight denominator, 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  activeIncrements : preset.budgetIncrements budget * WEIGHT_DENOMINATOR.toNat < 2 ^ 64
  -- The base reward bound times the weight of a flag times the increments of the budget must fit.
  flagNumerator : ∀ weight ∈ PARTICIPATION_FLAG_WEIGHTS,
    preset.baseRewardCeiling cap * weight.toNat * preset.budgetIncrements budget < 2 ^ 64
  -- A balance of the budget plus the rewards of the three flags must fit.
  --
  -- Those rewards are at most that product summed over the weights, divided by 64.
  flagRewards : preset.rewardsCeiling budget cap < 2 ^ 64
  -- The inactivity penalty multiplies the effective balance by the inactivity score.
  --
  -- So the cap times the score bound must fit.
  --
  -- The scores must then stay small, which bounds the epochs of a run.
  scorePenalty : cap * scoreBound < 2 ^ 64
  -- So must the score bias times the inactivity penalty quotient of each fork.
  penaltyQuotient : ∀ fork : Base.Fork, config.INACTIVITY_SCORE_BIAS.toNat *
    (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat < 2 ^ 64

/-- Under the bounds, the budget is below 2^64. -/
theorem RewardsFit.budget_lt {preset : Preset} {config : Config} {cap budget scoreBound : Nat}
    (fit : RewardsFit preset config cap budget scoreBound) : budget < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit.flagRewards

/-- The bound on base rewards does not fall as the cap rises. -/
theorem Preset.baseRewardCeiling_mono (preset : Preset) {low high : Nat} (le : low ≤ high) :
    preset.baseRewardCeiling low ≤ preset.baseRewardCeiling high :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right le)

/-- The ceiling on the balances after the rewards does not fall as the cap rises. -/
theorem Preset.rewardsCeiling_mono (preset : Preset) (budget : Nat) {low high : Nat}
    (le : low ≤ high) : preset.rewardsCeiling budget low ≤ preset.rewardsCeiling budget high := by
  unfold Preset.rewardsCeiling
  have := preset.baseRewardCeiling_mono le
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ this))) _

/-- The rewards that fit under a cap fit under any smaller cap. -/
theorem RewardsFit.mono {preset : Preset} {config : Config} {cap low budget scoreBound : Nat}
    (fit : RewardsFit preset config cap budget scoreBound) (le : low ≤ cap) :
    RewardsFit preset config low budget scoreBound where
  perIncrement := fit.perIncrement
  activeIncrements := fit.activeIncrements
  flagNumerator weight member := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (preset.baseRewardCeiling_mono le)))
    (fit.flagNumerator weight member)
  flagRewards := Nat.lt_of_le_of_lt (preset.rewardsCeiling_mono budget le) fit.flagRewards
  scorePenalty := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) fit.scorePenalty
  penaltyQuotient := fit.penaltyQuotient

/-- The bounds of `RewardsFit` without the numerator of a flag.

The numerator is the one bound that reads the participating balance.

`RewardsFit` bounds it by the budget, and `RewardsFitRoot` by the square root of the total. -/
structure RewardsFitBase (preset : Preset) (config : Config) (cap budget scoreBound : Nat) :
    Prop where
  perIncrement :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  activeIncrements : preset.budgetIncrements budget * WEIGHT_DENOMINATOR.toNat < 2 ^ 64
  flagRewards : preset.rewardsCeiling budget cap < 2 ^ 64
  scorePenalty : cap * scoreBound < 2 ^ 64
  penaltyQuotient : ∀ fork : Base.Fork, config.INACTIVITY_SCORE_BIAS.toNat *
    (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat < 2 ^ 64

/-- The bounds of `RewardsFit` include those of `RewardsFitBase`. -/
theorem RewardsFit.toBase {preset : Preset} {config : Config} {cap budget scoreBound : Nat}
    (fit : RewardsFit preset config cap budget scoreBound) :
    RewardsFitBase preset config cap budget scoreBound :=
  ⟨fit.perIncrement, fit.activeIncrements, fit.flagRewards, fit.scorePenalty, fit.penaltyQuotient⟩

/-- Under the bounds, the budget is below 2^64. -/
theorem RewardsFitBase.budget_lt {preset : Preset} {config : Config} {cap budget scoreBound : Nat}
    (fit : RewardsFitBase preset config cap budget scoreBound) : budget < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit.flagRewards

/-- The bounds of the rewards when, before PQ, the numerator of a flag reads the square root.

The base reward of one increment is `INC * BRF / r`, where `r = isqrt total`.

The participating increments are at most `(total + slack) / INC`.

Here `slack` bounds the participating balance above the base reward total (`ParticipatingWithin`).

Since `total < (r + 1)^2`, the total is at most `r * (r + 2)`, so their product is at most

```text
    BRF * (r + 2) + BRF * slack / r
```

The root `r` is at most `isqrt (max INC budget)` and at least `isqrt INC`.

So a base reward times a weight of at most 26 times the participating increments is at most

```text
    cap / INC * 26 * (BRF * (isqrt (max INC budget) + 2) + BRF * slack / isqrt INC)
```
-/
structure RewardsFitRoot (preset : Preset) (config : Config) (cap budget scoreBound slack : Nat) :
    Prop extends RewardsFitBase preset config cap budget scoreBound where
  flagNumeratorRoot : cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 26 *
    (preset.BASE_REWARD_FACTOR.toNat *
        ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2) +
      preset.BASE_REWARD_FACTOR.toNat * slack / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) <
    2 ^ 64

/-- Before Izar, the largest cap of a fork is at most the cap of a compounding validator. -/
theorem capMaxAt_le_electra {preset : Preset} (caps : CapOrder preset) {fork : Base.Fork}
    (early : fork < .izar) :
    (capMaxAt preset fork).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  have before : ¬Fork.izar ≤ fork := Nat.not_le_of_lt early
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  simp only [capMaxAt, before, ↓reduceIte]
  split <;> omega

/-- The largest cap of a fork is at most `MAX_EFFECTIVE_BALANCE_IZAR`, when Izar raises the cap. -/
theorem capMaxAt_le_izar {preset : Preset} (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {fork : Base.Fork} :
    (capMaxAt preset fork).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  by_cases izar : Fork.izar ≤ fork
  · simp only [capMaxAt, izar, ↓reduceIte, Nat.le_refl]
  · exact (capMaxAt_le_electra caps (Nat.lt_of_not_le izar)).trans
      (UInt64.le_iff_toNat_le.mp raised)

/-- The largest cap of a fork is at least the cap before Electra.

From Izar this needs that Izar does not lower the cap. -/
theorem capMaxAt_ge {preset : Preset} (caps : CapOrder preset) (fork : Base.Fork)
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    preset.MAX_EFFECTIVE_BALANCE.toNat ≤ (capMaxAt preset fork).toNat := by
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have compounding := UInt64.le_iff_toNat_le.mp caps.compounding
  unfold capMaxAt
  split
  · have := UInt64.le_iff_toNat_le.mp (raised ‹_›)
    omega
  · split <;> omega

/-- The rewards of mainnet fit at the cap of a compounding validator.

The budget is 2^57 Gwei, about 1.44 * 10^8 ETH, and the scores are at most 2^23.

The score bound is the score bias times 2^21 epochs. -/
private theorem rewardsFit_mainnet_electra : RewardsFit Preset.mainnet Config.mainnet
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat (2 ^ 57) (2 ^ 23) := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · decide
  · intro weight member
    simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [Preset.baseRewardCeiling, root]
    rcases member with rfl | rfl | rfl <;> decide
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · decide
  · intro fork
    simp only [parameters]
    split_ifs <;> decide

/-- Before Izar, the rewards of mainnet fit at the largest cap of the fork.

The budget is 2^57 Gwei, and the scores are at most 2^23.

At the cap of Izar the penalty at that score and the numerator of a flag pass 2^64.

`rewardsFitRoot_mainnet` bounds both at every fork, for scores of at most 2^21. -/
theorem rewardsFit_mainnet {fork : Base.Fork} (early : fork < .izar) :
    RewardsFit Preset.mainnet Config.mainnet (capMaxAt Preset.mainnet fork).toNat (2 ^ 57)
      (2 ^ 23) :=
  rewardsFit_mainnet_electra.mono (capMaxAt_le_electra CapOrder.mainnet early)

/-- The root bounds that hold under a cap hold under any smaller cap. -/
theorem RewardsFitRoot.mono {preset : Preset} {config : Config}
    {cap low budget scoreBound slack : Nat}
    (fit : RewardsFitRoot preset config cap budget scoreBound slack) (le : low ≤ cap) :
    RewardsFitRoot preset config low budget scoreBound slack where
  perIncrement := fit.perIncrement
  activeIncrements := fit.activeIncrements
  flagRewards := Nat.lt_of_le_of_lt (preset.rewardsCeiling_mono budget le) fit.flagRewards
  scorePenalty := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) fit.scorePenalty
  penaltyQuotient := fit.penaltyQuotient
  flagNumeratorRoot := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.div_le_div_right le)))
    fit.flagNumeratorRoot

/-- The root bounds of mainnet hold at `MAX_EFFECTIVE_BALANCE_IZAR`, 8192 ETH.

The budget is 2^57 Gwei, about 1.44 * 10^8 ETH, and the slack is at most 4 * 10^16 Gwei.

The scores are at most 2251799, the largest score whose product with the cap is below 2^64.

From a score of zero, 562949 epochs at the full bias of 4 fit, and the next one exceeds it. -/
theorem rewardsFitRoot_mainnet_izar {scoreBound slack : Nat} (scored : scoreBound ≤ 2251799)
    (small : slack ≤ 4 * 10 ^ 16) :
    RewardsFitRoot Preset.mainnet Config.mainnet Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
      (2 ^ 57) scoreBound slack := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine ⟨⟨by decide, by decide, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · exact (Nat.mul_le_mul_left _ scored).trans_lt (by decide)
  · intro fork
    simp only [parameters]
    split_ifs <;> decide
  · -- The numerator is `8192 * 26 * (64 * 379625064 + 64 * slack / 31622)`.
    --
    -- That is about 1.73 * 10^19 at the largest slack, below 2^64.
    have inc : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
    have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
    have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat / 10 ^ 9 = 8192 := by decide
    have budgetRoot : (max (10 ^ 9) (2 ^ 57) : Nat).sqrt = 379625062 :=
      (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    rw [root, inc, factor, cap, budgetRoot]
    omega

/-- The root bounds of mainnet hold at the largest cap of each fork. -/
theorem rewardsFitRoot_mainnet (fork : Base.Fork) {slack : Nat} (small : slack ≤ 4 * 10 ^ 16) :
    RewardsFitRoot Preset.mainnet Config.mainnet (capMaxAt Preset.mainnet fork).toNat (2 ^ 57)
      (2 ^ 21) slack :=
  (rewardsFitRoot_mainnet_izar (by decide) small).mono
    (capMaxAt_le_izar CapOrder.mainnet (by decide))

/-- On mainnet, the ceiling on the balances after the rewards is below 2^63 at every fork.

The budget is 2^57 Gwei. -/
theorem rewardsCeiling_mainnet {fork : Base.Fork} :
    Preset.mainnet.rewardsCeiling (2 ^ 57) (capMaxAt Preset.mainnet fork).toNat < 2 ^ 63 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine Nat.lt_of_le_of_lt (Preset.mainnet.rewardsCeiling_mono _
    (capMaxAt_le_izar CapOrder.mainnet (by decide))) ?_
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
  decide

/-- On minimal, the ceiling on the balances after the rewards is below 2^63 at every fork.

The budget is 2^57 Gwei. -/
theorem rewardsCeiling_minimal {fork : Base.Fork} :
    Preset.minimal.rewardsCeiling (2 ^ 57) (capMaxAt Preset.minimal fork).toNat < 2 ^ 63 := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine Nat.lt_of_le_of_lt (Preset.minimal.rewardsCeiling_mono _
    (capMaxAt_le_izar CapOrder.minimal (by decide))) ?_
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
  decide

private theorem rewardsFit_minimal_electra : RewardsFit Preset.minimal Config.minimal
    Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat (2 ^ 57) (2 ^ 23) := by
  have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · decide
  · intro weight member
    simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [Preset.baseRewardCeiling, root]
    rcases member with rfl | rfl | rfl <;> decide
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · decide
  · intro fork
    simp only [parameters]
    split_ifs <;> decide

/-- Before Izar, the rewards of minimal fit at the largest cap of the fork.

The budget is 2^57 Gwei, and the scores are at most 2^23.

At the cap of Izar the penalty at that score and the numerator of a flag pass 2^64.

No theorem about a run uses minimal from Izar, so it has no root bounds as mainnet does. -/
theorem rewardsFit_minimal {fork : Base.Fork} (early : fork < .izar) :
    RewardsFit Preset.minimal Config.minimal (capMaxAt Preset.minimal fork).toNat (2 ^ 57)
      (2 ^ 23) :=
  rewardsFit_minimal_electra.mono (capMaxAt_le_electra CapOrder.minimal early)

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The reward of one increment succeeds when the total is at least one positive increment.

It is then at most its value at a total of one increment. -/
theorem getBaseRewardPerIncrement_le (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) :
    ∃ per, getBaseRewardPerIncrement preset total = .ok per ∧
      per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have lowNat := UInt64.le_iff_toNat_le.mp low
  have root := toNat_integerSquareroot total
  have rootLow := Nat.sqrt_le_sqrt lowNat
  have rootPos := Nat.sqrt_pos.mpr incPos
  have nonzero : integerSquareroot total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  refine ⟨preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
    integerSquareroot total, ?_, ?_⟩
  · simp only [getBaseRewardPerIncrement, liftArith, mulChecked_of_lt fits, bind, Except.bind,
      divChecked, nonzero, ite_false, Except.mapError]
  · rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt fits, root]
    exact Nat.div_le_div_left rootLow rootPos

/-- From Altair, the base reward of a validator under the largest cap succeeds. -/
theorem getBaseReward_le
    -- The fork is Altair or later, with a total balance and a reward per increment.
    (altair : .altair ≤ fork) {cap : Nat} {total per : Gwei}
    -- The increment is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The reward of one increment at that total is `per`.
    (perOk : getBaseRewardPerIncrement preset total = .ok per)
    -- It is at most its value at a total of one increment.
    (perLe : per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)
    -- The bound on the base reward is below `2^64`.
    (fits : preset.baseRewardCeiling cap < 2 ^ 64)
    {index : ValidatorIndex} {validator : Validator}
    -- The registry holds `validator` at `index`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its effective balance is at most the largest cap.
    (capped : validator.effectiveBalance.toNat ≤ cap) :
    -- The base reward succeeds.
    ∃ base, getBaseReward state total index = .ok base ∧
      -- It is at most the bound.
      base.toNat ≤ preset.baseRewardCeiling cap := by
  have bound : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      per.toNat ≤ preset.baseRewardCeiling cap := by
    rw [UInt64.toNat_div]
    exact Nat.mul_le_mul (Nat.div_le_div_right capped) perLe
  refine ⟨validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT * per, ?_, ?_⟩
  · simp only [getBaseReward, getValidator, found, altair, ↓reduceIte, perOk, liftArith, divChecked,
      increment, mulChecked_of_lt (Nat.lt_of_le_of_lt bound fits), bind, Except.bind,
      Except.mapError]
  · rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fits)]
    exact bound

/-- The reward of one increment is the increment times the factor, over the root of the total.

It succeeds when the total is at least one positive increment. -/
theorem getBaseRewardPerIncrement_eq_div (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) :
    ∃ per, getBaseRewardPerIncrement preset total = .ok per ∧
      per.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        total.toNat.sqrt := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have root := toNat_integerSquareroot total
  have rootPos := Nat.sqrt_pos.mpr (Nat.lt_of_lt_of_le incPos (UInt64.le_iff_toNat_le.mp low))
  have nonzero : integerSquareroot total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  refine ⟨preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
    integerSquareroot total, ?_, ?_⟩
  · simp only [getBaseRewardPerIncrement, liftArith, mulChecked_of_lt fits, bind, Except.bind,
      divChecked, nonzero, ite_false, Except.mapError]
  · rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt fits, root]

/-- From Altair, the base reward of a validator under a cap is at most a product.

It is the whole increments of the cap times the reward of one increment. -/
theorem getBaseReward_le_mul (altair : .altair ≤ fork) {cap : Nat} {total per : Gwei}
    -- The increment is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The base reward per increment is `per`.
    (perOk : getBaseRewardPerIncrement preset total = .ok per)
    -- The whole increments of the cap times that reward fit in 64 bits.
    (fits : cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat < 2 ^ 64)
    {index : ValidatorIndex} {validator : Validator}
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its effective balance is at most `cap`.
    (capped : validator.effectiveBalance.toNat ≤ cap) :
    -- The base reward of the validator succeeds.
    ∃ base, getBaseReward state total index = .ok base ∧
      -- It is at most the whole increments of the cap times the reward per increment.
      base.toNat ≤ cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat := by
  have bound : (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      per.toNat ≤ cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right capped)
  refine ⟨validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT * per, ?_, ?_⟩
  · simp only [getBaseReward, getValidator, found, altair, ↓reduceIte, perOk, liftArith, divChecked,
      increment, mulChecked_of_lt (Nat.lt_of_le_of_lt bound fits), bind, Except.bind,
      Except.mapError]
  · rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fits)]
    exact bound

/-- The reward of one increment times the participating increments, bounded by the root.

Let `r = isqrt total`, with `r` positive.

The reward of one increment times `r` is at most `inc * factor`.

The participating increments times `inc` are at most `total + slack`.

Since `total < (r + 1)^2`, the total is at most `r * (r + 2)`.

So the product times `r` is at most `factor * (r + 2) * r + factor * slack`. -/
theorem per_mul_participating_le {inc factor total slack per part : Nat} (incPos : 0 < inc)
    (rootPos : 0 < total.sqrt) (perRoot : per * total.sqrt ≤ inc * factor)
    (partLe : part * inc ≤ total + slack) :
    per * part ≤ factor * (total.sqrt + 2) + factor * slack / total.sqrt := by
  have below : total < (total.sqrt + 1) * (total.sqrt + 1) := Nat.lt_succ_sqrt total
  set r := total.sqrt
  have square : (r + 1) * (r + 1) = r * (r + 2) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  -- The product times `r` times `inc` is at most `inc * factor * (total + slack)`.
  have scaled : per * part * r * inc ≤ factor * (r * (r + 2) + slack) * inc := by
    calc per * part * r * inc = (per * r) * (part * inc) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm part, ← Nat.mul_assoc]
      _ ≤ (inc * factor) * (total + slack) := Nat.mul_le_mul perRoot partLe
      _ ≤ (inc * factor) * (r * (r + 2) + slack) := Nat.mul_le_mul_left _ (by omega)
      _ = factor * (r * (r + 2) + slack) * inc := by rw [Nat.mul_comm inc, Nat.mul_right_comm]
  -- Cancel `inc`, then split off the multiple of `r`.
  have reduced : per * part * r ≤ factor * (r + 2) * r + factor * slack := by
    calc per * part * r ≤ factor * (r * (r + 2) + slack) :=
          Nat.le_of_mul_le_mul_right scaled incPos
      _ = factor * (r + 2) * r + factor * slack := by
          rw [Nat.mul_add, Nat.mul_comm r (r + 2), ← Nat.mul_assoc]
  have rest : (per * part - factor * (r + 2)) * r ≤ factor * slack := by
    rw [Nat.sub_mul]
    omega
  have := (Nat.le_div_iff_mul_le rootPos).mpr rest
  omega
/-- Adding an amount to a zero entry of the deltas succeeds. -/
theorem addDelta_exists_ok_of_zero {deltas : Array Gwei} {index : ValidatorIndex}
    (amount : Gwei) (inside : index.toNat < deltas.size)
    (zero : deltas.getD index.toNat 0 = 0) :
    ∃ result, addDelta deltas index amount = .ok result :=
  addDelta_exists_ok inside (by rw [zero, UInt64.toNat_zero, Nat.zero_add]; exact amount.toNat_lt)

/-- One step of the deltas of a flag succeeds at an index whose two entries are zero. -/
theorem addFlagDelta_exists_ok
    -- A flag, the marks of the participants, the total balance and two counts of increments.
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    -- The test for a leak succeeds.
    {leak : Bool} (leaking : isInInactivityLeak state = .ok leak)
    -- The active increments times `WEIGHT_DENOMINATOR` are below `2^64`.
    (active : activeIncrements.toNat * WEIGHT_DENOMINATOR.toNat < 2 ^ 64)
    -- The active increments are positive.
    (activePos : 0 < activeIncrements.toNat)
    -- The rewards, the penalties, an index and its base reward.
    {rewards penalties : Array Gwei} {index : ValidatorIndex} {base : Gwei}
    -- The base reward at `index` succeeds.
    (based : getBaseReward state total index = .ok base)
    -- The base reward times the weight of the flag is below `2^64`.
    (weighted : base.toNat * (participationFlagWeight fork flagIndex).toNat < 2 ^ 64)
    -- That product times the participating increments is below `2^64`.
    (fits : base.toNat * (participationFlagWeight fork flagIndex).toNat *
      participatingIncrements.toNat < 2 ^ 64)
    -- The index is inside the rewards.
    (insideRewards : index.toNat < rewards.size)
    -- The index is inside the penalties.
    (insidePenalties : index.toNat < penalties.size)
    -- Its reward entry is zero.
    (zeroRewards : rewards.getD index.toNat 0 = 0)
    -- Its penalty entry is zero.
    (zeroPenalties : penalties.getD index.toNat 0 = 0) :
    -- The step succeeds with some `next`.
    ∃ next, addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements { rewards, penalties } index = .ok next ∧
        -- It keeps the sizes of the two arrays.
        next.rewards.size = rewards.size ∧ next.penalties.size = penalties.size := by
  -- The base reward times the weight, and that times the participating increments, must fit.
  have weightOk := mulChecked_of_lt weighted
  have product : (base * (participationFlagWeight fork flagIndex)).toNat *
      participatingIncrements.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt weighted]
    exact fits
  have numeratorOk := mulChecked_of_lt product
  -- The active increments times the weight denominator must fit and be positive.
  have denominatorOk := mulChecked_of_lt active
  have nonzero : activeIncrements * WEIGHT_DENOMINATOR ≠ 0 := fun zero => by
    have := congrArg UInt64.toNat zero
    have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt active, UInt64.toNat_zero, denominator] at this
    omega
  obtain ⟨penalized, penalizedOk⟩ := addDelta_exists_ok_of_zero
    (base * (participationFlagWeight fork flagIndex) / WEIGHT_DENOMINATOR) insidePenalties
    zeroPenalties
  obtain ⟨rewarded, rewardedOk⟩ := addDelta_exists_ok_of_zero
    (base * (participationFlagWeight fork flagIndex) * participatingIncrements /
      (activeIncrements * WEIGHT_DENOMINATOR)) insideRewards zeroRewards
  simp only [addFlagDelta, based, leaking, liftAccessor, liftArith, weightOk, numeratorOk,
    denominatorOk, divChecked, nonzero, ite_false, Except.mapError, bind, Except.bind,
    rewardedOk, penalizedOk]
  split
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, addDelta_size rewardedOk, rfl⟩
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, addDelta_size penalizedOk⟩

/-- A product of two positive 64-bit integers that fits is not zero. -/
private theorem mul_ne_zero_of_lt {a b : UInt64} (left : a ≠ 0) (right : b ≠ 0)
    (fits : a.toNat * b.toNat < 2 ^ 64) : a * b ≠ 0 := fun zero => by
  have := congrArg UInt64.toNat zero
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits, UInt64.toNat_zero] at this
  rcases Nat.mul_eq_zero.mp this with first | second
  · exact left (UInt64.toNat_inj.mp (by simpa using first))
  · exact right (UInt64.toNat_inj.mp (by simpa using second))

/-- From Altair, one step of the inactivity penalties succeeds at an index with a zero entry. -/
private theorem addInactivityScorePenalty_exists_ok
    -- The fork is Altair or later.
    {config : Config} (altair : .altair ≤ fork)
    -- The marks of the target, the penalties, an index, its validator, its score and a bound.
    {targetMatched : Array Bool} {penalties : Array Gwei} {index : ValidatorIndex}
    {validator : Validator} {score : UInt64} {cap scoreBound : Nat}
    -- The validator is at `index`.
    (found : state.validators.data[index.toNat]? = some validator)
    -- Its effective balance is at most the largest cap.
    (capped : validator.effectiveBalance.toNat ≤ cap)
    -- Its score is at `index`.
    (read : (state.inactivityScores altair).data[index.toNat]? = some score)
    -- The score is at most the bound.
    (scored : score.toNat ≤ scoreBound)
    -- The largest cap times the bound is below `2^64`.
    (fits : cap * scoreBound < 2 ^ 64)
    -- The score bias times the inactivity penalty quotient is below `2^64`.
    (quotient : config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat < 2 ^ 64)
    -- The score bias is not 0.
    (biased : config.INACTIVITY_SCORE_BIAS ≠ 0)
    -- The inactivity penalty quotient is not 0.
    (positive : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0)
    -- The index is inside the penalties.
    (inside : index.toNat < penalties.size)
    -- Its penalty entry is zero.
    (zero : penalties.getD index.toNat 0 = 0) :
    -- The step succeeds with some `next`.
    ∃ next, addInactivityScorePenalty config state altair targetMatched penalties index =
      .ok next ∧
      -- It keeps the size of the penalties.
      next.size = penalties.size := by
  -- The largest cap times that bound must fit.
  have product : validator.effectiveBalance.toNat * score.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul capped scored) fits
  -- The score bias times the quotient must fit, and both must be positive.
  have nonzero := mul_ne_zero_of_lt biased positive quotient
  obtain ⟨penalized, penalizedOk⟩ := addDelta_exists_ok_of_zero
    (validator.effectiveBalance * score /
      (config.INACTIVITY_SCORE_BIAS * (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT))
    inside zero
  unfold addInactivityScorePenalty
  split
  · exact ⟨_, rfl, rfl⟩
  · simp only [getValidator, found, read, liftAccessor, liftArith, mulChecked_of_lt product,
      mulChecked_of_lt quotient, divChecked, nonzero, ite_false, Except.mapError, bind,
      Except.bind, penalizedOk]
    exact ⟨_, rfl, addDelta_size penalizedOk⟩

/-- Some deltas apply when each balance of the registry plus its reward fits in 64 bits.

Each validator must have a balance, a reward and a penalty.

The registry must have fewer than 2^64 validators. -/
theorem applyAllDeltas_exists_ok {rewards penalties : Array Gwei}
    (matched : BalancesMatch state) (small : state.validators.data.size < 2 ^ 64)
    (rewardSize : state.validators.data.size ≤ rewards.size)
    (penaltySize : state.validators.data.size ≤ penalties.size)
    (fits : ∀ i (inside : i < state.balances.data.size),
      state.balances.data[i].toNat + (rewards.getD i 0).toNat < 2 ^ 64) :
    ∃ after, applyAllDeltas state { rewards, penalties } = .ok after := by
  unfold applyAllDeltas BalancesMatch at *
  refine foldlM_exists_ok_of_distinct id (fun (last : BeaconState preset fork) i =>
      ∃ inside : i < last.balances.data.size, i < 2 ^ 64 ∧ i < rewards.size ∧
        i < penalties.size ∧ last.balances.data[i].toNat + (rewards.getD i 0).toNat < 2 ^ 64)
    (fun last i ⟨inside, lt, reward, penalty, fit⟩ => ?_) _ state
    (by simpa using List.nodup_range) ?_
  · intro i member
    have lt := List.mem_range.mp member
    exact ⟨by omega, by omega, by omega, by omega, fits i (by omega)⟩
  · refine ⟨_, applyDeltas_eq_ok_iff.mpr ⟨lt, reward, penalty, inside, fit, rfl⟩,
      fun j other ⟨insideJ, ltJ, rj, pj, fitJ⟩ => ?_⟩
    have ne : i ≠ j := fun same => other same.symm
    exact ⟨by simpa [BeaconState.putBalance] using insideJ, ltJ, rj, pj,
      by simpa [BeaconState.putBalance, Array.getElem_set, ne] using fitJ⟩

/-- A list of deltas applies in turn when each balance plus all its rewards fits in 64 bits. -/
private theorem foldlM_applyAllDeltas_exists_ok
    -- A bound on the balances.
    {cap : Nat} :
    -- For a list of pairs of rewards and penalties, and a state.
    ∀ (deltas : List RewardsAndPenalties) (state : BeaconState preset fork),
      -- There is one balance for each validator, and fewer than `2^64` validators.
      BalancesMatch state → state.validators.data.size < 2 ^ 64 →
      -- Each array of rewards and of penalties has one entry for each validator.
      (∀ delta ∈ deltas, delta.rewards.size = state.validators.data.size ∧
        delta.penalties.size = state.validators.data.size) →
      -- Each balance plus all its rewards is below `2^64`.
      (∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
        (deltas.map fun delta => (delta.rewards.getD i 0).toNat).sum < 2 ^ 64) →
      -- Each balance plus all its rewards is at most the bound.
      (∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
        (deltas.map fun delta => (delta.rewards.getD i 0).toNat).sum ≤ cap) →
      -- The deltas apply in turn, with some `after`.
      ∃ after, deltas.foldlM applyAllDeltas state = .ok after ∧
        -- Each balance after the deltas is at most the bound.
        ∀ balance ∈ after.balances.data, balance.toNat ≤ cap
  | [], state, _, _, _, _, bounded =>
    ⟨state, rfl, fun balance member => by
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
      simpa using bounded i inside⟩
  | { rewards, penalties } :: rest, state, matched, small, lengths, fits, bounded => by
    obtain ⟨rs, ps⟩ := lengths _ List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at fits bounded
    obtain ⟨middle, applied⟩ := applyAllDeltas_exists_ok (rewards := rewards)
      (penalties := penalties) matched small rs.ge ps.ge fun i inside => by
        have := fits i inside
        omega
    have sizes := sameSizes_applyAllDeltas applied
    have matchedMiddle := balancesMatch_of_sameSizes sizes matched
    have grown : ∀ i (old : i < state.balances.data.size) (new : i < middle.balances.data.size),
        middle.balances.data[i].toNat ≤ state.balances.data[i].toNat +
          (rewards.getD i 0).toNat := by
      intro i old new
      have inRegistry : i < state.validators.data.size := by
        unfold BalancesMatch at matched
        omega
      obtain ⟨balance, found, fit, raised⟩ := (applyAllDeltas_balances applied i).1 inRegistry
      have oldEq : state.balances.data[i] = balance :=
        Option.some.inj ((Array.getElem?_eq_getElem _).symm.trans found)
      have newEq : middle.balances.data[i] =
          saturatingSub (balance + rewards.getD i 0) (penalties.getD i 0) := by
        simpa [Array.getElem?_eq_getElem new] using raised
      rw [newEq, oldEq, toNat_saturatingSub, toNat_add_of_lt fit]
      omega
    have inside_of : ∀ i, i < middle.balances.data.size → i < state.balances.data.size := by
      intro i inside
      have := sizes.1
      unfold BalancesMatch at matched matchedMiddle
      omega
    obtain ⟨out, folded, outBounded⟩ := foldlM_applyAllDeltas_exists_ok (cap := cap) rest middle
      matchedMiddle (by rw [sizes.1]; exact small)
      (fun d mem => by rw [sizes.1]; exact lengths d (List.mem_cons_of_mem _ mem))
      (fun i inside => by
        have := fits i (inside_of i inside)
        have := grown i (inside_of i inside) inside
        omega)
      (fun i inside => by
        have := bounded i (inside_of i inside)
        have := grown i (inside_of i inside) inside
        omega)
    exact ⟨out, by rw [List.foldlM_cons, applied]; exact folded, outBounded⟩

/-- The whole increments of a budget are at least one, for a positive increment. -/
theorem one_le_budgetIncrements (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (budget : Nat) : 1 ≤ preset.budgetIncrements budget := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  exact Nat.div_pos (Nat.le_max_left _ _) incPos

/-- Under the bounds and for a positive increment, the ceiling on base rewards is below `2^64`. -/
theorem RewardsFit.baseRewardCeiling_lt {config : Config} {cap budget scoreBound : Nat}
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (fit : RewardsFit preset config cap budget scoreBound) :
    preset.baseRewardCeiling cap < 2 ^ 64 := by
  -- The source weight and the budget increments are positive, so the product bounds the ceiling.
  have numerator := fit.flagNumerator _ (List.getElem_mem (l := PARTICIPATION_FLAG_WEIGHTS)
    (n := 0) (by decide))
  have weight : 0 < PARTICIPATION_FLAG_WEIGHTS[0].toNat := by decide
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ weight)
    (Nat.le_mul_of_pos_right _ (one_le_budgetIncrements positive budget))) numerator

/-- An amount up to the budget or one increment has at most the whole increments of the budget. -/
theorem toNat_div_le_budgetIncrements {amount : Gwei} {budget : Nat}
    (bounded : amount.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget) :
    (amount / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ preset.budgetIncrements budget := by
  rw [UInt64.toNat_div]
  exact Nat.div_le_div_right bounded

/-- From PQ, the room the base reward curve needs at the current epoch.

The active stake is floored at one increment. -/
def BaseRewardRoom (state : BeaconState preset fork) : Prop :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (stakeEffectiveSum state (getCurrentEpoch state)) <
    2 ^ 64

/-- From PQ, the total of the base reward curve succeeds exactly when it has room.

It is then at least one increment.

The registry must stay within its limit, and its effective balances must fit 64 bits. -/
theorem getBaseRewardTotal_ok_iff_room {config : Config} (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64) :
    (∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) ↔ BaseRewardRoom state := by
  obtain ⟨stake, stakeOk, low, value⟩ := getTotalActiveStake_exists_ok within summed
  constructor
  · -- The stake is a 64-bit total, so it has room.
    intro _
    unfold BaseRewardRoom
    rw [← value]
    exact stake.toNat_lt
  · intro _
    exact ⟨stake, by simp only [getBaseRewardTotal, pq, ↓reduceIte, stakeOk], low⟩

/-- The effective balances plus the floor deficit of the active total give the room.

The stake is at most the effective balances. -/
theorem BaseRewardRoom.of_deficit
    (guard : effectiveBalanceSum state + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat -
      activeEffectiveSum state (getCurrentEpoch state)) < 2 ^ 64) :
    BaseRewardRoom state := by
  have stake := stakeEffectiveSum_le (state := state) (getCurrentEpoch state)
  have active : activeEffectiveSum state (getCurrentEpoch state) ≤ effectiveBalanceSum state := by
    rw [activeEffectiveSum, sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
    refine sum_map_le_sum_map fun j _ => ?_
    split <;> omega
  unfold BaseRewardRoom
  omega

/-- From Altair, a flag's participating balance at the previous epoch is bounded by the epoch now.

It is at most the active stake now, plus the stake that stops being active.

Each participant was active at the previous epoch, so it is active now or it leaves. -/
theorem sumMarked_participating_le (indexable : state.RegistryIndexable)
    (wellFormed : AttestingSetsWellFormed state) (altair : .altair ≤ fork) {flagIndex : UInt64}
    {indices : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices) :
    sumMarked state.validators.data (markIndices state.validators.data.size indices) ≤
      stakeEffectiveSum state (getCurrentEpoch state) + exitingStake state := by
  refine sumMarked_le_of_previous _ fun j inside marked => ?_
  simp only [getElem?_markIndices, inside, ↓reduceIte, Option.getD_some,
    List.any_eq_true] at marked
  obtain ⟨index, member, named⟩ := marked
  have at_ : index.toNat = j := by simpa using named
  have activeIndex := (mem_getUnslashedParticipatingIndices computed index member).1
  obtain ⟨validator, found, attesting⟩ :=
    (mem_getActiveValidatorIndices_of_indexable indexable wellFormed.inRange).mp activeIndex
  have same : state.validators.data[j] = validator := by
    subst at_
    exact Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans found)
  rw [same]
  exact isActiveValidator_of_isAttestingAtFork wellFormed.active found attesting

/-- Before PQ, a flag's participating balance at the previous epoch is bounded by the epoch now.

No attesting set is read. -/
theorem sumMarked_participating_le_of_lt (before : fork < .pq)
    (indexable : state.RegistryIndexable) (altair : .altair ≤ fork) {flagIndex : UInt64}
    {indices : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices) :
    sumMarked state.validators.data (markIndices state.validators.data.size indices) ≤
      stakeEffectiveSum state (getCurrentEpoch state) + exitingStake state :=
  sumMarked_participating_le indexable (AttestingSetsWellFormed.of_lt before state) altair computed

/-- From PQ, a flag's participating balance at the previous epoch is bounded by the curve total.

It is at most the total that the base reward reads, plus the stake that stops being active.

That total is the active stake, floored at one increment. -/
theorem participating_le_baseTotal_add_exitingStake {config : Config} (pq : .pq ≤ fork)
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    (wellFormed : AttestingSetsWellFormed state)
    (summed : effectiveBalanceSum state < 2 ^ 64) {flagIndex : UInt64}
    {indices : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices)
    {participating : Gwei} (participatingOk : getTotalBalance state indices = .ok participating)
    {baseTotal : Gwei} (baseTotalOk : getBaseRewardTotal config state = .ok baseTotal) :
    participating.toNat ≤ baseTotal.toNat + exitingStake state := by
  have marked := sumMarked_participating_le within.indexable wellFormed altair computed
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp participatingOk
  obtain ⟨stake, stakeOk, -, value⟩ := getTotalActiveStake_exists_ok within summed
  simp only [getBaseRewardTotal, pq, ↓reduceIte, stakeOk, Except.ok.injEq] at baseTotalOk
  subst baseTotalOk
  rw [value, UInt64.max_def]
  split
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    omega
  · omega

/-- On mainnet, a flag's numerator fits at 8192 ETH and a budget of 2^57 Gwei.

The stake that stops being active must be at most 2 * 10^16 Gwei.

The participating increments are at most the total plus that stake, and a weight is at most 26. -/
theorem flagNumerator_mainnet_pq {total exiting perIncrement participating weight : Nat}
    (low : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total) (high : total ≤ 2 ^ 57)
    (slack : exiting ≤ 2 * 10 ^ 16)
    (per : perIncrement ≤ Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat *
      Preset.mainnet.BASE_REWARD_FACTOR.toNat / total.sqrt)
    (part : participating * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total + exiting)
    (heavy : weight ≤ 26) :
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement * weight *
      participating < 2 ^ 64 := by
  -- The base reward is the whole increments of 8192 ETH, times the reward of one increment.
  --
  -- That reward times the square root of the total is at most the increment times 64.
  have inc : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat / 10 ^ 9 = 8192 := by decide
  rw [inc] at low per part
  rw [factor] at per
  rw [inc, cap]
  -- The square root of the total lies between those of one increment and of the budget.
  have rootLow : 31622 ≤ total.sqrt := by
    have := Nat.sqrt_le_sqrt low
    have root : (10 ^ 9 : Nat).sqrt = 31622 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    omega
  have rootHigh : total.sqrt ≤ 379625062 := by
    have := Nat.sqrt_le_sqrt high
    have root : (2 ^ 57 : Nat).sqrt = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    omega
  have below : total < (total.sqrt + 1) * (total.sqrt + 1) := Nat.lt_succ_sqrt total
  set r := total.sqrt
  have perRoot : perIncrement * r ≤ 10 ^ 9 * 64 :=
    Nat.le_trans (Nat.mul_le_mul_right _ per) (Nat.div_mul_le_self _ _)
  -- So the reward of one increment times the participating increments times the root is bounded.
  have product : perIncrement * participating * r * 10 ^ 9 ≤
      10 ^ 9 * 64 * ((r + 1) * (r + 1) + 2 * 10 ^ 16) := by
    calc perIncrement * participating * r * 10 ^ 9
        = (perIncrement * r) * (participating * 10 ^ 9) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm participating]
      _ ≤ (10 ^ 9 * 64) * (total + exiting) := Nat.mul_le_mul perRoot part
      _ ≤ 10 ^ 9 * 64 * ((r + 1) * (r + 1) + 2 * 10 ^ 16) := by
        apply Nat.mul_le_mul_left; omega
  have reduced : perIncrement * participating * r ≤ 64 * ((r + 1) * (r + 1) + 2 * 10 ^ 16) := by
    have := Nat.le_of_mul_le_mul_right
      (by calc perIncrement * participating * r * 10 ^ 9 ≤ _ := product
            _ = 64 * ((r + 1) * (r + 1) + 2 * 10 ^ 16) * 10 ^ 9 := by
              rw [Nat.mul_comm (10 ^ 9) 64, Nat.mul_assoc, Nat.mul_comm (10 ^ 9),
                Nat.mul_assoc]) (by decide)
    exact this
  have small : perIncrement * participating ≤ 41 * 10 ^ 12 := by
    refine Nat.le_of_not_lt fun over => ?_
    have grown : (41 * 10 ^ 12 + 1) * r ≤ perIncrement * participating * r :=
      Nat.mul_le_mul_right _ over
    have square : (r + 1) * (r + 1) ≤ (r + 1) * 379625063 := Nat.mul_le_mul_left _ (by omega)
    omega
  calc 8192 * perIncrement * weight * participating
      = 8192 * weight * (perIncrement * participating) := by
        rw [Nat.mul_assoc 8192 weight, Nat.mul_assoc 8192 perIncrement, Nat.mul_assoc,
          Nat.mul_assoc, Nat.mul_left_comm weight]
    _ ≤ 8192 * 26 * (41 * 10 ^ 12) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ heavy) small
    _ < 2 ^ 64 := by decide

/-- From Altair, the deltas of a flag succeed under bounds. -/
private theorem getFlagIndexDeltas_exists_ok
    -- A cap, a budget and a bound on the scores.
    {config : Config} {cap budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The increment is not 0.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFitBase preset config cap budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- The finalized epoch is at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- From PQ each member of an attesting set is a position of the registry.
    (inRange : AttestingSetsInRange state)
    -- From PQ the state holds the attesting set of the previous epoch.
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    -- The balance that the flag rewards read is `total`.
    {total : Gwei} (totalOk : flagRewardBalance state = .ok total)
    -- It is at least one increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- It is at most the budget or one increment.
    (high : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget)
    -- The total of the base reward curve is `baseTotal`.
    {baseTotal : Gwei} (baseTotalOk : getBaseRewardTotal config state = .ok baseTotal)
    -- Each base reward of the registry succeeds, at most the bound on base rewards.
    (baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state baseTotal index = .ok base ∧
        base.toNat ≤ preset.baseRewardCeiling cap)
    -- A flag.
    (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    (weighted : preset.baseRewardCeiling cap * (participationFlagWeight fork flagIndex).toNat < 2 ^ 64)
    (numerator : ∀ {indices : List ValidatorIndex} {participating : Gwei},
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
        (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok participating →
      participating.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget →
      ∀ (index : ValidatorIndex) (base : Gwei), index.toNat < state.validators.data.size →
        getBaseReward state baseTotal index = .ok base →
        base.toNat * (participationFlagWeight fork flagIndex).toNat *
          (participating / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64) :
    -- The deltas of the flag succeed.
    ∃ deltas, getFlagIndexDeltas config state altair flagIndex = .ok deltas := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  obtain ⟨participating, participatingOk, inside⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair flagIndex.val.toUInt64 (flagIndex_lt_eight flagIndex) (Or.inl rfl) sized inRange
    previousHeld
  obtain ⟨participatingBalance, balanceOk, balanceLe⟩ :=
    getTotalBalance_exists_ok inside (Nat.lt_of_le_of_lt summed budgetLt)
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within previousHeld
  have distinct := (getEligibleValidatorIndices_ok eligibleOk).1
  have eligibleLt := getEligibleValidatorIndices_lt within eligibleOk
  have leakOk := isInInactivityLeak_eq_ok finalized
  -- The balance that sets the flag is at most the budget or one increment.
  have participatingMax : participatingBalance.toNat ≤
      max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by omega
  -- The active increments are at most those of the budget.
  have activeLe : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.budgetIncrements budget := toNat_div_le_budgetIncrements high
  have activePos : 0 < (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_pos (UInt64.le_iff_toNat_le.mp low) incPos
  have activeFits : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      WEIGHT_DENOMINATOR.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ activeLe) fit.activeIncrements
  obtain ⟨deltas, folded⟩ := foldlM_exists_ok_of_distinct UInt64.toNat
    (fun (deltas : RewardsAndPenalties) (index : ValidatorIndex) =>
      index.toNat < state.validators.data.size ∧ index.toNat < deltas.rewards.size ∧
        index.toNat < deltas.penalties.size ∧ deltas.rewards.getD index.toNat 0 = 0 ∧
          deltas.penalties.getD index.toNat 0 = 0)
    (step := addFlagDelta state flagIndex
      (markIndices state.validators.data.size participating) baseTotal
      (participatingBalance / preset.EFFECTIVE_BALANCE_INCREMENT)
      (total / preset.EFFECTIVE_BALANCE_INCREMENT))
    (fun ⟨rewards, penalties⟩ index ⟨lt, insideRewards, insidePenalties, zeroRewards,
        zeroPenalties⟩ => by
      obtain ⟨base, based, baseLe⟩ := baseOk index lt
      have fits := numerator participatingOk balanceOk participatingMax index base lt based
      have weighted : base.toNat * (participationFlagWeight fork flagIndex).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ baseLe) weighted
      obtain ⟨next, stepped, sizeRewards, sizePenalties⟩ := addFlagDelta_exists_ok
        (participated := markIndices state.validators.data.size participating) leakOk
        activeFits activePos based weighted fits insideRewards insidePenalties zeroRewards
        zeroPenalties
      refine ⟨next, stepped, fun other ne ⟨lt', insideRewards', insidePenalties', zeroRewards',
        zeroPenalties'⟩ => ?_⟩
      have kept := addFlagDelta_getD_of_ne stepped ne
      simp only [Prod.mk.injEq] at kept
      exact ⟨lt', by rw [sizeRewards]; exact insideRewards',
        by rw [sizePenalties]; exact insidePenalties', kept.1.trans zeroRewards',
        kept.2.trans zeroPenalties'⟩)
    eligible
      { rewards := Array.replicate state.validators.data.size 0
        penalties := Array.replicate state.validators.data.size 0 }
      distinct
    (fun index member => by
      have lt := eligibleLt index member
      exact ⟨lt, by simpa using lt, by simpa using lt, replicate_getD_zero _ _,
        replicate_getD_zero _ _⟩)
  -- Each read succeeds, and the increment is not zero, so both divisions do too.
  refine ⟨deltas, ?_⟩
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    divChecked_ok_iff_div_eq]
  exact ⟨participating, participatingOk, participatingBalance, balanceOk, baseTotal, baseTotalOk,
    _, ⟨positive, rfl⟩, total, totalOk, _, ⟨positive, rfl⟩, eligible, eligibleOk, folded⟩

/-- A quotient by a positive multiple of a divisor, times that divisor, is at most the dividend. -/
private theorem div_mul_mul_le {dividend factor divisor bound : Nat} (pos : 0 < factor)
    (le : dividend ≤ bound) : dividend / (factor * divisor) * divisor ≤ bound := by
  have scaled := Nat.div_mul_le_self dividend (factor * divisor)
  have grow := Nat.mul_le_mul_left (dividend / (factor * divisor))
    (Nat.le_mul_of_pos_left divisor pos)
  omega

/-- From Altair, each reward of a flag times the weight denominator is at most a bound. -/
private theorem getFlagIndexDeltas_reward_le
    -- A budget and a bound on the scores.
    {config : Config} {cap budget scoreBound : Nat}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The increment is not 0.
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFitBase preset config cap budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state)
    (inRange : AttestingSetsInRange state)
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    -- The total active balance is `total`.
    {total : Gwei} (totalOk : flagRewardBalance state = .ok total)
    -- It is at least one increment.
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total)
    -- The total of the base reward curve is `baseTotal`.
    {baseTotal : Gwei} (baseTotalOk : getBaseRewardTotal config state = .ok baseTotal)
    -- Each base reward of the registry succeeds, at most the bound on base rewards.
    (baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state baseTotal index = .ok base ∧
        base.toNat ≤ preset.baseRewardCeiling cap)
    -- The value `flagIndex` is a flag, and `rewards` and `penalties` are arrays of Gwei.
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties })
    -- A position of the registry.
    (j : Nat) (inside : j < state.validators.data.size) :
    -- The reward times the denominator is at most the base bound times the weight and increments.
    (rewards.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤ preset.baseRewardCeiling cap *
      (participationFlagWeight fork flagIndex).toNat * preset.budgetIncrements budget := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  obtain ⟨participating, participatingBalance, total', baseTotal', participatingOk, balanceOk,
    totalOk', baseTotalOk', entries⟩ := getFlagIndexDeltas_getD within.indexable computed
  obtain rfl : total = total' := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain rfl : baseTotal = baseTotal' := Except.ok.inj (baseTotalOk.symm.trans baseTotalOk')
  obtain ⟨participating', participatingOk', inside'⟩ := getUnslashedParticipatingIndices_exists_ok
    within altair flagIndex.val.toUInt64 (flagIndex_lt_eight flagIndex) (Or.inl rfl) sized inRange
    previousHeld
  obtain rfl : participating = participating' :=
    Except.ok.inj (participatingOk.symm.trans participatingOk')
  obtain ⟨participatingBalance', balanceOk', balanceLe⟩ :=
    getTotalBalance_exists_ok inside' (Nat.lt_of_le_of_lt summed budgetLt)
  obtain rfl : participatingBalance = participatingBalance' :=
    Except.ok.inj (balanceOk.symm.trans balanceOk')
  have participatingLe : participatingBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      preset.budgetIncrements budget := Nat.div_le_div_right (by omega)
  have activePos : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp low) incPos
  obtain ⟨eligible, -, notEligible, isEligible⟩ := entries j inside
  cases eligible
  · rw [(notEligible rfl).1]
    simp
  · obtain ⟨base, based, present, absent⟩ := isEligible rfl
    obtain ⟨base', based', baseLe⟩ := baseOk j.toUInt64
      (by rw [toNat_toUInt64_of_lt within inside]; exact inside)
    obtain rfl : base = base' := Except.ok.inj (based.symm.trans based')
    by_cases member : j.toUInt64 ∈ participating
    · obtain ⟨leak, -, value, -⟩ := present member
      rw [value]
      split
      · simp
      · exact div_mul_mul_le activePos
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ baseLe) participatingLe)
    · rw [(absent member).1]
      simp

/-- From Altair, the inactivity deltas succeed under bounds. -/
private theorem getInactivityPenaltyDeltas_exists_ok
    -- A budget and a bound on the scores.
    {config : Config}
    {cap budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The divisors of the preset are positive.
    (positive : preset.DivisorsPositive)
    -- The score bias is not 0.
    (biased : config.INACTIVITY_SCORE_BIAS ≠ 0)
    -- The bounds make the rewards fit in 64 bits.
    (fit : RewardsFitBase preset config cap budget scoreBound)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- Each effective balance is at most the largest cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ cap)
    -- Each score is at most the score bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    -- The list of scores has one entry for each validator.
    (scoresMatch : InactivityScoresMatch state)
    -- Each list of flags has one entry for each validator.
    (sized : ParticipationMatches state)
    (inRange : AttestingSetsInRange state)
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state)) :
    -- The inactivity deltas succeed.
    ∃ deltas, getInactivityPenaltyDeltas config state = .ok deltas := by
  have quotientPos : (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0 :=
    positive.inactivityQuotient
  obtain ⟨matching, matchingOk, -⟩ := getUnslashedParticipatingIndices_exists_ok within altair
    TIMELY_TARGET_FLAG_INDEX (by decide) (Or.inl rfl) sized inRange
    previousHeld
  obtain ⟨eligible, eligibleOk⟩ := getEligibleValidatorIndices_exists_ok within previousHeld
  have distinct := (getEligibleValidatorIndices_ok eligibleOk).1
  have eligibleLt := getEligibleValidatorIndices_lt within eligibleOk
  obtain ⟨penalties, folded⟩ := foldlM_exists_ok_of_distinct UInt64.toNat
    (fun (last : Array Gwei) (index : ValidatorIndex) =>
      index.toNat < state.validators.data.size ∧ index.toNat < last.size ∧
        last.getD index.toNat 0 = 0)
    (step := addInactivityScorePenalty config state altair
      (markIndices state.validators.data.size matching))
    (fun last index ⟨lt, insideLast, zero⟩ => by
      have scoreInside : index.toNat < (state.inactivityScores altair).data.size := by
        rw [scoresMatch altair]
        exact lt
      obtain ⟨next, stepped, size⟩ := addInactivityScorePenalty_exists_ok altair
        (targetMatched := markIndices state.validators.data.size matching)
        (Array.getElem?_eq_getElem lt) (capped _ (Array.getElem_mem lt))
        (Array.getElem?_eq_getElem scoreInside) (scored _ (Array.getElem_mem scoreInside))
        fit.scorePenalty (fit.penaltyQuotient fork) biased quotientPos insideLast zero
      refine ⟨next, stepped, fun other ne ⟨lt', inside', zero'⟩ => ⟨lt', ?_, ?_⟩⟩
      · rw [size]
        exact inside'
      · rw [addInactivityScorePenalty_getD_of_ne stepped ne]
        exact zero')
    eligible (Array.replicate state.validators.data.size 0) distinct
    (fun index member => by
      have lt := eligibleLt index member
      exact ⟨lt, by simpa using lt, replicate_getD_zero _ _⟩)
  refine ⟨{ rewards := Array.replicate state.validators.data.size 0, penalties }, ?_⟩
  simp only [getInactivityPenaltyDeltas, altair, ↓reduceDIte, liftAccessor, matchingOk,
    eligibleOk, Except.mapError, bind, Except.bind, folded]
  rfl

/-- The weights of the flags, read in order of their indices, are the list of weights. -/
private theorem map_flag_weights :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) = PARTICIPATION_FLAG_WEIGHTS.map (·.toNat) := by
  decide

private theorem pq_flag_weights (pq : .pq ≤ fork) :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun i =>
      (participationFlagWeight fork i).toNat).sum = 56 := by
  simp only [participationFlagWeight, pq, ↓reduceIte]
  decide

private theorem fork_weight_le (i : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    (participationFlagWeight fork i).toNat ≤ 26 := by
  revert i
  cases fork <;> decide

private theorem weightedCeiling {b : Nat} (old : b * 26 < 2 ^ 64)
    (late : .pq ≤ fork → b * 26 < 2 ^ 38 * 64) (i : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    b * (participationFlagWeight fork i).toNat < 2 ^ 64 := by
  by_cases pq : .pq ≤ fork
  · exact (Nat.mul_le_mul_left b (fork_weight_le i)).trans_lt ((late pq).trans (by decide))
  · simpa [participationFlagWeight, pq] using (Nat.mul_le_mul_left b (flag_weight_le i)).trans_lt old

/-- PQ `get_flag_index_deltas` (6a1619b43) checks the product before division.
The rate comes from current stake while the participating increments come from the previous set. -/
def PqFlagNumeratorFits (config : Config) (state : BeaconState preset fork) (cap : Nat) : Prop :=
  ∀ (total per : Gwei), getBaseRewardTotal config state = .ok total →
    getBaseRewardPerIncrement preset total = .ok per → ∀ (altair : .altair ≤ fork) (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) indices p,
    getUnslashedParticipatingIndices state altair flag.val.toUInt64 (getPreviousEpoch state) = .ok indices →
    getTotalBalance state indices = .ok p →
    cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat * (participationFlagWeight fork flag).toNat *
      (p / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64

/-- At the cached PQ epoch end the 13 ETH floor bounds every checked numerator, up to weight 26.

The registry budget bounds the flag balance even when its signers have since exited. -/
theorem PqFlagNumeratorFits.of_mainnet_floor {s : BeaconState Preset.mainnet fork} {cap : Nat}
    (capped : cap ≤ 8192 * 10 ^ 9) (budget : effectiveBalanceSum s ≤ 2 ^ 57)
    (floor : ∀ t, getBaseRewardTotal Config.mainnet s = .ok t → 13 * 10 ^ 9 ≤ t.toNat) :
    PqFlagNumeratorFits Config.mainnet s cap := by
  intro total per based rated _ flag indices p _ weighed
  have low := floor total based
  have inc : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT ≤ total := by
    change 1000000000 ≤ total.toNat
    omega
  obtain ⟨_, rate, exactRate⟩ := getBaseRewardPerIncrement_eq_div (by decide) (by decide) inc
  cases Except.ok.inj (rate.symm.trans rated)
  obtain ⟨_, read, amount⟩ := getTotalBalance_exists_ok (getTotalBalance_ok_iff.mp weighed).1
    (budget.trans_lt (by decide : 2 ^ 57 < 2 ^ 64))
  cases Except.ok.inj (read.symm.trans weighed)
  rw [exactRate, UInt64.toNat_div]
  apply Nat.lt_of_le_of_lt (flagNumerator_le_pqEpochEnd_mainnet low (Nat.div_le_div_right capped)
    (fork_weight_le flag) (Nat.div_le_div_right (amount.trans (max_le (by decide) budget)))) (by decide)

/-- From Altair, the rewards and penalties succeed under bounds on the state and the scores.

The numerator of each flag is a hypothesis on the participating balance that the flag reads.

`processRewardsAndPenalties_total` bounds it by the budget, and `_of_root` by the root. -/
private theorem processRewardsAndPenalties_total_core
    -- A cap, a budget and a bound on the scores.
    {config : Config} {cap budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The divisors of the preset must be positive.
    (positive : preset.DivisorsPositive)
    -- The divisors of the configuration must be positive.
    (configPositive : config.DivisorsPositive)
    -- The bounds must make the rewards fit in 64 bits.
    (fit : RewardsFitBase preset config cap budget scoreBound)
    -- The registry must stay within its limit.
    (within : state.RegistryWithinLimit)
    -- There must be one balance for each validator.
    (matched : BalancesMatch state)
    -- From PQ the attesting sets must be well formed.
    (wellFormed : AttestingSetsWellFormed state)
    -- From PQ the state must hold the attesting set of the current epoch.
    (held : AttestingSetHeld state (getCurrentEpoch state))
    -- From PQ it must hold that of the previous epoch.
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    -- Each effective balance must be at most the largest cap, as the cap of its validator is.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ cap)
    -- The sum of the effective balances must be at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each balance must be at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score must be at most the score bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    -- The finalized epoch must be at most the previous epoch, so that the test for a leak succeeds.
    (finalized : FinalizedSettled state)
    -- The list of scores must have one entry for each validator.
    (scoresMatch : InactivityScoresMatch state)
    -- Each list of flags must have one entry for each validator.
    (sized : ParticipationMatches state)
    -- From PQ the base reward reads the active total, floored at one increment, plus the reserve.
    --
    -- That sum must fit, exactly when the read of the total succeeds.
    (pqRoom : .pq ≤ fork → BaseRewardRoom state)
    -- From PQ the orbit scaling needs a scale bound `C ≤ scale * K` and room.
    (scale : Nat)
    (orbit : ∀ pq : .pq ≤ fork, OrbitScaleFit state pq scale)
    (pqFit : .pq ≤ fork → preset.baseRewardCeiling cap * 26 < 2 ^ 38 * 64 ∧
      preset.rewardsCeilingPq budget scale cap < 2 ^ 64)
    (ceilingWeighted : ∀ i, preset.baseRewardCeiling cap * (participationFlagWeight fork i).toNat < 2 ^ 64)
    (numerator : ∀ (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length)
      {indices : List ValidatorIndex} {participating baseTotal per : Gwei},
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
        (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok participating →
      participating.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget →
      getBaseRewardTotal config state = .ok baseTotal →
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ baseTotal →
      getBaseRewardPerIncrement preset baseTotal = .ok per →
      cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat *
          (participationFlagWeight fork flagIndex).toNat *
        (participating / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64) :
    -- The rewards and penalties succeed with some `after`.
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      -- Each balance is then at most the ceiling on the balances after the rewards.
      ∀ balance ∈ after.balances.data, balance.toNat ≤
        if .pq ≤ fork then preset.rewardsCeilingPq budget scale cap
        else preset.rewardsCeiling budget cap := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · refine ⟨state, processRewardsAndPenalties_genesis config genesis, fun balance member => ?_⟩
    have := funded balance member
    have : budget ≤ preset.rewardsCeiling budget cap := Nat.le_add_right _ _
    have := preset.rewardsCeiling_le_rewardsCeilingPq budget scale cap
    split <;> omega
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  -- PQ get_flag_index_deltas reads the previous attesting set for its denominator (6a1619b43).
  obtain ⟨total, totalOk, low, high⟩ : ∃ total, flagRewardBalance state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
    by_cases pq : .pq ≤ fork
    · obtain ⟨total, read, high⟩ := getTotalBalance_exists_ok (indices :=
          getActiveValidatorIndices state (getPreviousEpoch state))
        (fun _ member => lt_size_of_mem_getActiveValidatorIndices wellFormed.inRange member)
        (summed.trans_lt budgetLt)
      refine ⟨total, by simpa [flagRewardBalance, pq, bind, Except.bind, getActiveValidatorIndicesChecked_of_within within previousHeld] using read,
        ?_, high.trans (max_le_max_left _ summed)⟩
      rw [UInt64.le_iff_toNat_le, (getTotalBalance_ok_iff_stake.mp read).2.2]
      exact le_max_left _ _
    · obtain ⟨total, read, low, high⟩ := getTotalActiveBalance_exists_ok within (summed.trans_lt budgetLt)
        wellFormed.inRange held
      refine ⟨total, by simpa [flagRewardBalance, pq] using read, low, ?_⟩
      rcases high with rfl | high <;> omega
  -- The base reward reads a total of at least one increment, from PQ with the reserve.
  obtain ⟨baseTotal, baseTotalOk, baseLow⟩ : ∃ baseTotal,
      getBaseRewardTotal config state = .ok baseTotal ∧
        preset.EFFECTIVE_BALANCE_INCREMENT ≤ baseTotal := by
    by_cases pq : Fork.pq ≤ fork
    · exact (getBaseRewardTotal_ok_iff_room pq within
        (Nat.lt_of_le_of_lt summed budgetLt)).mpr (pqRoom pq)
    · obtain ⟨baseTotal, ok, low, -⟩ := getBaseRewardTotal_le_of_lt_pq (Nat.lt_of_not_le pq)
        within (Nat.lt_of_le_of_lt summed budgetLt)
      exact ⟨baseTotal, ok, low⟩
  obtain ⟨per, perOk, perLe⟩ :=
    getBaseRewardPerIncrement_le positive.increment fit.perIncrement baseLow
  -- The bound on base rewards fits, since it fits times the target weight.
  have pos : 0 < (participationFlagWeight fork ⟨0, by decide⟩).toNat := by cases fork <;> decide
  have ceilingLt := (Nat.le_mul_of_pos_right _ pos).trans_lt (ceilingWeighted ⟨0, by decide⟩)
  have largest := capped
  -- Each base reward is at most the whole increments of the cap times the reward of one increment.
  have perCeiling : cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat ≤
      preset.baseRewardCeiling cap := Nat.mul_le_mul_left _ perLe
  have baseOkMul : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state baseTotal index = .ok base ∧
        base.toNat ≤ cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat := fun index lt =>
    getBaseReward_le_mul altair positive.increment perOk
      (Nat.lt_of_le_of_lt perCeiling ceilingLt) (Array.getElem?_eq_getElem lt)
      (largest _ (Array.getElem_mem lt))
  have baseOk : ∀ index : ValidatorIndex, index.toNat < state.validators.data.size →
      ∃ base, getBaseReward state baseTotal index = .ok base ∧
        base.toNat ≤ preset.baseRewardCeiling cap := fun index lt =>
    getBaseReward_le altair positive.increment perOk perLe ceilingLt (Array.getElem?_eq_getElem lt)
      (largest _ (Array.getElem_mem lt))
  -- Each delta is added once to a zero entry, since each eligible index comes once.
  obtain ⟨flagDeltas, flagOk⟩ := mapM_exists_ok (f := getFlagIndexDeltas config state altair)
    (xs := List.finRange PARTICIPATION_FLAG_WEIGHTS.length) fun flagIndex _ =>
      getFlagIndexDeltas_exists_ok altair positive.increment fit within summed finalized sized
        wellFormed.inRange previousHeld totalOk low high baseTotalOk baseOk flagIndex
        (ceilingWeighted flagIndex) fun computed balanceOk participatingMax index base lt based => by
          obtain ⟨base', based', le⟩ := baseOkMul index lt
          obtain rfl : base = base' := Except.ok.inj (based.symm.trans based')
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))
            (numerator flagIndex computed balanceOk participatingMax baseTotalOk baseLow perOk)
  obtain ⟨inactivity, inactivityOk⟩ :=
    getInactivityPenaltyDeltas_exists_ok altair positive configPositive.scoreBias fit within largest
      scored scoresMatch sized wellFormed.inRange previousHeld
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt within preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  by_cases pq : Fork.pq ≤ fork
  · -- From PQ the orbit's flag deltas are scaled by `C / K` before they apply.
    have scaleFit := orbit pq
    obtain ⟨room, ceilingFit⟩ := pqFit pq
    obtain ⟨set, read⟩ := previousHeld pq
    have baseLe : ∀ {baseTotal' base : Gwei} {index : ValidatorIndex},
        index.toNat < state.validators.data.size →
        getBaseRewardTotal config state = .ok baseTotal' →
        getBaseReward state baseTotal' index = .ok base →
        base.toNat ≤ preset.baseRewardCeiling cap := fun lt totalOk' based => by
      obtain rfl : baseTotal = _ := Except.ok.inj (baseTotalOk.symm.trans totalOk')
      obtain ⟨base', based', le⟩ := baseOk _ lt
      obtain rfl : _ = base' := Except.ok.inj (based.symm.trans based')
      exact le
    -- Each raw delta of a flag is within its weighted base reward, which fits `2^38`.
    have raw : ∀ (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) (d : RewardsAndPenalties),
        getFlagIndexDeltas config state altair flagIndex = .ok d →
        (d.rewards.size = state.validators.data.size ∧
          d.penalties.size = state.validators.data.size) ∧
        ∀ j < state.validators.data.size,
          (d.rewards.getD j 0).toNat * 64 ≤
              preset.baseRewardCeiling cap * (participationFlagWeight fork flagIndex).toNat ∧
            (d.rewards.getD j 0).toNat * 64 < 2 ^ 38 * 64 ∧
              (d.penalties.getD j 0).toNat * 64 < 2 ^ 38 * 64 :=
      fun flagIndex ⟨rewards, penalties⟩ computed => by
        refine ⟨getFlagIndexDeltas_size computed, fun j lt => ?_⟩
        have bounds := getFlagIndexDeltas_le_of_measured within (fun early => (Nat.not_lt_of_ge pq early).elim) baseLe computed j lt
        have weight := Nat.mul_le_mul_left (preset.baseRewardCeiling cap) (fork_weight_le (fork := fork) flagIndex)
        have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
        rw [denominator] at bounds
        exact ⟨bounds.1, (bounds.1.trans weight).trans_lt room,
          (bounds.2.trans weight).trans_lt room⟩
    -- So each flag's deltas scale, entry by entry.
    let scaled : RewardsAndPenalties → RewardsAndPenalties := fun d =>
      { rewards := set.scaledAtUnslashed state d.rewards
        penalties := set.scaledAtUnslashed state d.penalties }
    have scaledOk : flagDeltas.mapM (scaleOrbitDeltas state pq) = .ok (flagDeltas.map scaled) :=
      mapM_eq_ok_map fun d member => by
        obtain ⟨flagIndex, -, computed⟩ := mapM_ok_mem flagOk d member
        obtain ⟨sizes, bound⟩ := raw flagIndex d computed
        exact scaleOrbitDeltas_flag_ok pq wellFormed scaleFit read sizes
          fun j lt => ⟨(bound j lt).2.1, (bound j lt).2.2⟩
    -- A balance rises by at most the scaled rewards of the three flags.
    have ceiled : ∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
        ((flagDeltas.map scaled ++ [inactivity]).map
          fun delta => (delta.rewards.getD i 0).toNat).sum ≤
            preset.rewardsCeilingPq budget scale cap :=
      fun i inside => by
        have inRegistry : i < state.validators.data.size := by
          unfold BalancesMatch at matched
          omega
        have rewards := sum_map_le_sum_map_of_mapM_ok
          (value := fun delta : RewardsAndPenalties =>
            ((scaled delta).rewards.getD i 0).toNat * WEIGHT_DENOMINATOR.toNat)
          (bound := fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
            preset.baseRewardCeiling cap * (participationFlagWeight fork flagIndex).toNat *
              max (preset.budgetIncrements budget) scale)
          (fun flagIndex d computed => by
            obtain ⟨sizes, bound⟩ := raw flagIndex d computed
            have old := getFlagIndexDeltas_reward_le (rewards := d.rewards)
              (penalties := d.penalties) positive.increment fit within summed sized
              wellFormed.inRange previousHeld totalOk
              low baseTotalOk baseOk computed i inRegistry
            have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
            rw [denominator] at old ⊢
            have entry := scaledAtUnslashed_getD_le scaleFit read (sizes.1 ▸ inRegistry)
              (bound i inRegistry).1 old (by have := (bound i inRegistry).2.1; omega)
            refine entry.trans (Nat.max_le.mpr ⟨?_, ?_⟩)
            · exact Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
            · exact Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
          flagOk
        rw [sum_map_mul_right (fun delta : RewardsAndPenalties =>
            ((scaled delta).rewards.getD i 0).toNat),
          sum_map_mul_right (fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
            preset.baseRewardCeiling cap * (participationFlagWeight fork flagIndex).toNat),
          sum_map_mul_left (preset.baseRewardCeiling cap)
            (fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
              (participationFlagWeight fork flagIndex).toNat), pq_flag_weights pq] at rewards
        have balance := funded _ (Array.getElem_mem inside)
        have inactive := getInactivityPenaltyDeltas_rewards inactivityOk i
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, inactive, UInt64.toNat_zero, List.map_map, Function.comp_def]
        have quotient := (Nat.le_div_iff_mul_le (by decide : 0 < WEIGHT_DENOMINATOR.toNat)).mpr
          rewards
        unfold Preset.rewardsCeilingPq
        omega
    obtain ⟨after, applied, afterBounded⟩ := foldlM_applyAllDeltas_exists_ok
      (cap := preset.rewardsCeilingPq budget scale cap)
      (flagDeltas.map scaled ++ [inactivity])
      state matched small (fun d mem => by
        -- The scaling keeps the size of each array.
        rcases List.mem_append.mp mem with flag | inactive
        · obtain ⟨raw', member, rfl⟩ := List.mem_map.mp flag
          obtain ⟨flagIndex, -, computed⟩ := mapM_ok_mem flagOk raw' member
          obtain ⟨sizes, -⟩ := raw flagIndex raw' computed
          simpa only [scaled, AttestingSet.scaledAtUnslashed, Array.size_mapIdx] using sizes
        · obtain rfl := List.mem_singleton.mp inactive
          exact getInactivityPenaltyDeltas_size inactivityOk)
      (fun i inside => Nat.lt_of_le_of_lt (ceiled i inside) ceilingFit)
      ceiled
    refine ⟨after, ?_, fun balance member => by
      simp only [pq, ↓reduceIte]
      exact afterBounded balance member⟩
    simp only [processRewardsAndPenalties, genesis, altair, pq, ↓reduceIte, ↓reduceDIte, flagOk,
      scaledOk, inactivityOk, bind, Except.bind]
    exact applied
  -- A balance rises by at most the rewards of the three flags, which the budget leaves room for.
  have ceiled : ∀ i (inside : i < state.balances.data.size), state.balances.data[i].toNat +
      ((flagDeltas ++ [inactivity]).map
        fun delta => (delta.rewards.getD i 0).toNat).sum ≤ preset.rewardsCeiling budget cap :=
    fun i inside => by
      have inRegistry : i < state.validators.data.size := by
        unfold BalancesMatch at matched
        omega
      have rewards := sum_map_le_sum_map_of_mapM_ok
        (value := fun delta : RewardsAndPenalties =>
          (delta.rewards.getD i 0).toNat * WEIGHT_DENOMINATOR.toNat)
        (bound := fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
          preset.baseRewardCeiling cap * (participationFlagWeight fork flagIndex).toNat *
            preset.budgetIncrements budget)
        (fun flagIndex ⟨rewards, penalties⟩ computed =>
          getFlagIndexDeltas_reward_le positive.increment fit within summed sized
            wellFormed.inRange previousHeld totalOk low baseTotalOk baseOk computed i inRegistry)
          flagOk
      rw [sum_map_mul_right (fun delta : RewardsAndPenalties => (delta.rewards.getD i 0).toNat),
        sum_map_mul_right (fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
          preset.baseRewardCeiling cap * (participationFlagWeight fork flagIndex).toNat),
        sum_map_mul_left (preset.baseRewardCeiling cap)
          (fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
            (participationFlagWeight fork flagIndex).toNat)] at rewards
      simp only [participationFlagWeight, pq, ↓reduceIte, map_flag_weights] at rewards
      have balance := funded _ (Array.getElem_mem inside)
      have inactive := getInactivityPenaltyDeltas_rewards inactivityOk i
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, inactive, UInt64.toNat_zero]
      have quotient := (Nat.le_div_iff_mul_le (by decide : 0 < WEIGHT_DENOMINATOR.toNat)).mpr
        rewards
      unfold Preset.rewardsCeiling
      omega
  obtain ⟨after, applied, afterBounded⟩ := foldlM_applyAllDeltas_exists_ok
    (cap := preset.rewardsCeiling budget cap)
    (flagDeltas ++ [inactivity])
    state matched small (fun d mem => by
      rcases List.mem_append.mp mem with flag | inactive
      · obtain ⟨_, _, computed⟩ := mapM_ok_mem flagOk d flag
        exact getFlagIndexDeltas_size computed
      · obtain rfl := List.mem_singleton.mp inactive
        exact getInactivityPenaltyDeltas_size inactivityOk)
    (fun i inside => Nat.lt_of_le_of_lt (ceiled i inside) fit.flagRewards)
    ceiled
  refine ⟨after, ?_, fun balance member => by
    simp only [pq, ↓reduceIte]
    exact afterBounded balance member⟩
  simp only [processRewardsAndPenalties, genesis, altair, pq, ↓reduceIte, ↓reduceDIte, flagOk,
    inactivityOk, bind, Except.bind, pure, Except.pure]
  exact applied

/-- From Altair, the rewards and penalties succeed under bounds on the state and the scores.

The hypotheses are read on the state that the update of the inactivity scores returns.

A run must show that they hold there.

Each balance after the step is then at most the ceiling on the balances after the rewards. -/
theorem processRewardsAndPenalties_total {config : Config} {cap budget scoreBound : Nat}
    -- The divisors of the preset must be positive.
    (altair : .altair ≤ fork) (positive : preset.DivisorsPositive)
    -- So must those of the configuration, and the bounds must fit.
    (configPositive : config.DivisorsPositive)
    (fit : RewardsFit preset config cap budget scoreBound)
    -- The registry must stay within its limit, with one balance for each validator.
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state)
    -- From PQ the attesting sets must be well formed, and that of the current epoch held.
    (wellFormed : AttestingSetsWellFormed state)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    -- Each effective balance must be at most the largest cap, as the cap of its validator is.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ cap)
    -- The sum of the effective balances must be at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each balance must be at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score must be at most the score bound.
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    -- The finalized epoch must be at most the previous epoch, so that the test for a leak succeeds.
    --
    -- The list of scores must have one entry for each validator.
    (finalized : FinalizedSettled state) (scoresMatch : InactivityScoresMatch state)
    -- So must each list of flags.
    (sized : ParticipationMatches state)
    -- From PQ the base reward reads the active total, floored at one increment.
    --
    -- That total must fit, exactly when the read of the total succeeds.
    (pqRoom : .pq ≤ fork → BaseRewardRoom state)
    -- From PQ the orbit scaling needs a scale bound `C ≤ scale * K` and room.
    (scale : Nat)
    (orbit : ∀ pq : .pq ≤ fork, OrbitScaleFit state pq scale)
    (pqNumerator : .pq ≤ fork → PqFlagNumeratorFits config state cap)
    (pqFit : .pq ≤ fork → preset.baseRewardCeiling cap * 26 < 2 ^ 38 * 64 ∧
      preset.rewardsCeilingPq budget scale cap < 2 ^ 64) :
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      ∀ balance ∈ after.balances.data, balance.toNat ≤
        if .pq ≤ fork then preset.rewardsCeilingPq budget scale cap
        else preset.rewardsCeiling budget cap := by
  have one := one_le_budgetIncrements positive.increment budget
  -- The target weight is 26, so the numerator at the target bounds the base reward bound times 26.
  have target := fit.flagNumerator _ (List.getElem_mem (l := PARTICIPATION_FLAG_WEIGHTS)
    (n := 1) (by decide))
  have weight : PARTICIPATION_FLAG_WEIGHTS[1].toNat = 26 := by decide
  rw [weight] at target
  refine processRewardsAndPenalties_total_core altair positive configPositive fit.toBase within
    matched wellFormed held previousHeld capped summed funded scored finalized scoresMatch sized
    pqRoom scale orbit pqFit (weightedCeiling ((Nat.le_mul_of_pos_right _ one).trans_lt target) (fun pq => (pqFit pq).1))
    fun flagIndex _ _ _ _ listed weighed participatingMax totalOk low perOk => ?_
  by_cases pq : .pq ≤ fork
  · exact pqNumerator pq _ _ totalOk perOk altair _ _ _ listed weighed
  simp only [participationFlagWeight, pq, ↓reduceIte]
  -- The reward of one increment is at most its value at one increment.
  --
  -- The participating increments are at most those of the budget.
  obtain ⟨per', perOk', perLe⟩ :=
    getBaseRewardPerIncrement_le positive.increment fit.perIncrement low
  obtain rfl := Except.ok.inj (perOk.symm.trans perOk')
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ perLe))
    (toNat_div_le_budgetIncrements participatingMax))
    (fit.flagNumerator _ (List.getElem_mem flagIndex.isLt))

/-- The balance that sets a flag at the previous epoch is at most a sum.

The sum is the base reward total plus a slack.

`participating_le_baseTotal_add_exitingStake` gives it from PQ.

There the stake that stops being active is the slack.

It is weaker than that bound:

a member of the registry that leaves without having attested adds nothing to it. -/
def ParticipatingWithin (config : Config) (state : BeaconState preset fork)
    (altair : .altair ≤ fork) (slack : Nat) : Prop :=
  ∀ (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) {indices : List ValidatorIndex}
    {participating baseTotal : Gwei},
    getUnslashedParticipatingIndices state altair flag.val.toUInt64 (getPreviousEpoch state) =
      .ok indices →
    getTotalBalance state indices = .ok participating →
    getBaseRewardTotal config state = .ok baseTotal →
    participating.toNat ≤ baseTotal.toNat + slack

/-- Each measured flag weighs at most the attesting set, and its members are active in the registry. -/
theorem ParticipatingWithin.of_measured {config : Config} {altair : .altair ≤ fork} {n : Gwei}
    (measured : MeasuredParticipationLeActive state altair) (sets : AttestingSetsActive state)
    (active : getTotalActiveBalance state = .ok n) : ParticipatingWithin config state altair 0 :=
  fun flag _ _ _ listed weighed based => (UInt64.le_iff_toNat_le.mp
    (measured flag listed weighed active)).trans (le_getBaseRewardTotal sets active based)

/-- From PQ, the stake that stops being active is a slack for the participating balance. -/
theorem ParticipatingWithin.of_exitingStake {config : Config} (pq : .pq ≤ fork)
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    (wellFormed : AttestingSetsWellFormed state) (summed : effectiveBalanceSum state < 2 ^ 64)
    {slack : Nat} (exiting : exitingStake state ≤ slack) :
    ParticipatingWithin config state altair slack :=
  fun _ _ _ _ computed participatingOk baseTotalOk => Nat.le_trans
    (participating_le_baseTotal_add_exitingStake pq altair within wellFormed summed computed
      participatingOk baseTotalOk) (Nat.add_le_add_left exiting _)

/-- The stake active at an epoch, as a sum over the positions of the registry. -/
private theorem stakeEffectiveSum_eq_sum_range (epoch : Epoch) :
    stakeEffectiveSum state epoch = ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map fun v =>
        if isActiveValidator v epoch then v.effectiveBalance.toNat else 0).getD 0).sum := by
  -- The validators that are not active add zero.
  have kept : ∀ entries : List (Validator × Nat),
      ((entries.filter fun entry => isActiveValidator entry.1 epoch).map
        (·.1.effectiveBalance.toNat)).sum = (entries.map fun entry =>
          if isActiveValidator entry.1 epoch then entry.1.effectiveBalance.toNat else 0).sum := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry _ ih =>
      by_cases active : isActiveValidator entry.1 epoch = true <;> simp [active, ih]
  rw [stakeEffectiveSum, kept]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first _
    simp [List.getElem_zipIdx, Array.getElem?_eq_getElem (by simpa using first)]

/-- Before PQ, the stake that stops being active is a slack for the participating balance.

The flags are those of the previous epoch, and the total is the active balance of the current one.

A participant was active at the previous epoch, so it is active now or its stake is in the slack. -/
theorem ParticipatingWithin.of_exitingStake_of_lt {config : Config} (before : fork < .pq)
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit) {slack : Nat}
    (exiting : exitingStake state ≤ slack) : ParticipatingWithin config state altair slack := by
  intro flag indices participating baseTotal computed participatingOk baseTotalOk
  have marked := sumMarked_participating_le_of_lt before within.indexable altair computed
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp participatingOk
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [getBaseRewardTotal, notPq, ↓reduceIte] at baseTotalOk
  -- Before PQ each validator active by its epochs is in the list that the total sums.
  have active : stakeEffectiveSum state (getCurrentEpoch state) ≤
      activeEffectiveSum state (getCurrentEpoch state) := by
    rw [stakeEffectiveSum_eq_sum_range, activeEffectiveSum, sumMarked_eq_sum]
    refine sum_map_le_sum_map fun j range => ?_
    have inside := List.mem_range.mp range
    have small : j < 2 ^ 64 := inside.trans_le within.indexable
    simp only [Array.getElem?_eq_getElem inside]
    by_cases now : isActiveValidator state.validators.data[j] (getCurrentEpoch state)
    · have listed : j.toUInt64 ∈ getActiveValidatorIndices state (getCurrentEpoch state) := by
        refine mem_getActiveValidatorIndices_of_isActiveAt before (isActiveAt_eq_true_iff.mpr
          ⟨state.validators.data[j], ?_, now⟩)
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small, Array.getElem?_eq_getElem inside]
      have named : ∃ index ∈ getActiveValidatorIndices state (getCurrentEpoch state),
          index.toNat = j :=
        ⟨_, listed, by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]⟩
      simp [now, getElem?_markIndices, inside, named]
    · simp [now]
  rw [getTotalActiveBalance_eq_activeEffectiveSum baseTotalOk, UInt64.max_def]
  split
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    omega
  · omega

/-- The total that the base reward reads is at most the budget, or one increment. -/
theorem getBaseRewardTotal_le_budget {config : Config} {budget : Nat}
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state ≤ budget)
    (budgetLt : budget < 2 ^ 64) {baseTotal : Gwei}
    (baseTotalOk : getBaseRewardTotal config state = .ok baseTotal) :
    baseTotal.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
  have wider := max_le_max_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat summed
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨stake, stakeOk, -, value⟩ := getTotalActiveStake_exists_ok within (by omega)
    simp only [getBaseRewardTotal, pq, ↓reduceIte, stakeOk, Except.ok.injEq] at baseTotalOk
    subst baseTotalOk
    have := stakeEffectiveSum_le (state := state) (getCurrentEpoch state)
    rw [value]
    exact (max_le_max_left _ this).trans wider
  · obtain ⟨total, ok, -, high⟩ :=
      getBaseRewardTotal_le_of_lt_pq (config := config) (Nat.lt_of_not_le pq) within (by omega)
    obtain rfl := Except.ok.inj (baseTotalOk.symm.trans ok)
    exact high.trans wider

/-- At a cached PQ epoch end the current increments use the square-root bound.

Only the 19,456 ETH allowance uses the rate at 13 ETH. -/
theorem ParticipatingWithin.previousBase_mainnet {s : BeaconState Preset.mainnet fork}
    {altair : .altair ≤ fork} (previous : ParticipatingWithin Config.mainnet s altair (19456 * 10 ^ 9))
    (within : s.RegistryWithinLimit) (budget : effectiveBalanceSum s ≤ 2 ^ 57)
    (floor : ∀ t, getBaseRewardTotal Config.mainnet s = .ok t → 13 * 10 ^ 9 ≤ t.toNat)
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {indices p t per}
    (listed : getUnslashedParticipatingIndices s altair flag.val.toUInt64 (getPreviousEpoch s) = .ok indices)
    (weighed : getTotalBalance s indices = .ok p) (based : getBaseRewardTotal Config.mainnet s = .ok t)
    (rated : getBaseRewardPerIncrement Preset.mainnet t = .ok per) :
    p.toNat / 10 ^ 9 * per.toNat ≤ 35217026560 := by
  have low := floor t based
  have high := getBaseRewardTotal_le_budget within budget (by decide) based
  change t.toNat ≤ 2 ^ 57 at high
  have rate := toNat_getBaseRewardPerIncrement rated
  change per.toNat = 64000000000 / t.toNat.sqrt at rate
  have lo : (13 * 10 ^ 9 : Nat).sqrt = 114017 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have hi : (2 ^ 57 : Nat).sqrt = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have minRoot := Nat.sqrt_le_sqrt low
  have maxRoot := Nat.sqrt_le_sqrt high
  rw [lo] at minRoot
  rw [hi] at maxRoot
  apply previousBase_le_pqEpochEnd_mainnet (previous flag listed weighed based)
  · have bound := per_mul_participating_le (part := t.toNat / 10 ^ 9) (inc := 10 ^ 9) (factor := 64) (slack := 0) (by decide)
      (by omega : 0 < t.toNat.sqrt) (per := per.toNat) (by rw [rate]; exact Nat.div_mul_le_self _ _)
      (by rw [Nat.add_zero]; exact Nat.div_mul_le_self _ _)
    rw [Nat.mul_comm]
    simp only [Nat.mul_zero, Nat.zero_div, Nat.add_zero] at bound
    omega
  · rw [rate]
    exact Nat.div_le_div_left minRoot (by decide)

/-- Under the root bound, the bound on base rewards times 26 fits.

The base reward bound is `cap / INC * (INC * BRF / isqrt INC)`.

Since `INC <= isqrt INC * (isqrt INC + 2)`, the second factor is at most `BRF * (isqrt INC + 2)`. -/
theorem RewardsFitRoot.ceilingWeighted {preset : Preset} {config : Config}
    {cap budget scoreBound slack : Nat} (fit : RewardsFitRoot preset config cap budget scoreBound slack)
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) :
    preset.baseRewardCeiling cap * 26 < 2 ^ 64 := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set factor := preset.BASE_REWARD_FACTOR.toNat
  have below : inc < (inc.sqrt + 1) * (inc.sqrt + 1) := Nat.lt_succ_sqrt inc
  have rootPos : 0 < inc.sqrt := Nat.sqrt_pos.mpr incPos
  have rootLe : inc.sqrt ≤ (max inc budget).sqrt := Nat.sqrt_le_sqrt (Nat.le_max_left _ _)
  have square : (inc.sqrt + 1) * (inc.sqrt + 1) = inc.sqrt * (inc.sqrt + 2) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  -- The reward of one increment at a total of one increment is at most `factor * (r_0 + 2)`.
  have perLe : inc * factor / inc.sqrt ≤ factor * ((max inc budget).sqrt + 2) := by
    refine Nat.div_le_of_le_mul ?_
    calc inc * factor ≤ inc.sqrt * (inc.sqrt + 2) * factor := Nat.mul_le_mul_right _ (by omega)
      _ ≤ inc.sqrt * (factor * ((max inc budget).sqrt + 2)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (inc.sqrt + 2)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  calc preset.baseRewardCeiling cap * 26
      = cap / inc * 26 * (inc * factor / inc.sqrt) := by
        unfold Preset.baseRewardCeiling
        rw [Nat.mul_right_comm]
    _ ≤ cap / inc * 26 * (factor * ((max inc budget).sqrt + 2) + factor * slack / inc.sqrt) :=
        Nat.mul_le_mul_left _ (perLe.trans (Nat.le_add_right _ _))
    _ < 2 ^ 64 := fit.flagNumeratorRoot

/-- From Altair, the rewards and penalties succeed under the root bound on the numerator.

Before PQ, the participating balance of each flag must be within the base reward total plus `slack`.

From PQ, `PqFlagNumeratorFits` bounds the numerator instead.

The base reward of one increment falls as the square root of that total.

So the numerator is bounded without the budget increments that `RewardsFit` multiplies by.

Each balance after the step is then at most the ceiling on the balances after the rewards. -/
theorem processRewardsAndPenalties_total_of_root {config : Config}
    {cap budget scoreBound slack : Nat}
    (altair : .altair ≤ fork) (positive : preset.DivisorsPositive)
    (configPositive : config.DivisorsPositive)
    (fit : RewardsFitRoot preset config cap budget scoreBound slack)
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state)
    (wellFormed : AttestingSetsWellFormed state)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (capped : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ cap)
    (summed : effectiveBalanceSum state ≤ budget)
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    (finalized : FinalizedSettled state) (scoresMatch : InactivityScoresMatch state)
    (sized : ParticipationMatches state) (pqRoom : .pq ≤ fork → BaseRewardRoom state)
    (scale : Nat)
    (orbit : ∀ pq : .pq ≤ fork, OrbitScaleFit state pq scale)
    (pqNumerator : .pq ≤ fork → PqFlagNumeratorFits config state cap)
    (pqFit : .pq ≤ fork → preset.baseRewardCeiling cap * 26 < 2 ^ 38 * 64 ∧
      preset.rewardsCeilingPq budget scale cap < 2 ^ 64)
    -- The participating balance of each flag is at most the base reward total plus the slack.
    (participatingWithin : fork < .pq → ParticipatingWithin config state altair slack) :
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      ∀ balance ∈ after.balances.data, balance.toNat ≤
        if .pq ≤ fork then preset.rewardsCeilingPq budget scale cap
        else preset.rewardsCeiling budget cap := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive.increment (UInt64.toNat_inj.mp (by simpa using zero))
  have budgetLt := fit.budget_lt
  refine processRewardsAndPenalties_total_core altair positive configPositive fit.toRewardsFitBase
    within matched wellFormed held previousHeld capped summed funded scored finalized scoresMatch
    sized pqRoom scale orbit pqFit (weightedCeiling (fit.ceilingWeighted positive.increment) (fun pq => (pqFit pq).1))
    fun flagIndex _ participating baseTotal per computed participatingOk _ baseTotalOk low perOk =>
      ?_
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set factor := preset.BASE_REWARD_FACTOR.toNat
  by_cases pq : .pq ≤ fork
  · exact pqNumerator pq _ _ baseTotalOk perOk altair _ _ _ computed participatingOk
  simp only [participationFlagWeight, pq, ↓reduceIte]
  -- The reward of one increment is `inc * factor / r`, for `r` the root of the total.
  obtain ⟨per', perOk', perValue⟩ :=
    getBaseRewardPerIncrement_eq_div positive.increment fit.perIncrement low
  obtain rfl := Except.ok.inj (perOk.symm.trans perOk')
  have lowNat := UInt64.le_iff_toNat_le.mp low
  have rootPos : 0 < baseTotal.toNat.sqrt := Nat.sqrt_pos.mpr (Nat.lt_of_lt_of_le incPos lowNat)
  have perRoot : per.toNat * baseTotal.toNat.sqrt ≤ inc * factor := by
    rw [perValue]
    exact Nat.div_mul_le_self _ _
  -- The participating increments times `inc` are at most the total plus the slack.
  have partLe : (participating / preset.EFFECTIVE_BALANCE_INCREMENT).toNat * inc ≤
      baseTotal.toNat + slack := by
    rw [UInt64.toNat_div]
    exact (Nat.div_mul_le_self _ _).trans
      (participatingWithin (Nat.lt_of_not_le pq) _ computed participatingOk baseTotalOk)
  have product := per_mul_participating_le incPos rootPos perRoot partLe
  -- The root lies between the roots of one increment and of the budget.
  have rootLow : inc.sqrt ≤ baseTotal.toNat.sqrt := Nat.sqrt_le_sqrt lowNat
  have rootHigh : baseTotal.toNat.sqrt ≤ (max inc budget).sqrt :=
    Nat.sqrt_le_sqrt (getBaseRewardTotal_le_budget within summed budgetLt baseTotalOk)
  have slackLe : factor * slack / baseTotal.toNat.sqrt ≤ factor * slack / inc.sqrt :=
    Nat.div_le_div_left rootLow (Nat.sqrt_pos.mpr incPos)
  have bounded : per.toNat * (participating / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      factor * ((max inc budget).sqrt + 2) + factor * slack / inc.sqrt :=
    product.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) slackLe)
  calc cap / inc * per.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
        (participating / preset.EFFECTIVE_BALANCE_INCREMENT).toNat
      = cap / inc * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat *
          (per.toNat * (participating / preset.EFFECTIVE_BALANCE_INCREMENT).toNat) := by
        rw [Nat.mul_right_comm (cap / inc), Nat.mul_assoc]
    _ ≤ cap / inc * 26 *
          (factor * ((max inc budget).sqrt + 2) + factor * slack / inc.sqrt) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (flag_weight_le flagIndex)) bounded
    _ < 2 ^ 64 := fit.flagNumeratorRoot

/-- With room for orbit scaling, the budget increments bound the PQ scale.
Before PQ the unscaled ceiling still applies.

Room is `scale ≤ budgetIncrements budget` (OrbitScaleRoom). -/
theorem processRewardsAndPenalties_total_of_room {config : Config} {cap budget scoreBound : Nat}
    (altair : .altair ≤ fork) (positive : preset.DivisorsPositive)
    (configPositive : config.DivisorsPositive)
    (fit : RewardsFit preset config cap budget scoreBound)
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state)
    (wellFormed : AttestingSetsWellFormed state)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (capped : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ cap)
    (summed : effectiveBalanceSum state ≤ budget)
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    (finalized : FinalizedSettled state) (scoresMatch : InactivityScoresMatch state)
    (sized : ParticipationMatches state) (pqRoom : .pq ≤ fork → BaseRewardRoom state)
    (scale : Nat)
    (orbit : ∀ pq : .pq ≤ fork, OrbitScaleFit state pq scale)
    (pqNumerator : .pq ≤ fork → PqFlagNumeratorFits config state cap)
    (deltaFit : .pq ≤ fork → preset.baseRewardCeiling cap * 26 < 2 ^ 38 * 64 ∧
      preset.rewardsCeilingPq budget (preset.budgetIncrements budget) cap < 2 ^ 64)
    (room : scale ≤ preset.budgetIncrements budget) :
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      ∀ balance ∈ after.balances.data, balance.toNat ≤
        if .pq ≤ fork then preset.rewardsCeilingPq budget (preset.budgetIncrements budget) cap
        else preset.rewardsCeiling budget cap := by
  have same : preset.rewardsCeilingPq budget scale cap = preset.rewardsCeilingPq budget (preset.budgetIncrements budget) cap := by simp [Preset.rewardsCeilingPq, Nat.max_eq_left room]
  obtain ⟨after, ok, le⟩ := processRewardsAndPenalties_total altair positive configPositive fit
    within matched wellFormed held previousHeld capped summed funded scored finalized scoresMatch
    sized pqRoom scale orbit pqNumerator fun pq => ⟨(deltaFit pq).1, same ▸ (deltaFit pq).2⟩
  exact ⟨after, ok, fun balance member => by simpa only [same] using le balance member⟩

/-- Before PQ, the rewards and penalties succeed with each balance within the old ceiling.

No attesting set is read, and no orbit is scaled. -/
theorem processRewardsAndPenalties_total_of_lt {config : Config} {cap budget scoreBound : Nat}
    (before : fork < .pq) (altair : .altair ≤ fork) (positive : preset.DivisorsPositive)
    (configPositive : config.DivisorsPositive)
    (fit : RewardsFit preset config cap budget scoreBound)
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state)
    (capped : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ cap)
    (summed : effectiveBalanceSum state ≤ budget)
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ scoreBound)
    (finalized : FinalizedSettled state) (scoresMatch : InactivityScoresMatch state)
    (sized : ParticipationMatches state) :
    ∃ after, processRewardsAndPenalties config state = .ok after ∧
      ∀ balance ∈ after.balances.data, balance.toNat ≤ preset.rewardsCeiling budget cap := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  obtain ⟨after, ok, le⟩ := processRewardsAndPenalties_total altair positive configPositive fit
    within matched (AttestingSetsWellFormed.of_lt before state)
    (AttestingSetHeld.of_lt before state _) (AttestingSetHeld.of_lt before state _) capped summed
    funded scored finalized scoresMatch sized (fun pq => absurd pq notPq) 0
    (fun pq => absurd pq notPq) (fun pq => absurd pq notPq) (fun pq => absurd pq notPq)
  refine ⟨after, ok, fun balance member => ?_⟩
  have := le balance member
  simp only [notPq, ↓reduceIte] at this
  exact this

end EthLib.Consensus
