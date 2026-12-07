module

public import EthLib.Consensus.Proofs.Transition.Totality.Reserve
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import Mathlib.Data.Finset.Card

/-!
# Totality of the PQ reserve rewards

From PQ, the rewards of the reserve succeed under the bounds that the rewards and penalties use.

They change only the balances, keep their number, and add at most one reward ceiling of the reserve
for each validator of the registry.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- From PQ, a bound on the reserve reward of one validator.

It is the bound on the rewards of the three flags of one attester that `rewardsCeiling` adds. -/
def Preset.reserveRewardCeiling (preset : Preset) (budget : Nat) : Nat :=
  preset.baseRewardCeiling * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum *
    preset.budgetIncrements budget / WEIGHT_DENOMINATOR.toNat

/-- The ceiling on the balances after the rewards is the budget plus the reserve reward ceiling. -/
theorem Preset.rewardsCeiling_eq (preset : Preset) (budget : Nat) :
    preset.rewardsCeiling budget = budget + preset.reserveRewardCeiling budget := by
  unfold Preset.rewardsCeiling Preset.reserveRewardCeiling
  omega


/-- Each step of the reserve flag sum adds a rounded-down share that fits.

The accumulated reward times 64 stays at most the sum of the bounds of the flags read so far. -/
private theorem reserveFlagFold_ok {base denominator : Gwei} {ceilingBase increments : Nat}
    {step : Gwei → UInt64 × Gwei → Except ArithError Gwei}
    (stepEq : ∀ reward weight participating, step reward (weight, participating) = (do
      addChecked reward (← divChecked (← mulChecked (← mulChecked base weight) participating)
        denominator)))
    (baseLe : base.toNat ≤ ceilingBase) (wide : 64 ≤ denominator.toNat) (incPos : 0 < increments) :
    ∀ (flags : List (UInt64 × Gwei)) (reward : Gwei),
      (∀ flag ∈ flags, ceilingBase * flag.1.toNat * increments < 2 ^ 64 ∧
        flag.2.toNat ≤ increments) →
      reward.toNat * 64 + (flags.map fun flag => ceilingBase * flag.1.toNat * increments).sum <
        2 ^ 64 * 64 →
      ∃ total, flags.foldlM step reward = .ok total ∧
        total.toNat * 64 ≤ reward.toNat * 64 +
          (flags.map fun flag => ceilingBase * flag.1.toNat * increments).sum
  | [], reward, _, _ => ⟨reward, rfl, by simp⟩
  | (weight, participating) :: rest, reward, bounded, fits => by
    obtain ⟨numeratorLt, participatingLe⟩ := bounded _ List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    have scaledLe : base.toNat * weight.toNat ≤ ceilingBase * weight.toNat :=
      Nat.mul_le_mul_right _ baseLe
    have productLe : base.toNat * weight.toNat * participating.toNat ≤
        ceilingBase * weight.toNat * increments :=
      Nat.mul_le_mul scaledLe participatingLe
    have one : base.toNat * weight.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans scaledLe (Nat.le_mul_of_pos_right _ incPos)) numeratorLt
    have two : (base * weight).toNat * participating.toNat < 2 ^ 64 := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt one]
      exact Nat.lt_of_le_of_lt productLe numeratorLt
    have productValue : (base * weight * participating).toNat =
        base.toNat * weight.toNat * participating.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt two, UInt64.toNat_mul, Nat.mod_eq_of_lt one]
    have nonzero : denominator ≠ 0 := fun zero => by simp [zero] at wide
    have shareLe : (base * weight * participating / denominator).toNat * 64 ≤
        base.toNat * weight.toNat * participating.toNat := by
      rw [UInt64.toNat_div, productValue]
      calc _ ≤ base.toNat * weight.toNat * participating.toNat / denominator.toNat *
            denominator.toNat := Nat.mul_le_mul_left _ wide
        _ ≤ _ := Nat.div_mul_le_self _ _
    have sum : reward.toNat + (base * weight * participating / denominator).toNat < 2 ^ 64 := by
      omega
    obtain ⟨total, folded, value⟩ := reserveFlagFold_ok stepEq baseLe wide incPos rest
      (reward + base * weight * participating / denominator)
      (fun flag member => bounded flag (List.mem_cons_of_mem _ member))
      (by rw [toNat_add_of_lt sum]; omega)
    refine ⟨total, ?_, ?_⟩
    · rw [List.foldlM_cons, stepEq]
      simp only [mulChecked_of_lt one, mulChecked_of_lt two, divChecked, nonzero, ↓reduceIte,
        addChecked_of_lt sum, bind, Except.bind]
      exact folded
    · rw [toNat_add_of_lt sum] at value
      omega

/-- From PQ, the reward of a reserve validator succeeds, and 64 times it is at most the base reward
bound times 54 times the budget increments.

The flags give three participating increments, each at most the budget increments, and the active
increments are at least one. -/
theorem reserveFlagReward_le {base active : Gwei} {participating : List Gwei}
    {ceilingBase increments : Nat} (three : participating.length = 3)
    (baseLe : base.toNat ≤ ceilingBase)
    (participatingLe : ∀ p ∈ participating, p.toNat ≤ increments)
    (activePos : 1 ≤ active.toNat) (activeFits : active.toNat * WEIGHT_DENOMINATOR.toNat < 2 ^ 64)
    (incPos : 0 < increments)
    (numerator : ∀ weight ∈ PARTICIPATION_FLAG_WEIGHTS,
      ceilingBase * weight.toNat * increments < 2 ^ 64)
    (fits : ceilingBase * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum * increments <
      2 ^ 64 * WEIGHT_DENOMINATOR.toNat) :
    ∃ reward, reserveFlagReward base participating active = .ok reward ∧
      reward.toNat * WEIGHT_DENOMINATOR.toNat ≤
        ceilingBase * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum * increments := by
  match participating, three with
  | [source, target, head], _ =>
  have weights : PARTICIPATION_FLAG_WEIGHTS.map (·.toNat) = [14, 26, 14] := by decide
  have denominator : (active * WEIGHT_DENOMINATOR).toNat = active.toNat * 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt activeFits]
    rfl
  have wide : 64 ≤ (active * WEIGHT_DENOMINATOR).toNat := by
    rw [denominator]
    omega
  have each := participatingLe
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at each
  have numbers := numerator
  simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at numbers
  rw [weights] at fits ⊢
  obtain ⟨reward, folded, value⟩ := reserveFlagFold_ok (base := base)
    (denominator := active * WEIGHT_DENOMINATOR) (ceilingBase := ceilingBase)
    (increments := increments)
    (step := fun reward (weight, participating) => do
      addChecked reward (← divChecked (← mulChecked (← mulChecked base weight) participating)
        (active * WEIGHT_DENOMINATOR)))
    (fun _ _ _ => rfl) baseLe wide incPos
    (PARTICIPATION_FLAG_WEIGHTS.zip [source, target, head]) 0
    (by
      simp only [PARTICIPATION_FLAG_WEIGHTS, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨numbers.1, each.1⟩, ⟨numbers.2.1, each.2.1⟩, ⟨numbers.2.2, each.2.2⟩⟩)
    (by
      simp only [PARTICIPATION_FLAG_WEIGHTS, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, UInt64.toNat_zero]
      simp only [List.sum_cons, List.sum_nil] at fits
      have source : TIMELY_SOURCE_WEIGHT.toNat = 14 := rfl
      have target : TIMELY_TARGET_WEIGHT.toNat = 26 := rfl
      have head : TIMELY_HEAD_WEIGHT.toNat = 14 := rfl
      have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
      rw [source, target, head]
      rw [denominator] at fits
      have e14 : ceilingBase * 14 * increments = 14 * (ceilingBase * increments) := by
        rw [Nat.mul_right_comm, Nat.mul_comm]
      have e26 : ceilingBase * 26 * increments = 26 * (ceilingBase * increments) := by
        rw [Nat.mul_right_comm, Nat.mul_comm]
      have e54 : ceilingBase * (14 + (26 + (14 + 0))) * increments =
          54 * (ceilingBase * increments) := by
        rw [Nat.mul_right_comm, Nat.mul_comm]
      rw [e14, e26]
      rw [e54] at fits
      omega)
  refine ⟨reward, ?_, ?_⟩
  · simp only [bind, Except.bind] at folded
    simp only [reserveFlagReward, liftAccessor, liftArith, mulChecked_of_lt activeFits,
      Except.mapError, bind, Except.bind, folded]
  · simp only [PARTICIPATION_FLAG_WEIGHTS, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, UInt64.toNat_zero] at value
    have source : TIMELY_SOURCE_WEIGHT.toNat = 14 := rfl
    have target : TIMELY_TARGET_WEIGHT.toNat = 26 := rfl
    have head : TIMELY_HEAD_WEIGHT.toNat = 14 := rfl
    have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
    rw [source, target, head] at value
    simp only [List.sum_cons, List.sum_nil, denominator]
    have e14 : ceilingBase * 14 * increments = 14 * (ceilingBase * increments) := by
      rw [Nat.mul_right_comm, Nat.mul_comm]
    have e26 : ceilingBase * 26 * increments = 26 * (ceilingBase * increments) := by
      rw [Nat.mul_right_comm, Nat.mul_comm]
    have e54 : ceilingBase * (14 + (26 + (14 + 0))) * increments =
        54 * (ceilingBase * increments) := by
      rw [Nat.mul_right_comm, Nat.mul_comm]
    rw [e14, e26] at value
    rw [e54]
    omega

/-- The ceiling on the balances after the rewards is at least the reserve reward ceiling. -/
theorem Preset.reserveRewardCeiling_le_rewardsCeiling (preset : Preset) (budget : Nat) :
    preset.reserveRewardCeiling budget ≤ preset.rewardsCeiling budget := by
  rw [Preset.rewardsCeiling_eq]
  exact Nat.le_add_left _ _

/-- From PQ, the participating increments of the three flags succeed, each at most the budget
increments. -/
private theorem reserveIncrements_ok {budget : Nat} (altair : .altair ≤ fork)
    (within : state.RegistryWithinLimit) (sized : ParticipationMatches state)
    (summed : effectiveBalanceSum state ≤ budget) (fits : budget < 2 ^ 64) :
    ∃ increments, (List.range PARTICIPATION_FLAG_WEIGHTS.length).mapM (fun flagIndex => do
        let participating ← liftAccessor (getUnslashedParticipatingIndices state altair
          flagIndex.toUInt64 (getPreviousEpoch state))
        return (← liftAccessor (getTotalBalance state participating)) /
          preset.EFFECTIVE_BALANCE_INCREMENT) = .ok increments ∧
      increments.length = 3 ∧
      ∀ p ∈ increments, p.toNat ≤ preset.budgetIncrements budget := by
  obtain ⟨increments, made, bounded⟩ := mapM_exists_ok_forall
    (f := fun flagIndex : Nat => (do
        let participating ← liftAccessor (getUnslashedParticipatingIndices state altair
          flagIndex.toUInt64 (getPreviousEpoch state))
        return (← liftAccessor (getTotalBalance state participating)) /
          preset.EFFECTIVE_BALANCE_INCREMENT : Except TransitionError Gwei))
    (holds := fun p : Gwei => p.toNat ≤ preset.budgetIncrements budget)
    (List.range PARTICIPATION_FLAG_WEIGHTS.length) fun flagIndex _ => by
      obtain ⟨participating, participatingOk, inside⟩ := getUnslashedParticipatingIndices_exists_ok
        within altair flagIndex.toUInt64 (.inl rfl) sized
      obtain ⟨total, totalOk, totalLe⟩ := getTotalBalance_exists_ok inside (by omega)
      refine ⟨total / preset.EFFECTIVE_BALANCE_INCREMENT, ?_, ?_⟩
      · simp only [participatingOk, totalOk, liftAccessor, bind, Except.bind, pure, Except.pure,
          Except.mapError]
      · rw [UInt64.toNat_div]
        unfold Preset.budgetIncrements
        exact Nat.div_le_div_right (Nat.le_trans totalLe (max_le_max_left _ summed))
  exact ⟨increments, made, by rw [mapM_ok_length made]; rfl, bounded⟩

/-- From PQ, the rewards of the reserve succeed under the bounds of the rewards and penalties.

The divisors and the reserve reward quotient must be positive, and the leak test must succeed.

The curve total, active plus reserve, must fit, and so must each balance plus one reserve reward.

The stage then changes only the balances and keeps their number. It adds at most one reserve
reward ceiling to the balance sum for each validator of the registry. -/
theorem processReserveRewards_total {config : Config} {budget scoreBound ceiling : Nat}
    (pq : .pq ≤ fork) (positive : preset.DivisorsPositive)
    (fit : RewardsFit preset config budget scoreBound)
    (quotient : config.RESERVE_REWARD_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (finalized : FinalizedSettled state)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    (summed : effectiveBalanceSum state ≤ budget)
    (curve : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) +
      effectiveBalanceSum state < 2 ^ 64)
    (ceilinged : ∀ balance ∈ state.balances.data, balance.toNat ≤ ceiling)
    (headroom : ceiling + preset.reserveRewardCeiling budget < 2 ^ 64) :
    ∃ after, processReserveRewards config state pq = .ok after ∧
      after = { state with balances := after.balances } ∧
      after.balances.data.size = state.balances.data.size ∧
      balanceSum after ≤ balanceSum state +
        state.validators.data.size * preset.reserveRewardCeiling budget := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · exact ⟨state, by simp [processReserveRewards, genesis, pure, Except.pure], rfl, rfl, by omega⟩
  have leakOk := isInInactivityLeak_eq_ok finalized
  by_cases leak : preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY <
      getPreviousEpoch state - state.finalizedCheckpoint.epoch
  · exact ⟨state, by simp [processReserveRewards, genesis, leakOk, leak, bind, Except.bind, pure,
      Except.pure], rfl, rfl, by omega⟩
  obtain ⟨total, totalOk, low, -⟩ := getTotalActiveBalance_exists_ok within (by omega)
  obtain ⟨curveTotal, curveOk, curveLow, -⟩ :=
    getBaseRewardTotal_le_sum (config := config) within curve
  obtain ⟨increments, incrementsOk, three, incrementsLe⟩ :=
    reserveIncrements_ok altair within sized summed budgetLt
  obtain ⟨indices, indicesOk, distinct, inside⟩ :=
    getReserveValidatorIndices_exists_ok within config.PQ_FORK_EPOCH (getPreviousEpoch state)
  simp only [liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure] at incrementsOk
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive.increment (UInt64.toNat_inj.mp (by simpa using zero))
  have one := one_le_budgetIncrements positive.increment budget
  -- The active increments are at least one and at most the budget increments.
  have totalBounds := getTotalActiveBalance_bounds totalOk
  have activePos : 1 ≤ (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    rw [UInt64.toNat_div]
    exact (Nat.le_div_iff_mul_le incPos).mpr (by omega)
  have activeLe : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      preset.budgetIncrements budget := by
    rw [UInt64.toNat_div]
    unfold Preset.budgetIncrements
    exact Nat.div_le_div_right (Nat.le_trans totalBounds.2 (max_le_max_left _ summed))
  have activeFits : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
      WEIGHT_DENOMINATOR.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ activeLe) fit.activeIncrements
  -- The base reward over the curve total is at most the base reward ceiling.
  obtain ⟨per, perOk, perLe⟩ :=
    getBaseRewardPerIncrement_le positive.increment fit.perIncrement curveLow
  have ceilingLt : preset.baseRewardCeiling < 2 ^ 64 := by
    have numerator := fit.flagNumerator _ (List.getElem_mem (l := PARTICIPATION_FLAG_WEIGHTS)
      (n := 0) (by decide))
    have weight : 0 < PARTICIPATION_FLAG_WEIGHTS[0].toNat := by decide
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ weight)
      (Nat.le_mul_of_pos_right _ one)) numerator
  have rewardFits : preset.baseRewardCeiling * (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum *
      preset.budgetIncrements budget < 2 ^ 64 * WEIGHT_DENOMINATOR.toNat := by
    have flagRewards := fit.flagRewards
    rw [Preset.rewardsCeiling_eq] at flagRewards
    have reserveLt : preset.reserveRewardCeiling budget < 2 ^ 64 := by omega
    unfold Preset.reserveRewardCeiling at reserveLt
    exact Nat.lt_mul_of_div_lt reserveLt (by decide)
  -- Each step from a state with the registry of the input pays at most the reserve ceiling.
  have stepFacts : ∀ (b : BeaconState preset fork) (index : ValidatorIndex)
      (lt : index.toNat < state.validators.data.size), b.validators = state.validators →
      getValidator b index = .ok state.validators.data[index.toNat] ∧
        (state.validators.data[index.toNat].slashed = false →
          ∃ base reward share, getBaseReward b curveTotal index = .ok base ∧
            reserveFlagReward base increments (total / preset.EFFECTIVE_BALANCE_INCREMENT) =
              .ok reward ∧
            liftArith (divChecked reward config.RESERVE_REWARD_QUOTIENT) = .ok share ∧
            (reward - share).toNat ≤ preset.reserveRewardCeiling budget) := by
    intro b index lt same
    have found : b.validators.data[index.toNat]? = some state.validators.data[index.toNat] := by
      rw [same]
      exact Array.getElem?_eq_getElem lt
    refine ⟨by simp [getValidator, found], fun _ => ?_⟩
    obtain ⟨base, baseOk, baseLe⟩ := getBaseReward_le altair perOk perLe ceilingLt found
      (capped _ (Array.getElem_mem lt))
    obtain ⟨reward, rewardOk, rewardLe⟩ := reserveFlagReward_le three baseLe incrementsLe
      activePos activeFits (by omega) (fun weight member => fit.flagNumerator weight member)
      rewardFits
    have quotientNat : config.RESERVE_REWARD_QUOTIENT ≠ 0 := quotient
    refine ⟨base, reward, reward / config.RESERVE_REWARD_QUOTIENT, baseOk, rewardOk, ?_, ?_⟩
    · simp [liftArith, divChecked, quotientNat, Except.mapError]
    · have shareLe : reward / config.RESERVE_REWARD_QUOTIENT ≤ reward :=
        UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_div]; exact Nat.div_le_self _ _)
      rw [UInt64.toNat_sub_of_le _ _ shareLe]
      unfold Preset.reserveRewardCeiling
      exact Nat.le_trans (Nat.sub_le _ _) ((Nat.le_div_iff_mul_le (by decide)).mpr rewardLe)
  -- A state ready for an index keeps the registry and the size of the balances, and has the
  -- balance of the input at that index.
  let Ready (last : BeaconState preset fork) (index : ValidatorIndex) : Prop :=
    last = { state with balances := last.balances } ∧
      last.balances.data.size = state.balances.data.size ∧
      index.toNat < state.validators.data.size ∧
      last.balances.data[index.toNat]? = state.balances.data[index.toNat]?
  obtain ⟨after, computed⟩ : ∃ after, processReserveRewards config state pq = .ok after := by
    simp only [processReserveRewards, genesis, leakOk, leak, totalOk, curveOk, incrementsOk,
      indicesOk, decide_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
      Except.pure, liftAccessor, Except.mapError]
    exact foldlM_exists_ok_of_distinct UInt64.toNat Ready
      (fun last index ⟨frame, sizeKept, lt, balanceKept⟩ => by
        have sameValidators : last.validators = state.validators := by rw [frame]
        obtain ⟨validatorOk, paid⟩ := stepFacts last index lt sameValidators
        by_cases slashed : state.validators.data[index.toNat].slashed = true
        · exact ⟨last, by simp only [validatorOk, slashed, ↓reduceIte],
            fun _ _ ready => ready⟩
        obtain ⟨base, reward, share, baseOk, rewardOk, shareOk, payLe⟩ :=
          paid (by simpa using slashed)
        have balanceInside : index.toNat < last.balances.data.size := by
          unfold BalancesMatch at matched
          omega
        have balanceLe : last.balances.data[index.toNat].toNat ≤ ceiling := by
          have read : state.balances.data[index.toNat]? = some last.balances.data[index.toNat] := by
            rw [← balanceKept]
            exact Array.getElem?_eq_getElem balanceInside
          exact ceilinged _ (Array.mem_of_getElem? read)
        have fits : last.balances.data[index.toNat].toNat + (reward - share).toNat < 2 ^ 64 := by
          omega
        have increased : increaseBalance last index (reward - share) = .ok
            (last.putBalance index.toNat balanceInside
              (last.balances.data[index.toNat] + (reward - share))) :=
          increaseBalance_eq_ok_iff.mpr ⟨balanceInside, fits, rfl⟩
        refine ⟨last.putBalance index.toNat balanceInside
          (last.balances.data[index.toNat] + (reward - share)), ?_,
          fun other differs ⟨otherFrame, otherSize, otherLt, otherKept⟩ => ?_⟩
        · simp only [validatorOk, slashed, Bool.false_eq_true, ↓reduceIte, baseOk, rewardOk,
            shareOk, increased]
        · refine ⟨?_, ?_, otherLt, ?_⟩
          · exact congrArg (fun s : BeaconState preset fork => { s with balances :=
              (last.putBalance index.toNat balanceInside
                (last.balances.data[index.toNat] + (reward - share))).balances }) frame
          · simp only [BeaconState.putBalance, Array.size_set]
            exact sizeKept
          · simp only [BeaconState.putBalance]
            rw [Array.getElem?_set_ne balanceInside (Ne.symm differs)]
            exact otherKept)
      indices state distinct (fun index member => ⟨rfl, rfl, (inside index member).1, rfl⟩)
  -- The stage changes only the balances, and keeps their number.
  obtain ⟨frame, sizeKept⟩ := processReserveRewards_rel
    (fun s t => t = { s with balances := t.balances } ∧ t.balances.data.size = s.balances.data.size)
    (fun _ => ⟨rfl, rfl⟩)
    (fun {a b c} ⟨first, firstSize⟩ ⟨second, secondSize⟩ =>
      ⟨second.trans (congrArg (fun s : BeaconState preset fork =>
        { s with balances := c.balances }) first), secondSize.trans firstSize⟩)
    (fun increased => ⟨increaseBalance_frame increased, (sameSizes_increaseBalance increased).2⟩)
    computed
  -- Each step from a state with the input registry raises the balance sum by at most the ceiling.
  have folded := computed
  simp only [processReserveRewards, genesis, leakOk, leak, totalOk, curveOk, incrementsOk,
    indicesOk, decide_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
    Except.pure, liftAccessor, Except.mapError] at folded
  have weighted := foldlM_ok_weighted
    (fun s c => s = { state with balances := s.balances } ∧ balanceSum s ≤ balanceSum state + c)
    (fun _ => preset.reserveRewardCeiling budget)
    (fun b index b' c ⟨bFrame, sumLe⟩ stepped => by
      have sameValidators : b.validators = state.validators := by rw [bFrame]
      by_cases lt : index.toNat < state.validators.data.size
      · obtain ⟨validatorOk, paid⟩ := stepFacts b index lt sameValidators
        by_cases slashed : state.validators.data[index.toNat].slashed = true
        · simp only [validatorOk, slashed, ↓reduceIte, Except.ok.injEq] at stepped
          subst stepped
          exact ⟨bFrame, by omega⟩
        obtain ⟨base, reward, share, baseOk, rewardOk, shareOk, payLe⟩ :=
          paid (by simpa using slashed)
        simp only [validatorOk, slashed, Bool.false_eq_true, ↓reduceIte, baseOk, rewardOk,
          shareOk] at stepped
        split at stepped
        next => cases stepped
        next raised increased =>
          simp only [Except.ok.injEq] at stepped
          subst stepped
          refine ⟨(increaseBalance_frame increased).trans
            (congrArg (fun s : BeaconState preset fork =>
              { s with balances := raised.balances }) bFrame), ?_⟩
          rw [balanceSum_increaseBalance increased]
          omega
      · have missing : b.validators.data[index.toNat]? = none := by
          rw [sameValidators]
          exact Array.getElem?_eq_none (by omega)
        simp [getValidator, missing] at stepped)
    (b := state) (c := 0) ⟨rfl, by omega⟩ folded
  obtain ⟨-, summedLe⟩ := weighted
  -- The reserve indices are distinct positions of the registry, so there are at most its size.
  have length : indices.length ≤ state.validators.data.size := by
    have card := Finset.card_le_card (s := (indices.map UInt64.toNat).toFinset)
      (t := Finset.range state.validators.data.size) fun j member => by
        simp only [List.mem_toFinset, List.mem_map] at member
        obtain ⟨index, member, rfl⟩ := member
        exact Finset.mem_range.mpr (inside index member).1
    rw [List.toFinset_card_of_nodup distinct, Finset.card_range, List.length_map] at card
    exact card
  refine ⟨after, computed, frame, sizeKept, ?_⟩
  have constant : ∀ l : List ValidatorIndex,
      (l.map fun _ => preset.reserveRewardCeiling budget).sum =
        l.length * preset.reserveRewardCeiling budget := by
    intro l
    induction l with
    | nil => simp
    | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
      omega
  rw [constant, Nat.zero_add] at summedLe
  exact Nat.le_trans summedLe (Nat.add_le_add_left (Nat.mul_le_mul_right _ length) _)

end EthLib.Consensus
