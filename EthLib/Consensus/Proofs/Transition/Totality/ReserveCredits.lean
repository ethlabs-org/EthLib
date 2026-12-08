module

public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.Reserve
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Proofs: the reserve rewards credit at most their share of the curve

From PQ, `processReserveRewards` credits each unslashed reserve validator of the previous epoch.

Its credit is its flag rewards less a share, each flag at the rate of the base reward curve.

That curve reads the active set and the reserve of the current epoch together.

So the credits are at most the reserve of the previous epoch, in whole increments, times the base
reward per increment of the curve, times 54/64.

This needs each flag to be set by at most the active balance, as for the rewards of the active set.

The credits raise only balances, so the bound serves any measure that a balance raises by at most
its rise.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A sum of flag rewards, each at most its weight in the base reward, over a list of flags.

Each flag has at most as many increments as the active set. -/
private theorem foldlM_flagReward_le {base denominator activeIncrements : Gwei}
    (scaled : denominator.toNat = activeIncrements.toNat * 64) :
    ∀ (pairs : List (UInt64 × Gwei)) {acc reward : Gwei},
      (∀ pair ∈ pairs, pair.2.toNat ≤ activeIncrements.toNat) →
      pairs.foldlM (init := acc) (fun reward (weight, increments) => do
          addChecked reward (← divChecked (← mulChecked (← mulChecked base weight) increments)
            denominator)) = .ok reward →
      reward.toNat * 64 ≤ acc.toNat * 64 + base.toNat * (pairs.map (·.1.toNat)).sum
  | [], acc, reward, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | (weight, increments) :: rest, acc, reward, each, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, computed⟩ := computed
    simp only [bind_ok_iff] at first
    obtain ⟨product, productOk, scaledProduct, scaledOk, term, termOk, added⟩ := first
    obtain ⟨-, productValue⟩ := mulChecked_ok_iff.mp productOk
    obtain ⟨-, scaledValue⟩ := mulChecked_ok_iff.mp scaledOk
    obtain ⟨nonzero, termValue⟩ := divChecked_ok_iff.mp termOk
    obtain ⟨-, addedValue⟩ := addChecked_ok_iff.mp added
    have later := foldlM_flagReward_le scaled rest
      (fun pair member => each pair (List.mem_cons_of_mem _ member)) computed
    have few : increments.toNat ≤ activeIncrements.toNat := each _ List.mem_cons_self
    have positive : 0 < activeIncrements.toNat := by
      refine Nat.pos_of_ne_zero fun zero => nonzero ?_
      apply UInt64.toNat_inj.mp
      rw [scaled, zero]
      rfl
    -- One flag earns at most its weight in the base reward, over 64.
    have one : term.toNat * 64 ≤ base.toNat * weight.toNat := by
      rw [termValue, scaledValue, productValue, scaled]
      have divided := Nat.div_mul_le_self (base.toNat * weight.toNat * increments.toNat)
        (activeIncrements.toNat * 64)
      have most : base.toNat * weight.toNat * increments.toNat ≤
          base.toNat * weight.toNat * activeIncrements.toNat :=
        Nat.mul_le_mul_left _ few
      have cancel : (base.toNat * weight.toNat * increments.toNat /
          (activeIncrements.toNat * 64)) * 64 * activeIncrements.toNat ≤
          base.toNat * weight.toNat * activeIncrements.toNat := by
        calc _ = (base.toNat * weight.toNat * increments.toNat /
              (activeIncrements.toNat * 64)) * (activeIncrements.toNat * 64) := by ac_rfl
          _ ≤ _ := divided.trans most
      exact Nat.le_of_mul_le_mul_right cancel positive
    simp only [List.map_cons, List.sum_cons]
    rw [addedValue] at later
    rw [Nat.mul_add]
    omega

/-- The weights of the participation flags sum to 54. -/
private theorem sum_zip_weights_le (parts : List Gwei) :
    ((PARTICIPATION_FLAG_WEIGHTS.zip parts).map (·.1.toNat)).sum ≤ 54 := by
  match parts with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
    simp [PARTICIPATION_FLAG_WEIGHTS, TIMELY_SOURCE_WEIGHT, TIMELY_TARGET_WEIGHT,
      TIMELY_HEAD_WEIGHT]

/-- The reward of a reserve validator is at most 54/64 of its base reward.

Each flag must have at most as many increments as the active set. -/
theorem reserveFlagReward_mul_le {base activeIncrements reward : Gwei} {parts : List Gwei}
    (each : ∀ part ∈ parts, part.toNat ≤ activeIncrements.toNat)
    (computed : reserveFlagReward base parts activeIncrements = .ok reward) :
    reward.toNat * 64 ≤ base.toNat * 54 := by
  unfold reserveFlagReward liftArith at computed
  rw [liftAccessor_ok, mapError_ok_iff, bind_ok_iff] at computed
  obtain ⟨denominator, denominatorOk, folded⟩ := computed
  obtain ⟨-, denominatorValue⟩ := mulChecked_ok_iff.mp denominatorOk
  have weight : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [weight] at denominatorValue
  have bound := foldlM_flagReward_le denominatorValue _ (fun pair member =>
    each _ (List.of_mem_zip member).2) folded
  have weights := Nat.mul_le_mul_left base.toNat (sum_zip_weights_le parts)
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at bound
  omega

/-- From PQ, the reserve rewards change only balances: they keep the registry, so the effective
balances, the queue of pending deposits and the slashed balances. -/
theorem processReserveRewards_frame {config : Config} {pq : .pq ≤ fork}
    (computed : processReserveRewards config state pq = .ok after) :
    after.validators = state.validators ∧ after.pendingDeposits = state.pendingDeposits ∧
      after.slashings = state.slashings ∧ effectiveBalanceSum after = effectiveBalanceSum state := by
  have kept := processReserveRewards_rel
    (fun s t => t.validators = s.validators ∧ t.pendingDeposits = s.pendingDeposits ∧
      t.slashings = s.slashings)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    (fun raised => by
      obtain ⟨-, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact ⟨rfl, rfl, rfl⟩) computed
  refine ⟨kept.1, kept.2.1, kept.2.2, ?_⟩
  unfold effectiveBalanceSum
  rw [kept.1]

/-- The reserve stage keeps the registry, the effective balances, the queue of pending deposits and
the slashed balances at every fork. -/
theorem EpochStage.Edge.reserveRewards_frame {config : Config} {checks : SignatureChecks}
    (edge : EpochStage.Edge config checks .reserveRewards state after) :
    after.validators = state.validators ∧ after.pendingDeposits = state.pendingDeposits ∧
      after.slashings = state.slashings ∧ effectiveBalanceSum after = effectiveBalanceSum state := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · exact processReserveRewards_frame edge
  · subst edge
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The effective balance at a position of the registry, or zero past its end. -/
private def effectiveAt (state : BeaconState preset fork) (index : ValidatorIndex) : Nat :=
  ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0

/-- From PQ, the reserve rewards credit at most the reserve of the previous epoch, in whole
increments, times the base reward per increment of the curve, times 54/64.

The curve is the total that the base reward reads: the active set and the reserve together.

Each flag of the previous epoch must have been set by at most the total active balance.

The rewards keep the registry and the queue of pending deposits.

The bound is multiplied by 64, so that it rounds down once. -/
theorem processReserveRewards_balanceSum_le {config : Config} {pq : .pq ≤ fork}
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- No flag of the previous epoch was set by more balance than is active.
    (signed : ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices participatingBalance,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok participatingBalance → participatingBalance ≤ total)
    -- The curve and its base reward per increment.
    {curve perIncrement : Gwei} (curved : getBaseRewardTotal config state = .ok curve)
    (per : getBaseRewardPerIncrement preset curve = .ok perIncrement)
    (computed : processReserveRewards config state pq = .ok after) :
    after.validators = state.validators ∧ after.pendingDeposits = state.pendingDeposits ∧
      balanceSum after * 64 ≤ balanceSum state * 64 +
        reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state) /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat * 54 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  unfold processReserveRewards at computed
  -- The genesis epoch returns the state.
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
  rw [bind_ok_iff] at computed
  obtain ⟨leak, -, computed⟩ := computed
  -- A leak returns the state.
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨total', activeOk, curve', curveOk, parts, partsOk, indices, indicesOk, fold⟩ := computed
  have sameTotal : total = total' := Except.ok.inj (active.symm.trans activeOk)
  have sameCurve : curve = curve' := Except.ok.inj (curved.symm.trans curveOk)
  subst sameTotal sameCurve
  -- Each flag has at most as many increments as the active set.
  have few : ∀ part ∈ parts, part.toNat ≤ (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    intro part member
    obtain ⟨n, inside, made⟩ := mapM_ok_mem partsOk part member
    simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at made
    obtain ⟨participating, listed, balance, weighed, rfl⟩ := made
    have le := signed altair ⟨n, List.mem_range.mp inside⟩ participating balance listed weighed
    rw [UInt64.toNat_div, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp le)
  -- Each reserve validator adds at most its whole increments times the rate, times 54/64.
  have folded := Base.foldlM_ok_weighted
    (fun (s : BeaconState preset fork) c => s.validators = state.validators ∧
      s.pendingDeposits = state.pendingDeposits ∧ balanceSum s * 64 ≤ balanceSum state * 64 + c)
    (fun index => effectiveAt state index / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      perIncrement.toNat * 54)
    (fun s index t c ⟨validators, pending, bound⟩ stepped => by
      simp only [bind_ok_iff, liftAccessor_ok] at stepped
      obtain ⟨validator, -, stepped⟩ := stepped
      split at stepped
      · simp only [pure, Except.pure, Except.ok.injEq] at stepped
        subst stepped
        exact ⟨validators, pending, Nat.le_trans bound (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
      simp only [bind_ok_iff, liftAccessor_ok] at stepped
      obtain ⟨base, based, reward, rewarded, share, shared, raised⟩ := stepped
      obtain ⟨record, found, baseValue⟩ := getBaseReward_eq_mul_of_altair altair per based
      have rewardLe := reserveFlagReward_mul_le few rewarded
      simp only [liftArith, mapError_ok_iff] at shared
      obtain ⟨-, shareValue⟩ := divChecked_ok_iff.mp shared
      have shareLe : share ≤ reward := by
        rw [UInt64.le_iff_toNat_le, shareValue]
        exact Nat.div_le_self _ _
      have credit := balanceSum_increaseBalance raised
      rw [UInt64.toNat_sub_of_le _ _ shareLe] at credit
      have kept : t.pendingDeposits = s.pendingDeposits := by
        obtain ⟨-, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        rfl
      refine ⟨(increaseBalance_validators raised).trans validators, kept.trans pending, ?_⟩
      have weight : effectiveAt state index = record.effectiveBalance.toNat := by
        unfold effectiveAt
        rw [← validators, found]
        rfl
      rw [weight, credit, Nat.add_mul]
      rw [baseValue] at rewardLe
      have lower : (reward.toNat - share.toNat) * 64 ≤ reward.toNat * 64 :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega)
    (c := 0) ⟨rfl, rfl, by omega⟩ fold
  obtain ⟨validators, pending, bound⟩ := folded
  refine ⟨validators, pending, Nat.le_trans bound (Nat.add_le_add_left ?_ _)⟩
  -- The whole increments of the reserve add up to at most its sum in whole increments.
  have summed : (indices.map (effectiveAt state)).sum =
      reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state) :=
    sum_getReserveValidatorIndices indicesOk
  have floors := sum_map_div_le (effectiveAt state) preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    indices
  rw [summed] at floors
  rw [Nat.zero_add, sum_map_mul_right, sum_map_mul_right]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ floors)

/-- Two states with the same registry, slot and flags read the same totals for the reserve rewards.

These are the active total, the total of indices, the participating indices, the previous epoch,
the curve and the reserve sums. -/
theorem reserveReads_congr {config : Config} {other : BeaconState preset fork}
    (validators : other.validators = state.validators) (slot : other.slot = state.slot)
    (previous : other.previousEpochParticipation = state.previousEpochParticipation)
    (current : other.currentEpochParticipation = state.currentEpochParticipation) :
    getTotalActiveBalance other = getTotalActiveBalance state ∧
      (∀ indices, getTotalBalance other indices = getTotalBalance state indices) ∧
      (∀ altair flagIndex epoch, getUnslashedParticipatingIndices other altair flagIndex epoch =
        getUnslashedParticipatingIndices state altair flagIndex epoch) ∧
      getPreviousEpoch other = getPreviousEpoch state ∧
      getBaseRewardTotal config other = getBaseRewardTotal config state ∧
      (∀ pqForkEpoch epoch, reserveEffectiveSum pqForkEpoch other epoch =
        reserveEffectiveSum pqForkEpoch state epoch) ∧
      (other.RegistryWithinLimit ↔ state.RegistryWithinLimit) := by
  refine ⟨?_, fun indices => ?_, fun altair flagIndex epoch => ?_, ?_, ?_, fun _ _ => ?_, ?_⟩
  · simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance,
      getCurrentEpoch, validators, slot]
    rfl
  · simp only [getTotalBalance, validators]
  · simp only [getUnslashedParticipatingIndices, getActiveValidatorIndicesChecked, getValidator,
      getPreviousEpoch, getCurrentEpoch, validators, slot, previous, current]
    rfl
  · simp only [getPreviousEpoch, getCurrentEpoch, slot]
  · simp only [getBaseRewardTotal, getTotalReserveBalance, getReserveValidatorIndices,
      getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance, getCurrentEpoch,
      validators, slot]
    rfl
  · simp only [reserveEffectiveSum, validators]
  · simp only [BeaconState.RegistryWithinLimit, validators]

/-- From Altair, the steps of an epoch up to the rewards keep the registry, the slot and the flags.

They are justification and finalization, the update of the inactivity scores, and the rewards. -/
theorem EpochTrace.rewardReads {config : Config} {checks : SignatureChecks}
    (altair : .altair ≤ fork)
    (trace : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state after) :
    after.validators = state.validators ∧ after.slot = state.slot ∧
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    EpochStage.action_cases.mp justifiedOk
  have scoredEq := EpochStage.action_cases.mp scoredOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok after :=
    EpochStage.action_cases.mp rewardedOk
  obtain ⟨-, -, -, -, -, validators, -, -, previous, current⟩ :=
    processJustificationAndFinalization_keeps justifiedEq
  have slot := processJustificationAndFinalization_slot justifiedEq
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rewardedFrame, scoredFrame]; exact validators
  · rw [rewardedFrame, scoredFrame]; exact slot
  · rw [rewardedFrame, scoredFrame]; exact previous
  · rw [rewardedFrame, scoredFrame]; exact current

/-- The flags bound of `processEpoch_supply_le`, one balance per flag, gives the bound for every
list of participating indices. -/
theorem signed_of_weighed (altair : .altair ≤ fork) {total : Gwei}
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total) :
    ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices balance,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok balance → balance ≤ total := by
  intro _ flagIndex indices balance listed summed
  obtain ⟨indices', listed', summed'⟩ := weighed flagIndex
  obtain rfl : indices' = indices := Except.ok.inj (listed'.symm.trans listed)
  obtain rfl : participatingBalance flagIndex = balance := Except.ok.inj (summed'.symm.trans summed)
  exact kept flagIndex

/-- The reserve issuance: the reserve in whole increments, times a base reward per increment,
times 54/64. -/
def Preset.reserveIssuance (preset : Preset) (reserve perIncrement : Nat) : Nat :=
  reserve / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement * 54 / 64

/-- A bound multiplied by 64 gives the bound by the reserve issuance. -/
theorem le_add_reserveIssuance {low high reserve perIncrement : Nat}
    (scaled : low * 64 ≤ high * 64 +
      reserve / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement * 54) :
    low ≤ high + preset.reserveIssuance reserve perIncrement := by
  unfold Preset.reserveIssuance
  generalize reserve / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement * 54 = credit
    at scaled ⊢
  omega

/-- The reserve issuance of a state: from PQ, the reserve of the previous epoch at the rate of the
curve.

It reads the curve and its rate from the state, and is zero when either read fails.

Before PQ there are no reserve rewards, and it is zero. -/
def Preset.reserveIssuanceAt (preset : Preset) (config : Config)
    (state : BeaconState preset fork) : Nat :=
  if fork < .pq then 0 else
  match getBaseRewardTotal config state with
  | .ok curve =>
    match getBaseRewardPerIncrement preset curve with
    | .ok rate => preset.reserveIssuance
        (reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state)) rate.toNat
    | .error _ => 0
  | .error _ => 0

/-- When the curve and its rate succeed, the reserve issuance of the state reads them. -/
theorem reserveIssuanceAt_eq {config : Config} {curve rate : Gwei} (pq : .pq ≤ fork)
    (curved : getBaseRewardTotal config state = .ok curve)
    (per : getBaseRewardPerIncrement preset curve = .ok rate) :
    preset.reserveIssuanceAt config state = preset.reserveIssuance
      (reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state)) rate.toNat := by
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  unfold Preset.reserveIssuanceAt
  simp only [notBefore, ↓reduceIte, curved, per]

/-- Before PQ the reserve issuance of a state is zero. -/
theorem reserveIssuanceAt_of_lt_pq {config : Config} (before : fork < .pq) :
    preset.reserveIssuanceAt config state = 0 := by
  unfold Preset.reserveIssuanceAt
  simp only [before, ↓reduceIte]

/-- From PQ, the reserve rewards credit at most the reserve issuance of the state.

The curve and its rate come from the stage itself: a stage that credits anything reads the curve,
and a curve of at least one increment has a rate.

Each flag of the previous epoch must have been set by at most the total active balance. -/
theorem processReserveRewards_balanceSum_le_at {config : Config} {pq : .pq ≤ fork}
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- No flag of the previous epoch was set by more balance than is active.
    (signed : ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices participatingBalance,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok participatingBalance → participatingBalance ≤ total)
    -- The increment must be positive, and one increment times the base reward factor must fit.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (computed : processReserveRewards config state pq = .ok after) :
    after.validators = state.validators ∧ after.pendingDeposits = state.pendingDeposits ∧
      balanceSum after ≤ balanceSum state + preset.reserveIssuanceAt config state := by
  cases curvedCase : getBaseRewardTotal config state with
  | error e =>
    -- Without a curve the stage returns at the genesis epoch or in a leak, before any credit.
    have same : after = state := by
      unfold processReserveRewards at computed
      split at computed
      · simp only [pure, Except.pure, Except.ok.injEq] at computed
        exact computed.symm
      rw [bind_ok_iff] at computed
      obtain ⟨leak, -, computed⟩ := computed
      split at computed
      · simp only [pure, Except.pure, Except.ok.injEq] at computed
        exact computed.symm
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, -, curve', curveOk, -⟩ := computed
      rw [curvedCase] at curveOk
      cases curveOk
    subst same
    exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
  | ok curve =>
    have low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ curve := by
      have floor := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok active))
      exact UInt64.le_iff_toNat_le.mpr
        (Nat.le_trans floor (le_getBaseRewardTotal active curvedCase))
    obtain ⟨rate, per, -⟩ := getBaseRewardPerIncrement_le
      (fun zero => by rw [zero] at increment; exact absurd increment (by decide)) perIncrement low
    obtain ⟨validators, pending, bound⟩ :=
      processReserveRewards_balanceSum_le active signed curvedCase per computed
    refine ⟨validators, pending, ?_⟩
    rw [reserveIssuanceAt_eq pq curvedCase per]
    exact le_add_reserveIssuance bound

/-- From Altair, the reserve stage after the first three steps of the epoch credits at most the
reserve issuance of the state before the epoch.

The premises are those of the rewards of the active set, read at the state before the epoch.

Before PQ the stage keeps the state.

The stage keeps the registry and the queue of pending deposits. -/
theorem reserveRewards_balanceSum_le_of_head {config : Config} {checks : SignatureChecks}
    {rewarded reserved : BeaconState preset fork} (altair : .altair ≤ fork)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- No flag of the previous epoch was set by more balance than is active.
    (signed : ∀ altair : .altair ≤ fork, ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length,
      ∀ indices participatingBalance,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices →
      getTotalBalance state indices = .ok participatingBalance → participatingBalance ≤ total)
    -- The increment must be positive, and one increment times the base reward factor must fit.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (head : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state rewarded)
    (edge : EpochStage.Edge config checks .reserveRewards rewarded reserved) :
    reserved.validators = rewarded.validators ∧
      reserved.pendingDeposits = rewarded.pendingDeposits ∧
      balanceSum reserved ≤ balanceSum rewarded + preset.reserveIssuanceAt config state := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · obtain ⟨validators, slot, previous, current⟩ := head.rewardReads altair
    obtain ⟨activeSame, totalSame, indicesSame, previousSame, curveSame, reserveSame, limit⟩ :=
      reserveReads_congr (config := config) validators slot previous current
    have issued : preset.reserveIssuanceAt config rewarded =
        preset.reserveIssuanceAt config state := by
      unfold Preset.reserveIssuanceAt
      rw [curveSame, previousSame, reserveSame]
    rw [← issued]
    refine processReserveRewards_balanceSum_le_at (activeSame.trans active)
      (fun altair flagIndex indices balance listed summed => ?_) increment perIncrement edge
    rw [indicesSame, previousSame] at listed
    rw [totalSame] at summed
    exact signed altair flagIndex indices balance listed summed
  · subst edge
    exact ⟨rfl, rfl, Nat.le_add_right _ _⟩

/-! ## The reserve that leaves the curve

The reserve rewards pay the reserve of the previous epoch at the rate of the curve, which reads the
active set and the reserve of the current epoch.

A validator of the previous reserve is still on the curve when it is active or in the reserve now.

The rest leaves the reserve at the current epoch without joining the active set: its exit epoch is
the current epoch. A validator is in the reserve only before its exit epoch, so it leaves once for
each exit epoch it reaches. -/

/-- The effective balances of the validators in the reserve at the previous epoch that are neither
in the reserve nor active at the current epoch: the reserve that leaves the curve. -/
def reserveDepartingSum (pqForkEpoch : Epoch) (state : BeaconState preset fork) : Nat :=
  ((state.validators.data.toList.filter fun validator =>
    isReserveValidator pqForkEpoch validator (getPreviousEpoch state) &&
      !isReserveValidator pqForkEpoch validator (getCurrentEpoch state) &&
      !isActiveValidatorAtFork fork validator (getCurrentEpoch state)).map
    (·.effectiveBalance.toNat)).sum

/-- A filter whose members pass one of three others sums to at most their three sums. -/
private theorem sum_filter_le_three {α : Type} (f : α → Nat) (p q r t : α → Bool)
    (cover : ∀ a, p a = true → q a = true ∨ r a = true ∨ t a = true) :
    ∀ l : List α, ((l.filter p).map f).sum ≤
      ((l.filter q).map f).sum + ((l.filter r).map f).sum + ((l.filter t).map f).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_filter_le_three f p q r t cover rest
    by_cases first : p a = true
    · rcases cover a first with hit | hit | hit <;>
        by_cases q a = true <;> by_cases r a = true <;> by_cases t a = true <;>
        simp_all <;> omega
    · simp only [List.filter_cons, first, Bool.false_eq_true, ↓reduceIte]
      by_cases q a = true <;> by_cases r a = true <;> by_cases t a = true <;>
        simp_all <;> omega

/-- The reserve of the previous epoch is at most the active set and the reserve of the current
epoch, plus the reserve that leaves the curve. -/
theorem reserveEffectiveSum_previous_le (pqForkEpoch : Epoch) :
    reserveEffectiveSum pqForkEpoch state (getPreviousEpoch state) ≤
      activeEffectiveSum state (getCurrentEpoch state) +
        reserveEffectiveSum pqForkEpoch state (getCurrentEpoch state) +
        reserveDepartingSum pqForkEpoch state := by
  unfold reserveEffectiveSum activeEffectiveSum reserveDepartingSum
  refine sum_filter_le_three _ _ _ _ _ (fun validator held => ?_) _
  by_cases active : isActiveValidatorAtFork fork validator (getCurrentEpoch state) = true
  · exact .inl active
  by_cases reserve : isReserveValidator pqForkEpoch validator (getCurrentEpoch state) = true
  · exact .inr (.inl reserve)
  · right; right
    simp_all

/-- From PQ, the curve is at least the active set and the reserve of the current epoch. -/
theorem le_getBaseRewardTotal_sums {config : Config} (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    {curve : Gwei} (curved : getBaseRewardTotal config state = .ok curve) :
    activeEffectiveSum state (getCurrentEpoch state) +
      reserveEffectiveSum config.PQ_FORK_EPOCH state (getCurrentEpoch state) ≤ curve.toNat := by
  obtain ⟨active, activeOk, -, -⟩ := getTotalActiveBalance_exists_ok within summed
  have activeValue := getTotalActiveBalance_toNat_of_within within activeOk
  obtain ⟨reserve, reserveOk, reserveValue⟩ :=
    getTotalReserveBalance_eq within config.PQ_FORK_EPOCH summed
  unfold getBaseRewardTotal at curved
  simp only [activeOk, pq, ↓reduceIte, reserveOk, bind, Except.bind, liftArith,
    Except.mapError] at curved
  split at curved
  · cases curved
  · rename_i sum summedOk
    cases curved
    obtain ⟨-, value⟩ := addChecked_ok_iff.mp summedOk
    rw [value, activeValue, reserveValue]
    omega

/-- The reserve issuance grows with the reserve it pays. -/
theorem reserveIssuance_mono {low high rate : Nat} (le : low ≤ high) :
    preset.reserveIssuance low rate ≤ preset.reserveIssuance high rate := by
  unfold Preset.reserveIssuance
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.div_le_div_right le)))

/-- The reserve issuance of a state pays at most the curve and the reserve that leaves it.

In a steady state no reserve leaves the curve, and the reserve rewards pay at most the curve at its
own rate. An exit wave adds the stake that leaves, once, at the rate of the curve that remains. -/
theorem reserveIssuanceAt_le_departing {config : Config} (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) {curve rate : Gwei}
    (curved : getBaseRewardTotal config state = .ok curve)
    (per : getBaseRewardPerIncrement preset curve = .ok rate) :
    preset.reserveIssuanceAt config state ≤ preset.reserveIssuance
      (curve.toNat + reserveDepartingSum config.PQ_FORK_EPOCH state) rate.toNat := by
  by_cases before : fork < .pq
  · rw [reserveIssuanceAt_of_lt_pq before]
    exact Nat.zero_le _
  have pq : .pq ≤ fork := Nat.le_of_not_lt before
  rw [reserveIssuanceAt_eq pq curved per]
  refine reserveIssuance_mono ?_
  have split := reserveEffectiveSum_previous_le (state := state) config.PQ_FORK_EPOCH
  have curveLe := le_getBaseRewardTotal_sums pq within summed curved
  omega

/-- From PQ, a validator that leaves the curve at an epoch leaves at its exit epoch.

It is in the reserve at the epoch before, and neither in the reserve nor active at the epoch. -/
theorem exitEpoch_eq_of_departing (pq : .pq ≤ fork) {pqForkEpoch previous current : Epoch}
    {validator : Validator} (next : previous.toNat + 1 = current.toNat)
    (before : isReserveValidator pqForkEpoch validator previous = true)
    (left : isReserveValidator pqForkEpoch validator current = false)
    (inactive : isActiveValidatorAtFork fork validator current = false) :
    validator.exitEpoch = current := by
  apply UInt64.toNat_inj.mp
  simp only [isActiveValidatorAtFork, pq, ↓reduceIte, isActiveValidator, Bool.and_eq_false_iff,
    Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at inactive
  unfold isReserveValidator hasSeatValidator at before left
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have bounded := validator.activationEpoch.toNat_lt
  have farIff : validator.activationEpoch = FAR_FUTURE_EPOCH ↔
      validator.activationEpoch.toNat = 2 ^ 64 - 1 := by
    rw [← far]
    exact ⟨congrArg _, UInt64.toNat_inj.mp⟩
  split at before <;> split at left <;> simp_all [bne_iff_ne] <;>
    (try have same := congrArg UInt64.toNat before.2.2.2) <;> omega

/-- The reserve issuance of a sum is at most the issuances of its parts, plus one rate and two for
the rounding. -/
theorem reserveIssuance_add_le (low high rate : Nat) :
    preset.reserveIssuance (low + high) rate ≤
      preset.reserveIssuance low rate + preset.reserveIssuance high rate + rate + 2 := by
  unfold Preset.reserveIssuance
  have split : (low + high) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      low / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        high / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1 := by
    rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with zero | positive
    · simp [zero]
    · have := Nat.add_div (a := low) (b := high) positive
      split at this <;> omega
  generalize low / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = x at split ⊢
  generalize high / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = y at split ⊢
  generalize (low + high) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = z at split ⊢
  have scaled : z * rate * 54 ≤ x * rate * 54 + y * rate * 54 + rate * 54 := by
    have := Nat.mul_le_mul_right (rate * 54) split
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this ⊢
    omega
  omega

/-- The reserve issuance of the curve at its own rate is at most the issuance bound of the curve:
the base reward factor times two more than its root, times 54/64. -/
theorem reserveIssuance_curve_le {curve rate : Gwei}
    (per : getBaseRewardPerIncrement preset curve = .ok rate) :
    preset.reserveIssuance curve.toNat rate.toNat ≤
      preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt curve.toNat + 2) * 54 / 64 := by
  have rateValue := toNat_getBaseRewardPerIncrement per
  unfold Preset.reserveIssuance
  refine Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)
  rw [rateValue]
  rcases Nat.eq_zero_or_pos curve.toNat with zero | positive
  · simp [zero]
  have rootPositive : 0 < Nat.sqrt curve.toNat := Nat.sqrt_pos.mpr positive
  -- The curve is below the square of its root plus one.
  have below : curve.toNat ≤ Nat.sqrt curve.toNat * (Nat.sqrt curve.toNat + 2) := by
    have := Nat.lt_succ_sqrt curve.toNat
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_add] at this
    rw [Nat.mul_add]
    omega
  calc curve.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
          Nat.sqrt curve.toNat)
      ≤ curve.toNat * preset.BASE_REWARD_FACTOR.toNat / Nat.sqrt curve.toNat :=
        Base.div_mul_div_le_mul_div _ _ _ _
    _ ≤ Nat.sqrt curve.toNat * ((Nat.sqrt curve.toNat + 2) * preset.BASE_REWARD_FACTOR.toNat) /
          Nat.sqrt curve.toNat := by
        refine Nat.div_le_div_right ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ below
    _ = preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt curve.toNat + 2) := by
        rw [Nat.mul_div_cancel_left _ rootPositive, Nat.mul_comm]

/-- The reserve issuance of a state splits into the issuance bound of its curve, the reserve that
leaves the curve at the curve's rate, and the rounding of one rate and two.

Before PQ it is zero. -/
theorem reserveIssuanceAt_le_split {config : Config} (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) {curve rate : Gwei}
    (curved : getBaseRewardTotal config state = .ok curve)
    (per : getBaseRewardPerIncrement preset curve = .ok rate) :
    preset.reserveIssuanceAt config state ≤
      preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt curve.toNat + 2) * 54 / 64 +
        preset.reserveIssuance (reserveDepartingSum config.PQ_FORK_EPOCH state) rate.toNat +
        rate.toNat + 2 := by
  have bound := reserveIssuanceAt_le_departing within summed curved per
  have split := reserveIssuance_add_le (preset := preset) curve.toNat
    (reserveDepartingSum config.PQ_FORK_EPOCH state) rate.toNat
  have onCurve := reserveIssuance_curve_le per
  omega

/-! ## The stake-based wave charge

A run charges the reserve that leaves the curve by its stake, into a ghost accumulator, as it
charges the whistleblower rewards. Each epoch adds the departing stake at the largest rate of the
curve, the rate at a curve of one increment. -/

/-- The largest base reward per increment: the rate at a curve of one increment. -/
def Preset.rateCeiling (preset : Preset) : Nat :=
  preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt

/-- What one epoch adds to the ghost: the departing stake at the largest rate. -/
def Preset.reserveWave (preset : Preset) (config : Config) (state : BeaconState preset fork) :
    Nat :=
  preset.reserveIssuance (reserveDepartingSum config.PQ_FORK_EPOCH state) preset.rateCeiling

/-- The reserve issuance grows with the rate. -/
theorem reserveIssuance_mono_rate {reserve low high : Nat} (le : low ≤ high) :
    preset.reserveIssuance reserve low ≤ preset.reserveIssuance reserve high := by
  unfold Preset.reserveIssuance
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

/-- From the epoch split, the reserve issuance of a state is at most the steady bound of its curve,
the wave it adds to the ghost, and the rounding at the largest rate.

The curve must have a rate; its success follows from `perIncrement`. -/
theorem reserveIssuanceAt_le_wave {config : Config} (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {curve : Gwei} (curved : getBaseRewardTotal config state = .ok curve)
    (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ curve) :
    preset.reserveIssuanceAt config state ≤
      preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt curve.toNat + 2) * 54 / 64 +
        preset.reserveWave config state + preset.rateCeiling + 2 := by
  obtain ⟨rate, per, rateLe⟩ := getBaseRewardPerIncrement_le positive perIncrement low
  have split := reserveIssuanceAt_le_split within summed curved per
  have wave := reserveIssuance_mono_rate (preset := preset)
    (reserve := reserveDepartingSum config.PQ_FORK_EPOCH state) rateLe
  unfold Preset.reserveWave Preset.rateCeiling
  omega

/-! ## The ghost total telescopes against the stake that has not exited

The stake that has not exited by an epoch falls by at least the departing stake when the epoch
arrives, since a departing validator exits at that epoch. So over a run the departing stake is at
most the starting stake that has not exited, plus every rise of that stake between epochs: the
top-ups, deposits and effective balance rises of validators that have not exited. -/

/-- The effective balances of the validators whose exit epoch is after an epoch. -/
def unexitedStake (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((state.validators.data.toList.filter fun validator => epoch < validator.exitEpoch.toNat).map
    (·.effectiveBalance.toNat)).sum

/-- A filter that implies a second and excludes a third, with the third inside the second, sums to
at most the second less the third. -/
private theorem sum_filter_add_le {α : Type} (f : α → Nat) (p q r : α → Bool)
    (inside : ∀ a, p a = true → q a = true ∧ r a = false) (sub : ∀ a, r a = true → q a = true) :
    ∀ l : List α, ((l.filter p).map f).sum + ((l.filter r).map f).sum ≤ ((l.filter q).map f).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_filter_add_le f p q r inside sub rest
    by_cases hp : p a = true
    · obtain ⟨hq, hr⟩ := inside a hp
      simp [hp, hq, hr]
      omega
    · by_cases hr : r a = true
      · simp [hp, hr, sub a hr]
        omega
      · by_cases hq : q a = true
        · simp_all; omega
        · simp_all

/-- From PQ, at an epoch after genesis, the departing stake is at most the fall of the stake that has
not exited, from the epoch before to the epoch. -/
theorem reserveDepartingSum_add_le (pq : .pq ≤ fork) (pqForkEpoch : Epoch)
    (next : (getPreviousEpoch state).toNat + 1 = (getCurrentEpoch state).toNat) :
    reserveDepartingSum pqForkEpoch state + unexitedStake state (getCurrentEpoch state).toNat ≤
      unexitedStake state (getPreviousEpoch state).toNat := by
  unfold reserveDepartingSum unexitedStake
  refine sum_filter_add_le _ _ _ _ (fun validator held => ?_) (fun validator later => ?_) _
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at held
    obtain ⟨⟨before, left⟩, inactive⟩ := held
    have exit := exitEpoch_eq_of_departing pq next before left inactive
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, exit]
    omega
  · simp only [decide_eq_true_eq] at later ⊢
    omega

/-- Over a run of epochs, the departing stake telescopes.

`departing k` is at most `before k - after k`, and `before (k + 1)` exceeds `after k` by at most
`rise k`. Then the departing stake of the first `n` epochs is at most `before 0` plus the rises. -/
theorem sum_departing_le_telescope (departing before after rise : Nat → Nat)
    (fall : ∀ k, departing k + after k ≤ before k)
    (grow : ∀ k, before (k + 1) ≤ after k + rise k) :
    ∀ n, ((List.range n).map departing).sum + before n ≤
      before 0 + ((List.range n).map rise).sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have := fall n
    have := grow n
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil] at ih ⊢
    omega

/-- The stake that has not exited is at most the sum of the effective balances. -/
theorem unexitedStake_le_effectiveBalanceSum (epoch : Nat) :
    unexitedStake state epoch ≤ effectiveBalanceSum state := by
  unfold unexitedStake effectiveBalanceSum
  exact sum_map_filter_le

/-- The stake that has not exited falls as the epoch grows. -/
theorem unexitedStake_anti {early late : Nat} (le : early ≤ late) :
    unexitedStake state late ≤ unexitedStake state early := by
  unfold unexitedStake
  have := sum_filter_add_le (·.effectiveBalance.toNat)
    (fun _ => false) (fun validator : Validator => decide (early < validator.exitEpoch.toNat))
    (fun validator => decide (late < validator.exitEpoch.toNat)) (fun _ held => by cases held)
    (fun validator later => by simp only [decide_eq_true_eq] at later ⊢; omega)
    state.validators.data.toList
  simpa using this

/-! ## The run charge of the reserve

Each epoch of a run charges the steady part of the reserve issuance, at a curve bounded by the
budget, and adds the departing stake to a ghost. The ghost total is an input: the run supplies a
bound on the departing stake it has summed. -/

/-- The steady reserve charge of one epoch at a curve bound: the issuance bound of the curve and
the rounding at the largest rate. -/
def Preset.reserveSteady (preset : Preset) (curveBound : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt curveBound + 2) * 54 / 64 + preset.rateCeiling + 2

/-- The steady charge grows with the curve bound. -/
theorem reserveSteady_mono {low high : Nat} (le : low ≤ high) :
    preset.reserveSteady low ≤ preset.reserveSteady high := by
  unfold Preset.reserveSteady
  have := Nat.div_le_div_right (c := 64) (Nat.mul_le_mul_right 54
    (Nat.mul_le_mul_left preset.BASE_REWARD_FACTOR.toNat
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt le) 2)))
  omega

/-- The reserve issuance of a state is at most the steady charge at the curve bound of a budget,
plus the wave that the state adds to the ghost.

The sum of the effective balances must be at most the budget, and the curve bound must fit. -/
theorem reserveIssuanceAt_le_steady {config : Config} {budget : Nat}
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state ≤ budget)
    (fits : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget < 2 ^ 64)
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64) :
    preset.reserveIssuanceAt config state ≤
      preset.reserveSteady (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget) +
        preset.reserveWave config state := by
  obtain ⟨curve, curved, low, high⟩ := getBaseRewardTotal_le (config := config) within summed fits
  have wave := reserveIssuanceAt_le_wave within (by omega) positive perIncrement curved low
  have steady := reserveSteady_mono (preset := preset) high
  unfold Preset.reserveSteady at steady ⊢
  omega

/-- A sum of reserve issuances at one rate is at most the issuance of the summed reserve. -/
theorem sum_reserveIssuance_le (rate : Nat) :
    ∀ xs : List Nat, (xs.map (preset.reserveIssuance · rate)).sum ≤
      preset.reserveIssuance xs.sum rate
  | [] => by simp [Preset.reserveIssuance]
  | x :: rest => by
    have ih := sum_reserveIssuance_le rate rest
    simp only [List.map_cons, List.sum_cons]
    unfold Preset.reserveIssuance at ih ⊢
    have increments := Nat.div_add_div_le_add_div (x := x) (y := rest.sum)
      (z := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    have scaled := Nat.mul_le_mul_right 54 (Nat.mul_le_mul_right rate increments)
    have outer := Nat.div_add_div_le_add_div
      (x := x / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * rate * 54)
      (y := rest.sum / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * rate * 54) (z := 64)
    have spread : (x / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        rest.sum / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * rate * 54 =
        x / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * rate * 54 +
          rest.sum / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * rate * 54 := by
      rw [Nat.add_mul, Nat.add_mul]
    have := Nat.div_le_div_right (c := 64) scaled
    omega

/-- The reserve charge of a run of epoch states: each state's reserve issuance, summed, is at most
the steady charge of each epoch plus the departing stake of the ghost at the largest rate.

`ghost` bounds the departing stake that the run sums; the run supplies it. -/
theorem sum_reserveIssuanceAt_le {config : Config} {budget ghost : Nat}
    (states : List (BeaconState preset fork))
    (within : ∀ s ∈ states, s.RegistryWithinLimit)
    (summed : ∀ s ∈ states, effectiveBalanceSum s ≤ budget)
    (fits : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget < 2 ^ 64)
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (departed : (states.map (reserveDepartingSum config.PQ_FORK_EPOCH)).sum ≤ ghost) :
    (states.map (preset.reserveIssuanceAt config)).sum ≤
      states.length *
          preset.reserveSteady (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget) +
        preset.reserveIssuance ghost preset.rateCeiling := by
  have each : (states.map (preset.reserveIssuanceAt config)).sum ≤
      (states.map fun s =>
        preset.reserveSteady (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget) +
          preset.reserveWave config s).sum :=
    sum_map_le_sum_map fun s member =>
      reserveIssuanceAt_le_steady (within s member) (summed s member) fits positive perIncrement
  rw [List.sum_map_add, List.map_const', List.sum_replicate,
    show ∀ n a : Nat, n • a = n * a from fun _ _ => rfl] at each
  have waves := sum_reserveIssuance_le (preset := preset) preset.rateCeiling
    (states.map (reserveDepartingSum config.PQ_FORK_EPOCH))
  rw [List.map_map] at waves
  have capped := reserveIssuance_mono (preset := preset) (rate := preset.rateCeiling) departed
  unfold Preset.reserveWave at each
  have same : (states.map fun s => preset.reserveIssuance
      (reserveDepartingSum config.PQ_FORK_EPOCH s) preset.rateCeiling).sum =
      ((states.map ((preset.reserveIssuance · preset.rateCeiling) ∘
        reserveDepartingSum config.PQ_FORK_EPOCH))).sum := rfl
  omega

/-! ## The allowance of the rises of the unexited stake

The run allows the unexited stake to rise by its start gaps and bands, and per epoch by the inflow
weighted by a factor of the hysteresis. The factor is `HYSTERESIS_UPWARD_MULTIPLIER` over
`HYSTERESIS_UPWARD_MULTIPLIER - HYSTERESIS_QUOTIENT`: an effective balance rises when the balance
passes the upward band, at most the gain since it was last set plus a rounding gap below one
increment. The downward multiplier does not enter: a fall sets the effective balance to the rounded
balance, which leaves the same gap. -/

/-- The numerator of the hysteresis factor on the inflow. -/
def Preset.liftFactorNum (preset : Preset) : Nat := preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat

/-- The denominator of the hysteresis factor on the inflow. -/
def Preset.liftFactorDen (preset : Preset) : Nat :=
  preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat - preset.HYSTERESIS_QUOTIENT.toNat

/-- On mainnet the factor is 5 over 1. -/
theorem Preset.liftFactor_mainnet :
    Preset.mainnet.liftFactorNum = 5 ∧ Preset.mainnet.liftFactorDen = 1 := by decide

/-- A pending deposit to a withdrawn target credits outside the churn, but not the unexited stake:
under `ExitsOrdered`, a target whose withdrawable epoch is below the next epoch has exited by the
current one. -/
theorem not_unexited_of_withdrawn {validator : Validator} {current : Epoch}
    (ordered : validator.exitEpoch ≤ validator.withdrawableEpoch)
    (next : current.toNat + 1 < 2 ^ 64)
    (withdrawn : validator.withdrawableEpoch < current + 1) :
    ¬ current.toNat < validator.exitEpoch.toNat := by
  have le := UInt64.le_iff_toNat_le.mp ordered
  have lt := UInt64.lt_iff_toNat_lt.mp withdrawn
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt next] at lt
  omega

/-! ## Totality -/

/-- A bound on the reserve credit of one validator: the base reward bound times the weights of the
flags, 54, times the increments of the budget, over 64.

The flags of the previous epoch can be set by more increments than are active, so the bound counts
the increments of the budget. -/
def Preset.reserveCreditCeiling (preset : Preset) (budget : Nat) : Nat :=
  preset.baseRewardCeiling * 54 * preset.budgetIncrements budget / 64

/-- A sum of flag rewards succeeds when each product fits, and is at most its weights in the base
reward times a bound on the increments, over 64. -/
private theorem foldlM_flagReward_exists {base denominator activeIncrements : Gwei} {bound : Nat}
    (scaled : denominator.toNat = activeIncrements.toNat * 64)
    (positive : 1 ≤ activeIncrements.toNat) (one : 1 ≤ bound) :
    ∀ (pairs : List (UInt64 × Gwei)) (acc : Gwei),
      (∀ pair ∈ pairs, pair.2.toNat ≤ bound ∧ base.toNat * pair.1.toNat * bound < 2 ^ 64) →
      acc.toNat * 64 + base.toNat * (pairs.map (·.1.toNat)).sum * bound < 2 ^ 64 * 64 →
      ∃ reward, pairs.foldlM (init := acc) (fun reward (weight, increments) => do
          addChecked reward (← divChecked (← mulChecked (← mulChecked base weight) increments)
            denominator)) = .ok reward ∧
        reward.toNat * 64 ≤ acc.toNat * 64 + base.toNat * (pairs.map (·.1.toNat)).sum * bound
  | [], acc, _, _ => ⟨acc, rfl, by simp⟩
  | (weight, increments) :: rest, acc, each, room => by
    obtain ⟨few, fits⟩ := each _ List.mem_cons_self
    have weighted : base.toNat * weight.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ one) fits
    have product : (base * weight).toNat * increments.toNat < 2 ^ 64 := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt weighted]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ few) fits
    have nonzero : denominator ≠ 0 := fun zero => by
      have := congrArg UInt64.toNat zero
      rw [scaled, UInt64.toNat_zero] at this
      omega
    -- One flag earns at most its weight in the base reward times the bound, over 64.
    have termLe : ((base * weight * increments) / denominator).toNat * 64 ≤
        base.toNat * weight.toNat * bound := by
      rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt product, UInt64.toNat_mul,
        Nat.mod_eq_of_lt weighted, scaled]
      have smaller : base.toNat * weight.toNat * increments.toNat /
          (activeIncrements.toNat * 64) ≤ base.toNat * weight.toNat * increments.toNat / 64 :=
        Nat.div_le_div_left (by omega) (by omega)
      have most := Nat.div_mul_le_self (base.toNat * weight.toNat * increments.toNat) 64
      have raised : base.toNat * weight.toNat * increments.toNat ≤
          base.toNat * weight.toNat * bound := Nat.mul_le_mul_left _ few
      have := Nat.mul_le_mul_right 64 smaller
      omega
    simp only [List.map_cons, List.sum_cons] at room ⊢
    have spread : base.toNat * (weight.toNat + (rest.map (·.1.toNat)).sum) * bound =
        base.toNat * weight.toNat * bound + base.toNat * (rest.map (·.1.toNat)).sum * bound := by
      rw [Nat.mul_add, Nat.add_mul]
    rw [spread] at room ⊢
    have sumFits : acc.toNat + ((base * weight * increments) / denominator).toNat < 2 ^ 64 := by
      omega
    obtain ⟨reward, folded, bounded⟩ := foldlM_flagReward_exists scaled positive one rest
      (acc + (base * weight * increments) / denominator)
      (fun pair member => each pair (List.mem_cons_of_mem _ member))
      (by rw [toNat_add_of_lt sumFits]; omega)
    refine ⟨reward, ?_, ?_⟩
    · rw [List.foldlM_cons, bind_ok_iff]
      refine ⟨_, ?_, folded⟩
      simp only [bind, Except.bind, mulChecked_of_lt weighted, mulChecked_of_lt product,
        divChecked, nonzero, ite_false, addChecked_of_lt sumFits]
    · rw [toNat_add_of_lt sumFits] at bounded
      omega

/-- The reward of a reserve validator succeeds when each flag has at most a bound of increments,
and the active increments are positive and fit with the weight denominator.

It is then at most the base reward times the weights, 54, times the bound, over 64. -/
theorem reserveFlagReward_exists_ok {base activeIncrements : Gwei} {parts : List Gwei}
    {bound : Nat} (one : 1 ≤ bound) (positive : 1 ≤ activeIncrements.toNat)
    (active : activeIncrements.toNat * 64 < 2 ^ 64)
    (each : ∀ part ∈ parts, part.toNat ≤ bound) (fits : base.toNat * 26 * bound < 2 ^ 64) :
    ∃ reward, reserveFlagReward base parts activeIncrements = .ok reward ∧
      reward.toNat * 64 ≤ base.toNat * 54 * bound := by
  have weight : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  have denominatorOk : mulChecked activeIncrements WEIGHT_DENOMINATOR =
      .ok (activeIncrements * WEIGHT_DENOMINATOR) := mulChecked_of_lt (by rw [weight]; exact active)
  have scaled : (activeIncrements * WEIGHT_DENOMINATOR).toNat = activeIncrements.toNat * 64 := by
    rw [UInt64.toNat_mul, weight, Nat.mod_eq_of_lt active]
  have weights := sum_zip_weights_le parts
  have small : ∀ pair ∈ PARTICIPATION_FLAG_WEIGHTS.zip parts, pair.1.toNat ≤ 26 := by
    intro pair member
    have inList := (List.of_mem_zip member).1
    simp only [PARTICIPATION_FLAG_WEIGHTS, TIMELY_SOURCE_WEIGHT, TIMELY_TARGET_WEIGHT,
      TIMELY_HEAD_WEIGHT, List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with same | same | same <;> rw [same] <;> decide
  have total : base.toNat * ((PARTICIPATION_FLAG_WEIGHTS.zip parts).map (·.1.toNat)).sum * bound ≤
      base.toNat * 54 * bound :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ weights)
  obtain ⟨reward, folded, bounded⟩ := foldlM_flagReward_exists scaled positive one
    (PARTICIPATION_FLAG_WEIGHTS.zip parts) 0
    (fun pair member => ⟨each _ (List.of_mem_zip member).2,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (small pair member)))
        fits⟩)
    (by
      have triple : base.toNat * 54 * bound ≤ 3 * (base.toNat * 26 * bound) := by
        calc base.toNat * 54 * bound ≤ base.toNat * (3 * 26) * bound :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
          _ = 3 * (base.toNat * 26 * bound) := by ac_rfl
      simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
      omega)
  refine ⟨reward, ?_, by simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at bounded; omega⟩
  unfold reserveFlagReward liftArith
  rw [liftAccessor_ok, mapError_ok_iff, bind_ok_iff]
  exact ⟨_, denominatorOk, folded⟩

/-- A fold over distinct keys succeeds when each step from a ready state succeeds, keeps a global
property and keeps the other keys ready. -/
private theorem foldlM_exists_ok_of_distinct_inv {α σ ε : Type} {step : σ → α → Except ε σ}
    (key : α → Nat) (Ready : σ → α → Prop) (G : σ → Prop)
    (advance : ∀ last x, Ready last x → G last → ∃ next, step last x = .ok next ∧ G next ∧
      ∀ y, key y ≠ key x → Ready last y → Ready next y) :
    ∀ (xs : List α) (start : σ), (xs.map key).Nodup → (∀ x ∈ xs, Ready start x) → G start →
      ∃ out, xs.foldlM step start = .ok out ∧ G out
  | [], start, _, _, holds => ⟨start, rfl, holds⟩
  | x :: rest, start, distinct, ready, holds => by
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨next, stepped, kept, keeps⟩ := advance start x (ready x List.mem_cons_self) holds
    obtain ⟨out, folded, final⟩ := foldlM_exists_ok_of_distinct_inv key Ready G advance rest next
      distinct.2 (fun y member => keeps y (fun same => distinct.1 (same ▸ List.mem_map_of_mem member))
        (ready y (List.mem_cons_of_mem _ member))) kept
    exact ⟨out, by rw [List.foldlM_cons, stepped]; exact folded, final⟩

/-- From PQ, the reserve rewards succeed under the bounds of the rewards of the active set.

The reserve quotient must be positive, the curve must have room, and the finalized epoch must be at
most the previous epoch.

Each balance before the stage must be at most a ceiling that leaves room for one reserve credit.

Each reserve validator is credited once, so each balance after the stage is at most the ceiling
plus that credit. -/
theorem processReserveRewards_total {config : Config} {pq : .pq ≤ fork}
    {budget scoreBound ceiling : Nat}
    -- The divisors must be positive, and the bounds of the rewards must fit.
    (positive : preset.DivisorsPositive) (fit : RewardsFit preset config budget scoreBound)
    (quotient : config.RESERVE_REWARD_QUOTIENT ≠ 0)
    -- The registry must stay within its limit, with one balance for each validator.
    (within : state.RegistryWithinLimit) (matched : BalancesMatch state)
    -- Each effective balance must be at most the largest cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance)
    -- The sum of the effective balances must be at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- Each balance must be at most the ceiling, with room for one credit.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ ceiling)
    (room : ceiling + preset.reserveCreditCeiling budget < 2 ^ 64)
    -- The test for a leak must succeed, and each list of flags must match the registry.
    (finalized : FinalizedSettled state) (sized : ParticipationMatches state)
    -- The curve of the base reward must fit.
    (curveRoom : BaseRewardRoom config state) :
    ∃ after, processReserveRewards config state pq = .ok after ∧
      ∀ balance ∈ after.balances.data,
        balance.toNat ≤ ceiling + preset.reserveCreditCeiling budget := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have okBind {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
  have liftOk {α : Type} (a : α) : liftAccessor (.ok a : Except AccessorError α) = .ok a := rfl
  have widen : ∀ balance ∈ state.balances.data,
      balance.toNat ≤ ceiling + preset.reserveCreditCeiling budget :=
    fun balance member => Nat.le_trans (funded balance member) (Nat.le_add_right _ _)
  unfold processReserveRewards
  split
  · exact ⟨state, rfl, widen⟩
  rw [isInInactivityLeak_eq_ok finalized, okBind]
  split
  · exact ⟨state, rfl, widen⟩
  have budgetLt : budget < 2 ^ 64 := fit.budget_lt
  have summedLt : effectiveBalanceSum state < 2 ^ 64 := Nat.lt_of_le_of_lt summed budgetLt
  obtain ⟨total, totalOk, low, highCases⟩ := getTotalActiveBalance_exists_ok within summedLt
  have high : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
    rcases highCases with same | le
    · rw [same]
      exact Nat.le_max_left _ _
    · omega
  obtain ⟨curve, curveOk, curveLow⟩ :=
    (getBaseRewardTotal_ok_iff_room pq within summedLt).mpr curveRoom
  obtain ⟨per, perOk, perLe⟩ :=
    getBaseRewardPerIncrement_le positive.increment fit.perIncrement curveLow
  have one := one_le_budgetIncrements positive.increment budget
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive.increment (UInt64.toNat_inj.mp (by simpa using zero))
  -- The active increments are at least one and at most those of the budget.
  have activeLow : 1 ≤ (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    rw [UInt64.toNat_div]
    exact (Nat.le_div_iff_mul_le incPos).mpr (by simpa using UInt64.le_iff_toNat_le.mp low)
  have activeHigh := toNat_div_le_budgetIncrements high
  have activeFits : (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat * 64 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ activeHigh) fit.activeIncrements
  -- Each flag has at most the increments of the budget.
  obtain ⟨parts, partsOk, partsLe⟩ := mapM_exists_ok_forall
    (f := fun flagIndex : Nat => do
      let participating ← liftAccessor (getUnslashedParticipatingIndices state altair
        flagIndex.toUInt64 (getPreviousEpoch state))
      return (← liftAccessor (getTotalBalance state participating)) /
        preset.EFFECTIVE_BALANCE_INCREMENT)
    (holds := fun part : Gwei => part.toNat ≤ preset.budgetIncrements budget)
    (List.range PARTICIPATION_FLAG_WEIGHTS.length) fun flagIndex _ => by
      obtain ⟨indices, listed, inside⟩ := getUnslashedParticipatingIndices_exists_ok within altair
        flagIndex.toUInt64 (Or.inl rfl) sized
      obtain ⟨balance, weighed, balanceLe⟩ := getTotalBalance_exists_ok inside summedLt
      refine ⟨balance / preset.EFFECTIVE_BALANCE_INCREMENT, ?_,
        toNat_div_le_budgetIncrements (Nat.le_trans balanceLe (max_le_max_left _ summed))⟩
      simp only [listed, weighed, liftOk, okBind]
      rfl
  obtain ⟨indices, indicesOk, distinct, inside⟩ :=
    getReserveValidatorIndices_exists_ok within config.PQ_FORK_EPOCH (getPreviousEpoch state)
  rw [totalOk, liftOk, okBind, curveOk, liftOk, okBind, partsOk, okBind, indicesOk, liftOk, okBind]
  -- Each reserve validator is credited once, from a balance at most the ceiling.
  refine Exists.imp (fun after (held : _ ∧ (_ ∧ _ ∧ _)) => ⟨held.1, held.2.2.2⟩)
    (foldlM_exists_ok_of_distinct_inv UInt64.toNat
      (fun (s : BeaconState preset fork) (x : ValidatorIndex) =>
        x.toNat < state.validators.data.size ∧
          ∀ balance, s.balances.data[x.toNat]? = some balance → balance.toNat ≤ ceiling)
      (fun s => s.validators = state.validators ∧
        s.balances.data.size = state.balances.data.size ∧
        ∀ balance ∈ s.balances.data, balance.toNat ≤ ceiling + preset.reserveCreditCeiling budget)
      ?_ indices state distinct
      (fun x member => ⟨(inside x member).1,
        fun balance read => funded balance (Array.mem_of_getElem? read)⟩) ⟨rfl, rfl, widen⟩)
  intro s x ⟨xInside, ready⟩ ⟨validators, sizes, bounded⟩
  have liftArithOk {α : Type} (a : α) : liftArith (.ok a : Except ArithError α) = .ok a := rfl
  have xIn : x.toNat < s.validators.data.size := by rw [validators]; exact xInside
  have found : s.validators.data[x.toNat]? = some s.validators.data[x.toNat] :=
    Array.getElem?_eq_getElem xIn
  rw [getValidator_eq_ok_iff.mpr found, liftOk, okBind]
  split
  · exact ⟨s, rfl, ⟨validators, sizes, bounded⟩, fun _ _ held => held⟩
  -- The base reward fits under its bound.
  have ceilingLt : preset.baseRewardCeiling < 2 ^ 64 := by
    have numerator := fit.flagNumerator _ (List.getElem_mem (l := PARTICIPATION_FLAG_WEIGHTS)
      (n := 0) (by decide))
    have weight : 0 < PARTICIPATION_FLAG_WEIGHTS[0].toNat := by decide
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ weight)
      (Nat.le_mul_of_pos_right _ one)) numerator
  have member : s.validators.data[x.toNat] ∈ state.validators.data := by
    rw [← validators]
    exact Array.getElem_mem xIn
  obtain ⟨base, baseOk, baseLe⟩ :=
    getBaseReward_le altair perOk perLe ceilingLt found (capped _ member)
  have baseFits : base.toNat * 26 * preset.budgetIncrements budget < 2 ^ 64 := by
    have numerator := fit.flagNumerator _ (List.getElem_mem (l := PARTICIPATION_FLAG_WEIGHTS)
      (n := 1) (by decide))
    have weight : PARTICIPATION_FLAG_WEIGHTS[1].toNat = 26 := by decide
    rw [weight] at numerator
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ baseLe)) numerator
  obtain ⟨reward, rewardOk, rewardLe⟩ :=
    reserveFlagReward_exists_ok one activeLow activeFits partsLe baseFits
  have divided : divChecked reward config.RESERVE_REWARD_QUOTIENT =
      .ok (reward / config.RESERVE_REWARD_QUOTIENT) := by
    unfold divChecked
    simp [quotient]
  -- The credit is at most the reward, so at most the credit bound.
  have shareLe : reward / config.RESERVE_REWARD_QUOTIENT ≤ reward := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div]
    exact Nat.div_le_self _ _
  have creditLe : (reward - reward / config.RESERVE_REWARD_QUOTIENT).toNat ≤
      preset.reserveCreditCeiling budget := by
    rw [UInt64.toNat_sub_of_le _ _ shareLe]
    unfold Preset.reserveCreditCeiling
    have scaled := Nat.mul_le_mul_right (preset.budgetIncrements budget)
      (Nat.mul_le_mul_right 54 baseLe)
    have : reward.toNat ≤ base.toNat * 54 * preset.budgetIncrements budget / 64 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr rewardLe
    exact Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans this (Nat.div_le_div_right scaled))
  have bIn : x.toNat < s.balances.data.size := by
    rw [sizes, matched]
    exact xInside
  have held := ready _ (Array.getElem?_eq_getElem bIn)
  have fits : s.balances.data[x.toNat].toNat +
      (reward - reward / config.RESERVE_REWARD_QUOTIENT).toNat < 2 ^ 64 := by omega
  have raised : increaseBalance s x (reward - reward / config.RESERVE_REWARD_QUOTIENT) =
      .ok (s.putBalance x.toNat bIn
        (s.balances.data[x.toNat] + (reward - reward / config.RESERVE_REWARD_QUOTIENT))) :=
    increaseBalance_eq_ok_iff.mpr ⟨bIn, fits, rfl⟩
  rw [baseOk, liftOk, okBind, rewardOk, okBind, divided, liftArithOk, liftOk, okBind, raised,
    liftOk]
  refine ⟨_, rfl, ⟨validators, by simp [BeaconState.putBalance, sizes], ?_⟩, ?_⟩
  · intro balance written
    simp only [BeaconState.putBalance] at written
    obtain ⟨j, jIn, rfl⟩ := Array.getElem_of_mem written
    by_cases same : j = x.toNat
    · subst same
      simp only [Array.getElem_set_self]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
      omega
    · simp only [Array.size_set] at jIn
      simp only [Array.getElem_set, Ne.symm same, ↓reduceIte]
      exact bounded _ (Array.getElem_mem jIn)
  · intro y apart ⟨yInside, earlier⟩
    refine ⟨yInside, fun balance read => earlier balance ?_⟩
    simp only [BeaconState.putBalance] at read
    simpa only [Array.getElem?_set, Ne.symm apart, ↓reduceIte] using read

end EthLib.Consensus
