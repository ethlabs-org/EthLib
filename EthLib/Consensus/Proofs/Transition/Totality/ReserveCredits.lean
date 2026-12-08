module

public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.Reserve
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
    -- The registry must be within its limit.
    (within : state.RegistryWithinLimit)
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
    sum_getReserveValidatorIndices within indicesOk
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

/-- From Altair, the reserve stage after the first three steps of the epoch credits at most the
reserve of the previous epoch, in whole increments, times the base reward per increment of the
curve, times 54/64.

The premises are those of the rewards of the active set, read at the state before the epoch, with
the curve and its rate.

Before PQ the stage keeps the state.

The stage keeps the registry and the queue of pending deposits. -/
theorem reserveRewards_balanceSum_le_of_head {config : Config} {checks : SignatureChecks}
    {rewarded reserved : BeaconState preset fork} (altair : .altair ≤ fork)
    -- The registry must be within its limit.
    (within : state.RegistryWithinLimit)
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
    (head : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state rewarded)
    (edge : EpochStage.Edge config checks .reserveRewards rewarded reserved) :
    reserved.validators = rewarded.validators ∧
      reserved.pendingDeposits = rewarded.pendingDeposits ∧
      balanceSum reserved * 64 ≤ balanceSum rewarded * 64 +
        reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state) /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat * 54 := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · obtain ⟨validators, slot, previous, current⟩ := head.rewardReads altair
    obtain ⟨activeSame, totalSame, indicesSame, previousSame, curveSame, reserveSame, limit⟩ :=
      reserveReads_congr (config := config) validators slot previous current
    rw [← reserveSame, ← previousSame]
    refine processReserveRewards_balanceSum_le (limit.mpr within) (activeSame.trans active)
      (fun altair flagIndex indices balance listed summed => ?_) (curveSame.trans curved) per edge
    rw [indicesSame, previousSame] at listed
    rw [totalSame] at summed
    exact signed altair flagIndex indices balance listed summed
  · subst edge
    exact ⟨rfl, rfl, Nat.le_add_right _ _⟩

end EthLib.Consensus
