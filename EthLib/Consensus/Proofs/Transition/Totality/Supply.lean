module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Base.Proofs.Nat
import Mathlib.Tactic.Ring
import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad
import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# Proofs: the supply grows by at most the issuance over one epoch

The ceiling on a balance after the rewards grows about 4.5 times per epoch on mainnet.

So it cannot bound the next epoch.

The supply grows slowly: the sum of the balances and of the amounts of the pending deposits.

From Altair, only the rewards of the three flags raise it in the epoch transition.

The pending deposits move amounts from the queue to the balances, or drop them.

The other steps keep or lower the balances.

When no flag was set by more balance than is active, the rise over one epoch is small.

The effective balances follow the balances within the hysteresis band.

So their sum stays at most a fixed multiple of the sum of the balances, 4/3 on mainnet.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A bound on what the rewards of one epoch add to the supply, from Altair.

It is the base reward factor times two more than the root of the active balance, times 54/64.

The weights of the three flags add up to 54, out of a denominator of 64. -/
def Preset.epochIssuance (preset : Preset) (total : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt total + 2) * 54 / 64

/-- The bound on the issuance grows with the active balance. -/
theorem Preset.epochIssuance_mono {total total' : Nat} (le : total ≤ total') :
    preset.epochIssuance total ≤ preset.epochIssuance total' := by
  unfold Preset.epochIssuance
  gcongr

/-- On mainnet, at an active balance of `2^57` Gwei, the issuance bound is below `2^35` Gwei.

That is about 1.44 * 10^8 ETH at stake, and about 20.5 ETH of rewards. -/
theorem Preset.epochIssuance_mainnet : Preset.mainnet.epochIssuance (2 ^ 57) < 2 ^ 35 := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.epochIssuance, root]
  decide

/-- A whole number of increments within the downward band is at most a multiple of the balance.

The band is the increment over the quotient, times the multiplier. -/
private theorem aligned_mul_le {increment quotient multiplier value balance : Nat}
    (aligned : value % increment = 0)
    (band : value ≤ balance + increment / quotient * multiplier) :
    value * (quotient - multiplier) ≤ balance * quotient := by
  rcases Nat.eq_zero_or_pos value with rfl | positive
  · simp
  have large : increment ≤ value := Nat.le_of_dvd positive (Nat.dvd_of_mod_eq_zero aligned)
  have scaled : value * quotient ≤
      balance * quotient + increment / quotient * quotient * multiplier := by
    calc value * quotient ≤ (balance + increment / quotient * multiplier) * quotient :=
          Nat.mul_le_mul_right _ band
      _ = balance * quotient + increment / quotient * quotient * multiplier := by
          rw [Nat.add_mul, Nat.mul_right_comm]
  have small : increment / quotient * quotient * multiplier ≤ value * multiplier :=
    Nat.mul_le_mul_right _ ((Nat.div_mul_le_self _ _).trans large)
  rw [Nat.mul_sub]
  omega

/-- An updated effective balance is at most a multiple of the balance, if the old one is aligned.

The multiple is the hysteresis quotient over that quotient less the downward multiplier. -/
private theorem updatedEffectiveBalance_mul_le {largest balance effectiveBalance result : Gwei}
    (aligned : effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result.toNat *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balance.toNat * preset.HYSTERESIS_QUOTIENT.toNat := by
  have band := updatedEffectiveBalance_le_add computed
  rw [Preset.downwardBand, UInt64.toNat_div] at band
  rcases updatedEffectiveBalance_eq_or_le computed with rfl | ⟨below, -⟩
  · refine aligned_mul_le (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ?_ band
    rw [← UInt64.toNat_mod, aligned]
    rfl
  · exact Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp below) (Nat.sub_le _ _)

/-- The sum of the balances reads them at each position below their size. -/
private theorem balanceSum_eq_sum_range (state : BeaconState preset fork) :
    balanceSum state = ((List.range state.balances.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
  unfold balanceSum
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [Array.getElem?_eq_getElem (by simpa using first)]

/-- Each effective balance is at most the hysteresis multiple of its balance.

The multiple is the hysteresis quotient over that quotient less the downward multiplier.

A position past the registry reads zero, and so does a missing balance. -/
def EffectiveWithinBalances (state : BeaconState preset fork) : Prop :=
  ∀ i : Nat, ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 *
      (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
    ((state.balances.data[i]?).map (·.toNat)).getD 0 * preset.HYSTERESIS_QUOTIENT.toNat

/-- With each effective balance within the multiple of its balance, so is their sum.

The balances and the registry must have the same size. -/
theorem EffectiveWithinBalances.effectiveBalanceSum_le (within : EffectiveWithinBalances state)
    (matched : BalancesMatch state) :
    effectiveBalanceSum state *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balanceSum state * preset.HYSTERESIS_QUOTIENT.toNat := by
  rw [effectiveBalanceSum_eq_sum_range, balanceSum_eq_sum_range, matched,
    ← sum_map_mul_right, ← sum_map_mul_right]
  exact sum_map_le_sum_map fun index _ => within index

/-- After the update of the effective balances, each is within the multiple of its balance.

The balances and the registry must have the same size. -/
theorem EffectiveWithinBalances.of_processEffectiveBalanceUpdates (matched : BalancesMatch state)
    -- Each effective balance before the update must be a whole number of increments.
    (aligned : EffectiveBalancesAligned state)
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    EffectiveWithinBalances after := by
  intro index
  have sizes := sameSizes_processEffectiveBalanceUpdates computed
  rw [processEffectiveBalanceUpdates_balances computed]
  by_cases inside : index < state.validators.data.size
  · have found := Array.getElem?_eq_getElem inside
    have owned := Array.getElem?_eq_getElem (xs := state.balances.data)
      (by rw [matched]; exact inside)
    obtain ⟨effectiveBalance, updated, scalar⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap computed found owned
    rw [updated, owned]
    exact updatedEffectiveBalance_mul_le (aligned _ (Array.getElem_mem _)) scalar
  · have outside : after.validators.data.size ≤ index := by rw [sizes.1]; omega
    simp [Array.getElem?_eq_none outside]

/-- After the update of the effective balances, their sum is at most a multiple of the balances.

The multiple is the hysteresis quotient over that quotient less the downward multiplier.

It says something only when the downward multiplier is below the quotient.

The balances and the registry must have the same size. -/
theorem processEffectiveBalanceUpdates_effectiveBalanceSum_le (matched : BalancesMatch state)
    -- Each effective balance before the update must be a whole number of increments.
    (aligned : EffectiveBalancesAligned state)
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    -- On mainnet the multiple is 4/3.
    effectiveBalanceSum after *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balanceSum after * preset.HYSTERESIS_QUOTIENT.toNat := by
  -- The effective balances follow the balances within the hysteresis band.
  --
  -- Each positive effective balance is a whole number of increments.
  --
  -- So the band is a fraction of it.
  have sizes := sameSizes_processEffectiveBalanceUpdates computed
  rw [effectiveBalanceSum_eq_sum_range, balanceSum_eq_sum_range,
    processEffectiveBalanceUpdates_balances computed, sizes.1, matched,
    ← sum_map_mul_right, ← sum_map_mul_right]
  refine sum_map_le_sum_map fun index member => ?_
  have inside := List.mem_range.mp member
  have found := Array.getElem?_eq_getElem inside
  have owned := Array.getElem?_eq_getElem (xs := state.balances.data)
    (by rw [matched]; exact inside)
  obtain ⟨effectiveBalance, updated, scalar⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap computed found owned
  rw [updated, owned]
  exact updatedEffectiveBalance_mul_le (aligned _ (Array.getElem_mem _)) scalar

/-- A positive total times a factor, over its root, is at most the factor times the root plus 2. -/
theorem mul_div_sqrt_le {total : Nat} (positive : 0 < total) (factor : Nat) :
    total * factor / Nat.sqrt total ≤ factor * (Nat.sqrt total + 2) := by
  have rootPositive : 0 < Nat.sqrt total := Nat.sqrt_pos.mpr positive
  -- The total is below the square of the root plus one.
  have below : total ≤ Nat.sqrt total * (Nat.sqrt total + 2) := by
    have := Nat.lt_succ_sqrt total
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_add] at this
    rw [Nat.mul_add]
    omega
  calc total * factor / Nat.sqrt total
      ≤ Nat.sqrt total * ((Nat.sqrt total + 2) * factor) / Nat.sqrt total := by
        refine Nat.div_le_div_right ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ below
    _ = factor * (Nat.sqrt total + 2) := by
        rw [Nat.mul_div_cancel_left _ rootPositive, Nat.mul_comm]

/-- Whole increments of a positive total, times one increment's share of a factor, are bounded.

The share is the increment times the factor over the root of the total.

The bound is the factor times the root plus 2. -/
theorem div_mul_div_sqrt_le {total increment : Nat} (positive : 0 < total) (factor : Nat) :
    total / increment * (increment * factor / Nat.sqrt total) ≤
      factor * (Nat.sqrt total + 2) :=
  Nat.le_trans (div_mul_div_le_mul_div _ _ _ _) (mul_div_sqrt_le positive _)

/-- The rise of the rewards over one epoch is at most the issuance bound.

The rise is one base reward per increment for each active increment, times 54/64. -/
private theorem rise_le_epochIssuance {total increment : Nat} (positive : 0 < total) :
    total / increment * (increment * preset.BASE_REWARD_FACTOR.toNat / Nat.sqrt total) * 54 / 64 ≤
      preset.epochIssuance total := by
  unfold Preset.epochIssuance
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (div_mul_div_sqrt_le positive _))

/-- The base reward per increment is the increment times the factor over the root of the total.

It succeeds when the total is at least one positive increment and the product fits. -/
private theorem getBaseRewardPerIncrement_eq
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (low : preset.EFFECTIVE_BALANCE_INCREMENT ≤ total) :
    ∃ per, getBaseRewardPerIncrement preset total = .ok per ∧
      per.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        Nat.sqrt total.toNat := by
  have root := toNat_integerSquareroot total
  have rootPositive : 0 < Nat.sqrt total.toNat :=
    Nat.sqrt_pos.mpr (Nat.lt_of_lt_of_le positive (UInt64.le_iff_toNat_le.mp low))
  have nonzero : integerSquareroot total ≠ 0 := fun zero => by
    rw [zero, UInt64.toNat_zero] at root
    omega
  have computed : getBaseRewardPerIncrement preset total =
      .ok (preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
        integerSquareroot total) := by
    simp only [getBaseRewardPerIncrement, liftArith, mulChecked_of_lt fits, bind, Except.bind,
      divChecked, nonzero, ite_false, Except.mapError]
  exact ⟨_, computed, toNat_getBaseRewardPerIncrement computed⟩

/-- Two states with the same registry, attesting sets, slot and flags read the rewards alike.

These are the total active balance, the total balance of indices and the participating indices.

From PQ the active set reads the attesting sets, against the epoch of the upgrade.

The previous epoch is the same too.

From Altair, they read the flags of both recent epochs. -/
theorem rewardReads_congr {other : BeaconState preset fork}
    (validators : other.validators = state.validators)
    (sets : ∀ pq : .pq ≤ fork, other.forkVersions.epoch = state.forkVersions.epoch ∧
      other.attestingSets pq = state.attestingSets pq)
    (slot : other.slot = state.slot)
    (previous : other.previousEpochParticipation = state.previousEpochParticipation)
    (current : other.currentEpochParticipation = state.currentEpochParticipation) :
    getTotalActiveBalance other = getTotalActiveBalance state ∧
      (∀ indices, getTotalBalance other indices = getTotalBalance state indices) ∧
      (∀ altair flagIndex epoch, getUnslashedParticipatingIndices other altair flagIndex epoch =
        getUnslashedParticipatingIndices state altair flagIndex epoch) ∧
      getPreviousEpoch other = getPreviousEpoch state := by
  -- From PQ the attesting set of every epoch is the same.
  have sameSet : ∀ (pq : .pq ≤ fork) epoch,
      getAttestingSet other pq epoch = getAttestingSet state pq epoch := fun pq epoch => by
    unfold getAttestingSet
    rw [(sets pq).2]
  refine ⟨?_, fun indices => ?_, fun altair flagIndex epoch => ?_, ?_⟩
  · simp only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance,
      getCurrentEpoch, validators, slot, sameSet]
    rfl
  · simp only [getTotalBalance, validators]
  · simp only [getUnslashedParticipatingIndices, getActiveValidatorIndicesChecked, getValidator,
      getPreviousEpoch, getCurrentEpoch, validators, slot, previous, current, sameSet]
    rfl
  · simp only [getPreviousEpoch, getCurrentEpoch, slot]

/-- A step that keeps the queue of pending deposits keeps their sum. -/
theorem pendingDepositSum_eq_of_pendingDeposits
    (same : after.pendingDeposits = state.pendingDeposits) :
    pendingDepositSum after = pendingDepositSum state := by
  unfold pendingDepositSum
  rw [same]

/-- A step that keeps the balances keeps their sum. -/
theorem balanceSum_eq_of_balances (same : after.balances = state.balances) :
    balanceSum after = balanceSum state := by
  unfold balanceSum
  rw [same]

/-- The slashings never raise the sum of the balances. -/
private theorem balanceSum_processSlashings_le (computed : processSlashings state = .ok after) :
    balanceSum after ≤ balanceSum state := by
  rw [balanceSum_eq_sum_range, balanceSum_eq_sum_range, (sameSizes_processSlashings computed).2]
  refine sum_map_le_sum_map fun index _ => ?_
  cases found : after.balances.data[index]? with
  | none => exact Nat.zero_le _
  | some later =>
    obtain ⟨earlier, atState, low⟩ := balanceNotRaised_processSlashings computed index later found
    rw [atState]
    exact low

/-- A step from the registry updates to the effective balances raises no supply.

The supply is the sum of the balances and of the amounts of the pending deposits. -/
theorem supply_le_of_action {config : Config} {checks : SignatureChecks}
    {stage : EpochStage}
    (member : stage ∈ [.registry, .slashings, .eth1Reset, .pendingDeposits,
      .pendingConsolidations, .payments, .effectiveBalances])
    (computed : action config checks stage state = .ok after) :
    balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state := by
  have edge := action_cases.mp computed
  cases stage <;> simp only [Edge] at edge <;> try (simp at member; done)
  case pendingDeposits =>
    split at edge
    · rename_i electra
      unfold pendingDepositSum
      simp only [electra, ↓reduceDIte]
      unfold processPendingDepositsAtFork at edge
      exact processPendingDeposits_total_le edge
    · subst edge
      exact Nat.le_refl _
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact Nat.le_refl _
    · subst edge
      exact Nat.le_refl _
  all_goals
    have pending := pendingDepositSum_eq_of_pendingDeposits
      (loadKeptLaws.epochEdge (by simp) computed).2
    refine Nat.add_le_add ?_ (Nat.le_of_eq pending)
  case registry => exact Nat.le_of_eq (balanceSum_eq_of_balances
    (processRegistryUpdates_balances edge))
  case slashings => exact balanceSum_processSlashings_le edge
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact Nat.le_refl _
    · subst edge
      exact Nat.le_refl _
  case pendingConsolidations =>
    split at edge
    · exact Nat.le_of_eq (processPendingConsolidations_kept edge).2
    · subst edge
      exact Nat.le_refl _
  case effectiveBalances => exact Nat.le_of_eq (balanceSum_eq_of_balances
    (processEffectiveBalanceUpdates_balances edge))

/-- A stage between the rewards and the effective balance updates raises no supply. -/
theorem supply_le_of_mem_stagesBetween {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} (member : stage ∈ stagesBetween .rewards .effectiveBalances)
    (computed : action config checks stage state = .ok after) :
    balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state :=
  supply_le_of_action (by revert member; cases stage <;> decide) computed

/-- From Altair, the steps after the rewards raise no supply. -/
private theorem supply_le_of_tail {config : Config} {checks : SignatureChecks}
    (altair : .altair ≤ fork)
    (trace : EpochTrace (action config checks) (stagesAfter .rewards) state after) :
    balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state := by
  obtain ⟨ready, middle, head, updatedOk, last⟩ :=
    trace.cut_after (last := .effectiveBalances) (by decide)
  have before := head.transport
    (fun first second =>
      balanceSum second + pendingDepositSum second ≤ balanceSum first + pendingDepositSum first)
    (fun _ => Nat.le_refl _) (fun one two => Nat.le_trans two one)
    (fun _ member _ _ ok => supply_le_of_mem_stagesBetween member ok)
  have raised := Nat.le_trans (supply_le_of_action (by simp) updatedOk) before
  -- The last steps keep the balances and the queue of pending deposits.
  have balances := balanceSum_eq_of_balances (sameBalancesRegistryScores_tail altair last).1
  have queue := last.transport LoadKept LoadKept.refl LoadKept.trans fun stage member _ _ ok => by
    by_cases rotation : stage = .participation
    · subst rotation
      have edge := action_cases.mp ok
      simp only [Edge, altair, ↓reduceDIte] at edge
      subst edge
      exact ⟨rfl, rfl⟩
    · refine loadKeptLaws.epochEdge ⟨?_, ?_, rotation, ?_⟩ ok <;>
        exact ne_of_mem_of_not_mem member (by decide)
  rw [balances, pendingDepositSum_eq_of_pendingDeposits queue.2]
  exact raised

/-- From PQ, a bound on the orbit's scaled flag rewards of one epoch (r659).

Per flag the orbit adds at most `C * ⌊9 * b * w / 64⌋`, for `C ≤ count` and base rewards `≤ bound`.

The weights add up to 54. -/
def orbitIssuance (count bound : Nat) : Nat :=
  count * (9 * bound * 54 / 64)

/-- From PQ, what the orbit's issuance bound needs on the state that the rewards read (r659).

`wellFormed`, `held` and `previousHeld` are run invariants (L7); the orbit's Nodup rests on L8's M5.

`ratio`, `PrevSetStakeWithin` of r589, is the only scenario assumption; it gives the factor 9.

`counted` follows from the registry bound and `baseLe` from the cap law and a floor on the total.
-/
structure OrbitHeadFit (config : Config) (s : BeaconState preset fork) (pq : .pq ≤ fork)
    (count bound : Nat) : Prop where
  /-- The attesting sets are well formed. -/
  wellFormed : AttestingSetsWellFormed s
  /-- The sets of the current and the previous epoch are held. -/
  held : AttestingSetHeld s (getCurrentEpoch s)
  previousHeld : AttestingSetHeld s (getPreviousEpoch s)
  /-- The stake ratio of the attesting sets. -/
  ratio : PrevSetStakeWithin s pq
  /-- The previous set's candidates are at most `count`. -/
  counted : ∀ set : AttestingSet preset,
    getAttestingSet s pq (getPreviousEpoch s) = .ok set → set.orbitCandidateCount.toNat ≤ count
  /-- Each base reward of the registry is at most `bound`. -/
  baseLe : ∀ {baseTotal base : Gwei} {index : ValidatorIndex},
    index.toNat < s.validators.data.size → getBaseRewardTotal config s = .ok baseTotal →
    getBaseReward s baseTotal index = .ok base → base.toNat ≤ bound

/-- The flag weights add up to 54. -/
private theorem sum_weights_54 :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat).sum = 54 := by
  decide

/-- The flags' bounds `⌊9 * b * w / 64⌋` add up to at most `⌊9 * b * 54 / 64⌋`. -/
private theorem sum_orbit_flag_le (bound : Nat) :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      9 * (bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64).sum ≤
      9 * bound * 54 / 64 := by
  have weights : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) = [14, 26, 14] := by decide
  have shape : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      9 * (bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64) =
      ([14, 26, 14].map fun w => 9 * (bound * w) / 64) := by
    rw [← weights, List.map_map]
    rfl
  rw [shape]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- A measure that reads only the registry, the balances and the queue of pending deposits. -/
def ReadsSupply (measure : BeaconState preset fork → Nat) : Prop :=
  ∀ {a b : BeaconState preset fork}, b.validators = a.validators → b.balances = a.balances →
    b.pendingDeposits = a.pendingDeposits → measure b = measure a

/-- The supply reads only the balances and the queue of pending deposits. -/
theorem readsSupply_supply :
    ReadsSupply (preset := preset) (fork := fork) fun s => balanceSum s + pendingDepositSum s :=
  fun _ balances pending => by
    simp only [balanceSum_eq_of_balances balances, pendingDepositSum_eq_of_pendingDeposits pending]

/-- The deltas at one position raise the supply by at most the reward there. -/
theorem deltasRaise_supply :
    DeltasRaise (preset := preset) (fork := fork) fun s => balanceSum s + pendingDepositSum s :=
  fun {_ _ _ state _} computed => by
    have raised := deltasRaise_balanceSum computed
    obtain ⟨_, inside, _, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
    -- A new balance keeps the queue.
    have same (balance : Gwei) :
        pendingDepositSum (state.putBalance _ inside balance) = pendingDepositSum state := rfl
    simp only [same]
    omega

/-- From Altair, the first three steps of the epoch raise a measure by at most the issuance bound.

The measure reads only the registry, the balances and the queue.

The deltas raise it by at most their rewards.

They are justification and finalization, the update of the inactivity scores, and the rewards.

The bound reads the active balance of the state before the epoch. -/
theorem measure_le_of_head_of_lt {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure)
    -- The registry must be within its limit.
    --
    -- Before PQ; the form without `_of_lt` covers PQ, with the orbit scaling (r659).
    (altair : .altair ≤ fork) (before : fork < .pq) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + preset.epochIssuance total.toNat := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    action_cases.mp justifiedOk
  have scoredEq := action_cases.mp scoredOk
  simp only [Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok after :=
    action_cases.mp rewardedOk
  -- Justification changes only the checkpoints and their bits, and the scores only the scores.
  obtain ⟨-, -, -, -, -, validators1, -, -, previous1, current1⟩ :=
    processJustificationAndFinalization_keeps justifiedEq
  have slot1 := processJustificationAndFinalization_slot justifiedEq
  have kept1 : justified.balances = state.balances ∧
      justified.pendingDeposits = state.pendingDeposits := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest]⟩
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have field {α : Type} (read : BeaconState preset fork → α)
      (same : ∀ scores, read { justified with inactivityScores := scores } = read justified) :
      read scored = read justified := by
    rw [scoredFrame]
    exact same _
  -- So the rewards read the registry, slot and flags of the state before the epoch.
  obtain ⟨activeSame, totalSame, indicesSame, previousSame⟩ := rewardReads_congr
    ((field _ fun _ => rfl).trans validators1)
    (fun pq => absurd pq (Nat.not_le_of_lt before))
    ((field _ fun _ => rfl).trans slot1)
    ((field _ fun _ => rfl).trans previous1) ((field _ fun _ => rfl).trans current1)
  obtain ⟨perIncrement, per, perValue⟩ := getBaseRewardPerIncrement_eq increment perIncrement
    (le_getTotalBalance (getTotalActiveBalance_ok active))
  have rise := processRewardsAndPenalties_measure_le_of_participating_le raise altair before
    (by
      unfold BeaconState.RegistryIndexable
      rw [(field _ fun _ => rfl).trans validators1]
      exact within.indexable)
    rewardedEq (activeSame.trans active) per
    (fun flagIndex => by
      obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
      exact ⟨indices, by rw [indicesSame, previousSame]; exact listed,
        by rw [totalSame]; exact weighs⟩)
    kept increment
  have bounded := rise_le_epochIssuance (preset := preset)
    (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (Nat.lt_of_lt_of_le increment (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))))
  rw [← perValue] at bounded
  -- The scores and justification keep the registry, the balances and the queue.
  have same : measure scored = measure state :=
    reads ((field _ fun _ => rfl).trans validators1) ((field _ fun _ => rfl).trans kept1.1)
      ((field _ fun _ => rfl).trans kept1.2)
  omega

/-- From PQ, the head of the epoch raises a measure by at most the issuance and the orbit (r659).
-/
private theorem measure_le_of_head_pq {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure) (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit) (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total) {count bound : Nat}
    (orbit : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity]
      state scored → OrbitHeadFit config scored pq count bound)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤
      measure state + preset.epochIssuance total.toNat + orbitIssuance count bound := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have fitS := orbit scored (.cons justifiedOk (.cons scoredOk .nil))
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    action_cases.mp justifiedOk
  have scoredEq := action_cases.mp scoredOk
  simp only [Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok after :=
    action_cases.mp rewardedOk
  -- Justification changes only the checkpoints and their bits, and the scores only the scores.
  obtain ⟨-, -, -, -, -, validators1, -, -, previous1, current1⟩ :=
    processJustificationAndFinalization_keeps justifiedEq
  have slot1 := processJustificationAndFinalization_slot justifiedEq
  have kept1 : justified.balances = state.balances ∧
      justified.pendingDeposits = state.pendingDeposits ∧
      justified.forkVersions = state.forkVersions ∧
      justified.attestingSets = state.attestingSets := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have field {α : Type} (read : BeaconState preset fork → α)
      (same : ∀ scores, read { justified with inactivityScores := scores } = read justified) :
      read scored = read justified := by
    rw [scoredFrame]
    exact same _
  have validatorsS : scored.validators = state.validators :=
    (field _ fun _ => rfl).trans validators1
  -- So the rewards read the registry, the attesting sets, the slot and the flags of the state.
  obtain ⟨activeSame, totalSame, indicesSame, previousSame⟩ := rewardReads_congr validatorsS
    (fun _ => ⟨by rw [field (·.forkVersions) fun _ => rfl, kept1.2.2.1],
      by rw [field (·.attestingSets) fun _ => rfl, kept1.2.2.2]⟩)
    ((field _ fun _ => rfl).trans slot1)
    ((field _ fun _ => rfl).trans previous1) ((field _ fun _ => rfl).trans current1)
  obtain ⟨perIncrement, per, perValue⟩ := getBaseRewardPerIncrement_eq increment perIncrement
    (le_getTotalBalance (getTotalActiveBalance_ok active))
  have withinS : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validatorsS]
    exact within
  have positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := fun zero => by
    rw [zero] at increment
    simp at increment
  obtain ⟨set, read⟩ := fitS.previousHeld pq
  -- Each raw flag reward is at most `⌊9 * b * w / 64⌋`, under the stake ratio.
  have bounded : ∀ flagIndex (d : Array Gwei × Array Gwei),
      getFlagIndexDeltas config scored altair flagIndex = .ok d →
      ∀ j < scored.validators.data.size,
        (d.1.getD j 0).toNat ≤ 9 * (bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64 := by
    rintro flagIndex ⟨rewards, penalties⟩ computed j lt
    have deltas := getFlagIndexDeltas_le_of_within pq positive withinS fitS.wellFormed fitS.held
      fitS.previousHeld fitS.ratio fitS.baseLe computed j lt
    have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
    rw [denominator] at deltas
    exact (Nat.le_div_iff_mul_le (by decide)).mpr deltas.1
  have rise := processRewardsAndPenalties_measure_le_pq raise altair pq withinS.indexable
    fitS.wellFormed read rewardedEq (activeSame.trans active) per
    (fun flagIndex => by
      obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
      exact ⟨indices, by rw [indicesSame, previousSame]; exact listed,
        by rw [totalSame]; exact weighs⟩)
    bounded
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator, List.sum_map_add] at rise
  have incrementsPositive : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))) increment
  -- Each flag counts at most every active increment.
  have flags : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
        ((participatingBalance flagIndex).toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum ≤
      54 * (perIncrement.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))) := by
    rw [← sum_weights_54, ← sum_map_mul_right]
    refine sum_map_le_sum_map fun flagIndex _ => ?_
    have share : (participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
      Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (kept flagIndex))
    rw [Nat.pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul share share))
  -- The orbit adds at most `count * ⌊9 * b * 54 / 64⌋`, times 64 per active increment.
  have orbitSum : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 *
        (set.orbitCandidateCount.toNat *
          (9 * (bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64))).sum ≤
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 * orbitIssuance count bound := by
    rw [sum_map_mul_left, sum_map_mul_left]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (fitS.counted set read) (sum_orbit_flag_le bound))
  have bounded' := rise_le_epochIssuance (preset := preset)
    (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (Nat.lt_of_lt_of_le increment (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))))
  rw [← perValue] at bounded'
  have same : measure scored = measure state :=
    reads validatorsS ((field _ fun _ => rfl).trans kept1.1)
      ((field _ fun _ => rfl).trans kept1.2.1)
  rw [same] at rise
  generalize total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increments at *
  generalize orbitIssuance count bound = orbitBound at *
  have combined : measure after * 64 * increments ≤
      (measure state * 64 + increments * perIncrement.toNat * 54 + 64 * orbitBound) *
        increments := by
    calc measure after * 64 * increments = measure after * (increments * 64) := by ring
      _ ≤ _ := rise
      _ ≤ measure state * (increments * 64) +
          (54 * (perIncrement.toNat * (increments * increments)) +
            increments * 64 * orbitBound) := Nat.add_le_add_left (Nat.add_le_add flags orbitSum) _
      _ = _ := by ring
  have cancelled := Nat.le_of_mul_le_mul_right combined incrementsPositive
  omega

/-- From PQ, a bound on the orbit's scaled flag rewards of one epoch that reads the square root
of the total (r955).

Let `r = isqrt total`, with the total at most the budget or one increment.

Each orbit member's raw flag reward is at most `9 * b_j * w / 64`, under the stake ratio.

Its base reward `b_j` is its whole increments times `INC * BRF / r`.

The previous orbit's effective balances sum to at most five times the current set's stake, which
is at most the total, and `total <= r * (r + 2)`.

So the raw orbit rewards of a flag sum to at most `9 * (5 * BRF * (r + 2) * w) / 64`.

The scaling multiplies them by at most `scale`, and the weights add up to 54. -/
def orbitIssuanceRoot (preset : Preset) (scale budget : Nat) : Nat :=
  scale * (9 * (5 * preset.BASE_REWARD_FACTOR.toNat *
    ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2)) * 54 / 64)

/-- On mainnet at a budget of 2^57 Gwei, the root bound is `scale * 2430 * 379625064` Gwei per
epoch, about `9.22 * 10^11` per unit of scale. -/
theorem orbitIssuanceRoot_mainnet (scale : Nat) :
    orbitIssuanceRoot Preset.mainnet scale (2 ^ 57) = scale * 922488905520 := by
  have root : (max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat (2 ^ 57)).sqrt = 379625062 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  rw [orbitIssuanceRoot, root, factor]

/-- On mainnet, with `C / K` at most 1514, 6500 epochs of the root bound fit with the budget below
2^63.

Today's ratio is about 516 (r924), which gives about `4.76 * 10^14` Gwei per epoch. -/
theorem orbitIssuanceRoot_mainnet_epochs {scale : Nat} (small : scale ≤ 1514) :
    2 ^ 57 + 6500 * orbitIssuanceRoot Preset.mainnet scale (2 ^ 57) < 2 ^ 63 := by
  rw [orbitIssuanceRoot_mainnet]
  omega

/-- From PQ, what the root form of the orbit's issuance bound needs on the state that the rewards
read (r955).

`ratio` is the scenario assumption of `OrbitHeadFit`, and `scaleFit` bounds `C / K` by `scale`.

The budget bounds the sum of the effective balances, so it bounds the total. -/
structure OrbitHeadFitRoot (s : BeaconState preset fork) (pq : .pq ≤ fork) (scale budget : Nat) :
    Prop where
  /-- The attesting sets are well formed. -/
  wellFormed : AttestingSetsWellFormed s
  /-- The sets of the current and the previous epoch are held. -/
  held : AttestingSetHeld s (getCurrentEpoch s)
  previousHeld : AttestingSetHeld s (getPreviousEpoch s)
  /-- The stake ratio of the attesting sets. -/
  ratio : PrevSetStakeWithin s pq
  /-- The previous set's candidates are at most `scale` per orbit seat. -/
  scaleFit : OrbitScaleFit s pq scale
  /-- The effective balances sum to at most the budget, which fits 64 bits. -/
  summed : effectiveBalanceSum s ≤ budget
  budgetLt : budget < 2 ^ 64

/-- From PQ, the raw rewards of a flag at the previous orbit sum to at most
`9 * (5 * BRF * (isqrt (max INC budget) + 2) * w) / 64`. -/
private theorem orbitRewards_le_root {config : Config} (pq : .pq ≤ fork)
    {altair : .altair ≤ fork} {s : BeaconState preset fork}
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) (within : s.RegistryWithinLimit)
    {scale budget : Nat} (fit : OrbitHeadFitRoot s pq scale budget) {set : AttestingSet preset}
    (read : getAttestingSet s pq (getPreviousEpoch s) = .ok set)
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {d : Array Gwei × Array Gwei}
    (computed : getFlagIndexDeltas config s altair flagIndex = .ok d) :
    (set.orbit.data.toList.map fun i => (d.1.getD i.toNat 0).toNat).sum ≤
      9 * (5 * preset.BASE_REWARD_FACTOR.toNat *
        ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2) *
          PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64 := by
  obtain ⟨rewards, penalties⟩ := d
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  obtain ⟨participating, participatingBalance, total, baseTotal, -, -, totalOk, baseTotalOk,
    -⟩ := getFlagIndexDeltas_getD within.indexable computed
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set factor := preset.BASE_REWARD_FACTOR.toNat
  set w := PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat
  -- The base reward reads a total of at least one increment and at most the budget.
  have totalLe := le_getBaseRewardTotal fit.wellFormed.active totalOk baseTotalOk
  have lowTotal := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok totalOk))
  have high := getBaseRewardTotal_le_budget within fit.summed fit.budgetLt baseTotalOk
  set B := baseTotal.toNat
  have below : B < (B.sqrt + 1) * (B.sqrt + 1) := Nat.lt_succ_sqrt B
  set r := B.sqrt
  have rootPos : 0 < r := Nat.sqrt_pos.mpr (by omega)
  have rootHigh : r ≤ (max inc budget).sqrt := Nat.sqrt_le_sqrt high
  have square : (r + 1) * (r + 1) = r * (r + 2) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  set p := inc * factor / r
  have perRoot : p * r ≤ inc * factor := Nat.div_mul_le_self _ _
  obtain ⟨nodup, inside⟩ := fit.wellFormed.orbit pq read
  -- Each orbit member's raw reward times `64 * inc` is at most `9 * w * p` times its balance.
  have each : ∀ i ∈ set.orbit.data.toList, (rewards.getD i.toNat 0).toNat * 64 * inc ≤
      9 * w * p * (effectiveBalanceOf s i).toNat := by
    intro i member
    have lt := inside i (Array.mem_toList_iff.mp member)
    have found := Array.getElem?_eq_getElem lt
    have bounds := getFlagIndexDeltas_le_of_within_at pq positive within fit.wellFormed fit.held
      fit.previousHeld fit.ratio computed i.toNat lt
      (bound := s.validators.data[i.toNat].effectiveBalance.toNat / inc * p)
      fun {baseTotal' base} baseTotalOk' based => by
        obtain rfl : baseTotal' = baseTotal := Except.ok.inj (baseTotalOk'.symm.trans baseTotalOk)
        exact toNat_getBaseReward_le altair based
          (by rw [toNat_toUInt64_of_lt within lt]; exact found)
    have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
    rw [denominator] at bounds
    have balance : (effectiveBalanceOf s i).toNat = s.validators.data[i.toNat].effectiveBalance.toNat := by
      simp only [effectiveBalanceOf, found, Option.map_some, Option.getD_some]
    rw [balance]
    set e := s.validators.data[i.toNat].effectiveBalance.toNat
    have whole : e / inc * p * inc ≤ e * p := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    calc (rewards.getD i.toNat 0).toNat * 64 * inc ≤ 9 * (e / inc * p * w) * inc :=
          Nat.mul_le_mul_right _ bounds.1
      _ = 9 * w * (e / inc * p * inc) := by ring
      _ ≤ 9 * w * (e * p) := Nat.mul_le_mul_left _ whole
      _ = 9 * w * p * e := by ring
  have summedEach := EthLib.Base.sum_map_le_sum_map each
  rw [EthLib.Base.sum_map_mul_right, EthLib.Base.sum_map_mul_right,
    EthLib.Base.sum_map_mul_left] at summedEach
  -- The previous orbit's balances are at most five times the current set's stake.
  obtain ⟨current, currentOk⟩ := fit.held pq
  have orbitStake : (set.orbit.data.toList.map fun i => (effectiveBalanceOf s i).toNat).sum ≤
      set.stake s := by
    unfold AttestingSet.stake
    rw [List.map_append, List.sum_append]
    exact Nat.le_add_left _ _
  have ratio := fit.ratio set current read currentOk
  -- The current set's stake is the active balance, which is at most the total.
  have members : getActiveValidatorIndices s (getCurrentEpoch s) = current.members := by
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, currentOk]
  have stakeLe : current.stake s ≤ B := by
    rw [AttestingSet.stake_eq_sumMarked s (fit.wellFormed.nodup pq _ current currentOk)
      (fit.wellFormed.inRange pq _ current currentOk)]
    have activeOk := getTotalActiveBalance_ok totalOk
    rw [members] at activeOk
    obtain ⟨-, fits, value⟩ := getTotalBalance_ok_iff.mp activeOk
    have : total.toNat ≥ sumMarked s.validators.data
        (markIndices s.validators.data.size current.members) := by
      rw [value, UInt64.max_def]
      split
      · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
      · rename_i h
        rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt fits] at h
        omega
    omega
  -- So the raw orbit rewards of the flag, times `64 * inc * r`, are at most
  -- `45 * w * inc * factor * total`.
  set S := (set.orbit.data.toList.map fun i => (rewards.getD i.toNat 0).toNat).sum
  have scaled : S * 64 * inc * r ≤ 9 * w * (inc * factor) * (5 * B) := by
    calc S * 64 * inc * r ≤ 9 * w * p * (5 * B) * r :=
          Nat.mul_le_mul_right _ (summedEach.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = 9 * w * (p * r) * (5 * B) := by ring
      _ ≤ 9 * w * (inc * factor) * (5 * B) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ perRoot)
  -- Cancel `inc`, then use `total <= r * (r + 2)` and cancel `r`.
  have cancelled : S * 64 * r ≤ 9 * w * factor * 5 * (r * (r + 2)) := by
    have rearranged : S * 64 * r * inc ≤ 9 * w * factor * 5 * (r * (r + 2)) * inc := by
      calc S * 64 * r * inc = S * 64 * inc * r := Nat.mul_right_comm _ _ _
        _ ≤ 9 * w * (inc * factor) * (5 * B) := scaled
        _ = 9 * w * factor * 5 * B * inc := by ring
        _ ≤ 9 * w * factor * 5 * (r * (r + 2)) * inc :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    exact Nat.le_of_mul_le_mul_right rearranged incPos
  have perOne : S * 64 ≤ 9 * w * factor * 5 * (r + 2) := by
    have : S * 64 * r ≤ 9 * w * factor * 5 * (r + 2) * r := by
      calc S * 64 * r ≤ _ := cancelled
        _ = 9 * w * factor * 5 * (r + 2) * r := by ring
    exact Nat.le_of_mul_le_mul_right this rootPos
  have widened : 9 * w * factor * 5 * (r + 2) ≤
      9 * (5 * factor * ((max inc budget).sqrt + 2) * w) := by
    calc 9 * w * factor * 5 * (r + 2) = 9 * (5 * factor * (r + 2) * w) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (perOne.trans widened)

/-- From PQ, the head of the epoch raises a measure by at most the issuance and the root form of
the orbit's bound (r955). -/
private theorem measure_le_of_head_pq_root {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure) (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit) (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total) {scale budget : Nat}
    (orbit : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity]
      state scored → OrbitHeadFitRoot scored pq scale budget)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤
      measure state + preset.epochIssuance total.toNat + orbitIssuanceRoot preset scale budget := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have fitS := orbit scored (.cons justifiedOk (.cons scoredOk .nil))
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    action_cases.mp justifiedOk
  have scoredEq := action_cases.mp scoredOk
  simp only [Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok after :=
    action_cases.mp rewardedOk
  -- Justification changes only the checkpoints and their bits, and the scores only the scores.
  obtain ⟨-, -, -, -, -, validators1, -, -, previous1, current1⟩ :=
    processJustificationAndFinalization_keeps justifiedEq
  have slot1 := processJustificationAndFinalization_slot justifiedEq
  have kept1 : justified.balances = state.balances ∧
      justified.pendingDeposits = state.pendingDeposits ∧
      justified.forkVersions = state.forkVersions ∧
      justified.attestingSets = state.attestingSets := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have field {α : Type} (read : BeaconState preset fork → α)
      (same : ∀ scores, read { justified with inactivityScores := scores } = read justified) :
      read scored = read justified := by
    rw [scoredFrame]
    exact same _
  have validatorsS : scored.validators = state.validators :=
    (field _ fun _ => rfl).trans validators1
  -- So the rewards read the registry, the attesting sets, the slot and the flags of the state.
  obtain ⟨activeSame, totalSame, indicesSame, previousSame⟩ := rewardReads_congr validatorsS
    (fun _ => ⟨by rw [field (·.forkVersions) fun _ => rfl, kept1.2.2.1],
      by rw [field (·.attestingSets) fun _ => rfl, kept1.2.2.2]⟩)
    ((field _ fun _ => rfl).trans slot1)
    ((field _ fun _ => rfl).trans previous1) ((field _ fun _ => rfl).trans current1)
  obtain ⟨perIncrement, per, perValue⟩ := getBaseRewardPerIncrement_eq increment perIncrement
    (le_getTotalBalance (getTotalActiveBalance_ok active))
  have withinS : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validatorsS]
    exact within
  have positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := fun zero => by
    rw [zero] at increment
    simp at increment
  obtain ⟨set, read⟩ := fitS.previousHeld pq
  have rise := processRewardsAndPenalties_measure_le_pq_scaled raise altair pq withinS.indexable
    fitS.wellFormed read rewardedEq (activeSame.trans active) per
    (fun flagIndex => by
      obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
      exact ⟨indices, by rw [indicesSame, previousSame]; exact listed,
        by rw [totalSame]; exact weighs⟩)
    fitS.scaleFit (o := fun flagIndex => 9 * (5 * preset.BASE_REWARD_FACTOR.toNat *
      ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2) *
        PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64)
    fun _ _ computed => orbitRewards_le_root pq positive withinS fitS read computed
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator, List.sum_map_add] at rise
  have incrementsPositive : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))) increment
  -- Each flag counts at most every active increment.
  have flags : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * perIncrement.toNat *
        ((participatingBalance flagIndex).toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum ≤
      54 * (perIncrement.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))) := by
    rw [← sum_weights_54, ← sum_map_mul_right]
    refine sum_map_le_sum_map fun flagIndex _ => ?_
    have share : (participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
      Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (kept flagIndex))
    rw [Nat.pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul share share))
  -- The orbit adds at most `scale * ⌊9 * (5 * BRF * (r + 2)) * 54 / 64⌋`, times 64 per active
  -- increment.
  have orbitSum : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 *
        (scale * (9 * (5 * preset.BASE_REWARD_FACTOR.toNat *
          ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2) *
            PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64))).sum ≤
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 *
        orbitIssuanceRoot preset scale budget := by
    rw [sum_map_mul_left, sum_map_mul_left]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_orbit_flag_le _))
  have bounded' := rise_le_epochIssuance (preset := preset)
    (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (Nat.lt_of_lt_of_le increment (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))))
  rw [← perValue] at bounded'
  have same : measure scored = measure state :=
    reads validatorsS ((field _ fun _ => rfl).trans kept1.1)
      ((field _ fun _ => rfl).trans kept1.2.1)
  rw [same] at rise
  generalize total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increments at *
  generalize orbitIssuanceRoot preset scale budget = orbitBound at *
  have combined : measure after * 64 * increments ≤
      (measure state * 64 + increments * perIncrement.toNat * 54 + 64 * orbitBound) *
        increments := by
    calc measure after * 64 * increments = measure after * (increments * 64) := by ring
      _ ≤ _ := rise
      _ ≤ measure state * (increments * 64) +
          (54 * (perIncrement.toNat * (increments * increments)) +
            increments * 64 * orbitBound) := Nat.add_le_add_left (Nat.add_le_add flags orbitSum) _
      _ = _ := by ring
  have cancelled := Nat.le_of_mul_le_mul_right combined incrementsPositive
  omega

/-- From Altair, the first three steps of the epoch raise the supply by at most the issuance bound.

They are justification and finalization, the update of the inactivity scores, and the rewards.

The bound reads the active balance of the state before the epoch. -/
theorem supply_le_of_head_of_lt {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    --
    -- Before PQ; the form without `_of_lt` covers PQ, with the orbit scaling (r659).
    (altair : .altair ≤ fork) (before : fork < .pq) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat :=
  measure_le_of_head_of_lt deltasRaise_supply readsSupply_supply altair before within increment
    perIncrement active weighed kept trace

/-- A new validator raises the sum of the effective balances by at most the amount it starts with.

It takes the amount rounded down to an increment, capped by its largest one. -/
theorem effectiveBalanceSum_addValidatorToRegistry_le {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey credentials amount = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + amount.toNat := by
  unfold effectiveBalanceSum
  rw [addValidatorToRegistry_validators_eq_push added, Array.toList_push, List.map_append,
    List.sum_append_nat]
  refine Nat.add_le_add_left ?_ _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le _ _ _)

/-- A deposit raises the sum of the effective balances by at most its amount. -/
theorem effectiveBalanceSum_applyPendingDeposit_le {config : Config}
    {checks : SignatureChecks} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + deposit.amount.toNat := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, added, addedOk, same | ⟨_, _, -, same⟩ |
      ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact Nat.le_add_right _ _
  · unfold effectiveBalanceSum
    rw [increaseBalance_validators raised]
    exact Nat.le_add_right _ _
  -- A registration writes only the registrations, so it keeps the validators added.
  · rw [same]
    exact effectiveBalanceSum_addValidatorToRegistry_le addedOk
  · rw [same]
    have le := effectiveBalanceSum_addValidatorToRegistry_le addedOk
    exact le
  -- From PQ an exit at once writes only the exit of the validator added, not its balance.
  · unfold effectiveBalanceSum
    rw [(exitAtOnce_spec addedOk position read written).1, Array.toList_push, List.map_append,
      List.sum_append_nat]
    refine Nat.add_le_add_left ?_ _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le _ _ _)

/-- From Electra, the pending deposits do not raise the effective balances plus the pending amounts.

A deposit to a known validator raises only its balance.

A new validator takes an effective balance at most the amount of its deposit.

A postponed deposit stays in the queue, and a dropped one leaves it. -/
theorem processPendingDeposits_effectiveSupply_le {config : Config} {checks : SignatureChecks}
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    effectiveBalanceSum after + pendingDepositSum after ≤
      effectiveBalanceSum state + pendingDepositSum state := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Deposits applied in order raise the effective balances by at most their amounts.
  have raised := foldlM_ok_le_add_sum effectiveBalanceSum (·.amount.toNat)
    (fun _ _ _ step => effectiveBalanceSum_applyPendingDeposit_le step) run.applies
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change effectiveBalanceSum run.next + pendingDepositSum { run.next with
    pendingDeposits := fun _ => run.pending, depositBalanceToConsume := fun _ => run.carried } ≤ _
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte]
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

/-- From Electra, the pending consolidations keep the sum of the pending deposits.

Before PQ they also keep the sum of the effective balances: they move balances, and only the next
update of the effective balances reads them. From PQ they raise the effective balance of a target
without a seat (spec 42111688b) by at most the amount its consolidation moves, so that sum rises
by at most the amounts that the pass moves. -/
theorem processPendingConsolidations_effectiveSupply_eq {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    ((fork < .pq → effectiveBalanceSum after = effectiveBalanceSum state) ∧
      (.pq ≤ fork → ∃ moved, passMoved (getCurrentEpoch state + 1) state
          (state.pendingConsolidations electra).data.toList = .ok moved ∧
        effectiveBalanceSum after ≤ effectiveBalanceSum state + moved)) ∧
      pendingDepositSum after = pendingDepositSum state := by
  obtain ⟨registry, -, -, -, pending, -⟩ := processPendingConsolidations_fields computed
  refine ⟨⟨fun early => by unfold effectiveBalanceSum; rw [registry.1 early], fun _ => ?_⟩,
    pendingDepositSum_eq_of_pendingDeposits pending⟩
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  rename_i nextEpoch next
  split at computed
  · cases computed
  rename_i passed
  cases computed
  -- The next epoch that the step computes is the wrapping sum, since the step succeeds.
  have added := liftAccessor_ok.mp next
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  exact passPendingConsolidations_effectiveBalanceSum_le passed

/-- From Altair, before PQ, an epoch raises the supply by at most the issuance.

The supply is the sum of the balances and of the amounts of the pending deposits.

The bound reads the active balance of the state before the epoch. -/
theorem processEpoch_supply_le_of_lt {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    --
    -- Before PQ; the form without `_of_lt` covers PQ, with the orbit scaling (r659).
    (altair : .altair ≤ fork) (before : fork < .pq) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    (computed : processEpoch config checks state = .ok after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  -- From Altair, the rewards of the three flags raise the supply by at most the issuance.
  have raised := supply_le_of_head_of_lt altair before within increment perIncrement active weighed
    kept
    (append_iff.mpr ⟨scored, head, .cons rewardedOk .nil⟩)
  -- The pending deposits move amounts from the queue to the balances, or drop them.
  --
  -- The other steps keep or lower the balances.
  have lowered := supply_le_of_tail altair tail
  omega

/-- From Altair, the first three steps of the epoch raise a measure by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuance count bound` (r659). -/
theorem measure_le_of_head {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure)
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ the orbit's bound needs `OrbitHeadFit` where the rewards read, after the scores.
    (count bound : Nat)
    (orbit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFit config scored pq count bound)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + preset.epochIssuance total.toNat +
      if .pq ≤ fork then orbitIssuance count bound else 0 := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte]
    exact measure_le_of_head_pq raise reads altair pq within increment perIncrement active weighed
      kept (orbit pq) trace
  · simp only [pq, ↓reduceIte, Nat.add_zero]
    exact measure_le_of_head_of_lt raise reads altair (Nat.lt_of_not_le pq) within increment
      perIncrement active weighed kept trace

/-- From Altair, the first three steps of the epoch raise the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuance count bound` (r659). -/
theorem supply_le_of_head {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ the orbit's bound needs `OrbitHeadFit` where the rewards read, after the scores.
    (count bound : Nat)
    (orbit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFit config scored pq count bound)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
        if .pq ≤ fork then orbitIssuance count bound else 0 :=
  measure_le_of_head deltasRaise_supply readsSupply_supply altair within increment perIncrement
    active weighed kept count bound orbit trace

/-- From Altair, an epoch raises the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuance count bound` (r659). -/
theorem processEpoch_supply_le {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ the orbit's bound needs `OrbitHeadFit` where the rewards read, after the scores.
    (count bound : Nat)
    (orbit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFit config scored pq count bound)
    (computed : processEpoch config checks state = .ok after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
        if .pq ≤ fork then orbitIssuance count bound else 0 := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  have raised := supply_le_of_head altair within increment perIncrement active weighed kept count
    bound orbit (append_iff.mpr ⟨scored, head, .cons rewardedOk .nil⟩)
  have lowered := supply_le_of_tail altair tail
  omega

/-- From Altair, the first three steps of the epoch raise a measure by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuanceRoot preset scale budget` (r955). -/
theorem measure_le_of_head_root {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure)
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ the orbit's bound needs `OrbitHeadFitRoot` where the rewards read, after the scores.
    (scale budget : Nat)
    (orbit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFitRoot scored pq scale budget)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + preset.epochIssuance total.toNat +
      if .pq ≤ fork then orbitIssuanceRoot preset scale budget else 0 := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte]
    exact measure_le_of_head_pq_root raise reads altair pq within increment perIncrement active weighed
      kept (orbit pq) trace
  · simp only [pq, ↓reduceIte, Nat.add_zero]
    exact measure_le_of_head_of_lt raise reads altair (Nat.lt_of_not_le pq) within increment
      perIncrement active weighed kept trace

/-- From Altair, the first three steps of the epoch raise the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuanceRoot preset scale budget` (r955). -/
theorem supply_le_of_head_root {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ the orbit's bound needs `OrbitHeadFitRoot` where the rewards read, after the scores.
    (scale budget : Nat)
    (orbit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFitRoot scored pq scale budget)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
        if .pq ≤ fork then orbitIssuanceRoot preset scale budget else 0 :=
  measure_le_of_head_root deltasRaise_supply readsSupply_supply altair within increment
    perIncrement active weighed kept scale budget orbit trace

/-- From Altair, an epoch raises the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuanceRoot preset scale budget` (r955). -/
theorem processEpoch_supply_le_root {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ the orbit's bound needs `OrbitHeadFitRoot` where the rewards read, after the scores.
    (scale budget : Nat)
    (orbit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFitRoot scored pq scale budget)
    (computed : processEpoch config checks state = .ok after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
        if .pq ≤ fork then orbitIssuanceRoot preset scale budget else 0 := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  have raised := supply_le_of_head_root altair within increment perIncrement active weighed kept
    scale budget orbit (append_iff.mpr ⟨scored, head, .cons rewardedOk .nil⟩)
  have lowered := supply_le_of_tail altair tail
  omega

/-- From Altair, when no flag is set, no flag has more participating balance than is active.

A run of slots without blocks sets no flag, so these hypotheses hold from its third epoch on. -/
theorem participatingBalance_le_of_unset (altair : .altair ≤ fork) {flagIndex : UInt64}
    -- Both lists of flags are read, since in the first epoch the previous epoch is the current one.
    (previousUnset : ∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0)
    (currentUnset : ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0)
    {indices : List ValidatorIndex} {participatingBalance total : Gwei}
    (listed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices)
    (weighed : getTotalBalance state indices = .ok participatingBalance)
    (active : getTotalActiveBalance state = .ok total) :
    participatingBalance ≤ total := by
  -- Without a flag set, no validator participates.
  have empty : indices = [] := by
    unfold getUnslashedParticipatingIndices at listed
    have bits : hasFlag 0 flagIndex = false := by
      have shifted : ∀ k : UInt8, (1 <<< k : UInt8) ≠ 0 := by
        intro k h
        have := congrArg UInt8.toNat h
        rw [UInt8.toNat_shiftLeft] at this
        simp at this
        have h8 : k.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
        generalize k.toNat % 8 = m at *
        rw [Nat.shiftLeft_eq, Nat.one_mul] at this
        have a := Nat.pow_lt_pow_right (by omega : 1 < 2) h8
        have b := Nat.two_pow_pos m
        omega
      have := shifted flagIndex.toUInt8
      simp only [hasFlag, flagBit]
      simp
      exact fun h => this h.symm
    have key : ∀ (participation : Array ParticipationFlags),
        (∀ flags ∈ participation, flags = 0) → ∀ (L : List ValidatorIndex)
          (r : List (ValidatorIndex × Bool)),
        (List.mapM (fun index =>
              match participation[UInt64.toNat index]? with
              | some flags => do
                let v ← getValidator state index
                pure (index, hasFlag flags flagIndex && !v.slashed)
              | x => throw (AccessorError.indexOutOfRange index)) L :
          Except AccessorError (List (ValidatorIndex × Bool))) = .ok r →
          ∀ x ∈ r, x.2 = false := by
      intro participation zero L
      induction L with
      | nil => intro r h x hx; simp [pure, Except.pure] at h; subst h; simp at hx
      | cons a t ih =>
        intro r h x hx
        simp only [List.mapM_cons] at h
        cases hp : participation[a.toNat]? with
        | none => simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | some flags =>
          have f0 := zero flags (Array.mem_of_getElem? hp)
          simp only [hp, f0, bits] at h
          cases hv : getValidator state a with
          | error e => simp [hv, bind, Except.bind] at h
          | ok v =>
            simp only [hv, bind, Except.bind, pure, Except.pure] at h
            split at h
            · cases h
            · rename_i rest ht
              cases h
              rcases List.mem_cons.mp hx with rfl | member
              · simp
              · exact ih rest ht x member
    have pickZero := key (if getPreviousEpoch state = getCurrentEpoch state then
        (state.currentEpochParticipation altair).data
      else (state.previousEpochParticipation altair).data) (by split <;> assumption)
    simp only [bind, Except.bind, pure, Except.pure] at pickZero
    simp only [true_or, ↓reduceIte, bind, Except.bind, pure, Except.pure] at listed
    split at listed
    · cases listed
    · split at listed
      · cases listed
      · rename_i read marked
        cases listed
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        have := pickZero _ _ marked x (List.mem_of_mem_filter hx)
        have := (List.mem_filter.mp hx).2
        simp_all
  subst empty
  -- So the total is the floor of one increment.
  obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  have zero : sumMarked state.validators.data
      (markIndices state.validators.data.size []) = 0 := by
    rw [sumMarked_eq_sum]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simp only [getElem?_markIndices]
    split_ifs <;> simp_all
  rw [zero]
  -- The active balance has the same floor.
  --
  -- So the hypothesis on the flags of the supply bound holds.
  have := le_getTotalBalance (getTotalActiveBalance_ok active)
  rw [UInt64.max_def]
  split
  · simp
  · exact this

end EthLib.Consensus
