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
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositPostconditions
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

The ratio is `Q / (Q - D)` for the hysteresis quotient `Q = 4` and downward multiplier `D = 1`.

The Phase 0 beacon chain specification sets both on mainnet, §Presets, Misc.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A bound on what the rewards of one epoch add to the supply, from Altair.

It is the base reward factor times two more than the root of the active balance, times 54/64.

The weights of the three flags add up to 54, out of a denominator of 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
def Preset.epochIssuance (preset : Preset) (total : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt total + 2) * 54 / 64

/-- PQ flags have weights 15, 26 and 15 (2bd5af717). This form assumes zero signer slack. -/
def Preset.pqEpochIssuance (preset : Preset) (total : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (total.sqrt + 2) * 56 / 64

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

Each effective balance before it is a whole number of increments, or at most its balance. -/
theorem processEffectiveBalanceUpdates_effectiveBalanceSum_le_of (matched : BalancesMatch state)
    -- Each effective balance is a whole number of increments, or at most its balance.
    (each : ∀ (i : Nat) (v : Validator) (b : Gwei), state.validators.data[i]? = some v →
      state.balances.data[i]? = some b →
        v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∨ v.effectiveBalance ≤ b)
    -- The update of the effective balances takes `state` to `after`.
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    -- The scaled sum of the effective balances is at most the scaled sum of the balances.
    effectiveBalanceSum after *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      -- The first scale is the quotient less the downward multiplier, and the second the quotient.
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
  rcases each _ _ _ found owned with whole | low
  · exact updatedEffectiveBalance_mul_le whole scalar
  · have le := updatedEffectiveBalance_le_max scalar
    have low := UInt64.le_iff_toNat_le.mp low
    exact Nat.mul_le_mul (le.trans (Nat.max_le.mpr ⟨low, Nat.le_refl _⟩)) (Nat.sub_le _ _)

/-- After the update of the effective balances, their sum is at most a multiple of the balances. -/
theorem processEffectiveBalanceUpdates_effectiveBalanceSum_le
    -- The balances and the registry have the same size.
    (matched : BalancesMatch state)
    -- Each effective balance before the update is a whole number of increments.
    (aligned : EffectiveBalancesAligned state)
    -- The update of the effective balances takes `state` to `after`.
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    -- The multiple is the quotient over the quotient less the downward multiplier, 4/3 on mainnet.
    --
    -- Quotient 4, multiplier 1 on mainnet: Phase 0 beacon chain specification, §Presets, Misc.
    effectiveBalanceSum after *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balanceSum after * preset.HYSTERESIS_QUOTIENT.toNat := by
  exact processEffectiveBalanceUpdates_effectiveBalanceSum_le_of matched
    (fun _ v _ found _ => .inl (aligned v (Array.mem_of_getElem? found))) computed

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

The rise is one base reward per increment for each active increment, times 54/64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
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

/-- Two states with the same registry, attesting sets, slot and flags read the rewards alike. -/
theorem rewardReads_congr
    -- Another state of the fork.
    {other : BeaconState preset fork}
    -- The state `other` has the registry of `state`.
    (validators : other.validators = state.validators)
    -- From PQ, the state `other` has the attesting sets and the upgrade epoch of `state`.
    (sets : ∀ pq : .pq ≤ fork, other.forkVersions.epoch = state.forkVersions.epoch ∧
      other.attestingSets pq = state.attestingSets pq)
    -- The state `other` has the slot of `state`.
    (slot : other.slot = state.slot)
    -- The state `other` has the flags of the previous epoch of `state`, which Altair reads use.
    (previous : other.previousEpochParticipation = state.previousEpochParticipation)
    -- The state `other` has the flags of the current epoch of `state`, which Altair reads use.
    (current : other.currentEpochParticipation = state.currentEpochParticipation) :
    -- The total active balance is the same.
    getTotalActiveBalance other = getTotalActiveBalance state ∧
      -- The total balance of any indices is the same.
      (∀ indices, getTotalBalance other indices = getTotalBalance state indices) ∧
      -- The unslashed participating indices of any flag and epoch are the same.
      (∀ altair flagIndex epoch, getUnslashedParticipatingIndices other altair flagIndex epoch =
        getUnslashedParticipatingIndices state altair flagIndex epoch) ∧
      -- The previous epoch is the same.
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
      unfold processPendingDepositsAtFork at edge
      split at edge
      · exact processPendingDepositsIzar_sum_le balanceSum (fun _ => True)
          (fun added _ => ⟨trivial, balanceSum_addValidatorToRegistry_le added⟩)
          (fun _ _ => rfl) edge trivial
      · unfold pendingDepositSum
        simp only [electra, ↓reduceDIte]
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
theorem supply_le_of_tail {config : Config} {checks : SignatureChecks}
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

/-- From PQ, a bound on the orbit's scaled flag rewards of one epoch.

Per flag the orbit adds at most `C * ⌊b * w / 64⌋`, for `C ≤ count` and base rewards `≤ bound`.

The weights add up to 56. -/
def orbitIssuance (count bound : Nat) : Nat :=
  count * (bound * 56 / 64)

/-- From PQ, what the orbit's issuance bound needs on the state that the rewards read.

The rewards pass reads the previous set and bounds participating stake by the active balance.

`counted` follows from the registry bound and `baseLe` from the cap law and a floor on the total.
-/
structure OrbitHeadFit (config : Config) (s : BeaconState preset fork) (pq : .pq ≤ fork)
    (count bound : Nat) : Prop where
  /-- The attesting sets are well formed. -/
  wellFormed : AttestingSetsWellFormed s
  /-- The previous set's candidates are at most `count`. -/
  counted : ∀ set : AttestingSet preset,
    getAttestingSet s pq (getPreviousEpoch s) = .ok set → set.orbitCandidateCount.toNat ≤ count
  /-- Each base reward of the registry is at most `bound`. -/
  baseLe : ∀ {baseTotal base : Gwei} {index : ValidatorIndex},
    index.toNat < s.validators.data.size → getBaseRewardTotal config s = .ok baseTotal →
    getBaseReward s baseTotal index = .ok base → base.toNat ≤ bound

/-- The flags' bounds `⌊b * w / 64⌋` add up to at most `⌊b * 56 / 64⌋`. -/
private theorem sum_orbit_flag_le (pq : .pq ≤ fork) (bound : Nat) :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      (bound * (participationFlagWeight fork flagIndex).toNat) / 64).sum ≤
      bound * 56 / 64 := by
  have weights : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      (participationFlagWeight fork flagIndex).toNat) = [15, 26, 15] := by
    simp only [participationFlagWeight, pq, ↓reduceIte]
    decide
  have shape : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      (bound * (participationFlagWeight fork flagIndex).toNat) / 64) =
      ([15, 26, 15].map fun w => (bound * w) / 64) := by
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
    obtain ⟨_, _, _, inside, _, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
    -- A new balance keeps the queue.
    have same (balance : Gwei) :
        pendingDepositSum (state.putBalance _ inside balance) = pendingDepositSum state := rfl
    simp only [same]
    omega

/-- Before PQ, the rewards read what the state before the epoch holds.

Justification changes only the checkpoints and their bits, and the scores only the scores. -/
private theorem rewardsHead_reads {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat}
    -- The measure reads only the registry, the balances and the queue of pending deposits.
    (reads : ReadsSupply measure)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ.
    (before : fork < .pq)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The rewards and penalties take some state `scored` to `after`.
    ∃ scored perReward, processRewardsAndPenalties config scored = .ok after ∧
      -- Its registry is indexable, and its total active balance is `total`.
      scored.RegistryIndexable ∧ getTotalActiveBalance scored = .ok total ∧
      -- The base reward per increment of `total` succeeds with `perReward`.
      getBaseRewardPerIncrement preset total = .ok perReward ∧
      -- That reward is `increment * BASE_REWARD_FACTOR / sqrt(total)`, both rounded down.
      perReward.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        preset.BASE_REWARD_FACTOR.toNat / Nat.sqrt total.toNat ∧
      -- In `scored`, each flag has participating indices of the same total balance.
      (∀ flagIndex, ∃ indices,
        getUnslashedParticipatingIndices scored altair flagIndex.val.toUInt64
            (getPreviousEpoch scored) = .ok indices ∧
          getTotalBalance scored indices = .ok (participatingBalance flagIndex)) ∧
      -- The measure of `scored` is that of the state before the epoch.
      measure scored = measure state := by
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
    · have rest := weighJustificationAndFinalization_frame weighed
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
  refine ⟨scored, perIncrement, rewardedEq, ?_, activeSame.trans active, per, perValue,
    fun flagIndex => ?_, ?_⟩
  · unfold BeaconState.RegistryIndexable
    rw [(field _ fun _ => rfl).trans validators1]
    exact within.indexable
  · obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
    exact ⟨indices, by rw [indicesSame, previousSame]; exact listed,
      by rw [totalSame]; exact weighs⟩
  -- The scores and justification keep the registry, the balances and the queue.
  · exact reads ((field _ fun _ => rfl).trans validators1) ((field _ fun _ => rfl).trans kept1.1)
      ((field _ fun _ => rfl).trans kept1.2)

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
    -- Before PQ; the form without `_of_lt` covers PQ, with the orbit scaling.
    (altair : .altair ≤ fork) (before : fork < .pq) (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward must fit.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch may have been set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The measure rises by at most the issuance bound of `total`.
    measure after ≤ measure state + preset.epochIssuance total.toNat := by
  obtain ⟨scored, per, rewardedEq, indexable, activeScored, perOk, perValue, weighedScored, same⟩ :=
    rewardsHead_reads reads altair before within increment perIncrement active weighed trace
  have rise := processRewardsAndPenalties_measure_le_of_participating_le raise altair before
    indexable rewardedEq activeScored perOk weighedScored kept increment
  have bounded := rise_le_epochIssuance (preset := preset)
    (increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (Nat.lt_of_lt_of_le increment (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))))
  rw [← perValue] at bounded
  omega

/-- The weights of the three flags add up to 54. -/
private theorem flagWeights_sum :
    ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat).sum = 54 := by
  decide

/-- From Altair, a stake floor bounds the rewards of an epoch, whoever signed.

The rewards grow with the square of the signers' stake over the active stake.

So `fits` compares them at signers of `signed` Gwei, the most that any flag has. -/
theorem measure_le_of_head_of_signed {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    -- The measure reads only the registry, the balances and the queue of pending deposits.
    (reads : ReadsSupply measure)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ.
    (before : fork < .pq)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- Each flag was set by at most `signed` Gwei.
    {signed rise : Nat} (few : ∀ flagIndex, (participatingBalance flagIndex).toNat ≤ signed)
    -- The three flags have weights that add up to 54, out of 64.
    (fits : 54 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
        Nat.sqrt total.toNat) * (signed / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 ≤
      rise * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64))
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The measure rises by at most `rise`.
    measure after ≤ measure state + rise := by
  obtain ⟨scored, per, rewardedEq, indexable, activeScored, perOk, perValue, weighedScored, same⟩ :=
    rewardsHead_reads reads altair before within increment perIncrement active weighed trace
  have bound := processRewardsAndPenalties_measure_le raise altair before indexable rewardedEq
    activeScored perOk weighedScored
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator, same] at bound
  have positive : 0 < total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_pos (UInt64.le_iff_toNat_le.mp
      (le_getTotalBalance (getTotalActiveBalance_ok active))) increment
  have flags : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
      PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat * per.toNat *
        ((participatingBalance flagIndex).toNat /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2).sum ≤
      54 * (per.toNat * (signed / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2) := by
    rw [← flagWeights_sum, ← sum_map_mul_right]
    refine sum_map_le_sum_map fun flagIndex _ => ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.div_le_div_right (few flagIndex)) 2))
  rw [← perValue, Nat.mul_assoc] at fits
  refine Nat.le_of_mul_le_mul_right (bound.trans ?_) (Nat.mul_pos positive (by decide : 0 < 64))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (flags.trans fits) _

private theorem previousSet_of_weighed (pq : .pq ≤ fork) {altair : .altair ≤ fork}
    {flag : UInt64} {indices : List ValidatorIndex}
    (listed : getUnslashedParticipatingIndices state altair flag (getPreviousEpoch state) = .ok indices) :
    ∃ set, getAttestingSet state pq (getPreviousEpoch state) = .ok set := by
  cases h : getAttestingSet state pq (getPreviousEpoch state) with
  | ok set => exact ⟨set, rfl⟩
  | error _ => simp [getUnslashedParticipatingIndices, getActiveValidatorIndicesChecked, pq, h,
      bind, Except.bind] at listed

/-- PQ `get_flag_index_deltas` reads a previous-set denominator and prices a current-registry increment.
Only a non-genesis reward step makes these reads. -/
private theorem pqRewardReads {config : Config} (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    (within : state.RegistryIndexable) (sets : AttestingSetsActive state)
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH) (step : processRewardsAndPenalties config state = .ok after)
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    (inc : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64) :
    ∃ denom curve per, flagRewardBalance state = .ok denom ∧ getBaseRewardTotal config state = .ok curve ∧
      getBaseRewardPerIncrement preset curve = .ok per ∧ 0 < denom.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat ≤
        preset.BASE_REWARD_FACTOR.toNat * (total.toNat.sqrt + 2) ∧
      total.toNat ≤ curve.toNat := by
  obtain ⟨_, _, _, flags, -⟩ := processRewardsAndPenalties_altair_steps altair later step
  obtain ⟨⟨_, _⟩, _, computed⟩ := exists_mem_of_mapM_ok flags (List.mem_finRange ⟨0, by decide⟩)
  obtain ⟨_, _, denom, curve, _, _, denomOk, curveOk, _⟩ := getFlagIndexDeltas_getD within computed
  have current := le_getBaseRewardTotal sets active curveOk
  have low := UInt64.le_iff_toNat_le.mp (le_getTotalBalance (getTotalActiveBalance_ok active))
  obtain ⟨per, rated, price⟩ := getBaseRewardPerIncrement_eq inc fits (UInt64.le_iff_toNat_le.mpr (low.trans current))
  refine ⟨_, _, _, denomOk, curveOk, rated, ?_, ?_, current⟩
  · simp only [flagRewardBalance, pq, ↓reduceIte, bind_ok_iff] at denomOk
    obtain ⟨_, _, ok⟩ := denomOk
    exact Nat.div_pos (UInt64.le_iff_toNat_le.mp (le_getTotalBalance ok)) inc
  · rw [price]
    have pos := inc.trans_le low
    exact (Nat.mul_le_mul_left _ (Nat.div_le_div_left (Nat.sqrt_le_sqrt current) (Nat.sqrt_pos.mpr pos))).trans
      (div_mul_div_sqrt_le pos _)

/-- From PQ, the head of the epoch raises a measure by at most the issuance and the orbit.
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
    -- Each flag's participating increments, priced at the curve's rate, are at most `base`.
    --
    -- The curve is at least the active total, whose increments that rate prices within the root.
    {base : Nat}
    (priced : ∀ {curve per : Gwei}, getBaseRewardTotal config state = .ok curve →
      getBaseRewardPerIncrement preset curve = .ok per → total.toNat ≤ curve.toNat →
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat ≤
        preset.BASE_REWARD_FACTOR.toNat * (total.toNat.sqrt + 2) →
      ∀ flagIndex, per.toNat *
        ((participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤ base)
    {count bound : Nat}
    (orbit : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity]
      state scored → OrbitHeadFit config scored pq count bound)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + base * 56 / 64 + orbitIssuance count bound := by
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
  have withinS : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validatorsS]
    exact within
  have weighedS (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) := weighed flag
  simp_rw [← totalSame, ← previousSame, ← indicesSame] at weighedS
  have identical : measure scored = measure state := reads validatorsS ((field _ fun _ => rfl).trans kept1.1) ((field _ fun _ => rfl).trans kept1.2.1)
  by_cases genesis : getCurrentEpoch scored = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at rewardedEq
    cases rewardedEq
    rw [identical]
    omega
  obtain ⟨denom, curve, perIncrement, denomOk, based, per, pos, rate, current⟩ :=
    pqRewardReads altair pq withinS.indexable fitS.wellFormed.active genesis rewardedEq
      (activeSame.trans active) increment perIncrement
  let part := fun i => (participatingBalance i).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have share : ∀ i, part i ≤ denom.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    intro i
    obtain ⟨_, listed, weighed⟩ := weighedS i
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (participating_le_flagRewardBalance pq listed weighed denomOk))
  -- The scores keep the registry and the slot, so the curve is that of the state.
  have basedState : getBaseRewardTotal config state = .ok curve := by
    rw [← getBaseRewardTotal_congr validatorsS (by
      simp only [getCurrentEpoch, (field _ fun _ => rfl).trans slot1])]
    exact based
  have priced := priced basedState per current rate
  obtain ⟨set, read⟩ := previousSet_of_weighed pq (weighedS ⟨0, by decide⟩).choose_spec.1
  -- The flag's participating increments do not exceed the active increments.
  have bounded : ∀ flagIndex (d : RewardsAndPenalties),
      getFlagIndexDeltas config scored altair flagIndex = .ok d →
      ∀ j < scored.validators.data.size,
        (d.rewards.getD j 0).toNat ≤
          (bound * (participationFlagWeight fork flagIndex).toNat) / 64 := by
    rintro flagIndex ⟨rewards, penalties⟩ computed j lt
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
      (getFlagIndexDeltas_le_of_measured withinS (fun early => (Nat.not_lt_of_ge pq early).elim) fitS.baseLe computed j lt).1
  have rise := processRewardsAndPenalties_measure_le_pq raise altair pq withinS.indexable
    fitS.wellFormed read rewardedEq denomOk based per weighedS bounded
  rw [identical] at rise
  have result := pqFlagRise_le pq pos part (fun i => bound * (participationFlagWeight fork i).toNat / 64) share priced (sum_orbit_flag_le pq bound) rise
  exact result.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (fitS.counted set read)) _)

/-- From PQ, a bound on the orbit's scaled flag rewards of one epoch.

It reads the square root of the total.

Let `r = isqrt total`, with the total at most the budget or one increment.
The raw orbit sum is at most the whole registry sum because the indices are distinct.
The scaling multiplies them by at most `scale`, and the weights add up to 56. -/
def orbitIssuanceRoot (preset : Preset) (scale budget : Nat) : Nat :=
  scale * preset.pqEpochIssuance (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget)

/-- Mainnet issuance at a budget of 2^57 Gwei, per unit of orbit scale. -/
theorem orbitIssuanceRoot_mainnet (scale : Nat) :
    orbitIssuanceRoot Preset.mainnet scale (2 ^ 57) = scale * 21259003584 := by
  have root : (max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat (2 ^ 57)).sqrt = 379625062 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  rw [orbitIssuanceRoot, Preset.pqEpochIssuance, root, factor]

/-- On mainnet, take `C / K` at most 65704.

Then 6500 epochs of the root bound fit with the budget below 2^63.

Today's ratio is about 516, which gives about `1.10 * 10^13` Gwei per epoch. -/
theorem orbitIssuanceRoot_mainnet_epochs {scale : Nat} (small : scale ≤ 65704) :
    2 ^ 57 + 6500 * orbitIssuanceRoot Preset.mainnet scale (2 ^ 57) < 2 ^ 63 := by
  rw [orbitIssuanceRoot_mainnet]
  omega

/-- From PQ, what the root form of the orbit's issuance bound needs.

These needs are on the state that the rewards read.

`scaleFit` bounds the orbit candidate count by `scale` times its seat count.

The budget bounds the sum of the effective balances, so it bounds the total. -/
structure OrbitHeadFitRoot (s : BeaconState preset fork) (pq : .pq ≤ fork) (scale budget : Nat) :
    Prop where
  /-- The attesting sets are well formed. -/
  wellFormed : AttestingSetsWellFormed s
  /-- The previous set's candidates are at most `scale` per orbit seat. -/
  scaleFit : ∀ set, getAttestingSet s pq (getPreviousEpoch s) = .ok set →
    set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size
  /-- The effective balances sum to at most the budget. -/
  summed : effectiveBalanceSum s ≤ budget

/-- From PQ, the head of the epoch raises a measure by at most a sum.

The sum is of the issuance and the root form of the orbit's bound. -/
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
    -- Each flag's participating increments, priced at the curve's rate, are at most `base`.
    --
    -- The curve is at least the active total, whose increments that rate prices within the root.
    {base : Nat}
    (priced : ∀ {curve per : Gwei}, getBaseRewardTotal config state = .ok curve →
      getBaseRewardPerIncrement preset curve = .ok per → total.toNat ≤ curve.toNat →
      total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat ≤
        preset.BASE_REWARD_FACTOR.toNat * (total.toNat.sqrt + 2) →
      ∀ flagIndex, per.toNat *
        ((participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤ base)
    {scale budget : Nat}
    -- The orbit's base `orbitBase` is at least `base` when the effective balances fit the budget.
    {orbitBase : Nat}
    (grow : ∀ {curve : Gwei}, getBaseRewardTotal config state = .ok curve →
      effectiveBalanceSum state ≤ budget → total.toNat ≤ curve.toNat → base ≤ orbitBase)
    (orbit : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity]
      state scored → OrbitHeadFitRoot scored pq scale budget)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + base * 56 / 64 + scale * (orbitBase * 56 / 64) := by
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
  have withinS : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validatorsS]
    exact within
  have weighedS (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) := weighed flag
  simp_rw [← totalSame, ← previousSame, ← indicesSame] at weighedS
  have identical : measure scored = measure state := reads validatorsS ((field _ fun _ => rfl).trans kept1.1) ((field _ fun _ => rfl).trans kept1.2.1)
  by_cases genesis : getCurrentEpoch scored = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at rewardedEq
    cases rewardedEq
    rw [identical]
    omega
  obtain ⟨denom, curve, perIncrement, denomOk, based, per, pos, rate, current⟩ :=
    pqRewardReads altair pq withinS.indexable fitS.wellFormed.active genesis rewardedEq
      (activeSame.trans active) increment perIncrement
  let part := fun i => (participatingBalance i).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have share : ∀ i, part i ≤ denom.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    intro i
    obtain ⟨_, listed, weighed⟩ := weighedS i
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (participating_le_flagRewardBalance pq listed weighed denomOk))
  -- The scores keep the registry and the slot, so the curve is that of the state.
  have basedState : getBaseRewardTotal config state = .ok curve := by
    rw [← getBaseRewardTotal_congr validatorsS (by
      simp only [getCurrentEpoch, (field _ fun _ => rfl).trans slot1])]
    exact based
  have priced := priced basedState per current rate
  obtain ⟨set, read⟩ := previousSet_of_weighed pq (weighedS ⟨0, by decide⟩).choose_spec.1
  set N := denom.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set B := orbitBase
  have summedState : effectiveBalanceSum state ≤ budget := by
    have summed := fitS.summed
    unfold effectiveBalanceSum at summed ⊢
    rwa [validatorsS] at summed
  have grow := grow basedState summedState current
  have rise := processRewardsAndPenalties_measure_le_pq_scaled raise altair pq withinS.indexable
    fitS.wellFormed read rewardedEq denomOk based per weighedS (fitS.scaleFit set read)
    (o := fun flag => B * (participationFlagWeight fork flag).toNat / 64) (by
      rintro flag ⟨rewards, penalties⟩ computed
      obtain ⟨indices, listed, weighs⟩ := weighedS flag
      have all := getFlagIndexDeltas_rewards_le withinS.indexable computed
        listed weighs denomOk based per
      obtain ⟨distinct, inside⟩ := fitS.wellFormed.orbit pq read
      let O := set.orbit.data.toList.map (·.toNat)
      have unique : O.Nodup := distinct.map_on fun _ _ _ _ h => UInt64.toNat_inj.mp h
      have subset : O ⊆ List.range scored.validators.data.size := by
        intro j m
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
        exact List.mem_range.mpr (inside i (Array.mem_toList_iff.mp hi))
      obtain ⟨l, perm, sub⟩ := unique.subperm subset
      let f := fun j : Nat => (rewards.getD j 0).toNat
      have subsetSum : (O.map f).sum ≤ ((List.range scored.validators.data.size).map f).sum := by
        rw [← (perm.map f).sum_eq]; exact (sub.map f).sum_le_sum fun _ _ => Nat.zero_le _
      set w := (participationFlagWeight fork flag).toNat
      have scaled : (O.map f).sum * 64 * N ≤ B * w * N := by
        calc _ = (O.map f).sum * (N * WEIGHT_DENOMINATOR.toNat) := by change _ = _ * (N * 64); ring
             _ ≤ _ := (Nat.mul_le_mul_right _ subsetSum).trans all
             _ = w * ((perIncrement.toNat * part flag) * part flag) := by dsimp [part]; ring
             _ ≤ w * (B * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((priced flag).trans grow) (share flag))
             _ = _ := by ring
      have bound := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr (Nat.le_of_mul_le_mul_right scaled pos)
      simpa only [O, List.map_map, Function.comp_def, f] using bound)
  rw [identical] at rise
  exact pqFlagRise_le pq pos part (fun i => B * (participationFlagWeight fork i).toNat / 64) share priced (sum_orbit_flag_le pq B) rise

/-- From Altair before PQ, the first three epoch steps raise the supply by at most the issuance. -/
theorem supply_le_of_head_of_lt
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ; the form without `_of_lt` covers PQ, with the orbit scaling.
    (before : fork < .pq)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- Justification and finalization, the update of the scores and the rewards reach `after`.
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    -- The balances plus the pending deposits rise by at most the issuance bound at that total.
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat :=
  measure_le_of_head_of_lt deltasRaise_supply readsSupply_supply altair before within increment
    perIncrement active weighed kept trace

/-- A new validator raises the sum of the effective balances by at most the amount it starts with.

It takes the amount rounded down to an increment, capped by its largest one. -/
theorem effectiveBalanceSum_addValidatorToRegistry_le {pubkey : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot
      = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + amount.toNat := by
  unfold effectiveBalanceSum
  rw [addValidatorToRegistry_validators_eq_push added, Array.toList_push, List.map_append,
    List.sum_append_nat]
  refine Nat.add_le_add_left ?_ _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le _ _ _)

/-- A deposit raises the sum of the effective balances by at most its amount. -/
theorem effectiveBalanceSum_applyPendingDeposit_le {config : Config}
    {checks : SignatureChecks} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + deposit.amount.toNat := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, added, addedOk, same |
      ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact Nat.le_add_right _ _
  · unfold effectiveBalanceSum
    rw [increaseBalance_validators raised]
    exact Nat.le_add_right _ _
  · rw [same]
    exact effectiveBalanceSum_addValidatorToRegistry_le addedOk
  -- From PQ an exit at once writes only the exit of the validator added, not its balance.
  · unfold effectiveBalanceSum
    rw [(exitAtOnce_spec addedOk position read written).1, Array.toList_push, List.map_append,
      List.sum_append_nat]
    refine Nat.add_le_add_left ?_ _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le _ _ _)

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

Before PQ they also keep the sum of the effective balances:

they move balances, and only the next update of the effective balances reads them.

From PQ the theorem states only a weaker bound (spec 42111688b).

It lets that sum rise by at most the amounts that the pass moves.

The pass itself changes no effective balance. -/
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

/-- From Altair, before PQ, an epoch raises the supply by at most the issuance bound. -/
theorem processEpoch_supply_le_of_lt
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork is before PQ; the form without `_of_lt` covers PQ, with the orbit scaling.
    (before : fork < .pq)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The base reward of one increment fits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The total active balance of the state before the epoch succeeds with `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    -- The balance that set each flag in the previous epoch.
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- For each flag, the unslashed participating indices and their total balance succeed.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The supply, the balances plus the pending deposits, rises by at most the issuance bound.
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

From PQ the orbit's scaled flag rewards add at most `orbitIssuance count bound`. -/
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
    measure after ≤ measure state + (if .pq ≤ fork then preset.pqEpochIssuance total.toNat else preset.epochIssuance total.toNat) +
      if .pq ≤ fork then orbitIssuance count bound else 0 := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte]
    exact measure_le_of_head_pq raise reads altair pq within increment perIncrement active weighed
      (base := preset.BASE_REWARD_FACTOR.toNat * (total.toNat.sqrt + 2))
      (fun _ _ _ rate i => by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right _
          (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (kept i)))).trans rate)
      (orbit pq) trace
  · simp only [pq, ↓reduceIte, Nat.add_zero]
    exact measure_le_of_head_of_lt raise reads altair (Nat.lt_of_not_le pq) within increment
      perIncrement active weighed kept trace

/-- From Altair, the first three steps of the epoch raise the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuance count bound`. -/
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
      balanceSum state + pendingDepositSum state + (if .pq ≤ fork then preset.pqEpochIssuance total.toNat else preset.epochIssuance total.toNat) +
        if .pq ≤ fork then orbitIssuance count bound else 0 :=
  measure_le_of_head deltasRaise_supply readsSupply_supply altair within increment perIncrement
    active weighed kept count bound orbit trace

/-- From Altair, an epoch raises the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuance count bound`. -/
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
      balanceSum state + pendingDepositSum state + (if .pq ≤ fork then preset.pqEpochIssuance total.toNat else preset.epochIssuance total.toNat) +
        if .pq ≤ fork then orbitIssuance count bound else 0 := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  have raised := supply_le_of_head altair within increment perIncrement active weighed kept count
    bound orbit (append_iff.mpr ⟨scored, head, .cons rewardedOk .nil⟩)
  have lowered := supply_le_of_tail altair tail
  omega

/-- From Altair, the first three steps of the epoch raise a measure by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuanceRoot preset scale budget`. -/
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
    measure after ≤ measure state + (if .pq ≤ fork then preset.pqEpochIssuance total.toNat else preset.epochIssuance total.toNat) +
      if .pq ≤ fork then orbitIssuanceRoot preset scale budget else 0 := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte]
    exact measure_le_of_head_pq_root raise reads altair pq within increment perIncrement active
      weighed (base := preset.BASE_REWARD_FACTOR.toNat * (total.toNat.sqrt + 2))
      (fun _ _ _ rate i => by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_right _
          (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (kept i)))).trans rate)
      (orbitBase := preset.BASE_REWARD_FACTOR.toNat *
        ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2))
      (fun _ summed _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt
        ((getTotalActiveBalance_bounds active).2.trans (max_le_max_left _ summed))) _))
      (orbit pq) trace
  · simp only [pq, ↓reduceIte, Nat.add_zero]
    exact measure_le_of_head_of_lt raise reads altair (Nat.lt_of_not_le pq) within increment
      perIncrement active weighed kept trace

/-- From Altair, the first three steps of the epoch raise the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuanceRoot preset scale budget`. -/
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
      balanceSum state + pendingDepositSum state + (if .pq ≤ fork then preset.pqEpochIssuance total.toNat else preset.epochIssuance total.toNat) +
        if .pq ≤ fork then orbitIssuanceRoot preset scale budget else 0 :=
  measure_le_of_head_root deltasRaise_supply readsSupply_supply altair within increment
    perIncrement active weighed kept scale budget orbit trace

/-! ## From PQ, previous signers above the reward curve

From PQ the flag rewards price the previous signers at the rate of `getBaseRewardTotal`.

`ParticipatingWithin … slack` lets those signers outweigh that curve by `slack`.

Each flag then prices at most the curve's increments and the slack's, rounded up. -/

/-- From PQ, the issuance bound of one epoch when previous signers outweigh the curve by `slack`.

`curve` is the total of the reward curve. The weights add up to 56.

At `slack = 0` it is `pqEpochIssuance curve`. -/
def Preset.pqSlackIssuance (preset : Preset) (curve slack : Nat) : Nat :=
  (preset.BASE_REWARD_FACTOR.toNat * (curve.sqrt + 2) +
    (slack + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / curve.sqrt)) *
    56 / 64

/-- From PQ, the orbit's root bound when previous signers outweigh the curve by `slack`.

The curve's increments are bounded through the budget, and the slack's at the rate of `curve`.

At `slack = 0` it is `orbitIssuanceRoot preset scale budget`. -/
def orbitIssuanceRootSlack (preset : Preset) (scale budget slack curve : Nat) : Nat :=
  scale * ((preset.BASE_REWARD_FACTOR.toNat *
      ((max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget).sqrt + 2) +
    (slack + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / curve.sqrt)) *
    56 / 64)

/-- A balance at most `slack` above the curve, priced at the curve's rate, is within the bound.

The slack's increments are rounded up. -/
private theorem priced_le_of_slack {inc factor curve slack p : Nat} (incPos : 0 < inc)
    (curvePos : 0 < curve) (within : p ≤ curve + slack) :
    inc * factor / curve.sqrt * (p / inc) ≤
      factor * (curve.sqrt + 2) + (slack + inc - 1) / inc * (inc * factor / curve.sqrt) := by
  -- The increments of the balance are at most those of the curve and the slack, rounded up.
  have split : p / inc ≤ curve / inc + (slack + inc - 1) / inc := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul incPos).mpr ?_)
    have curveLt := Nat.lt_div_mul_add (a := curve) incPos
    have slackLt := Nat.lt_div_mul_add (a := slack + inc - 1) incPos
    rw [Nat.succ_mul, Nat.add_mul]
    generalize curve / inc * inc = c at curveLt
    generalize (slack + inc - 1) / inc * inc = d at slackLt
    omega
  calc inc * factor / curve.sqrt * (p / inc)
      ≤ inc * factor / curve.sqrt * (curve / inc + (slack + inc - 1) / inc) :=
        Nat.mul_le_mul_left _ split
    _ = curve / inc * (inc * factor / curve.sqrt) +
        (slack + inc - 1) / inc * (inc * factor / curve.sqrt) := by ring
    _ ≤ _ := Nat.add_le_add_right (div_mul_div_sqrt_le curvePos factor) _

/-- The rate of a curve prices each flag within the slack bound. -/
private theorem pricedSlack {config : Config} (altair : .altair ≤ fork)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) {total : Gwei}
    (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    {slack : Nat} (participating : ParticipatingWithin config state altair slack)
    {curve per : Gwei} (based : getBaseRewardTotal config state = .ok curve)
    (rated : getBaseRewardPerIncrement preset curve = .ok per) (current : total.toNat ≤ curve.toNat)
    (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    per.toNat *
        ((participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
      preset.BASE_REWARD_FACTOR.toNat * (curve.toNat.sqrt + 2) +
        (slack + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
            curve.toNat.sqrt) := by
  obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
  have low := (getTotalActiveBalance_bounds active).1
  rw [toNat_getBaseRewardPerIncrement rated]
  exact priced_le_of_slack increment (by omega) (participating flagIndex listed weighs based)

/-- From PQ, the head of the epoch raises the supply by at most the slack issuance and the orbit.

The previous signers may outweigh the reward curve by `slack` (`ParticipatingWithin`).

The bound reads the curve of the state before the epoch. -/
theorem measure_le_of_head_slack {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure)
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (pq : .pq ≤ fork) (within : state.RegistryWithinLimit)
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
    -- The previous signers of each flag outweigh the curve by at most `slack`.
    {slack : Nat} (participating : ParticipatingWithin config state altair slack)
    {curve : Gwei} (based : getBaseRewardTotal config state = .ok curve)
    -- The orbit's bound needs `OrbitHeadFit` where the rewards read, after the scores.
    (count bound : Nat)
    (orbit : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity]
      state scored → OrbitHeadFit config scored pq count bound)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + preset.pqSlackIssuance curve.toNat slack +
        orbitIssuance count bound :=
  measure_le_of_head_pq raise reads altair pq within increment
    perIncrement active weighed
    (fun curveOk rated current _ => by
      cases Except.ok.inj (based.symm.trans curveOk)
      exact pricedSlack altair increment active weighed participating based rated current)
    orbit trace

/-- From PQ, the head of the epoch raises the supply by at most the slack issuance and root.

The previous signers may outweigh the reward curve by `slack` (`ParticipatingWithin`).

The bound reads the curve of the state before the epoch. -/
theorem measure_le_of_head_root_slack {config : Config} {checks : SignatureChecks}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure)
    -- The registry must be within its limit.
    (altair : .altair ≤ fork) (pq : .pq ≤ fork) (within : state.RegistryWithinLimit)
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
    -- The previous signers of each flag outweigh the curve by at most `slack`.
    {slack : Nat} (participating : ParticipatingWithin config state altair slack)
    {curve : Gwei} (based : getBaseRewardTotal config state = .ok curve)
    -- The orbit's bound needs `OrbitHeadFitRoot` where the rewards read, after the scores.
    (scale budget : Nat)
    (orbit : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity]
      state scored → OrbitHeadFitRoot scored pq scale budget)
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + preset.pqSlackIssuance curve.toNat slack +
        orbitIssuanceRootSlack preset scale budget slack curve.toNat :=
  measure_le_of_head_pq_root raise reads altair pq within increment
    perIncrement active weighed
    (fun curveOk rated current _ => by
      cases Except.ok.inj (based.symm.trans curveOk)
      exact pricedSlack altair increment active weighed participating based rated current)
    (fun curveOk summed _ => by
      cases Except.ok.inj (based.symm.trans curveOk)
      -- The curve is at most the budget, or a 64-bit total below a larger budget.
      have upper : curve.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget := by
        by_cases small : budget < 2 ^ 64
        · exact getBaseRewardTotal_le_budget within summed small based
        · exact (Nat.le_of_lt (UInt64.toNat_lt curve)).trans
            ((Nat.le_of_not_lt small).trans (le_max_right _ _))
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.sqrt_le_sqrt upper) _)) _)
    orbit trace

/-- Specialize the slack measure to balances and pending deposits. -/
abbrev supply_le_of_head_slack {config : Config} {checks : SignatureChecks} :=
  measure_le_of_head_slack (state := state) (after := after) (config := config) (checks := checks)
    deltasRaise_supply readsSupply_supply

/-- Specialize the slack measure with the orbit root to balances and pending deposits. -/
abbrev supply_le_of_head_root_slack {config : Config} {checks : SignatureChecks} :=
  measure_le_of_head_root_slack (state := state) (after := after) (config := config)
    (checks := checks) deltasRaise_supply readsSupply_supply

/-- From Altair, an epoch raises the supply by at most the issuance bound.

From PQ the orbit's scaled flag rewards add at most `orbitIssuanceRoot preset scale budget`. -/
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
      balanceSum state + pendingDepositSum state + (if .pq ≤ fork then preset.pqEpochIssuance total.toNat else preset.epochIssuance total.toNat) +
        if .pq ≤ fork then orbitIssuanceRoot preset scale budget else 0 := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  have raised := supply_le_of_head_root altair within increment perIncrement active weighed kept
    scale budget orbit (append_iff.mpr ⟨scored, head, .cons rewardedOk .nil⟩)
  have lowered := supply_le_of_tail altair tail
  omega

/-- From Altair, when no flag is set, no validator participates in the previous epoch.

A run of slots without blocks sets no flag, so this holds from its third epoch on. -/
theorem getUnslashedParticipatingIndices_eq_nil_of_unset (altair : .altair ≤ fork)
    {flagIndex : UInt64}
    -- Both lists of flags are read, since in the first epoch the previous epoch is the current one.
    (previousUnset : ∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0)
    (currentUnset : ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0)
    {indices : List ValidatorIndex}
    (listed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices) :
    indices = [] := by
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
  -- Each listed validator has a flag set in a list of flags, and each entry is empty.
  refine List.eq_nil_iff_forall_not_mem.mpr fun index member => ?_
  obtain ⟨-, -, flags, read, set⟩ := mem_getUnslashedParticipatingIndices listed index member
  have zero : flags = 0 := by
    split at read
    · exact currentUnset _ (Array.mem_of_getElem? read)
    · exact previousUnset _ (Array.mem_of_getElem? read)
  rw [zero, bits] at set
  cases set

/-- From Altair, when no flag is set, no flag has more participating balance than is active. -/
theorem participatingBalance_le_of_unset
    -- The fork is Altair or later, and a flag index.
    (altair : .altair ≤ fork) {flagIndex : UInt64}
    -- No flag of the previous epoch is set.
    (previousUnset : ∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0)
    -- No flag of the current epoch is set, as in the first epoch the previous one is the current.
    (currentUnset : ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0)
    -- The participating indices, their balance and the total active balance.
    {indices : List ValidatorIndex} {participatingBalance total : Gwei}
    -- The unslashed participating indices of the flag in the previous epoch are `indices`.
    (listed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok indices)
    -- Their total balance is `participatingBalance`.
    (weighed : getTotalBalance state indices = .ok participatingBalance)
    -- The total active balance is `total`.
    (active : getTotalActiveBalance state = .ok total) :
    -- The participating balance is at most the total active balance.
    participatingBalance ≤ total := by
  -- Without a flag set, no validator participates.
  have empty := getUnslashedParticipatingIndices_eq_nil_of_unset altair previousUnset currentUnset
    listed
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
