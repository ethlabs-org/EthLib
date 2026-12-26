module

public import EthLib.Base.Proofs.List
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Config
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Accessors.DrawBounds
public import EthLib.Consensus.Proofs.Transition.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Proofs: the bounds under which a run of slots succeeds

The steps of a run of slots divide by constants of the preset and of the configuration.

This file names, among others:

- The presets and the configurations whose divisors are all positive, as mainnet and minimal are.
- The presets whose buffer of block roots reaches the epoch before.
- The sum of the effective balances, and the sum of the slashed balances of the recent epochs.
- The sum of the larger of each balance and its effective balance.
- The sum of the amounts of the pending deposits.
- The shape of a state: lists that match the registry, capped effective balances, consolidations.
- A count: the validators plus the pending deposits, which bounds the registry.
- The bounds on the amounts of a state that a run of slots needs.

It also shows that a checked sum of a list and the total active balance succeed under such bounds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Each constant of a preset that a run of slots divides by is positive.

The specification raises an error on a division by zero and on a remainder by zero.

In Lean a division of 64-bit integers by zero returns zero, and a remainder returns the dividend.

Some of these divisions are checked and fail on zero, as the specification does.

Others are not, so with a zero divisor a step can succeed in Lean where the specification fails.

Either way, a proof that a step succeeds needs the divisor positive.

The lengths of the circular buffers are not listed here.

A read or a write fails on a zero length, so the proofs take them as separate hypotheses. -/
structure Preset.DivisorsPositive (preset : Preset) : Prop where
  -- The run computes epochs from slots.
  slotsPerEpoch : preset.SLOTS_PER_EPOCH ≠ 0
  -- It also counts balances in increments, as the slashings do at every fork.
  --
  -- Rounding a churn or a balance down to an increment takes a remainder by it.
  increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0
  -- The update of an effective balance divides the increment by the hysteresis quotient.
  hysteresis : preset.HYSTERESIS_QUOTIENT ≠ 0
  -- The reset of the deposit votes fails on a period of no epoch, as the specification does.
  --
  -- So a proof that the reset succeeds needs the period positive.
  votingPeriod : preset.EPOCHS_PER_ETH1_VOTING_PERIOD ≠ 0
  -- The update of the history fails on a span of no epoch, as the specification does.
  --
  -- So a proof that the update succeeds needs the span positive.
  historicalPeriod : preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH ≠ 0
  -- The run also starts the periods of sync committees.
  syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0
  -- The count of committees is the active validators of a slot over the target committee size.
  committeeSize : preset.TARGET_COMMITTEE_SIZE ≠ 0
  -- The proposer share of a base reward divides by the quotient of the proposer reward.
  proposerReward : preset.PROPOSER_REWARD_QUOTIENT ≠ 0
  -- The inactivity penalty divides by the quotient of its fork.
  --
  -- That division fails on zero, so a proof that the penalty succeeds needs the quotient positive.
  inactivityPenalty : preset.INACTIVITY_PENALTY_QUOTIENT ≠ 0
  inactivityPenaltyAltair : preset.INACTIVITY_PENALTY_QUOTIENT_ALTAIR ≠ 0
  inactivityPenaltyBellatrix : preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX ≠ 0

/-- The inactivity penalty quotient of each fork is positive. -/
theorem Preset.DivisorsPositive.inactivityQuotient {preset : Preset} {fork : Base.Fork}
    (positive : preset.DivisorsPositive) :
    (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT ≠ 0 := by
  unfold parameters
  dsimp only
  split
  · exact positive.inactivityPenaltyBellatrix
  · split
    · exact positive.inactivityPenaltyAltair
    · exact positive.inactivityPenalty

/-- Each divisor of the mainnet preset is positive. -/
theorem Preset.divisorsPositive_mainnet : Preset.mainnet.DivisorsPositive := by
  constructor <;> decide

/-- Each divisor of the minimal preset is positive. -/
theorem Preset.divisorsPositive_minimal : Preset.minimal.DivisorsPositive := by
  constructor <;> decide

/-- The downward hysteresis multiplier of the mainnet preset is below the quotient. -/
theorem Preset.hysteresisDownward_lt_quotient_mainnet :
    Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat <
      Preset.mainnet.HYSTERESIS_QUOTIENT.toNat := by
  decide

/-- The downward hysteresis multiplier of the minimal preset is below the quotient. -/
theorem Preset.hysteresisDownward_lt_quotient_minimal :
    Preset.minimal.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat <
      Preset.minimal.HYSTERESIS_QUOTIENT.toNat := by
  decide

/-- The whistleblower quotient of the mainnet preset is at least 512 at every fork. -/
theorem Preset.whistleblowerQuotient_ge_mainnet (fork : Base.Fork) :
    512 ≤ (parameters Preset.mainnet fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  cases fork <;> decide

/-- The whistleblower quotient of the minimal preset is at least 512 at every fork. -/
theorem Preset.whistleblowerQuotient_ge_minimal (fork : Base.Fork) :
    512 ≤ (parameters Preset.minimal fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  cases fork <;> decide

/-- The vector of slashed balances of the mainnet preset covers at least five epochs. -/
theorem Preset.slashingsVector_ge_five_mainnet :
    5 ≤ Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat := by
  decide

/-- The vector of slashed balances of the minimal preset covers at least five epochs. -/
theorem Preset.slashingsVector_ge_five_minimal :
    5 ≤ Preset.minimal.EPOCHS_PER_SLASHINGS_VECTOR.toNat := by
  decide

/-- An epoch has two slots at least, and the buffer of block roots reaches the epoch before.

The epoch steps run at the last slot of an epoch.

They read the roots of the first slots of that epoch and of the one before. -/
structure Preset.RootsReachPreviousEpoch (preset : Preset) : Prop where
  -- With one slot an epoch, the first slot of the current epoch is the slot of the state.
  --
  -- The specification then refuses to read its root, which a justification of that epoch needs.
  twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat
  -- The first slot of the previous epoch is two epochs less one slot back.
  --
  -- The buffer must reach that far.
  reach : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat + 1

/-- The buffer of block roots of the mainnet preset reaches the epoch before. -/
theorem Preset.rootsReachPreviousEpoch_mainnet : Preset.mainnet.RootsReachPreviousEpoch := by
  constructor <;> decide

/-- The buffer of block roots of the minimal preset reaches the epoch before. -/
theorem Preset.rootsReachPreviousEpoch_minimal : Preset.minimal.RootsReachPreviousEpoch := by
  constructor <;> decide

/-- An epoch of the mainnet preset has more than one slot. -/
theorem Preset.one_lt_slotsPerEpoch_mainnet : 1 < Preset.mainnet.SLOTS_PER_EPOCH := by decide

/-- An epoch of the minimal preset has more than one slot. -/
theorem Preset.one_lt_slotsPerEpoch_minimal : 1 < Preset.minimal.SLOTS_PER_EPOCH := by decide

/-- An epoch of the mainnet preset has at least six slots. -/
theorem Preset.slotsPerEpoch_ge_six_mainnet : 6 ≤ Preset.mainnet.SLOTS_PER_EPOCH.toNat := by decide

/-- An epoch of the minimal preset has at least six slots. -/
theorem Preset.slotsPerEpoch_ge_six_minimal : 6 ≤ Preset.minimal.SLOTS_PER_EPOCH.toNat := by decide

/-- Each constant of a configuration that a run of slots divides by is positive.

The limits of churn divide the active validators or the active balance by a quotient.

From Gloas the churn of exits and the churn of consolidations each have their own quotient.

The inactivity penalty divides by the score bias times a quotient, with a check. -/
structure Config.DivisorsPositive (config : Config) : Prop where
  churn : config.CHURN_LIMIT_QUOTIENT ≠ 0
  churnGloas : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0
  consolidationChurn : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0
  scoreBias : config.INACTIVITY_SCORE_BIAS ≠ 0

/-- Each divisor of the mainnet configuration is positive. -/
theorem Config.divisorsPositive_mainnet : Config.mainnet.DivisorsPositive := by
  constructor <;> decide

/-- Each divisor of the minimal configuration is positive. -/
theorem Config.divisorsPositive_minimal : Config.minimal.DivisorsPositive := by
  constructor <;> decide

/-- From PQ, the quotients that the epoch reads fit.

The ring at spec 0ea9ee01d reads no PQ quotient, so this asks nothing.

It used to ask for a positive `RESERVE_REWARD_QUOTIENT`, which the ring removes. -/
structure Config.PqQuotientsFit (config : Config) : Prop

/-- The quotients of the mainnet configuration fit at PQ. -/
theorem Config.pqQuotientsFit_mainnet : Config.mainnet.PqQuotientsFit := ⟨⟩

/-- The churn quotient of exits and deposits is positive.

From Gloas it is the quotient of exits, and before it the quotient of the whole churn. -/
theorem Config.DivisorsPositive.exitQuotient {config : Config} {fork : Base.Fork}
    (positive : config.DivisorsPositive) :
    (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 := by
  split
  · exact positive.churnGloas
  · exact positive.churn

/-- The effective-balance caps of a preset are in order. -/
structure CapOrder (preset : Preset) : Prop where
  /-- The cap before Electra is at most the least balance to activate. -/
  activation : preset.MAX_EFFECTIVE_BALANCE ≤ preset.MIN_ACTIVATION_BALANCE
  /-- The least balance to activate is at most the cap of a compounding validator. -/
  compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA

/-- The mainnet preset orders its effective-balance caps. -/
theorem CapOrder.mainnet : CapOrder Preset.mainnet :=
  ⟨by decide, by decide⟩

/-- The minimal preset orders its effective-balance caps. -/
theorem CapOrder.minimal : CapOrder Preset.minimal :=
  ⟨by decide, by decide⟩

/-- The Electra cap of the mainnet preset is at most its Izar cap. -/
theorem Preset.electraCap_le_izarCap_mainnet :
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR := by
  decide

/-- The Electra cap of the minimal preset is at most its Izar cap. -/
theorem Preset.electraCap_le_izarCap_minimal :
    Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR := by
  decide

/-- The Electra cap of the mainnet preset is below `2^63` Gwei. -/
theorem Preset.electraCap_lt_mainnet :
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 63 := by
  decide

/-- The Electra cap of the minimal preset is below `2^63` Gwei. -/
theorem Preset.electraCap_lt_minimal :
    Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 63 := by
  decide

/-- The increment of the mainnet preset is at most the least balance to activate. -/
theorem Preset.increment_le_minActivationBalance_mainnet :
    Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT ≤ Preset.mainnet.MIN_ACTIVATION_BALANCE := by
  decide

/-- The increment of the minimal preset is at most the least balance to activate. -/
theorem Preset.increment_le_minActivationBalance_minimal :
    Preset.minimal.EFFECTIVE_BALANCE_INCREMENT ≤ Preset.minimal.MIN_ACTIVATION_BALANCE := by
  decide

/-- The increment of the mainnet preset is a multiple of 100 Gwei, so its percentages are exact. -/
theorem Preset.increment_mod_hundred_mainnet :
    Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0 := by
  decide

/-- The increment of the minimal preset is a multiple of 100 Gwei, so its percentages are exact. -/
theorem Preset.increment_mod_hundred_minimal :
    Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0 := by
  decide

/-- The largest cap on an effective balance at a fork, for any credentials.

It is `MAX_EFFECTIVE_BALANCE` before Electra and `MAX_EFFECTIVE_BALANCE_ELECTRA` from Electra.

It is `MAX_EFFECTIVE_BALANCE_IZAR` from Izar. -/
def capMaxAt (preset : Preset) (fork : Base.Fork) : Gwei :=
  if .izar ≤ fork then preset.MAX_EFFECTIVE_BALANCE_IZAR
  else if .pectra ≤ fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  else preset.MAX_EFFECTIVE_BALANCE

/-- From PQ the largest cap is `MAX_EFFECTIVE_BALANCE_IZAR`, since PQ comes after Izar. -/
theorem capMaxAt_of_pq {preset : Preset} {fork : Base.Fork} (pq : .pq ≤ fork) :
    capMaxAt preset fork = preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  simp only [capMaxAt, izar, ↓reduceIte]

/-- The cap of the draw of a fork is the largest cap of that fork. -/
theorem drawCap_eq_capMaxAt (preset : Preset) (fork : Base.Fork) :
    drawCap preset fork = (capMaxAt preset fork).toNat := by
  unfold drawCap capMaxAt
  split
  · rfl
  · split <;> rfl

/-- Before Izar, the cap of a validator at a fork is at most the largest cap of that fork. -/
theorem maxEffectiveBalanceAtFork_le_capMaxAt {preset : Preset} (caps : CapOrder preset)
    {fork : Base.Fork} (early : fork < .izar) (validator : Validator) :
    maxEffectiveBalanceAtFork preset fork validator ≤ capMaxAt preset fork := by
  have before : ¬ Fork.izar ≤ fork := Nat.not_le_of_lt early
  have activation := UInt64.le_iff_toNat_le.mp caps.compounding
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance capMaxAt
  simp only [before, ↓reduceIte]
  rw [UInt64.le_iff_toNat_le]
  split
  · split <;> omega
  · exact Nat.le_refl _

/-- From Izar, a stored cap of at most `MAX_EFFECTIVE_BALANCE_IZAR` is within the largest cap. -/
theorem maxEffectiveBalanceAtFork_le_capMaxAt_of_izar {preset : Preset} {fork : Base.Fork}
    (izar : .izar ≤ fork) {validator : Validator}
    (stored : validator.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    maxEffectiveBalanceAtFork preset fork validator ≤ capMaxAt preset fork := by
  simpa only [maxEffectiveBalanceAtFork, capMaxAt, izar, ↓reduceIte] using stored

/-- The bound that the steps keep on an effective balance.

Before Izar it is the cap of the validator.

From Izar it is `MAX_EFFECTIVE_BALANCE_IZAR`, the largest cap of the fork, for every validator. -/
def capBoundAt (preset : Preset) (fork : Base.Fork) (validator : Validator) : Gwei :=
  if .izar ≤ fork then preset.MAX_EFFECTIVE_BALANCE_IZAR
  else maxEffectiveBalanceAtFork preset fork validator

/-- Before Izar the bound is the cap. -/
theorem capBoundAt_of_lt_izar {preset : Preset} {fork : Base.Fork} (early : fork < .izar)
    (validator : Validator) :
    capBoundAt preset fork validator = maxEffectiveBalanceAtFork preset fork validator := by
  have before : ¬Fork.izar ≤ fork := Nat.not_le_of_lt early
  simp only [capBoundAt, before, ↓reduceIte]

/-- Before Izar, without compounding credentials, the bound is the cap. -/
theorem capBoundAt_of_not_compounding {preset : Preset} {fork : Base.Fork} {validator : Validator}
    (early : fork < .izar) (_other : hasCompoundingWithdrawalCredential validator = false) :
    capBoundAt preset fork validator = maxEffectiveBalanceAtFork preset fork validator :=
  capBoundAt_of_lt_izar early validator

/-- From Izar the bound is `MAX_EFFECTIVE_BALANCE_IZAR`, whatever the validator. -/
theorem capBoundAt_of_izar {preset : Preset} {fork : Base.Fork} (izar : .izar ≤ fork)
    (validator : Validator) :
    capBoundAt preset fork validator = preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  simp only [capBoundAt, izar, ↓reduceIte]

/-- The cap of a validator is at most its bound.

From Izar this needs the validator's stored cap to be at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalanceAtFork_le_capBoundAt {preset : Preset} {fork : Base.Fork}
    {validator : Validator}
    (stored : .izar ≤ fork → validator.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    maxEffectiveBalanceAtFork preset fork validator ≤ capBoundAt preset fork validator := by
  by_cases izar : Fork.izar ≤ fork
  · simpa only [maxEffectiveBalanceAtFork, capBoundAt, izar, ↓reduceIte] using stored izar
  · simp only [capBoundAt, izar, ↓reduceIte]
    exact UInt64.le_refl _

/-- A cap that does not fall, with compounding credentials kept, gives a bound that does not fall.

From Izar the bound is constant. -/
theorem capBoundAt_mono {preset : Preset} {fork : Base.Fork} {v w : Validator}
    (rises : maxEffectiveBalanceAtFork preset fork v ≤
      maxEffectiveBalanceAtFork preset fork w)
    (_kept : hasCompoundingWithdrawalCredential v = true →
      hasCompoundingWithdrawalCredential w = true) :
    capBoundAt preset fork v ≤ capBoundAt preset fork w := by
  unfold capBoundAt
  split
  · exact UInt64.le_refl _
  · exact rises

/-- Before Izar a validator's bound is its own cap. -/
theorem capBoundAt_eq_maxEffectiveBalanceAtFork {preset : Preset} {fork : Base.Fork}
    (early : fork < .izar) (v : Validator) :
    capBoundAt preset fork v = maxEffectiveBalanceAtFork preset fork v :=
  capBoundAt_of_lt_izar early v

/-- Two validators with one cap and the same compounding test have one bound. -/
theorem capBoundAt_congr {preset : Preset} {fork : Base.Fork} {v w : Validator}
    (cap : maxEffectiveBalanceAtFork preset fork w =
      maxEffectiveBalanceAtFork preset fork v)
    (_compounding : hasCompoundingWithdrawalCredential w = hasCompoundingWithdrawalCredential v) :
    capBoundAt preset fork w = capBoundAt preset fork v := by
  simp only [capBoundAt, cap]

/-- The bound of a validator at a fork is at most the largest cap of that fork. -/
theorem capBoundAt_le_capMaxAt {preset : Preset} (caps : CapOrder preset) (fork : Base.Fork)
    (validator : Validator) : capBoundAt preset fork validator ≤ capMaxAt preset fork := by
  by_cases izar : Fork.izar ≤ fork
  · simp only [capBoundAt, capMaxAt, izar, ↓reduceIte]
    exact UInt64.le_refl _
  · rw [capBoundAt_of_lt_izar (Nat.lt_of_not_le izar)]
    exact maxEffectiveBalanceAtFork_le_capMaxAt caps (Nat.lt_of_not_le izar) validator

/-- A fold of checked sums succeeds when the start and the list sum below 2^64.

It returns the sum on natural numbers. -/
theorem foldlM_addChecked_exists_ok (list : List UInt64) (start : UInt64)
    (fits : start.toNat + (list.map (·.toNat)).sum < 2 ^ 64) :
    ∃ sum, list.foldlM addChecked start = .ok sum ∧
      sum.toNat = start.toNat + (list.map (·.toNat)).sum := by
  induction list generalizing start with
  | nil => exact ⟨start, rfl, by simp⟩
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    have step := addChecked_of_lt (a := start) (b := head) (by omega)
    obtain ⟨sum, computed, value⟩ := ih (start + head) (by rw [toNat_add_of_lt (by omega)]; omega)
    exact ⟨sum, by rw [List.foldlM_cons, step]; exact computed,
      by rw [value, toNat_add_of_lt (by omega)]; omega⟩

variable {preset : Preset} {fork : Base.Fork}

/-- The sum of the effective balances of the registry, on natural numbers. -/
def effectiveBalanceSum (state : BeaconState preset fork) : Nat :=
  (state.validators.data.toList.map (·.effectiveBalance.toNat)).sum

/-- The sum of the slashed balances of the recent epochs, on natural numbers. -/
def slashedBalanceSum (state : BeaconState preset fork) : Nat :=
  (state.slashings.elements.toList.map (·.toNat)).sum

/-- The sum of the effective balances reads the registry at each position below its size. -/
theorem effectiveBalanceSum_eq_sum_range (state : BeaconState preset fork) :
    effectiveBalanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum := by
  unfold effectiveBalanceSum
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [Array.getElem?_eq_getElem (by simpa using first)]

/-- The marked sum of the effective balances is at most the sum of all of them. -/
private theorem sumMarked_le_effectiveBalanceSum {state : BeaconState preset fork}
    (marks : Array Bool) :
    sumMarked state.validators.data marks ≤ effectiveBalanceSum state := by
  rw [sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
  refine sum_map_le_sum_map fun j _ => ?_
  split <;> omega

/-- The total active balance succeeds when the sum of the effective balances is below 2^64.

The registry must stay within its limit.

From PQ the attesting set of the current epoch must be held, and its members in the registry.

The total is then one increment, or at least one increment and at most that sum. -/
theorem getTotalActiveBalance_exists_ok {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state)) :
    ∃ total, getTotalActiveBalance state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      (total = preset.EFFECTIVE_BALANCE_INCREMENT ∨ total.toNat ≤ effectiveBalanceSum state) := by
  have inside : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size := by
    exact fun i member => lt_size_of_mem_getActiveValidatorIndices inRange member
  have lt := Nat.lt_of_le_of_lt (sumMarked_le_effectiveBalanceSum (state := state)
    (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state)))) summed
  have ok : getTotalActiveBalance state = .ok (max preset.EFFECTIVE_BALANCE_INCREMENT
      (sumMarked state.validators.data (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getCurrentEpoch state)))).toUInt64) := by
    rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_of_within within held]
    exact getTotalBalance_ok_iff.mpr ⟨inside, lt, rfl⟩
  refine ⟨_, ok, le_getTotalBalance (getTotalActiveBalance_ok ok), ?_⟩
  rw [UInt64.max_def]
  split
  · right
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    exact sumMarked_le_effectiveBalanceSum _
  · exact .inl rfl

/-- Before PQ, the total active balance succeeds when the effective balances sum below 2^64.

No attesting set is read. -/
theorem getTotalActiveBalance_exists_ok_of_lt {state : BeaconState preset fork}
    (before : fork < .pq) (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalActiveBalance state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      (total = preset.EFFECTIVE_BALANCE_INCREMENT ∨ total.toNat ≤ effectiveBalanceSum state) :=
  getTotalActiveBalance_exists_ok within summed (AttestingSetsInRange.of_lt before state)
    (AttestingSetHeld.of_lt before state _)

/-- A total active balance is at least one increment.

It is at most the larger of one increment and the sum of the effective balances. -/
theorem getTotalActiveBalance_bounds {state : BeaconState preset fork} {total : Gwei}
    (computed : getTotalActiveBalance state = .ok total) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) := by
  have ok := getTotalActiveBalance_ok computed
  refine ⟨UInt64.le_iff_toNat_le.mp (le_getTotalBalance ok), ?_⟩
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp ok
  have marked := sumMarked_le_effectiveBalanceSum (state := state)
    (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state)))
  rw [UInt64.max_def]
  split
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    omega
  · omega

/-- The total balance of indices of the registry succeeds when the effective balances fit.

Their sum must be below 2^64.

The total is then at most one increment or that sum, whichever is larger. -/
theorem getTotalBalance_exists_ok {state : BeaconState preset fork}
    {indices : List ValidatorIndex}
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalBalance state indices = .ok total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) := by
  have bounded := sumMarked_le_effectiveBalanceSum (state := state)
    (markIndices state.validators.data.size indices)
  have lt := Nat.lt_of_le_of_lt bounded summed
  refine ⟨_, getTotalBalance_ok_iff.mpr ⟨inside, lt, rfl⟩, ?_⟩
  rw [UInt64.max_def]
  split
  · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
    omega
  · omega

/-- From Altair, the lists of participation flags have one entry for each validator. -/
def ParticipationMatches (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork,
    (state.previousEpochParticipation altair).data.size = state.validators.data.size ∧
      (state.currentEpochParticipation altair).data.size = state.validators.data.size

/-- From Altair, the list of inactivity scores has one entry for each validator. -/
def InactivityScoresMatch (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork, (state.inactivityScores altair).data.size = state.validators.data.size

/-- Each effective balance is at most the bound of its validator, at the fork of the state.

Before Izar the bound is the cap; from Izar it is `MAX_EFFECTIVE_BALANCE_IZAR`. -/
def EffectiveBalancesCapped (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data,
    validator.effectiveBalance ≤ capBoundAt preset fork validator

/-- From Electra, each queued consolidation names two validators of the registry. -/
def ConsolidationsInside (state : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ consolidation ∈ (state.pendingConsolidations electra).data,
    consolidation.sourceIndex.toNat < state.validators.data.size ∧
      consolidation.targetIndex.toNat < state.validators.data.size

/-- The sum over the registry of the larger of each balance and its effective balance.

The registry and the balances are read in step, so an entry past the shorter list does not count. -/
def stakeSum (state : BeaconState preset fork) : Nat :=
  (state.validators.data.toList.zipWith (fun validator balance =>
    max validator.effectiveBalance.toNat balance.toNat) state.balances.data.toList).sum

/-- From Electra: the sum of the amounts of the pending deposits, and zero before. -/
def pendingDepositSum (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then pendingAmount (state.pendingDeposits electra).data.toList
  else 0

/-- From Electra, the sum of the pending deposits reads the queue. -/
theorem pendingDepositSum_of_electra {fork : Base.Fork} {state : BeaconState preset fork}
    (electra : .pectra ≤ fork) :
    pendingDepositSum state = pendingAmount (state.pendingDeposits electra).data.toList := by
  simp [pendingDepositSum, electra]

/-- Before Electra there is no pending deposit. -/
theorem pendingDepositSum_of_lt {fork : Base.Fork} {state : BeaconState preset fork}
    (early : fork < .pectra) : pendingDepositSum state = 0 := by
  have notElectra : ¬ Base.Fork.pectra ≤ fork := Nat.not_le_of_lt early
  simp only [pendingDepositSum, notElectra, ↓reduceDIte]

/-- Two lists of slashed balances that are the same have the same sum. -/
theorem slashedBalanceSum_eq_of_slashings {fork post : Base.Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} (same : other.slashings = state.slashings) :
    slashedBalanceSum other = slashedBalanceSum state := by
  unfold slashedBalanceSum
  rw [same]

/-- The number of validators plus, from Electra, the number of pending deposits.

Each pending deposit can add at most one validator, when it is applied and leaves the queue.

So this count bounds the registry after every pending deposit is applied. -/
def registryLoad (state : BeaconState preset fork) : Nat :=
  state.validators.data.size +
    if electra : .pectra ≤ fork then (state.pendingDeposits electra).data.size else 0

/-- The bounds on the amounts of a state that a run of slots needs.

They hold a budget of Gwei, and a bound on the inactivity scores.

They are not enough alone.

A run also needs these facts:

- The budget is below a ceiling.
- The epochs of the run are within a horizon.
- The indices of the run are in range.
- The inactivity scores and the participation lists match the registry.

They leave out the balances of the builders and the churn of the consolidations.

A run of slots does no checked sum on them. -/
structure WithinBudget (budget scoreBound : Nat) (state : BeaconState preset fork) : Prop where
  -- The registry stays within its limit, and has one balance for each validator.
  within : state.RegistryWithinLimit
  matched : BalancesMatch state
  -- Each effective balance is at most the largest one of its validator.
  capped : ∀ validator ∈ state.validators.data,
    validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator
  -- The budget covers the pending deposits.
  --
  -- It also covers the larger of each balance and its effective balance.
  --
  -- The budget is an assumption about the ether at stake, not a fact that a state keeps forever.
  funded : stakeSum state + pendingDepositSum state ≤ budget
  -- The slashed balances of the recent epochs fit in the same budget, on their own.
  --
  -- A run of slots adds no pending deposit and no slashed balance, which only blocks bring.
  slashed : slashedBalanceSum state ≤ budget
  -- From Altair each inactivity score is at most a bound.
  scored : ∀ altair : .altair ≤ fork, ∀ score ∈ (state.inactivityScores altair).data,
    score.toNat ≤ scoreBound
  -- From Electra the balances left to consume for deposits and for exits fit in the budget too.
  carried : ∀ electra : .pectra ≤ fork,
    (state.depositBalanceToConsume electra).toNat ≤ budget ∧
      (state.exitBalanceToConsume electra).toNat ≤ budget

namespace WithinBudget

/-- A sum over a list is at most a sum read in step with a second list at least as long.

Each term of the first sum must be at most the term read in step with it. -/
private theorem sum_map_le_sum_zipWith {α β : Type} (f : α → Nat) (g : α → β → Nat)
    (bounded : ∀ a b, f a ≤ g a b) :
    ∀ (first : List α) (second : List β), first.length ≤ second.length →
      (first.map f).sum ≤ (first.zipWith g second).sum
  | [], _, _ => by simp
  | _ :: _, [], long => by simp at long
  | a :: first, b :: second, long => by
    simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
    have := sum_map_le_sum_zipWith f g bounded first second (by simpa using long)
    have := bounded a b
    omega

/-- The term of the stake sum at an index of the registry is at most the stake sum. -/
private theorem le_stakeSum {state : BeaconState preset fork} (matched : BalancesMatch state)
    (i : Nat) (inside : i < state.validators.data.size) :
    max (state.validators.data[i]).effectiveBalance.toNat
      (state.balances.data[i]'(by unfold BalancesMatch at matched; omega)).toNat ≤
      stakeSum state := by
  unfold stakeSum
  apply List.le_sum_of_mem
  rw [List.mem_iff_getElem]
  refine ⟨i, by unfold BalancesMatch at matched; simp; omega, ?_⟩
  simp

variable {budget scoreBound : Nat} {state : BeaconState preset fork}

/-- Under the bounds, each balance is at most the budget. -/
theorem balance_le (holds : WithinBudget budget scoreBound state) :
    ∀ balance ∈ state.balances.data, balance.toNat ≤ budget := by
  intro balance member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have matched := holds.matched
  unfold BalancesMatch at matched
  have := le_stakeSum holds.matched i (by omega)
  have := holds.funded
  omega

/-- Under the bounds, each effective balance is at most the budget. -/
theorem effectiveBalance_le (holds : WithinBudget budget scoreBound state) :
    ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat ≤ budget := by
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have := le_stakeSum holds.matched i inside
  have := holds.funded
  omega

/-- Under the bounds, the sum of the effective balances is at most the budget. -/
theorem effectiveBalanceSum_le (holds : WithinBudget budget scoreBound state) :
    effectiveBalanceSum state ≤ budget := by
  have matched := holds.matched
  unfold BalancesMatch at matched
  have := sum_map_le_sum_zipWith (fun validator : Validator => validator.effectiveBalance.toNat)
    (fun validator (balance : UInt64) => max validator.effectiveBalance.toNat balance.toNat)
    (fun _ _ => Nat.le_max_left _ _) state.validators.data.toList state.balances.data.toList
    (by simp [matched])
  exact Nat.le_trans this (Nat.le_trans (Nat.le_add_right _ _) holds.funded)

end WithinBudget

end EthLib.Consensus
