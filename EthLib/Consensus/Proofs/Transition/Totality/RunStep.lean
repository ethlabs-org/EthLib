module

public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.TargetPending
public import EthLib.Consensus.Proofs.Transition.Totality.Horizon
public import EthLib.Consensus.Proofs.Transition.Totality.Pending
public import EthLib.Consensus.Proofs.Transition.Totality.RunBounds
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses
public import EthLib.Consensus.Proofs.Transition.Totality.Shape
public import EthLib.Consensus.Proofs.Transition.Totality.SeatNumerator

/-!
# Proofs: each epoch and each upgrade of a bounded run of slots succeeds

A run of slots keeps bounds whose parameters grow with each epoch.

Fixed conditions on the preset, the configuration and those parameters hold for the whole run.

Under them, each epoch and each upgrade succeeds.

The conditions are global: they read the start of the run and its last epoch, not each state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The orbit scale of a run: how many candidates there are per orbit seat, at most.

It is `ceil(load / ORBIT_SIZE)`, and at least 1.

A previous set has at most as many candidates as the registry, which the load bounds.

Its orbit draws `min ORBIT_SIZE candidates` (`OrbitSizes`).

So the candidates are at most this scale times the orbit.

On mainnet a load of `2^22` gives 2048. -/
def RunStart.orbitScale (start : RunStart) (config : Config) : Nat :=
  max 1 ((start.load + config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat)

/-- A larger load gives a larger orbit scale. -/
theorem RunStart.orbitScale_mono {small large : RunStart} (le : small.load ≤ large.load)
    (config : Config) : small.orbitScale config ≤ large.orbitScale config :=
  max_le_max le_rfl (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right le _) _))

/-- The ceiling after the scaled rewards grows with the scale. -/
theorem Preset.rewardsCeilingPq_mono_scale (preset : Preset) {budget small large cap : Nat}
    (le : small ≤ large) :
    preset.rewardsCeilingPq budget small cap ≤ preset.rewardsCeilingPq budget large cap := by
  unfold Preset.rewardsCeilingPq
  exact Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_left _ (max_le_max le_rfl le))) _

/-- The conditions on a run of slots that make each of its epochs and upgrades succeed.

The run starts within some bounds, crosses at most some number of epochs, and ends by an epoch.

The budget bounds the sum of the effective balances at every epoch of the run.

The conditions on the preset and the configuration hold on mainnet. -/
structure RunConditions (preset : Preset) (config : Config) (start : RunStart)
    (budget epochs lastEpoch : Nat) : Prop where
  /-- The divisors of the preset are positive. -/
  positive : preset.DivisorsPositive
  /-- The divisors of the configuration are positive. -/
  configPositive : config.DivisorsPositive
  /-- The buffer of block roots reaches the epoch before, and an epoch has at least two slots. -/
  roots : preset.RootsReachPreviousEpoch
  /-- The hysteresis bands are below `2^63`. -/
  bands : preset.HysteresisBandsBelow
  /-- The downward hysteresis multiplier is below the quotient. -/
  hysteresis : preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < preset.HYSTERESIS_QUOTIENT.toNat
  /-- The shortest seed lookahead is shorter than the history of mixes. -/
  lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The shortest seed lookahead plus two epochs is shorter than the history of mixes.

  A slot then keeps the committees of the pending attestations. -/
  apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- A sync committee has members. -/
  members : preset.SYNC_COMMITTEE_SIZE ≠ 0
  /-- The largest effective balances are whole numbers of increments. -/
  aligned : MaxEffectiveBalancesAligned preset
  /-- The effective-balance caps are in order. -/
  caps : CapOrder preset
  /-- The least churn is at least one increment. -/
  minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
  /-- The largest activation and exit churn is at least one increment. -/
  maximum :
    preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
  /-- The withdrawal delay is positive, so a slashing assigns an exit. -/
  withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  /-- An epoch has at least six slots, which the payload committees need from Gloas. -/
  slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat
  /-- From PQ the ring holds the sets of a window of three epochs around the current one. -/
  ring : RingWindow preset
  /-- The budget covers one increment and the effective balances at the start. -/
  effectiveStart :
    max preset.EFFECTIVE_BALANCE_INCREMENT.toNat start.effective ≤ budget
  /-- The bound on the supply at the last epoch, in the ratio of the hysteresis, fits the budget. -/
  supplyRatio : (start.supply + epochs * preset.epochIssuanceBeforeAltair budget) *
      preset.HYSTERESIS_QUOTIENT.toNat ≤
    budget * (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat)
  /-- The supply at the last epoch plus the issuance of one more epoch is below `2^63`. -/
  supplyRoom : start.supply + epochs * preset.epochIssuanceBeforeAltair budget +
    preset.epochIssuance budget < 2 ^ 63
  /-- Three times one increment plus the budget fits in 64 bits. -/
  tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + budget) < 2 ^ 64
  /-- Before Electra, the cap in increments, times the budget, fits in 64 bits. -/
  product :
    preset.MAX_EFFECTIVE_BALANCE.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * budget < 2 ^ 64
  /-- From Altair, the rewards fit for the budget at the largest cap of the fork.

  The scores are at most their bound at the start.

  PQ keeps Electra's caps, so the PQ cap is the Electra cap. -/
  fit : ∀ f, RewardsFit preset config (capMaxAt preset f).toNat budget start.scores
  /-- The run crosses at most as many epochs as the horizon of its scores. -/
  horizon : ∀ f, epochs ≤ preset.horizon config start.scores (capMaxAt preset f).toNat
  /-- The ceiling on the balances after the rewards is below `2^63`. -/
  half : ∀ f, preset.rewardsCeiling budget (capMaxAt preset f).toNat < 2 ^ 63
  /-- From PQ, the rewards fit their root form at the Electra cap, with no slack.

  The flag numerators themselves read the seats (`seatNumerator`). -/
  fitRoot : RewardsFitRoot preset config preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat budget
    start.scores 0
  /-- From PQ, the seat bound on each flag's numerator fits in 64 bits.

  On mainnet it is 1,808,063,790,030,258,176 (`seatNumerator_mainnet`). -/
  seatNumerator : preset.seatNumerator config preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 64
  /-- From PQ, a base reward at the Electra cap times the largest weight, 26, fits the scaling.

  On mainnet it is 107,768,999,936, below `2^38 * 64`. -/
  pqWeighted :
    preset.baseRewardCeiling preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat * 26 < 2 ^ 38 * 64
  /-- From PQ, the balances after the scaled rewards fit in 64 bits, at the run's orbit scale.

  On mainnet the scale is at most the budget's increments, 144,115,188.

  So the ceiling is the unscaled one with weight 56, about `2.17 * 10^18`. -/
  pqCeiling : preset.rewardsCeilingPq budget (start.orbitScale config)
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 64
  /-- The orbit has seats, and the registry load is below `2^26`, the bound of the orbit scaling.

  On mainnet the load is `2^22`. -/
  orbitLoad : 0 < config.ORBIT_SIZE.toNat ∧ start.load < 2 ^ 26
  /-- From PQ, the supply at the last epoch plus one more epoch's issuance is below `2^63`.

  A run with no orbit allowance reads it as the room of its supply bound at a PQ epoch.

  On mainnet it is about `9.1 * 10^16`. -/
  pqSupplyRoom : start.supply + epochs * preset.epochIssuanceBeforeAltair budget +
    preset.epochIssuanceBeforeAltair budget < 2 ^ 63
  /-- From PQ, three Electra caps and one exit churn ceiling fit in 64 bits.

  The ceiling counts the effective balances before the attesting-set update.

  The hysteresis keeps those within `Q / (Q - D)` times balances below `2^63`.

  On mainnet that is three caps, the least churn, `4/3 * 2^63` and one increment.

  Together they are about `1.23 * 10^19`. -/
  movedRoom : 3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      2 ^ 63 * preset.HYSTERESIS_QUOTIENT.toNat /
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64
  /-- Before Altair, the rewards fit for the budget up to the epoch limit. -/
  fitBefore : RewardsFitBeforeAltair preset budget preset.epochLimitBeforeAltair
  /-- Before Altair, the ceiling on the balances after the rewards is below `2^63`. -/
  halfBefore : preset.rewardsCeilingBeforeAltair budget < 2 ^ 63
  /-- The exit ceiling at the start covers the first epoch, plus one and the longest seed lookahead.

  The first epoch of the run is the last epoch less the number of epochs. -/
  firstStart : lastEpoch - epochs + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ start.ceiling
  /-- The exit ceiling at the last epoch, plus one step, the delay and one, is below `2^64 - 1`. -/
  exitRoom : start.ceilingAt preset budget epochs + start.exitStep preset budget +
    config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 < 2 ^ 64 - 1
  /-- The carried exit churn plus three churns fits in 64 bits. -/
  churnRoom : max start.exitChurn (exitChurnBound preset config budget) +
    3 * exitChurnBound preset config budget < 2 ^ 64
  /-- The carried deposit churn at the last epoch plus one churn fits in 64 bits. -/
  depositRoom : start.depositChurn + (epochs + 1) * depositChurnBound config < 2 ^ 64
  /-- The slashed balances, times the multiplier of any fork, fit in 64 bits. -/
  slashed : ∀ fork,
    start.slashed * ((parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat + 1) < 2 ^ 64
  /-- The history has room for one entry in each epoch of the run.

  The bound is generous, since the history gains an entry only once per period of roots. -/
  history : start.history + epochs < preset.HISTORICAL_ROOTS_LIMIT.toNat
  /-- The registry load is within the registry limit, the deposit queue limit and `2^40`. -/
  load : start.load ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
    start.load ≤ preset.PENDING_DEPOSITS_LIMIT.toNat ∧ start.load ≤ 2 ^ 40
  /-- The draws of committees fit in 64 bits for the registry load.

  The payload committee is sized before PQ and from PQ, so the larger size bounds both. -/
  loadRoom : preset.SYNC_COMMITTEE_SIZE.toNat * start.load < 2 ^ 64 ∧
    max preset.PTC_SIZE.toNat preset.PTC_SIZE_PQ.toNat * start.load < 2 ^ 64 ∧
    start.load * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64
  /-- The slots up to the last epoch, with the lookahead and the buffer of roots, fit in 64 bits. -/
  slotRoom : (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat +
    preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64
  /-- The last epoch plus the lookahead and the buffers of mixes and slashings fits in 64 bits. -/
  epochRoom : lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
    preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64
  /-- The payload committee from PQ is at most the one before.

  So the upgrade to PQ keeps a prefix of each committee. -/
  ptcPq : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat
  /-- The last epoch plus the delay of an unregistered validator fits in 64 bits.

  The upgrade to PQ exits each unregistered validator outside the reserve with that delay. -/
  pqDelayRoom : lastEpoch + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
  /-- The cap of a compounding validator fits in 63 bits. -/
  electraCap : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat < 2 ^ 63
  /-- These fit in 64 bits together:

  - the exit ceiling at the last epoch;
  - one more step;
  - the bookings of `2^63` Gwei at the least balance to activate. -/
  headroomRoom : start.ceilingAt preset budget epochs + start.exitStep preset budget +
    2 ^ 63 / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 < 2 ^ 64
  /-- The core and the orbit fit in an attesting set. -/
  setFits : AttestingSetFits preset config

/-! ## The facts that the conditions and the bounds give on a state of the run -/

section Facts

variable {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
  {state : BeaconState preset fork}

/-- The registry load is at most the bound on the load. -/
private theorem RunBounded.registryLoad_le (holds : RunBounded config start budget elapsed state) :
    registryLoad state ≤ start.load :=
  (Nat.le_mul_of_pos_left _ (one_le_registryLoadFactor fork)).trans holds.load

/-- The registry size is at most the bound on the load. -/
theorem RunBounded.size_le (holds : RunBounded config start budget elapsed state) :
    state.validators.data.size ≤ start.load := by
  have := holds.registryLoad_le
  unfold registryLoad at this
  omega

/-- The bound on the supply at the last epoch is at most the budget. -/
theorem RunConditions.supply_le_budget
    (conditions : RunConditions preset config start budget epochs lastEpoch) :
    start.supply + epochs * preset.epochIssuanceBeforeAltair budget ≤ budget := by
  have quotient : 0 < preset.HYSTERESIS_QUOTIENT.toNat := by
    have := conditions.hysteresis
    omega
  refine Nat.le_of_mul_le_mul_right ?_ quotient
  exact conditions.supplyRatio.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- The budget is below `2^63`. -/
private theorem RunConditions.budget_lt
    (conditions : RunConditions preset config start budget epochs lastEpoch) :
    budget < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (conditions.half .phase0)

/-- Up to the last epoch, the balances plus the pending deposits are within the bound at its end. -/
private theorem RunBounded.supply_le_of_le (holds : RunBounded config start budget elapsed state)
    (le : elapsed ≤ epochs) : balanceSum state + pendingDepositSum state ≤
      start.supply + epochs * preset.epochIssuanceBeforeAltair budget :=
  holds.supply.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

/-- Up to the last epoch, either bound keeps the effective balances within the budget. -/
theorem RunConditions.effective_le_budget {elapsed : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : elapsed ≤ epochs)
    (effective : effectiveBalanceSum state ≤ start.effective ∨
      effectiveBalanceSum state *
          (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
        (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
          preset.HYSTERESIS_QUOTIENT.toNat) :
    effectiveBalanceSum state ≤ budget := by
  rcases effective with low | ratio
  · exact low.trans ((le_max_right _ _).trans conditions.effectiveStart)
  · have gap : 0 < preset.HYSTERESIS_QUOTIENT.toNat -
        preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat := by
      have := conditions.hysteresis
      omega
    refine Nat.le_of_mul_le_mul_right ?_ gap
    refine ratio.trans (le_trans ?_ conditions.supplyRatio)
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

/-- Up to the last epoch, the sum of the effective balances is at most the budget. -/
theorem RunBounded.effective_le (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : elapsed ≤ epochs) : effectiveBalanceSum state ≤ budget :=
  conditions.effective_le_budget le holds.effective

/-- The cached mainnet floor and the run's registry budget bound each flag numerator. -/
theorem RunBounded.flagNumerator_mainnet {state : BeaconState Preset.mainnet fork}
    (holds : RunBounded Config.mainnet start (2 ^ 57) elapsed state)
    (conditions : RunConditions Preset.mainnet Config.mainnet start (2 ^ 57) epochs lastEpoch)
    (le : elapsed ≤ epochs)
    (floor : ∀ t, getBaseRewardTotal Config.mainnet state = .ok t → 13 * 10 ^ 9 ≤ t.toNat) :
    PqFlagNumeratorFits Config.mainnet state (capMaxAt Preset.mainnet fork).toNat :=
  .of_mainnet_floor ((capMaxAt_le_electra CapOrder.mainnet).trans (by decide))
    (holds.effective_le conditions le) floor

/-- Up to the last epoch, each balance is at most the budget. -/
private theorem RunBounded.funded (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : elapsed ≤ epochs) : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget := by
  intro balance member
  have single : balance.toNat ≤ balanceSum state :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨balance, Array.mem_toList_iff.mpr member, rfl⟩)
  have := holds.supply_le_of_le le
  have := conditions.supply_le_budget
  omega

/-- Each effective balance of a shaped state is at most the largest cap. -/
private theorem Shaped.le_largest (shaped : Shaped state) :
    ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.largestEffectiveBalance := fun validator member =>
  (UInt64.le_iff_toNat_le.mp (shaped.capped validator member)).trans
    (capBoundAt_le_largestEffectiveBalance preset fork validator)

/-- Before Electra, each effective balance of a shaped state is at most the cap of the draw. -/
private theorem Shaped.le_drawCap_of_lt_electra (shaped : Shaped state) (before : fork < .pectra) :
    ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset fork := by
  intro validator member
  have := UInt64.le_iff_toNat_le.mp (shaped.capped validator member)
  rw [capBoundAt_of_lt_pq (Nat.lt_trans before (by decide))] at this
  have electra : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt before
  have notPq : ¬Fork.pq ≤ fork := fun pq => electra (Nat.le_trans (by decide) pq)
  simpa only [withdrawalMaxEffectiveBalance, drawCap, notPq, decide_false, Bool.false_and,
    Bool.false_eq_true, electra, ↓reduceIte] using this

/-- Before Electra, each effective balance in increments, times their sum, fits in 64 bits. -/
private theorem RunBounded.product (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (shaped : Shaped state) (before : fork < .pectra) (le : elapsed ≤ epochs) :
    ∀ validator ∈ state.validators.data,
      (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat *
        effectiveBalanceSum state < 2 ^ 64 := by
  intro validator member
  have capped := shaped.le_drawCap_of_lt_electra before validator member
  have electra : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt before
  simp only [drawCap, electra, ↓reduceIte] at capped
  rw [UInt64.toNat_div]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul ?_ (holds.effective_le conditions le))
    conditions.product
  exact Nat.div_le_div_right capped

/-- The slashed balances fit, and so does their product with the multiplier of the fork. -/
private theorem RunBounded.slashed_fits (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch) :
    slashedBalanceSum state < 2 ^ 64 ∧ slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64 := by
  have room := conditions.slashed fork
  have product := Nat.mul_le_mul holds.slashed
    (Nat.le_add_right (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat 1)
  have single : start.slashed ≤ start.slashed *
      ((parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have := holds.slashed
  constructor <;> omega

/-- The exit ceiling one epoch on is at most the exit ceiling at the last epoch. -/
private theorem RunStart.ceilingAt_succ_le (start : RunStart) (le : elapsed < epochs) :
    start.ceilingAt preset budget elapsed + start.exitStep preset budget ≤
      start.ceilingAt preset budget epochs := by
  unfold RunStart.ceilingAt
  have := Nat.mul_le_mul_right (start.exitStep preset budget) (Nat.succ_le_of_lt le)
  rw [Nat.succ_mul] at this
  omega

/-- Within the horizon, the scores one epoch on still fit in 64 bits. -/
private theorem scores_lt_of_lt_horizon {scoreStart cap : Nat}
    (within : elapsed < preset.horizon config scoreStart cap) :
    scoreStart + config.INACTIVITY_SCORE_BIAS.toNat * elapsed +
      config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64 := by
  unfold Preset.horizon at within
  have bias : 0 < config.INACTIVITY_SCORE_BIAS.toNat := by
    rcases Nat.eq_zero_or_pos config.INACTIVITY_SCORE_BIAS.toNat with zero | positive
    · rw [zero, Nat.div_zero] at within
      omega
    · exact positive
  have grown := (Nat.le_div_iff_mul_le bias).mp (Nat.succ_le_of_lt within)
  rw [Nat.succ_mul] at grown
  have := Nat.div_le_self (2 ^ 64 - 1) cap
  rw [Nat.mul_comm] at grown
  omega

/-- A slot is before the first slot of the epoch after its own. -/
private theorem slot_lt_of_epoch (positive : preset.DivisorsPositive) :
    state.slot.toNat < ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
  have spe : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := positive.slotsPerEpoch
    have := UInt64.toNat_inj.not.mpr this
    simp only [UInt64.toNat_zero] at this
    omega
  rw [getCurrentEpoch_toNat, Nat.succ_mul]
  exact Nat.lt_div_mul_add spe

/-- From Electra until PQ, each effective balance of a shaped state is at most the cap of the draw.

The activation balance must be at most the cap of a compounding validator. -/
theorem Shaped.le_drawCap_of_electra (shaped : Shaped state) (electra : .pectra ≤ fork)
    (early : fork < .pq)
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA) :
    ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset fork := by
  intro validator member
  have := UInt64.le_iff_toNat_le.mp (shaped.capped validator member)
  rw [capBoundAt_of_lt_pq early] at this
  have ordered := UInt64.le_iff_toNat_le.mp compounding
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance,
    electra, ↓reduceIte] at this
  simp only [drawCap, electra, ↓reduceIte]
  split at this <;> omega

/-- The increment is positive. -/
theorem increment_pos (positive : preset.DivisorsPositive) :
    0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have := UInt64.toNat_inj.not.mpr positive.increment
  simp only [UInt64.toNat_zero] at this
  omega

end Facts

/-- From PQ, what the epoch of a run reads beyond the conditions of the run.

- The mainnet flag numerator uses the registry budget to bound previous participants.
  The cached 13 ETH floor bounds the rate at an 8192 ETH cap (`cf229747e`), above PQ's 2048 ETH.
  The run also requires the score horizon and the ceiling after the rewards.
- The supply room with the orbit's issuance bound.
- The PQ inputs of the epoch that the run does not give.
  The run gives the window, the fit of the sets and the core entry budget.
  Its draws give the payload committees after the update.
  See `PqRunInputs.epochInputs`. -/
structure PqRunInputs (config : Config) (checks : SignatureChecks) (start : RunStart)
    (budget epochs elapsed : Nat) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (scale count bound : Nat) : Prop where
  fit : RewardsFitRoot preset config (capMaxAt preset fork).toNat budget start.scores 0
  horizon : epochs ≤ preset.horizon config start.scores (capMaxAt preset fork).toNat
  half : preset.rewardsCeiling budget (capMaxAt preset fork).toNat < 2 ^ 63
  orbitRoom : ∃ slack, ParticipatingWithin config state (Nat.le_trans (by decide) pq) slack ∧
    ∀ curve, getBaseRewardTotal config state = .ok curve →
      start.supply + epochs * preset.epochIssuanceBeforeAltair budget +
        preset.pqSlackIssuance curve.toNat slack +
        min (orbitIssuance count bound) (orbitIssuanceRootSlack preset scale budget slack
          curve.toNat) < 2 ^ 63
  inRange : AttestingSetsInRange state
  nodup : AttestingSetsNodup state
  ring : RingHolds state (getCurrentEpoch state).toNat
  head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
      state scored →
    OrbitHeadFit config scored pq count bound ∧ OrbitScaleFit scored pq scale ∧
      BaseRewardRoom scored
  numerator : PqFlagNumeratorFits config state (capMaxAt preset fork).toNat
  rewardsFit : preset.baseRewardCeiling (capMaxAt preset fork).toNat * 26 < 2 ^ 38 * 64 ∧
    preset.rewardsCeilingPq budget scale (capMaxAt preset fork).toNat < 2 ^ 64
  movedRoom : ∀ moved,
    EpochTrace.run (EpochStage.action config checks)
        (readyStages ++ [.syncCommittees, .proposerLookahead]) state = .ok moved →
      3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + exitChurnCeiling config moved < 2 ^ 64

/-- The PQ inputs of the epoch, from:

- those of the run;
- the run conditions;
- the run bounds;
- the draws. -/
theorem PqRunInputs.epochInputs {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
    {state : BeaconState preset fork} {pq : .pq ≤ fork} {scale count bound : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed state) (draws : EpochDrawsEnd config checks state)
    (inputs : PqRunInputs config checks start budget epochs elapsed state pq scale count bound) :
    PqEpochInputs config checks state pq (capMaxAt preset fork).toNat budget scale count bound :=
  { window := conditions.ring
    inRange := inputs.inRange
    nodup := inputs.nodup
    ring := inputs.ring
    fits := conditions.setFits
    head := inputs.head
    numerator := by
      intro scored trace
      cases trace
      rename_i justified justOk rest
      cases rest
      rename_i inactive inactiveOk tail
      cases tail
      have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
      simp only [EpochStage.action, altair, ↓reduceDIte] at inactiveOk
      rw [processInactivityUpdates_frame inactiveOk, processJustificationAndFinalization_eq justOk]
      exact inputs.numerator
    rewardsFit := inputs.rewardsFit
    coreEntry := holds.coreEntry.le pq
    movedRoom := inputs.movedRoom
    ptcEnd := draws.ptcPq pq }

/-- The epoch transition of a bounded run succeeds at every fork.

The state is within the bounds of its epoch count. From PQ it takes `PqRunInputs`. -/
theorem processEpoch_exists_ok_of_runInputs [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
    {state : BeaconState preset fork}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The state keeps the invariant of the state transition.
    (holds : RunBounded config start budget elapsed state) (invariant : Invariant state)
    -- It keeps the shape and the facts on pending attestations.
    (shaped : Shaped state) (wellFormed : PendingWellFormed state)
    (resolved : PendingResolved state)
    -- The state is fewer epochs past the start than the run counts.
    (counted : elapsed < epochs)
    -- Its epoch is before the last one.
    (ended : (getCurrentEpoch state).toNat < lastEpoch)
    -- It is at the end of an epoch of the run.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The current epoch plus one plus the longest seed lookahead is at most the exit ceiling.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    -- The signers of the epoch hold at most the active balance.
    --
    -- The draws end.
    --
    -- The run assumes both.
    (signers : fork < .pq → SignersWithinActive state) (draws : EpochDrawsEnd config checks state)
    -- Before Altair, the epoch is within the epoch limit.
    (limit : fork < .altair → (getCurrentEpoch state).toNat ≤ preset.epochLimitBeforeAltair)
    -- From PQ the epoch reads the PQ inputs, with an open rewards fit at the budget.
    (scale count bound : Nat)
    (pqRun : ∀ pq : .pq ≤ fork,
      PqRunInputs config checks start budget epochs elapsed state pq scale count bound) :
    ∃ after, processEpoch config checks state = .ok after := by
  -- From PQ the members of the sets are in the registry, and the ring holds the window.
  have inRange0 : AttestingSetsInRange state := fun pq => (pqRun pq).inRange pq
  have ring0 : RingHolds state (getCurrentEpoch state).toNat := fun pq => (pqRun pq).ring pq
  -- The rewards fit at the cap of the fork, from the conditions before PQ and the inputs from PQ.
  have fitFork : epochs ≤ preset.horizon config start.scores (capMaxAt preset fork).toNat ∧
      preset.rewardsCeiling budget (capMaxAt preset fork).toNat < 2 ^ 63 := by
    by_cases pq : .pq ≤ fork
    · exact ⟨(pqRun pq).horizon, (pqRun pq).half⟩
    · have early := Nat.lt_of_not_le pq
      exact ⟨conditions.horizon fork, conditions.half fork⟩
  have le := Nat.le_of_lt counted
  have summedLe := holds.effective_le conditions le
  have budgetLt := conditions.budget_lt
  have funded := holds.funded conditions le
  obtain ⟨slashedFits, slashedProduct⟩ := holds.slashed_fits conditions
  have sizeLe := holds.size_le
  have load := conditions.load
  have tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) <
      2 ^ 64 := by
    have := conditions.tripled
    omega
  have within : state.RegistryWithinLimit := sizeLe.trans load.1
  -- The slot and the epoch are before the end of the last epoch, so their sums fit.
  have slotLt := slot_lt_of_epoch (state := state) conditions.positive
  have slotRoomC := conditions.slotRoom
  have epochRoomC := conditions.epochRoom
  have slotMul : ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤
      (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 := by omega
  have halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64 := by
    have : (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ≤
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat := by
      rw [UInt64.toNat_div]
      exact Nat.div_le_self _ _
    omega
  -- The exit ceiling one epoch on is within the room at the last epoch.
  have stepLe := start.ceilingAt_succ_le (preset := preset) (budget := budget) counted
  have exitRoomC := conditions.exitRoom
  have stepSize : state.validators.data.size + 1 ≤ start.exitStep preset budget :=
    Nat.add_le_add_right (sizeLe.trans (Nat.le_add_left _ _)) 1
  have historyC := conditions.history
  have rootsLe := holds.roots
  by_cases altair : Fork.altair ≤ fork
  · -- From Altair, the rewards fit at the bound on the scores one epoch on.
    have short := Nat.lt_of_lt_of_le counted fitFork.1
    have fitted := fun (_ : fork < .pq) => RewardsFit.of_lt_horizon (conditions.fit fork)
      (conditions.fit fork).scorePenalty short
    have scoreRoom := scores_lt_of_lt_horizon short
    by_cases electra : Fork.pectra ≤ fork
    · have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) electra
      have incLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget :=
        (le_max_left _ _).trans conditions.effectiveStart
      -- The total active balance and the balance of each flag read, within the active balance.
      obtain ⟨total, active, _, totalLe⟩ :=
        getTotalActiveBalance_exists_ok within (by omega) inRange0 ring0.held_current
      have totalBudget : total.toNat ≤ budget := by
        rcases totalLe with rfl | totalLe <;> omega
      choose indices listed inside using fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
        getUnslashedParticipatingIndices_exists_ok within altair
          flagIndex.val.toUInt64 (Or.inl rfl) shaped.participationMatches inRange0
          ring0.held_previous
      choose participatingBalance weighed _ using fun flagIndex =>
        getTotalBalance_exists_ok (inside flagIndex) (by omega)
      have supply : balanceSum state + pendingDepositSum state +
          preset.epochIssuance total.toNat < 2 ^ 63 := by
        have := holds.supply_le_of_le le
        have := preset.epochIssuance_mono totalBudget
        have := conditions.supplyRoom
        omega
      -- The exits not yet started cost at most one step of the ceiling.
      have costLe : exitCost preset state + 1 ≤ start.exitStep preset budget := by
        have := exitCost_le state
        have := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) summedLe
        unfold RunStart.exitStep
        omega
      have exitCarried : (state.exitBalanceToConsume electra).toNat +
          3 * exitChurnCeiling config state < 2 ^ 64 := by
        have churnLe : exitChurnCeiling config state ≤ exitChurnBound preset config budget := by
          unfold exitChurnCeiling exitChurnBound
          omega
        have := holds.exitChurn electra
        have := conditions.churnRoom
        omega
      have depositCarried : (state.depositBalanceToConsume electra).toNat +
          depositChurnCap config fork < 2 ^ 64 := by
        have capLe : depositChurnCap config fork ≤ depositChurnBound config := by
          unfold depositChurnCap depositChurnBound
          split
          · exact le_max_left _ _
          · exact le_max_right _ _
        have grown := Nat.mul_le_mul_right (depositChurnBound config) (Nat.succ_le_of_lt counted)
        rw [Nat.succ_mul] at grown
        have := holds.depositChurn electra
        have depositRoom := conditions.depositRoom
        rw [Nat.succ_mul] at depositRoom
        omega
      have loadLe := holds.registryLoad_le
      have seedMul : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
          preset.SLOTS_PER_EPOCH.toNat ≤
          (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      have loadRoom := conditions.loadRoom
      have ptcFits : .glamsterdam ≤ fork →
          (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
          registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
            preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := fun _ => ⟨Nat.lt_of_le_of_lt
          (Nat.mul_le_mul (by unfold ptcSize; split <;> omega) loadLe) loadRoom.2.1,
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ loadLe))
            loadRoom.2.2⟩
      by_cases pq : Fork.pq ≤ fork
      · -- From PQ the supply room counts the orbit's issuance bound.
        have inputs := pqRun pq
        have penalty := Preset.largestEffectiveBalance_mul_lt_of_le_horizon inputs.fit.scorePenalty
          (Nat.succ_le_of_lt short)
        rw [Nat.mul_succ, ← Nat.add_assoc] at penalty
        obtain ⟨_, participating, supplyPq⟩ := inputs.orbitRoom
        exact processEpoch_total_of_pq pq (inputs.epochInputs conditions holds draws)
          conditions.positive
          conditions.configPositive conditions.roots conditions.bands
          { inputs.fit with scorePenalty := penalty } fitFork.2
          (fun validator => UInt64.le_iff_toNat_le.mp
            (capBoundAt_le_capMaxAt conditions.caps fork validator))
          conditions.lookahead last room (by omega) (by omega)
          (loadLe.trans load.1) shaped.balancesMatch shaped.participationMatches
          shaped.inactivityScoresMatch shaped.capped
          summedLe tripled funded (holds.scores _)
          scoreRoom active (fun flagIndex => ⟨indices flagIndex, listed flagIndex, weighed flagIndex⟩)
          participating
          (fun curve read => by
            have := supplyPq curve read
            have := holds.supply_le_of_le le
            omega)
          invariant.ordered invariant.settled
          (ceiling := start.ceilingAt preset budget elapsed + 1) (by omega) (holds.queue electra)
          (fun validator member set => (holds.exits validator member set).trans (Nat.le_succ _))
          (by omega) conditions.minimum conditions.maximum exitCarried depositCarried
          (shaped.inside electra) slashedFits slashedProduct halfway
          (by have := holds.summaries capella; omega) (fun _ => conditions.slots)
          conditions.caps (loadLe.trans load.2.2) ptcFits draws.proposers
      have beforePq : fork < .pq := Nat.lt_of_not_le pq
      have early := beforePq
      exact processEpoch_total_of_electra electra beforePq conditions.positive
        conditions.configPositive
        conditions.roots conditions.bands (fitted early) fitFork.2
        (fun validator => UInt64.le_iff_toNat_le.mp
          (withdrawalMaxEffectiveBalance_le_capMaxAt conditions.caps fork validator))
        conditions.lookahead conditions.members last room (by omega) (by omega) (fun _ => by omega)
        (loadLe.trans load.1) shaped.balancesMatch shaped.participationMatches
        shaped.inactivityScoresMatch
        (fun validator member => capBoundAt_of_lt_pq early validator ▸ shaped.capped validator member)
        summedLe tripled funded (holds.scores _)
        scoreRoom active (fun flagIndex => ⟨indices flagIndex, listed flagIndex, weighed flagIndex⟩)
        (fun flagIndex => (signers beforePq total active).2 altair flagIndex _ _ (listed flagIndex)
          (weighed flagIndex))
        supply invariant.ordered invariant.settled
        (ceiling := start.ceilingAt preset budget elapsed + 1) (by omega) (holds.queue electra)
        (fun validator member set => (holds.exits validator member set).trans (Nat.le_succ _))
        (by omega) conditions.minimum conditions.maximum exitCarried depositCarried
        (shaped.inside electra) slashedFits slashedProduct halfway
        (by have := holds.summaries capella; omega) (fun _ => conditions.slots)
        conditions.caps (loadLe.trans load.2.2)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ loadLe) loadRoom.1)
        ptcFits (draws.keys ⟨altair, beforePq⟩) (fun before => draws.sync ⟨altair, before⟩)
        draws.proposers
        (fun gloas => draws.ptc ⟨gloas, beforePq⟩)
    · -- Before Electra, the cap of the draw is the cap of every validator.
      have before : fork < .pectra := Nat.lt_of_not_le electra
      have early : fork < .pq := Nat.lt_trans before (by decide)
      have drawCapped := shaped.le_drawCap_of_lt_electra before
      have product := holds.product conditions shaped before le
      have loadRoom := conditions.loadRoom
      exact processEpoch_total_of_altair_of_lt_electra altair before conditions.positive
        conditions.configPositive conditions.roots conditions.bands (fitted early)
        (conditions.half fork) (capMaxAt_ge conditions.caps fork)
        conditions.lookahead conditions.members last room (by omega)
        within shaped.balancesMatch shaped.participationMatches shaped.inactivityScoresMatch
        drawCapped summedLe tripled funded (holds.scores altair) scoreRoom invariant.ordered
        invariant.settled (ceiling := start.ceilingAt preset budget elapsed) first holds.exits
        (by omega) slashedFits slashedProduct halfway product (fun _ => by omega)
        (fun capella => by have := holds.summaries capella; omega) (draws.keys ⟨altair, early⟩)
        (fun _ => sizeLe.trans load.2.2)
        (fun _ => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ sizeLe) loadRoom.1)
        (draws.sync ⟨altair, Nat.lt_trans before (by decide)⟩)
  · have before : fork < .altair := Nat.lt_of_not_le altair
    have product := holds.product conditions shaped (Nat.lt_trans before (by decide)) le
    exact processEpoch_total_of_lt_altair (epochBound := preset.epochLimitBeforeAltair)
      (ceiling := start.ceilingAt preset budget elapsed) before conditions.positive
      conditions.configPositive.churn conditions.roots conditions.bands conditions.fitBefore
      conditions.halfBefore last room
      (limit before) within shaped.balancesMatch shaped.le_largest summedLe tripled funded
      invariant.ordered invariant.settled resolved wellFormed first holds.exits (by omega)
      slashedFits slashedProduct halfway product (by omega)

/-- The epoch transition of a bounded run keeps its bounds, one epoch further on.

The conditions are those under which the epoch succeeds. -/
theorem RunBounded.of_processEpoch_of_run {start : RunStart}
    {budget epochs lastEpoch elapsed extra : Nat} {state after : BeaconState preset fork}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed state) (invariant : Invariant state)
    (shaped : Shaped state) (resolved : PendingResolved state)
    (counted : elapsed < epochs)
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    -- Only the supply step before PQ reads the signers.
    (signers : fork < .pq → SignersWithinActive state)
    -- From PQ, the epoch raises the supply by at most the issuance plus `extra`.
    --
    -- See `RunBounded.of_processEpoch`.
    (pqSupply : .pq ≤ fork → balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget +
        extra)
    -- From PQ the members of the attesting sets are in the registry, as on a run.
    (inRange : AttestingSetsInRange state)
    (computed : processEpoch config checks state = .ok after) :
    RunBounded config { start with supply := start.supply + extra } budget (elapsed + 1) after := by
  have summedLe := holds.effective_le conditions (Nat.le_of_lt counted)
  have budgetLt := conditions.budget_lt
  have stepLe := start.ceilingAt_succ_le (preset := preset) (budget := budget) counted
  have exitRoom := conditions.exitRoom
  exact holds.of_processEpoch invariant conditions.aligned
    (holds.size_le.trans conditions.load.1) (increment_pos conditions.positive)
    (conditions.fit .phase0).perIncrement (by omega)
    (max_le ((le_max_left _ _).trans conditions.effectiveStart) summedLe)
    shaped.participationMatches resolved signers pqSupply first conditions.minimum
    conditions.maximum (by omega) conditions.churnRoom inRange conditions.caps shaped.capped
    computed

/-- Before Altair, the flags of each pending attestation of the previous epoch are computed.

The parent slot can be any slot. -/
theorem getAttestationParticipationFlagIndices_exists_ok_of_voted
    {votes : Set (ValidatorIndex × AttestationData)} {state : BeaconState preset fork}
    -- An epoch must have two slots at least.
    --
    -- The buffer of block roots must reach the epoch before.
    (before : fork < .altair) (roots : preset.RootsReachPreviousEpoch)
    -- Each attestation must target the previous epoch and have its slot in it.
    --
    -- It must also have the previous justified source.
    --
    -- The state must be past its first epoch.
    (voted : PendingVoted votes state) (started : 0 < (getCurrentEpoch state).toNat)
    -- Its slot plus the length of the buffer of block roots must fit in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    {attestation : PendingAttestation preset}
    (member : attestation ∈ (state.previousEpochAttestations before).data) (parentSlot : Slot) :
    ∃ flags, getAttestationParticipationFlagIndices state attestation.data
      attestation.inclusionDelay parentSlot = .ok flags := by
  obtain ⟨target, slotEpoch, source, -⟩ := voted before false attestation member
  simp only [Bool.false_eq_true, ↓reduceIte] at target source
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have current := getCurrentEpoch_toNat state
  have previous := getPreviousEpoch_toNat state
  have slotEpochNat : attestation.data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      (getCurrentEpoch state).toNat - 1 := by
    rw [← previous, ← target, ← slotEpoch]
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have targetNat : attestation.data.target.epoch.toNat = (getCurrentEpoch state).toNat - 1 := by
    rw [target, previous]
  -- The slot of the state is in the current epoch, and the attestation slot in the previous one.
  have stateSplit := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have stateMod := Nat.mod_lt state.slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
  have slotSplit := Nat.div_add_mod attestation.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have slotMod := Nat.mod_lt attestation.data.slot.toNat
    (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
  rw [← current] at stateSplit
  rw [slotEpochNat] at slotSplit
  have back : preset.SLOTS_PER_EPOCH.toNat * (getCurrentEpoch state).toNat =
      preset.SLOTS_PER_EPOCH.toNat * ((getCurrentEpoch state).toNat - 1) +
        preset.SLOTS_PER_EPOCH.toNat := by
    rw [Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right preset.SLOTS_PER_EPOCH.toNat started
    omega
  have epochStart : attestation.data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat =
      preset.SLOTS_PER_EPOCH.toNat * ((getCurrentEpoch state).toNat - 1) := by
    rw [targetNat, Nat.mul_comm]
  obtain ⟨targetRoot, targetOk⟩ := getBlockRoot_exists (state := state)
    (epoch := attestation.data.target.epoch) (by omega) (by omega) (by omega)
  obtain ⟨slotRoot, slotOk⟩ := getBlockRootAtSlot_exists (state := state)
    (slot := attestation.data.slot) (by omega) (by omega) (by omega) (by omega)
  have older : attestation.data.target.epoch ≠ getCurrentEpoch state := fun same => by
    rw [same] at targetNat
    omega
  have notGloas : ¬ Fork.glamsterdam ≤ fork := fun gloas =>
    absurd (Nat.lt_of_le_of_lt gloas before) (by decide)
  unfold getAttestationParticipationFlagIndices
  simp only [targetOk, slotOk, older, ↓reduceIte, source, notGloas, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- The upgrade from the fork of a bounded state to the next fork succeeds.

The upgrade must be due, so the fork has a next fork. -/
theorem UpgradeReady.of_run {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed forked.state)
    -- The state keeps the shape and, before Altair, the pending attestations resolve.
    (shaped : Shaped forked.state) (resolved : PendingResolved forked.state)
    (counted : elapsed ≤ epochs)
    -- Its epoch is at most the last one.
    (ended : (getCurrentEpoch forked.state).toNat ≤ lastEpoch)
    -- The draws of the upgrade end.
    (draws : UpgradeDrawsEnd forked) (due : upgradeDue config forked = true)
    -- Before Altair, each pending attestation has the target, slot and source its block checked.
    {votes : Set (ValidatorIndex × AttestationData)} (voted : PendingVoted votes forked.state)
    -- Before Altair, the slot of the state must not be zero.
    (started : forked.fork < .altair → forked.state.slot ≠ 0) :
    UpgradeReady forked := by
  have summedLe := holds.effective_le conditions counted
  have budgetLt := conditions.budget_lt
  have sizeLe := holds.size_le
  have load := conditions.load
  have loadRoom := conditions.loadRoom
  have epochRoomC := conditions.epochRoom
  have slotRoomC := conditions.slotRoom
  have slotMul : ((getCurrentEpoch forked.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤
      (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  -- The exit ceiling at the last epoch is past the last epoch and the longest lookahead.
  have maxRoom : (getCurrentEpoch forked.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat + 1 <
      2 ^ 64 := by
    have first := conditions.firstStart
    have exitRoom := conditions.exitRoom
    have step : 1 ≤ start.exitStep preset budget := Nat.le_add_left _ _
    have grown : start.ceiling + epochs ≤ start.ceilingAt preset budget epochs := by
      unfold RunStart.ceilingAt
      have := Nat.le_mul_of_pos_right epochs step
      omega
    omega
  have supplyLe := holds.supply_le_of_le counted
  have supplyBudget := conditions.supply_le_budget
  obtain ⟨fork, pre⟩ := forked
  dsimp only at *
  cases fork with
  | phase0 =>
    obtain ⟨keys, ends⟩ := draws
    refine ⟨by omega, conditions.lookahead, conditions.members,
      ⟨keys, sizeLe.trans load.2.2, ends (shaped.le_drawCap_of_lt_electra (by decide))
        (sizeLe.trans load.2.2) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ sizeLe) loadRoom.1)⟩,
      fun attestation member => ?_⟩
    have listed := Array.mem_toList_iff.mp member
    have twoSlots := conditions.roots.twoSlots
    have current := getCurrentEpoch_toNat pre
    have split := Nat.div_add_mod pre.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have below := Nat.mod_lt pre.slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
    rw [← current] at split
    -- The slot is in the current epoch, so it lies below the end of the lookahead.
    have within : preset.SLOTS_PER_EPOCH.toNat * ((getCurrentEpoch pre).toNat + 1) ≤
        ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at within
    -- The upgrade is due at the first slot of an epoch, and that slot is not zero.
    have first : pre.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      simp only [upgradeDue, Bool.and_eq_true, beq_iff_eq] at due
      have := congrArg UInt64.toNat due.1
      simpa [UInt64.toNat_mod] using this
    have nonzero : pre.slot.toNat ≠ 0 := fun zero =>
      started (by decide) (UInt64.toNat_inj.mp (by simpa))
    have positive : 0 < (getCurrentEpoch pre).toNat := by
      rcases Nat.eq_zero_or_pos (getCurrentEpoch pre).toNat with zero | pos
      · rw [zero, Nat.mul_zero] at split
        omega
      · exact pos
    exact ⟨getAttestationParticipationFlagIndices_exists_ok_of_voted (by decide) conditions.roots
      voted positive (by omega) listed _, resolved (by decide) attestation (.inl listed)⟩
  | altair => trivial
  | bellatrix => trivial
  | shapella => trivial
  | dencun =>
    -- Before Electra the load counts the registry twice.
    have doubled : 2 * registryLoad pre ≤ start.load := holds.load
    have := holds.size_le
    unfold registryLoad at doubled
    exact ⟨shaped.balancesMatch, by omega, maxRoom, by omega⟩
  | pectra =>
    exact ⟨by omega, conditions.lookahead, by omega,
      fun offset within => ⟨sizeLe.trans load.2.2, draws offset within
        (shaped.le_drawCap_of_electra (by decide) (by decide) conditions.caps.compounding)
        (sizeLe.trans load.2.2)⟩⟩
  | fusaka =>
    have pending : pendingDepositSum pre =
        pendingAmount (pre.pendingDeposits (by decide)).data.toList := by
      simp only [pendingDepositSum, (by decide : Fork.pectra ≤ .fusaka), ↓reduceDIte]
    refine ⟨by omega, conditions.lookahead, by omega, conditions.positive.slotsPerEpoch,
      fun offset within => ⟨draws offset within
        (shaped.le_drawCap_of_electra (by decide) (by decide) conditions.caps.compounding)
        (sizeLe.trans load.2.2)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_max_left _ _) sizeLe) loadRoom.2.1),
        -- At Fulu no attesting set is read.
        fun pq => absurd pq (by decide), .of_lt (by decide) pre, .of_lt (by decide) pre _,
        sizeLe.trans load.2.2,
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sizeLe))
          loadRoom.2.2⟩, by omega⟩
  | glamsterdam => exact draws
  | hegota =>
    -- The upgrade to PQ reads the room and the draws on the upgraded state.
    obtain ⟨live, drawn⟩ := draws
    refine ⟨conditions.ptcPq, by omega, conditions.lookahead, by omega,
      fun delay out outOk post validators mixes offset within => ?_⟩
    have size := (computeValidators_spec outOk).1
    -- The upgrade keeps each effective balance, so the cap of the draw carries.
    have capped : ∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < pre.validators.data.size := size ▸ ho
      have kept := (computeValidators_kept outOk i hi ho).2.1
      rw [kept]
      have := shaped.le_drawCap_of_electra (by decide) (by decide) conditions.caps.compounding
        pre.validators.data[i] (Array.getElem_mem hi)
      -- PQ keeps the cap of the draw.
      have rises : drawCap preset .hegota ≤ drawCap preset .pq := by
        have hegota : Fork.pectra ≤ Fork.hegota := by decide
        have pq : Fork.pectra ≤ Fork.pq := by decide
        simp only [drawCap, hegota, pq, ↓reduceIte, Nat.le_refl]
      omega
    have few : out.size ≤ 2 ^ 40 := by rw [size]; exact sizeLe.trans load.2.2
    exact ⟨validators ▸ few, drawn delay out outOk offset within (live offset within) capped few
      post validators mixes⟩
  | _ => simp [upgradeDue, Config.nextFork] at due

/-- The obligations of the upgrade to PQ that no run fact gives.

On the filtered state each nonzero pending payment names a builder.

The payment quorum is computed.

The proposers of the upgrade epoch and its lookahead are drawable on the upgraded registry.

The payload timeliness committees of those epochs are drawable after the proposers (196f71028).

The upgrade reads the state without its unfinalized registrations. -/
def PqUpgradeObligations (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∀ m, removeUnfinalizedPqRegistrations pre = m →
    (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size) ∧
    (∃ q, getBuilderPaymentQuorumThreshold m = .ok q) ∧
    (∀ delay out, computeValidators delay m = .ok out →
      ∀ post : BeaconState preset .pq, post.validators.data = out →
        post.randaoMixes.elements = m.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
    ∀ post, upgradeToPqMergedLookahead config m = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)

/-- `PqUpgradeTotal` is a sufficient discharge: its next to last part is the obligation. -/
theorem PqUpgradeTotal.obligations {pre : BeaconState preset .hegota}
    (total : PqUpgradeTotal config pre) : PqUpgradeObligations config pre :=
  total.2.2.2.2.2.1

/-- On a run, the upgrade to PQ succeeds from a Heze state that meets its obligations.

The run gives the rest:

- the positive slots and increment;
- the matched balances;
- the registry size;
- the balance sum below `2^63`;
- the room of the epochs;
- the payload committee bound;
- the ring window.

`AttestingSetFits` is a fact of the preset and configuration, proved for mainnet and minimal. -/
theorem upgradeToPq_exists_ok_of_run {elapsed : Nat} {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs) (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch)
    (fits : AttestingSetFits preset config)
    (obligations : PqUpgradeObligations config pre)
    -- `RunBounded` does not order the checkpoints, so the finalized epoch is a premise of its own.
    (finalized : PqFinalizedNotAhead pre) :
    ∃ post, upgradeToPq config pre = .ok post := by
  have sizeLe := holds.size_le
  have load := conditions.load
  have supplyLe := holds.supply_le_of_le counted
  have supplyRoom := conditions.supplyRoom
  have epochRoomC := conditions.epochRoom
  have slotRoomC := conditions.slotRoom
  have delayRoom := conditions.pqDelayRoom
  have slotMul : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤
      (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
    have := conditions.slots
    simp [zero] at this
  -- The Heze cap is the PQ cap, so the first seeded core rank cannot underflow.
  have cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA :=
    fun v mem => UInt64.le_trans (shaped.capped v mem) (UInt64.le_trans
      (capBoundAt_le_capMaxAt conditions.caps .hegota v)
      (UInt64.le_iff_toNat_le.mpr (capMaxAt_le_electra conditions.caps)))
  exact upgradeToPq_exists_ok_of_lookahead cap (by rw [conditions.ring.1]; decide) slots
    (by omega) conditions.ptcPq (by omega) conditions.lookahead (by omega) fits
    (by rw [conditions.ring.2]; decide) obligations finalized

/-- The bounds at the start of a run on mainnet, from a given epoch. -/
def RunStart.mainnet (startEpoch : Nat) : RunStart :=
  -- The balances plus the pending deposits are at most 36 million ETH.
  --
  -- The effective balances are at most as much.
  --
  -- The registry load is at most `2^22`.
  --
  -- Every score is zero.
  { supply := 36 * 10 ^ 15, effective := 36 * 10 ^ 15, load := 2 ^ 22, scores := 0,
    -- The end of the exit queue is at most `2^20` epochs past the given epoch.
    --
    -- So is every exit epoch that is set.
    --
    -- The history has at most `2^20` entries.
    --
    -- The carried deposit churn is at most 36 million ETH.
    ceiling := startEpoch + 2 ^ 20, history := 2 ^ 20, depositChurn := 36 * 10 ^ 15,
    -- The carried exit and consolidation churns and the slashed balances are each bounded.
    --
    -- Each is at most 36 million ETH.
    exitChurn := 36 * 10 ^ 15, consolidationChurn := 36 * 10 ^ 15, slashed := 36 * 10 ^ 15,
    -- Four lists each start with at most `2^40` entries, far above any run from genesis.
    --
    -- They are the builder pending withdrawals, the builders and the two lists of preregistrations.
    --
    -- Any `UInt64` start keeps every count of the state below `2^256`.
    --
    -- So the value need not be tight.
    builderWithdrawals := 2 ^ 40, builders := 2 ^ 40, validatorPreregistrations := 2 ^ 40,
    builderPreregistrations := 2 ^ 40 }

/-- On mainnet, a run from the mainnet start carries at most `2^57` Gwei of consolidation churn. -/
theorem RunBounded.consolidationChurn_le_mainnet {startEpoch elapsed : Nat}
    {state : BeaconState Preset.mainnet fork}
    (holds : RunBounded Config.mainnet (RunStart.mainnet startEpoch) (2 ^ 57) elapsed state)
    (electra : .pectra ≤ fork) :
    (state.consolidationBalanceToConsume electra).toNat ≤ 2 ^ 57 :=
  holds.consolidationChurn_le_budget (by simp [RunStart.mainnet]) (by decide) (by decide) electra

/-- On mainnet the conditions hold for a supply of 36 million ETH and a budget of `2^57` Gwei.

The run crosses `2.25 * 10^6` epochs, from any epoch up to `2^40`. -/
theorem runConditions_mainnet {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) :
    RunConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch) (2 ^ 57) 2250000
      (startEpoch + 2250000) := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have fitBefore := rewardsFitBeforeAltair_mainnet
  exact {
    positive := Preset.divisorsPositive_mainnet
    configPositive := Config.divisorsPositive_mainnet
    roots := Preset.rootsReachPreviousEpoch_mainnet
    bands := Preset.hysteresisBandsBelow_mainnet
    hysteresis := by decide
    lookahead := seedLookahead_lt_presets.1
    apart := by decide
    members := syncCommitteeSize_ne_zero_presets.1
    aligned := maxEffectiveBalancesAligned_mainnet
    caps := CapOrder.mainnet
    minimum := by decide
    maximum := by decide
    withdrawable := by decide
    slots := by decide
    ring := RingWindow.mainnet
    setFits := attestingSetFits_mainnet
    effectiveStart := by dsimp only [RunStart.mainnet]; decide
    supplyRatio := by
      simp only [Preset.epochIssuanceBeforeAltair, root, RunStart.mainnet]
      decide
    supplyRoom := by
      simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root, RunStart.mainnet]
      decide
    tripled := by decide
    product := by decide
    fit := fun _ => rewardsFit_mainnet.of_scoreBound
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (capMaxAt_le_electra CapOrder.mainnet))
        (by dsimp only [RunStart.mainnet]; decide))
    horizon := fun _ => Preset.horizon_mainnet
    half := fun _ => rewardsCeiling_mainnet
    fitRoot := { rewardsFitRoot_mainnet_electra (slack := 0) (by decide) with
      scorePenalty := by dsimp only [RunStart.mainnet]; decide }
    seatNumerator := seatNumerator_mainnet
    pqWeighted := orbitDeltaFit_mainnet
    pqCeiling := by
      have scale : (RunStart.mainnet startEpoch).orbitScale Config.mainnet = 2048 := by
        dsimp only [RunStart.orbitScale, RunStart.mainnet]; decide
      have incRoot : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
        (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
      rw [scale, Preset.rewardsCeilingPq_of_le _ (by decide)]
      simp only [Preset.baseRewardCeiling, incRoot]
      decide
    orbitLoad := by dsimp only [RunStart.mainnet]; decide
    pqSupplyRoom := by
      simp only [Preset.epochIssuanceBeforeAltair, root, RunStart.mainnet]
      decide
    movedRoom := by decide
    fitBefore := ⟨fitBefore.product, fitBefore.rewards,
      Preset.penalties_lt_of_le_epochLimitBeforeAltair le_rfl
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fitBefore.penalties)⟩
    halfBefore := rewardsCeilingBeforeAltair_mainnet
    firstStart := by
      show startEpoch + 2250000 - 2250000 + 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat ≤
        startEpoch + 2 ^ 20
      have a : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
      rw [a]
      omega
    exitRoom := by
      have step : (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) = 148309493 :=
        by dsimp only [RunStart.exitStep, RunStart.mainnet]; decide
      show startEpoch + 2 ^ 20 + 2250000 * (RunStart.mainnet startEpoch).exitStep Preset.mainnet
        (2 ^ 57) + (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) +
        Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1 < 2 ^ 64 - 1
      rw [step]
      have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
      omega
    churnRoom := by dsimp only [RunStart.mainnet]; decide
    depositRoom := by dsimp only [RunStart.mainnet]; decide
    slashed := fun fork => by dsimp only [RunStart.mainnet]; cases fork <;> decide
    history := by dsimp only [RunStart.mainnet]; decide
    load := by dsimp only [RunStart.mainnet]; decide
    loadRoom := by
      dsimp only [RunStart.mainnet]
      exact ⟨by decide, by decide, by decide⟩
    slotRoom := by
      have a : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
      have b : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
      have c : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
      show (startEpoch + 2250000 + Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 2) *
        Preset.mainnet.SLOTS_PER_EPOCH.toNat + Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat <
          2 ^ 64
      rw [a, b, c]
      omega
    epochRoom := by
      have a : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
      have d : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := by decide
      have e : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
      show startEpoch + 2250000 + Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 1 +
        Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat +
          Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64
      rw [a, d, e]
      omega
    ptcPq := by decide
    pqDelayRoom := by
      have delay : Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 16384 := by
        decide
      rw [delay]
      omega
    electraCap := by decide
    headroomRoom := by
      have step : (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) = 148309493 :=
        by dsimp only [RunStart.exitStep, RunStart.mainnet]; decide
      have reserve : 2 ^ 63 / (Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat + 1) ≤ 2 ^ 29 := by
        decide
      show startEpoch + 2 ^ 20 + 2250000 * (RunStart.mainnet startEpoch).exitStep Preset.mainnet
        (2 ^ 57) + (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) +
        2 ^ 63 / (Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 < 2 ^ 64
      rw [step]
      omega }

end EthLib.Consensus
