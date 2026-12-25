module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Room
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private costs of the exits of one block.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainBlock

/-!
# Proofs: the facts of a chain give a block from Gloas room for its exits and slashings

The conditions of a chain cover one more block than the chain has.

So before each block the exit queue, the churn and the balances have room for its requests.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {start : RunStart}
  {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
  {state : BeaconState preset fork}

/-- **A state of a chain has room for the exits of one more block.**

The withdrawal requests of the block may start exits before its slashings do. -/
theorem ChainHolds.exitRoom (gloas : .glamsterdam ≤ fork)
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The epochs of the chain end no later than the last epoch.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs fork)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- The current epoch is within the epochs of the chain.
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    -- The requests of the block cost at most what the limits allow.
    {owed : Nat} (owedLe : owed ≤ limits.withdrawals *
      (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1)) :
    -- The state has room for exits, with `owed` epochs left for the requests.
    ExitRoom config state owed := by
  have le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have raisedRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    raised (by omega)
  have bounded := holds.bounded
  have effectiveLe := bounded.effective_le baseRun le
  have pectra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- The ceiling after one more block covers every exit of this one.
  have reached := reached_le_ceilingAt covers.ceiling effectiveLe (RunBounded.size_le bounded)
    (elapsed := (getCurrentEpoch state).toNat - startEpoch) (joined := 0) (withdrawn := owed)
    (reached := (start.afterChain step blocks
      ((getCurrentEpoch state).toNat - startEpoch)).ceilingAt preset budget
      ((getCurrentEpoch state).toNat - startEpoch) + 1)
    (cost := exitCost preset state + owed) (by omega) (Nat.zero_le _) owedLe 0
  rw [RunStart.spend_zero] at reached
  have ceilingLe : (start.afterChain step (blocks + 1)
        ((getCurrentEpoch state).toNat - startEpoch)).ceilingAt preset budget
        ((getCurrentEpoch state).toNat - startEpoch) ≤
      (start.afterChain step (blocks + 1)
        ((getCurrentEpoch state).toNat - startEpoch)).ceilingAt preset budget epochs := by
    unfold RunStart.ceilingAt
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have room := raisedRun.exitRoom
  have churnRoom := baseRun.churnRoom
  have churn : exitChurnCeiling config state ≤ exitChurnBound preset config budget := by
    unfold exitChurnCeiling exitChurnBound
    omega
  have opens := baseRun.first_le_ceilingAt fits holds.started
  refine ⟨baseRun.configPositive.churnGloas, baseRun.configPositive.consolidationChurn,
    UInt64.pos_iff_ne_zero.mpr baseRun.positive.increment, baseRun.minimum, baseRun.maximum,
    activation, baseRun.withdrawable, (RunBounded.size_le bounded).trans baseRun.load.1,
    holds.sets.inRange, fun pq => holds.ring.held_current pq, fun electra => ?_, _, by omega,
    fun electra => ⟨bounded.queue electra, (bounded.consolidations electra).trans (Nat.le_succ _)⟩,
    fun validator member set => (bounded.exits validator member set).trans (Nat.le_succ _),
    by omega⟩
  have carried := bounded.exitChurn electra
  have maxLe := max_le carried (churn.trans (le_max_right _ _))
  omega

/-- The supply of a state of a chain is within the budget. -/
theorem ChainHolds.supply_le_budget
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) :
    balanceSum state + pendingDepositSum state ≤ budget := by
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have supply := holds.bounded.supply
  have funded := baseRun.supply_le_budget
  have paid := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
    (show (getCurrentEpoch state).toNat - startEpoch ≤ epochs by omega)
  omega

/-- The withdrawal requests of a block within the limits cost at most what the limits allow. -/
theorem partialExitCost_le_limits {body : BeaconBlockBody preset fork} {cap : Nat}
    (bounded : BlockBounded limits body) (capped : cap ≤ budget) :
    partialExitCost preset cap body ≤ limits.withdrawals *
      (budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) :=
  (partialExitCost_le cap body).trans (Nat.mul_le_mul bounded.withdrawals
    (Nat.add_le_add_right (Nat.div_le_div_right capped) 1))

/-- **A state of a chain has room for the slashings of one more block.** -/
theorem ChainHolds.slashingRoom (gloas : .glamsterdam ≤ fork)
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The epochs of the chain end no later than the last epoch.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : step.Covers preset limits start budget epochs fork)
    -- The increment is at most the least balance to activate.
    (activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The slashings vector is not empty.
    (vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0)
    -- The quotient of the first penalty is not zero.
    (penalty : (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0)
    -- The slashed balances count at least once.
    (multiplier : 1 ≤ (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ preset.chainBlocks epochs)
    -- The current epoch is within the epochs of the chain.
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    -- The slot has a proposer in the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size) :
    -- The state has room for slashings.
    SlashingRoom config state := by
  have le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have effectiveLe := holds.bounded.effective_le baseRun le
  have unslashed := unslashedBalanceSum_le_effectiveBalanceSum state
  have funded := holds.supply_le_budget conditions raised within
  have tripled := baseRun.tripled
  have epochRoom := baseRun.epochRoom
  have slashed := holds.bounded.slashed
  have half := Nat.mul_le_mul_left (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).slashed (Nat.add_le_add_right multiplier 1)
  have doubled := baseRun.slashed fork
  have quotient := covers.quotient fork
  have weight : PROPOSER_WEIGHT.toNat = 8 := rfl
  exact ⟨holds.exitRoom gloas conditions fits covers activation raised within (Nat.zero_le _),
    holds.invariant.balancesMatch, by omega, vector, penalty, by omega, by omega, by omega,
    proposer⟩

end EthLib.Consensus
