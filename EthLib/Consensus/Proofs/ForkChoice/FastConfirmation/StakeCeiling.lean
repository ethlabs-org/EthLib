module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.RingStore
public import EthLib.Consensus.Proofs.Transition.Totality.DepositBudget

/-!
# Proofs: the stake ceiling of honest checkpoint states before PQ

`CheckpointStakeCeiling` bounds the active stake of each honest checkpoint state up to a time.

The active stake of a state is at most the sum of its effective balances.

Before PQ, that sum is within the budget for a state that a run within its deposit budget reaches.

The deposit budget is an assumption on the blocks, not a protocol rule.

Each honest checkpoint state must be such a state, which the caller supplies.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock
    assignment genesisTimeMs) J}

/-- Honest checkpoint states whose effective balances fit a cap have active stake within it. -/
theorem CheckpointStakeCeiling.of_effective {cap last : Nat}
    (bounded : ∀ w ∈ J, ∀ k checkpoint (state : BeaconState preset fork),
      (e.world k).time ≤ last →
      ((e.world k).state w).checkpointState checkpoint = .ok state →
      effectiveBalanceSum state ≤ cap) :
    CheckpointStakeCeiling (e := e) cap last :=
  fun w hw k checkpoint state time ok =>
    (stake_le_effectiveBalanceSum state _).trans (bounded w hw k checkpoint state time ok)

/-- Before PQ, a deposit budget caps the active stake of honest checkpoint states at `2 * 10 ^ 17`.

The budget of the chain must be at most `2 * 10 ^ 17` Gwei. -/
theorem CheckpointStakeCeiling.of_depositBudget {last budget : Nat}
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (delays : config.UpgradeDelayFits) (budgetLe : budget ≤ 2 * 10 ^ 17)
    (reached : ∀ w ∈ J, ∀ k checkpoint (state : BeaconState preset fork),
      (e.world k).time ≤ last →
      ((e.world k).state w).checkpointState checkpoint = .ok state →
      ReachedWithinDepositBudget config budget state) :
    CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) last :=
  CheckpointStakeCeiling.of_effective fun w hw k checkpoint state time ok =>
    ((reached w hw k checkpoint state time ok).effective_le inclusion withdrawable
      activationIncrement delays).trans budgetLe

end EthLib.Consensus.Models.Network
