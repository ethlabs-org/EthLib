module

public import EthLib.Consensus.Config
public import EthLib.Consensus.Containers.Misc
public import EthLib.Consensus.Preset

/-!
# Proofs: the exits that PQ assigns outside the exit queue

From PQ, two steps give a validator an exit without the exit queue.

A reserve exit gives a validator that was never activated the same exit and withdrawable epoch.

The upgrade to PQ lowers an exit to the PQ fork epoch.

The facts that hold of every exit of the queue also hold of such a validator up to this exception.

From PQ, a validator can also be eligible for activation after the finalized epoch.

Replacement records its handover in the eligibility epoch, after the activation epoch.

Or its activation is scheduled at least a seed lookahead after its eligibility epoch.
-/

@[expose] public section

namespace EthLib.Consensus

/-- A validator whose exit PQ assigned outside the exit queue.

Either a reserve exit wrote it, so it was never activated and it withdraws when it exits.

Or the upgrade to PQ lowered its exit to the PQ fork epoch. -/
def PqUnqueuedExit (config : Config) (v : Validator) : Prop :=
  (v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = v.exitEpoch) ∨
    v.exitEpoch = config.PQ_FORK_EPOCH

/-- A validator whose eligibility epoch PQ wrote with its activation already scheduled.

Either replacement recorded its handover there, after its activation epoch.

Or its activation epoch is at least a seed lookahead after its eligibility epoch. -/
def PqScheduled (preset : Preset) (v : Validator) : Prop :=
  v.activationEpoch < v.activationEligibilityEpoch ∨
    v.activationEligibilityEpoch + preset.MAX_SEED_LOOKAHEAD ≤ v.activationEpoch

/-- The withdrawability delays of a configuration fit the upgrade to PQ.

The usual delay is at most the delay of an unregistered validator, and that delay is positive. -/
structure Config.UpgradeDelayFits (config : Config) : Prop where
  delay : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  positive : 0 < config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- The mainnet delays fit the upgrade to PQ: `2^8 ≤ 2^14`, and `2^14` is positive. -/
theorem Config.upgradeDelayFits_mainnet : Config.mainnet.UpgradeDelayFits :=
  ⟨by decide, by decide⟩

/-- The minimal delays fit the upgrade to PQ. -/
theorem Config.upgradeDelayFits_minimal : Config.minimal.UpgradeDelayFits :=
  ⟨by decide, by decide⟩

end EthLib.Consensus
