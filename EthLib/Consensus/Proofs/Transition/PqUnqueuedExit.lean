module

public import EthLib.Consensus.Config
public import EthLib.Consensus.Containers.Misc
public import EthLib.Consensus.Preset

/-!
# Proofs: the exits that PQ assigns outside the exit queue

From PQ, two steps give a validator an exit without the exit queue.

The new validator of a legacy deposit exits at once, before any activation.

The registry pass may still activate it later, after that exit.

The upgrade to PQ lowers an exit to the PQ fork epoch.

The facts that hold of every exit of the queue also hold of such a validator up to this exception.
-/

@[expose] public section

namespace EthLib.Consensus

/-- A validator whose exit comes before it entered.

Its exit is before its activation and before its eligibility.

Unless it is slashed, its withdrawable epoch is exactly the deposit's delay after the exit.

If it is slashed, it is at least that delay after the exit.

From PQ the new validator of a legacy deposit exits at once (spec e181c0d1e).

The registry pass may still queue and activate it, after that exit.

PQ-FORK.md describes the case in "An exit before entry is a named PQ exception".

This case names it until a spec fix makes such a validator skip the queue. -/
def ExitBeforeEntry (config : Config) (v : Validator) : Prop :=
  v.exitEpoch < v.activationEpoch ∧ v.exitEpoch < v.activationEligibilityEpoch ∧
    (v.slashed = false → v.withdrawableEpoch.toNat =
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
    (v.slashed = true → v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      v.withdrawableEpoch.toNat)

/-- A validator whose exit Izar or PQ assigned outside the exit queue.

Either it has no activation: the new validator of a legacy deposit exits at once.

Or the upgrade to Izar lowered its exit to the Izar fork epoch.

Or its exit comes before it entered (`ExitBeforeEntry`).

Such a validator was queued and activated after it exited at once. -/
def PqUnqueuedExit (config : Config) (v : Validator) : Prop :=
  v.activationEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch = config.IZAR_FORK_EPOCH ∨
    ExitBeforeEntry config v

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
