module

public import EthLib.Consensus.Config
public import EthLib.Consensus.Containers.Misc
public import EthLib.Consensus.Preset

/-!
# Proofs: the exits that PQ assigns outside the exit queue

From PQ, an exit need not come from the exit queue: a new validator that may not enter exits at
once, and the upgrade to PQ lowers an exit to the PQ fork epoch.

The facts that hold of every exit of the queue hold of every exit up to the exception below.
-/

@[expose] public section

namespace EthLib.Consensus

/-- A validator whose exit comes before it entered: before its activation and before its
eligibility.

Unless it is slashed, its withdrawable epoch is exactly the deposit's delay after the exit. If it
is slashed, it is at least that delay after the exit.

The case exists while the registry pass can activate a validator after its exit
(#13/7569543887). A spec fix that lets a validator with an assigned exit skip the queue removes it.
-/
def ExitBeforeEntry (config : Config) (v : Validator) : Prop :=
  v.exitEpoch < v.activationEpoch ∧ v.exitEpoch < v.activationEligibilityEpoch ∧
    (v.slashed = false → v.withdrawableEpoch.toNat =
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
    (v.slashed = true → v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      v.withdrawableEpoch.toNat)

/-- The PQ exception to the laws of an exit of the queue.

Either the validator has no activation, or its exit is the PQ fork epoch, or its exit comes before
it entered (`ExitBeforeEntry`). -/
def PqUnqueuedExit (config : Config) (v : Validator) : Prop :=
  v.activationEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch = config.PQ_FORK_EPOCH ∨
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
