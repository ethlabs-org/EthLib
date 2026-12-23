module

public import EthLib.Consensus.Transition.IzarValidators
public import EthLib.Consensus.Transition.UpgradeSweepThreshold

/-!
# The sweep threshold of a registration at the upgrade to Izar

Izar `get_upgrade_sweep_threshold`, izar/fork.md:50-68 at ethlabs-org/consensus-specs 1880af939.

It reads the threshold of the validator's registration record and the validator of the Heze state.

`upgrade_validators_to_izar` stores it as `max_effective_balance` (fork.md:88-134).

The largest valid threshold, `MAX_EFFECTIVE_BALANCE_IZAR`, is an argument: the preset has none.
-/

@[expose] public section

namespace EthLib.Consensus

/-- Izar `get_upgrade_sweep_threshold` for the validator `v` of the Heze state and its record `r`.

The registered threshold, in increments, is kept in `[MIN_ACTIVATION_BALANCE, cap]`.

Outside that range it is the Heze maximum of `v`, and either is raised to the effective balance. -/
def izarSweepThreshold (preset : Preset) (cap : Gwei) (v : Validator)
    (r : ValidatorPQRegistration) : Gwei :=
  upgradeSweepThreshold preset.EFFECTIVE_BALANCE_INCREMENT preset.MIN_ACTIVATION_BALANCE cap
    (getMaxEffectiveBalance preset v) v.effectiveBalance r.sweepThreshold

end EthLib.Consensus
