module

public import EthLib.Consensus.Types

/-!
# `Consensus.Transition.UpgradeSweepThreshold`

From Izar: the sweep threshold that a validator's registration sets at the upgrade.

Its source is izar/fork.md:49-68 at ethlabs-org/consensus-specs 28bf3801c.
-/

@[expose] public section

namespace EthLib.Consensus

/-- From Izar: the sweep threshold of a registration at the upgrade, in Gwei.

It is never below the effective balance.

So a registration cannot withdraw counted stake without consuming churn. -/
def upgradeSweepThreshold (increment minActivation maxIzar maxEffective effective : Gwei)
    (registered : UInt16) : Gwei :=
  -- The arguments are the increment and the bounds of a valid threshold.

  -- Then come the largest effective balance before Izar, the effective balance and the threshold.

  -- Step 1: `t = registered * increment`, in Gwei.

  -- The source fails on an overflow of 64 bits, and this product wraps instead.

  -- A 16-bit threshold times an increment below `2^48` stays below `2^64`, so neither happens.
  let threshold := registered.toUInt64 * increment

  -- Step 2: a threshold outside `[minActivation, maxIzar]` becomes `maxEffective`.
  let threshold :=
    if threshold < minActivation || threshold > maxIzar then maxEffective else threshold

  -- Step 3: the result is `max(t, effective)`.
  max threshold effective

end EthLib.Consensus
