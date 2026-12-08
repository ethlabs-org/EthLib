module

public import EthLib.Consensus.Config
public import EthLib.Consensus.Containers.Misc

/-!
# Proofs: the exits that PQ assigns outside the exit queue

From PQ, two steps give a validator an exit without the exit queue.

A reserve exit gives a validator that was never activated the same exit and withdrawable epoch.

The upgrade to PQ lowers an exit to the PQ fork epoch.

The facts that hold of every exit of the queue also hold of such a validator up to this exception.
-/

@[expose] public section

namespace EthLib.Consensus

/-- A validator whose exit PQ assigned outside the exit queue.

Either a reserve exit wrote it, so it was never activated and it withdraws when it exits.

Or the upgrade to PQ lowered its exit to the PQ fork epoch. -/
def PqUnqueuedExit (config : Config) (v : Validator) : Prop :=
  (v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = v.exitEpoch) ∨
    v.exitEpoch = config.PQ_FORK_EPOCH

end EthLib.Consensus
