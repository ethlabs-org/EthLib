module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepEnds
public import EthLib.Consensus.Proofs.Transition.ExitsLate

/-!
# `exitsLate` holds on every run from PQ

`PinExitsLate` is the deep producer's premise (pq-orbit-swarm task 350).

This file discharges it on a run from PQ (pq-orbit-swarm task 467).

The proof is `Run.exitEpoch_late_of_pq`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **`exitsLate` holds on every run from PQ.**

Each exit that a step of the run assigns is at least the step's epoch plus one plus the lookahead.

Otherwise the validator had no activation before the step. -/
theorem pinExitsLate_of_pq {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) : PinExitsLate run :=
  fun _ member _ _ _ before later unset set =>
    run.exitEpoch_late_of_pq pq member before later unset set

end EthLib.Consensus.Models.Network
