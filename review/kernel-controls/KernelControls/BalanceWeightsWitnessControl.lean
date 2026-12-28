import PqRing.BalanceWeightsWitness

/-!
# Control: the balance charge weights on one real crossing (pq-orbit-swarm task 466)

Witness: positive fall and credit charges on one real crossing; effective balances unchanged.

`check_true` runs, in the kernel, one slot of `BalanceWeightsWitness.state` across epoch 10.

It also runs the slot's balance replay and reads the facts at the end and on the events.

`witness` is `BalanceWeightsWitness.WeightsWitnessed`, from `check_true`.

This file does not build now: `decide` fails to reduce `processSlot`.

Compiled evaluation of `check` gives `true`.

The replay adds only the stages before the payments, so it sits in `KernelControls`.

Build it alone, with at least 30 GiB, as BUILDING.md says.
-/

namespace EthLib.Consensus.BalanceWeightsWitnessControl

open BalanceWeightsWitness

/-- The slot, its replay and the facts, evaluated in the kernel. -/
theorem check_true : check = true := by decide +kernel

/-- The charge weights on one real crossing. -/
theorem witness : WeightsWitnessed := witness_of_check check_true

end EthLib.Consensus.BalanceWeightsWitnessControl
