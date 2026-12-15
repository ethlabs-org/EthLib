import KernelControls.LeakWitnessSlots
import KernelControls.LeakWitnessRoots

/-!
# The crossing into epoch 12 of the leaking-run witness

The epoch transition at slot 95, checked in the kernel (pq-orbit-swarm task 442).

It is one crossing, so it runs on the box alone, at about 2.5 min and 23 GiB as task 443's did.

The check leaves out the state roots: `processEpoch_stateRoots` keeps them.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The epoch transition at slot 95. -/
theorem epoch95 : processEpoch config .acceptAll c95 = .ok e95 :=
  ok_of_stateEq_kept (d := c95) (by decide +kernel)
    (fun _ => EthLib.Consensus.processEpoch_stateRoots)
    (by unfold e95; rfl)

/-- One slot from 95, which ends epoch 11. -/
theorem step95 : advanceSlot config .acceptAll s95 = .ok s96 :=
  advanceSlot_boundary cached95 epoch95 (by rfl) (by decide)

end EthLib.Consensus.LeakWitness
