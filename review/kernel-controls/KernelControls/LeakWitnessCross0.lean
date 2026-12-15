import KernelControls.LeakWitnessSlots
import KernelControls.LeakWitnessRoots

/-!
# The crossing into epoch 11 of the leaking-run witness

The epoch transition at slot 87, checked in the kernel (pq-orbit-swarm task 442).

It is one crossing, so it runs on the box alone, at about 2.5 min and 23 GiB as task 443's did.

The check leaves out the state roots: `processEpoch_stateRoots` keeps them.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- The epoch transition at slot 87. -/
theorem epoch87 : processEpoch config .acceptAll c87 = .ok e87 :=
  ok_of_stateEq_kept (d := c87) (by decide +kernel)
    (fun _ => EthLib.Consensus.processEpoch_stateRoots)
    (by unfold e87; rfl)

/-- One slot from 87, which ends epoch 10. -/
theorem step87 : advanceSlot config .acceptAll s0 = .ok s88 :=
  advanceSlot_boundary cached87 epoch87 (by rfl) (by decide)

end EthLib.Consensus.LeakWitness
