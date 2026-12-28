import KernelControls.LeakWitnessSlots
import KernelControls.LeakWitnessRoots

/-!
# The crossing into epoch 12 of the leaking-run witness

The epoch transition at slot 95, checked in the kernel.

With its imports built, the check took 3 min 18 s and 45.8 GiB at 4e5e91439.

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
