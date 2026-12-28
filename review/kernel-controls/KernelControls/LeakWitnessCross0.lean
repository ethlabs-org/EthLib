import KernelControls.LeakWitnessSlots
import KernelControls.LeakWitnessRoots

/-!
# The crossing into epoch 11 of the leaking-run witness

The epoch transition at slot 87, checked in the kernel.

With its imports built, the check took 7 min 58 s and 54.5 GiB at 4e5e91439.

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
