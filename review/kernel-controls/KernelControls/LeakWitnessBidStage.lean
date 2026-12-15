import KernelControls.LeakWitnessStates

/-!
# The bid stage of the block of slot 98, checked in the kernel

One stage of the block of the leaking-run witness (pq-orbit-swarm task 442).

`processBlockExecution` runs the withdrawals and the self-built bid of the block.

Its bid check compares the bid's 2,264-byte leanXMSS signature with zero bytes.

This module measures that stage in the kernel, before and after pq-orbit-swarm task 469.
-/

namespace EthLib.Consensus.LeakWitness

open Base StatePrinter

/-- The block of slot 98, with the attestations of slots 88, 91, 92 and 93. -/
def block98 : BeaconBlock Preset.minimal .pq := block s98 [88, 91, 92, 93] (by decide)

/-- The bid stage of the block of slot 98 gives `x98`, on every field but the state roots. -/
theorem bidStage : (processBlockExecution config .acceptAll (.constant true) h98 block98.body
    (by decide)).toOption.map (stateEq · x98) = some true := by
  decide +kernel

end EthLib.Consensus.LeakWitness
