import PqRing.EnterCoreControl

/-!
# Control for N1: an exiting validator does not enter the core (lane E, #13 r576)

Kernel-checked, on the state of `PqRing.EnterCoreControl`: a minimal PQ state with validators 0
and 1 in the core (32 and 2048 ETH) and validator 2 (64 ETH) as the would-be entrant. With
validator 2 exiting at epoch 20, `getCoreEntrants` skips it; with no exit it is the one entrant.
This is the filter N1 (`PqRing.CoreEntry`) reads (sketch :149–160).
-/

namespace EthLib.Consensus.Ring.CoreEntryControl

open Base EnterCoreControl

/-- `s0` with validator 2 exiting at epoch 20. -/
def exitingState : BeaconState Preset.minimal .pq :=
  { s0 with validators := .ofData #[validatorWith 7 32000000000, validatorWith 8 2048000000000,
      { validatorWith 9 64000000000 with exitEpoch := 20 }] (fun h => absurd h (by decide)) }

/-- The ring over `exitingState`. -/
def exitingRing : RingState Preset.minimal := initialRingState exitingState

/-- With validator 2 exiting, no candidate outside the core `[0, 1]` is an entrant. -/
theorem getCoreEntrants_skips_exiting : getCoreEntrants exitingRing [0, 1] [0, 1, 2] = [] := by
  decide +kernel

/-- With validator 2 not exiting, it is the one entrant. -/
theorem getCoreEntrants_takes_live : getCoreEntrants ring [0, 1] [0, 1, 2] = [2] := by
  decide +kernel

end EthLib.Consensus.Ring.CoreEntryControl
