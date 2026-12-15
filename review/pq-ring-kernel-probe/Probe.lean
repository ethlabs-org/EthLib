import PqRing.LeakCoreControl

/-!
# Probe: which PQ epoch stages reduce in the kernel

Not built by any target; run it with `lake build PqRing`, then `lake env lean` on this file.

The state is `LeakCoreControl.state`, a constructed minimal PQ state with three validators, moved
to slot 87, the last slot of epoch 10.

Its ring holds epochs 10 to 12, not epoch 9, so the inactivity and rewards stages fail on the
previous epoch's read here; that is the state, not the kernel.

Seen on pq-orbit-swarm task 442's probe: the first two examples fail to reduce, and so does the PTC
window. The other stages reduce.
-/

open EthLib EthLib.Consensus

set_option maxRecDepth 100000

/-- The probe state, at the last slot of epoch 10. -/
def s : BeaconState Preset.minimal .pq := { LeakCoreControl.state with slot := 87 }

-- Stuck: `decide +kernel` fails to reduce.
example : (processJustificationAndFinalization s).toOption.isSome = true := by decide +kernel
example : (processSlashings s).toOption.isSome = true := by decide +kernel
example : (processPtcWindow s (by decide)).toOption.isSome = true := by decide +kernel

-- Reduce: these pass.
example : (processRegistryUpdates Config.minimal s).toOption.isSome = true := by decide +kernel
example : (processEffectiveBalanceUpdates s).toOption.isSome = true := by decide +kernel
example : (processProposerLookahead s (by decide)).toOption.isSome = true := by decide +kernel
example : (processAttestingSetUpdate Config.minimal s (by decide)).toOption.isSome = true := by
  decide +kernel

-- A slot that ends no epoch, from slot 88, reduces.
example : (advanceSlot Config.minimal .acceptAll LeakCoreControl.state).toOption.isSome = true := by
  decide +kernel

-- The whole boundary slot, from slot 87, gets stuck.
example : (advanceSlot Config.minimal .acceptAll s).toOption.isSome = true := by decide +kernel
