import EthLib.Consensus.Transition.EpochUpdates

/-!
# The effective-balance update at a cap raised by the PQ upgrade, on mainnet

Control for the former anchor premise of the PQ drift producer (pq-orbit-swarm task 165, L11).

The upgrade to Izar now updates every effective balance, so no theorem takes that premise.

Run it with `lake env lean` on this file.

When the premise was added, an upgrade could raise a cap and keep the effective balance.

Take a cap that rises from 2,048 ETH to 8,192 ETH at the upgrade slot.

The validator has 2,048 ETH effective and 2,049.25 ETH and one Gwei of balance.

At its old cap it stays at 2,048 ETH.

At the raised cap its balance is above the upward band, and the update raises it to 2,049 ETH.

So the hysteresis band fails before that update.

The cap is passed by hand, so this is the band's arithmetic.

`CapCrossingControl.raised_hysteresis_fails` proves the state-level band failure.
-/

open EthLib.Consensus EthLib.Base

/-- At the raised cap of 8,192 ETH the effective balance rises to 2,049 ETH. -/
example : (updatedEffectiveBalance Preset.mainnet 8192000000000 2049250000001
    2048000000000).toOption = some 2049000000000 := by
  decide +kernel

/-- At the old cap of 2,048 ETH the same balance leaves it at 2,048 ETH. -/
example : (updatedEffectiveBalance Preset.mainnet 2048000000000 2049250000001
    2048000000000).toOption = some 2048000000000 := by
  decide +kernel
