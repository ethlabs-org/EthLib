import EthLib.Consensus.Transition.EpochUpdates

/-!
# The effective-balance update at a cap raised by the PQ upgrade, on mainnet

Control for the strict anchor premise of the PQ drift producer (pq-orbit-swarm task 165, L11).

Run it with `lake env lean` on this file.

From PQ a compounding validator's cap is read from its credentials.

So its cap can rise from 2,048 ETH to 8,192 ETH at the upgrade slot.

The validator has 2,048 ETH effective and 2,049.25 ETH and one Gwei of balance.

At its old cap it stays at 2,048 ETH.

At the raised cap its balance is above the upward band, and the update raises it to 2,049 ETH.

So the hysteresis band fails at the upgrade slot.

The drift bound's band route then needs every target after that slot.

The cap is passed by hand, so this is the band's arithmetic.

It is not a counterexample to the non-strict premise, which is not shown false.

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
