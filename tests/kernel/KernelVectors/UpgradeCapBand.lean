module

import EthLib.Consensus.Transition.EpochUpdates

/-!
# A raised cap at the PQ upgrade breaks the band of hysteresis

The PQ upgrade's merge can raise a validator's cap from 2,048 ETH to 8,192 ETH at the upgrade slot.

The case pins why the PQ drift producer takes `PQ_FORK_EPOCH < getCurrentEpoch anchorState`, strict.

A call can target `PQ_FORK_EPOCH`, whose boundary is the upgrade slot.

The validator has 2,048 ETH effective and 2,049.25 ETH and one Gwei of balance, on mainnet.

At its old cap it stays at 2,048 ETH.

At the raised cap its balance is above the upward band, and the update raises it by one increment.

The integrator's ruling on pq-orbit-swarm task 165 asks for this case in the tree.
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
