module

public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The PQ pin's windows start past the first PQ epoch (pq-orbit-swarm tasks 349 and 350)

A window of the PQ pin, within depth 4 or past it, starts at the call's finalized state `fin`.

The PQ headline takes `config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState`.

A run leads from the anchor to `fin`, so `fin` is past the first PQ epoch.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinUpgradeWindow

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The finalized state of a call is past the first PQ epoch.

The anchor is past it, as the PQ headline assumes, and a run leads from the anchor to `fin`. -/
theorem pqForkEpoch_lt_fin {anchorState fin : BeaconState preset fork}
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
    (toFin : Run config checks ⟨fork, anchorState⟩ ⟨fork, fin⟩) :
    config.IZAR_FORK_EPOCH < getCurrentEpoch fin :=
  UInt64.lt_of_lt_of_le upgraded (currentEpoch_le_of_chainSteps toFin.chainSteps)

/-- The end of the first PQ epoch is before the finalized state.

The epoch after it, `IZAR_FORK_EPOCH + 1`, is at or before `fin`'s epoch. -/
theorem pqForkEpoch_succ_le_fin {anchorState fin : BeaconState preset fork}
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
    (toFin : Run config checks ⟨fork, anchorState⟩ ⟨fork, fin⟩) :
    config.IZAR_FORK_EPOCH.toNat + 1 ≤ (getCurrentEpoch fin).toNat :=
  UInt64.lt_iff_toNat_lt.mp (pqForkEpoch_lt_fin upgraded toFin)

end EthLib.Consensus.Models.Network.PinUpgradeWindow
