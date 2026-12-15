module

public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The PQ pin's windows contain no upgrade (pq-orbit-swarm tasks 349 and 350)

Before pq-orbit dcf80de99 `upgrade_to_pq` merged consolidation entries into their targets.

That is `merge_consolidation_registrations`.

That can raise a target's effective balance by up to `MAX_EFFECTIVE_BALANCE_ELECTRA` at the upgrade.

A window of the PQ pin, within depth 4 or past it, starts at the call's finalized state `fin`.

The PQ headline takes `config.PQ_FORK_EPOCH < getCurrentEpoch anchorState`.

A run leads from the anchor to `fin`.

So `fin` is past the first PQ epoch.

The upgrade and the end of that epoch are before it.

No run from `fin` crosses the upgrade, so no end of a window has its rise term in its kept rise.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinUpgradeWindow

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The finalized state of a call is past the first PQ epoch.

The anchor is past it, as the PQ headline assumes, and a run leads from the anchor to `fin`. -/
theorem pqForkEpoch_lt_fin {anchorState fin : BeaconState preset fork}
    (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
    (toFin : Run config checks ⟨fork, anchorState⟩ ⟨fork, fin⟩) :
    config.PQ_FORK_EPOCH < getCurrentEpoch fin :=
  UInt64.lt_of_lt_of_le upgraded (currentEpoch_le_of_chainSteps toFin.chainSteps)

/-- The end of the first PQ epoch is before the finalized state.

The epoch after it, `PQ_FORK_EPOCH + 1`, is at or before `fin`'s epoch. -/
theorem pqForkEpoch_succ_le_fin {anchorState fin : BeaconState preset fork}
    (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
    (toFin : Run config checks ⟨fork, anchorState⟩ ⟨fork, fin⟩) :
    config.PQ_FORK_EPOCH.toNat + 1 ≤ (getCurrentEpoch fin).toNat :=
  UInt64.lt_iff_toNat_lt.mp (pqForkEpoch_lt_fin upgraded toFin)

/-- From PQ, a run from the finalized state crosses no upgrade, at any key.

A branch of the pin runs from the split, which `fin` runs to, so each branch is such a run. -/
theorem mergeGain_eq_zero_of_window (pq : .pq ≤ fork) {fin : BeaconState preset fork}
    {y : ForkedBeaconState preset} (run : Run config checks ⟨fork, fin⟩ y) (i : ℕ) :
    run.mergeGain i = 0 :=
  run.mergeGain_eq_zero_of_pq pq i

end EthLib.Consensus.Models.Network.PinUpgradeWindow
