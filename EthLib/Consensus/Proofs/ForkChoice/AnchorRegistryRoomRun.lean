module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.Transition.RegistryGrowth
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# Proofs: the anchor's registry room on a run from genesis

`AnchorRegistryRoom preset anchorState horizon` asks the anchor's registry to leave room.

The room is `MAX_PENDING_DEPOSITS_PER_EPOCH` for each epoch up to the horizon, within the limit.

On a run to the anchor the registry grows by a bounded number per epoch (`Run.validators_size_le`).

Before Gloas a block's deposits add up to `MAX_DEPOSITS` each, so the run's rate is the true one.

It is `MAX_DEPOSITS · SLOTS_PER_EPOCH` per epoch for the blocks, plus the pending deposits.

So the room holds once the start's registry plus that growth up to the horizon fits the limit.

On mainnet it holds from a genesis registry of at most `2^20` with a horizon below `2^30` epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The anchor's registry room follows from a run to the anchor.

The run's start registry and the growth up to the horizon must fit the limit.

The growth counts `MAX_DEPOSITS · SLOTS_PER_EPOCH` for each epoch the run touches.

It counts `MAX_PENDING_DEPOSITS_PER_EPOCH` for each epoch from the start up to the horizon.

If the anchor is past the horizon, it counts up to the anchor instead. -/
theorem AnchorRegistryRoom.of_run {x : ForkedBeaconState preset}
    {anchorState : BeaconState preset fork} (run : Run config checks x ⟨fork, anchorState⟩)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    (fits : x.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1 - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          (max horizon.toNat (getCurrentEpoch anchorState).toNat -
            (getCurrentEpoch x.state).toNat) ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat) :
    AnchorRegistryRoom preset anchorState horizon := by
  have grow := run.validators_size_le positive
  have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at grow start
  -- The epochs from the start to the anchor, then to the horizon, are those to the later one.
  have epochs : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch anchorState).toNat - (getCurrentEpoch x.state).toNat) +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon.toNat - (getCurrentEpoch anchorState).toNat) ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (max horizon.toNat (getCurrentEpoch anchorState).toNat -
          (getCurrentEpoch x.state).toNat) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by simp only [Nat.max_def]; split <;> omega)
  unfold AnchorRegistryRoom
  omega

/-- A state built from deposits is at epoch 0. -/
private theorem Genesis.epoch_eq_zero {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) : (getCurrentEpoch g.state).toNat = 0 := by
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  have slot := (initializeBeaconStateFromEth1_checkpoints initialized).1
  rw [getCurrentEpoch_toNat, slot, show GENESIS_SLOT.toNat = 0 from rfl, Nat.zero_div]

/-- The anchor's registry room follows from a run from genesis to the anchor.

The genesis registry and the growth from epoch 0 must fit the limit.

The growth is `MAX_DEPOSITS · SLOTS_PER_EPOCH` for each epoch up to the anchor's.

It adds `MAX_PENDING_DEPOSITS_PER_EPOCH` for each epoch up to the later of the anchor and horizon.
-/
theorem AnchorRegistryRoom.of_genesis {g : ForkedBeaconState preset}
    {anchorState : BeaconState preset fork} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    (fits : g.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          max horizon.toNat (getCurrentEpoch anchorState).toNat ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat) :
    AnchorRegistryRoom preset anchorState horizon := by
  refine AnchorRegistryRoom.of_run pre positive ?_
  rw [Genesis.epoch_eq_zero genesis, Nat.sub_zero, Nat.sub_zero]
  exact fits

/-- On mainnet the room holds from a genesis registry of at most `2^20` validators.

The anchor must be within a horizon below `2^30` epochs, about 13,000 years.

The rate is 512 validators an epoch for the blocks before Gloas, plus 16 for the pending deposits.
-/
theorem AnchorRegistryRoom.of_genesis_mainnet {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState Preset.mainnet} {anchorState : BeaconState Preset.mainnet fork}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20) {horizon : Epoch}
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30) :
    AnchorRegistryRoom Preset.mainnet anchorState horizon := by
  have within := UInt64.le_iff_toNat_le.mp anchorWithin
  refine AnchorRegistryRoom.of_genesis genesis pre (by decide) ?_
  rw [Nat.max_eq_left within]
  have deposits : Preset.mainnet.MAX_DEPOSITS.toNat = 16 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have pending : Preset.mainnet.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = 16 := by decide
  have limit : Preset.mainnet.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 := by decide
  rw [deposits, slots, pending]
  omega

/-- On minimal the room holds from a genesis registry of at most `2^20` validators.

The anchor must be within a horizon below `2^30` epochs.

The rate is 128 validators an epoch for the blocks before Gloas, plus 16 for the pending deposits.
-/
theorem AnchorRegistryRoom.of_genesis_minimal {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState Preset.minimal} {anchorState : BeaconState Preset.minimal fork}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20) {horizon : Epoch}
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30) :
    AnchorRegistryRoom Preset.minimal anchorState horizon := by
  have within := UInt64.le_iff_toNat_le.mp anchorWithin
  refine AnchorRegistryRoom.of_genesis genesis pre (by decide) ?_
  rw [Nat.max_eq_left within]
  have deposits : Preset.minimal.MAX_DEPOSITS.toNat = 16 := by decide
  have slots : Preset.minimal.SLOTS_PER_EPOCH.toNat = 8 := by decide
  have pending : Preset.minimal.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = 16 := by decide
  have limit : Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 := by decide
  rw [deposits, slots, pending]
  omega

end EthLib.Consensus
