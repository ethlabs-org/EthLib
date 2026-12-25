module

public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.Transition.RegistryGrowth
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# Proofs: the anchor's registry room on a run from genesis

`AnchorRegistryRoom` asks for room for the pending deposits of each epoch up to the horizon.

A run to the anchor bounds the anchor's registry by `Run.validators_size_le`.

So the room holds when the start's registry plus the growth up to the horizon fits the limit.

The mainnet and minimal forms take a genesis registry of at most `2^20` validators.

They also take an anchor epoch at most the horizon, and a horizon below `2^30` epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The anchor's registry room follows from a run to the anchor.

The start's registry, the blocks' deposits and the pending deposits must fit the limit.

So must the validators that the upgrade to Izar adds.

Blocks count for each epoch the run touches.

Pending deposits count up to the later of the anchor's epoch and the horizon. -/
theorem AnchorRegistryRoom.of_run {x : ForkedBeaconState preset}
    -- A run goes from `x` to the anchor state.
    {anchorState : BeaconState preset fork} (run : Run config checks x ⟨fork, anchorState⟩)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    -- The registry of `x`, the blocks' deposits and the pending deposits fit the registry limit.
    (fits : x.state.validators.data.size +
        -- The blocks add at most `MAX_DEPOSITS` each, over each slot of the epochs the run touches.
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1 - (getCurrentEpoch x.state).toNat) *
            preset.SLOTS_PER_EPOCH.toNat) +
        -- Pending deposits add at most an epoch's limit, to the later of anchor and horizon.
        maxPendingDepositsPerEpoch preset *
          (max horizon.toNat (getCurrentEpoch anchorState).toNat -
            (getCurrentEpoch x.state).toNat) +
        -- The upgrade to Izar adds the validators of the leftover deposits.
        run.leftovers ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat) :
    -- The registry of the anchor leaves room up to the horizon.
    AnchorRegistryRoom preset anchorState horizon := by
  have grow := run.validators_size_le positive
  have start := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at grow start
  -- The epochs from the start to the anchor, then to the horizon, are those to the later one.
  have epochs : maxPendingDepositsPerEpoch preset *
        ((getCurrentEpoch anchorState).toNat - (getCurrentEpoch x.state).toNat) +
      maxPendingDepositsPerEpoch preset *
        (horizon.toNat - (getCurrentEpoch anchorState).toNat) ≤
      maxPendingDepositsPerEpoch preset *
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

/-- On a run from genesis to the anchor, the room holds if the total fits the registry limit.

The total is the genesis registry plus the bounded growth. -/
theorem AnchorRegistryRoom.of_genesis {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to the anchor state.
    {anchorState : BeaconState preset fork} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    -- The genesis registry, the blocks' deposits and the pending deposits fit the registry limit.
    (fits : g.state.validators.data.size +
        -- The blocks add at most `MAX_DEPOSITS` each, over each slot up to the anchor's epoch.
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        -- Pending deposits add at most an epoch's limit, to the later of anchor and horizon.
        maxPendingDepositsPerEpoch preset *
          max horizon.toNat (getCurrentEpoch anchorState).toNat +
        -- The upgrade to Izar adds the validators of the leftover deposits.
        pre.leftovers ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat) :
    -- The registry of the anchor leaves room up to the horizon.
    AnchorRegistryRoom preset anchorState horizon := by
  refine AnchorRegistryRoom.of_run pre positive ?_
  rw [Genesis.epoch_eq_zero genesis, Nat.sub_zero, Nat.sub_zero]
  exact fits

/-- On mainnet the room holds from a genesis registry of at most `2^20` validators.

The anchor must be within a horizon below `2^30` epochs.

The upgrade to Izar may add `2^27` validators.

The deposit contract takes at least 1 ETH a deposit, so more would need over `2^27` ETH.

The rate is 512 validators an epoch for the blocks, plus 128 for the pending deposits. -/
theorem AnchorRegistryRoom.of_genesis_mainnet
    {g : ForkedBeaconState Preset.mainnet} {anchorState : BeaconState Preset.mainnet fork}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20) (few : pre.leftovers ≤ 2 ^ 27)
    {horizon : Epoch}
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30) :
    AnchorRegistryRoom Preset.mainnet anchorState horizon := by
  have within := UInt64.le_iff_toNat_le.mp anchorWithin
  refine AnchorRegistryRoom.of_genesis genesis pre (by decide) ?_
  rw [Nat.max_eq_left within]
  have deposits : Preset.mainnet.MAX_DEPOSITS.toNat = 16 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have pending : maxPendingDepositsPerEpoch Preset.mainnet = 128 := by decide
  have limit : Preset.mainnet.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 := by decide
  rw [deposits, slots, pending]
  omega

/-- On minimal the room holds from a genesis registry of at most `2^20` validators.

The anchor must be within a horizon below `2^30` epochs.

The upgrade to Izar may add `2^27` validators.

The deposit contract takes at least 1 ETH a deposit, so more would need over `2^27` ETH.

The rate is 128 validators an epoch for the blocks, plus 32 for the pending deposits. -/
theorem AnchorRegistryRoom.of_genesis_minimal
    {g : ForkedBeaconState Preset.minimal} {anchorState : BeaconState Preset.minimal fork}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20) (few : pre.leftovers ≤ 2 ^ 27)
    {horizon : Epoch}
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30) :
    AnchorRegistryRoom Preset.minimal anchorState horizon := by
  have within := UInt64.le_iff_toNat_le.mp anchorWithin
  refine AnchorRegistryRoom.of_genesis genesis pre (by decide) ?_
  rw [Nat.max_eq_left within]
  have deposits : Preset.minimal.MAX_DEPOSITS.toNat = 16 := by decide
  have slots : Preset.minimal.SLOTS_PER_EPOCH.toNat = 8 := by decide
  have pending : maxPendingDepositsPerEpoch Preset.minimal = 32 := by decide
  have limit : Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 := by decide
  rw [deposits, slots, pending]
  omega

end EthLib.Consensus
