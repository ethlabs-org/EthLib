module

public import EthLib.Consensus.Preset
public import EthLib.Serialization.Ssz.Typed.Collections
public import EthLib.Serialization.Ssz.Typed.Container

/-!
# `Consensus.Containers.AcSnapshot`

A snapshot fixes the weights and randomness used to draw available-chain seats and proposers.
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

/-- Effective-balance increments in validator registry order. -/
abbrev AcWeights (preset : Preset) := SszList UInt16 preset.VALIDATOR_REGISTRY_LIMIT.toNat

/-- The descriptor captured for a future snapshot draw. -/
structure AcSnapshot (preset : Preset) where
  /-- The weight of each validator at capture. -/
  weights : AcWeights preset
  /-- The randomness used by the draw. -/
  seed : Base.Bytes32
  /-- The epoch whose RANDAO mix supplies the seed. -/
  seedEpoch : Epoch
  deriving DecidableEq

instance {preset : Preset} : SszType (AcSnapshot preset) :=
  .container ["weights", "seed", "seed_epoch"]
    (fun s => (s.weights, s.seed, s.seedEpoch))
    (fun (weights, seed, seedEpoch) => ⟨weights, seed, seedEpoch⟩)

end EthLib.Consensus
