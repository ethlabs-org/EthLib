module

public import EthLib.Consensus.Containers.State

/-!
# Alignment of effective balances, preset caps and stored maxima

The Izar upgrade uses both facts to show that its new per-validator thresholds are aligned.
-/

@[expose] public section

namespace EthLib.Consensus

/-- Every effective balance of the registry is a whole number of increments. -/
def EffectiveBalancesAligned {preset : Preset} {fork : Base.Fork}
    (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data,
    validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0

/-- From Izar, each validator stores its own maximum effective balance. -/
def StoredCapsAligned {preset : Preset} {fork : Base.Fork}
    (state : BeaconState preset fork) : Prop :=
  ∀ v ∈ state.validators.data,
    v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0

/-- The three preset caps used before Izar are whole numbers of increments. -/
def MaxEffectiveBalancesAligned (preset : Preset) : Prop :=
  preset.MAX_EFFECTIVE_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    preset.MIN_ACTIVATION_BALANCE % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA % preset.EFFECTIVE_BALANCE_INCREMENT = 0

end EthLib.Consensus
