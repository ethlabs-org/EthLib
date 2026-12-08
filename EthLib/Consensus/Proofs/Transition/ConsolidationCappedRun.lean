module

public import EthLib.Consensus.Proofs.Transition.ConsolidationCapped
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.Totality.EpochExits

/-!
# Proofs: capped effective balances at every block of a run

The capped block charge reads the capped effective-balance law at each block input.

The law holds along any run that starts with it, and along any run from genesis.
-/

@[expose] public section

namespace EthLib.Consensus

open Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A run that starts with capped effective balances has them at every block input. -/
theorem Run.blockInputs_capped (caps : CapOrder preset) {x : ForkedBeaconState preset}
    (held : EffectiveBalancesCapped x.state) :
    {y : ForkedBeaconState preset} → (run : Run config checks x y) →
      run.blockInputs EffectiveBalancesCapped
  | _, .nil => trivial
  | _, .snoc pre (.slot _) => Run.blockInputs_capped caps held pre
  | _, .snoc pre (.block ..) =>
    ⟨Run.blockInputs_capped caps held pre, (CapStep.run pre caps).1.capped held⟩

/-- A run from genesis has capped effective balances at every block input. -/
theorem Run.blockInputs_capped_of_genesis (caps : CapOrder preset)
    {g y : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g y) : run.blockInputs EffectiveBalancesCapped :=
  Run.blockInputs_capped caps genesis.effectiveBalance_capped run

/-- On mainnet at a budget of `2^57`, the consolidation charge of an epoch, an epoch of blocks at
the capped block charge, and one for the first epoch add up to 4 525 104 epochs.

The domination condition compares this sum with the step of the exit ceiling. -/
theorem consolidationDominated_mainnet_value :
    epochConsolidationChargeAt Preset.mainnet Config.mainnet (2 ^ 57) +
        Preset.mainnet.SLOTS_PER_EPOCH.toNat * blockChargeAt Preset.mainnet + 1 = 4525104 := by
  decide

end EthLib.Consensus
