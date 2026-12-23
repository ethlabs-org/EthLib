module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveCharge

/-!
# The estimates of the move charge apply on mainnet and on minimal
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

/-- What a config and a preset need so that no call within depth 4 costs `pinMoveCeiling`. -/
def PinMoveEstimates (config : Config) (preset : Preset) : Prop :=
  4 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
    2 ≤ (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ∧
    preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat

instance (config : Config) (preset : Preset) : Decidable (PinMoveEstimates config preset) := by
  unfold PinMoveEstimates; infer_instance

/-- **Mainnet and minimal meet all three conditions.** -/
theorem pinMoveEstimates_presets : PinMoveEstimates Config.mainnet Preset.mainnet ∧
    PinMoveEstimates Config.minimal Preset.minimal := by
  decide

/-- **Under these conditions a call within depth 4 does not take the ceiling.** -/
theorem PinMoveEstimates.no_ceiling {config : Config} {preset : Preset}
    (estimates : PinMoveEstimates config preset) {state fin : BeaconState preset .pq}
    (shallow : pinDepth state fin ≤ 4) :
    ¬ (config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < pinDepth state fin ∨
      (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat < 2 ∨
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat < preset.downwardBand) := by
  obtain ⟨delay, quotient, narrow⟩ := estimates
  omega

end EthLib.Consensus.Models.Network
