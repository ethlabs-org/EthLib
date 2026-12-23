module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# The PQ churns that the deep pin charges per epoch

Past depth 5, exits that the counted branch books after the split land before its end.

From PQ every churn reads the attesting-set total, at most `pinCoreTotal`.

A backlog booked before PQ carries a rate from before PQ, which nothing from PQ caps.

`pinCarryExcess` reads what a queue carries above these churns; `PinCarriesDrain.lean` bounds it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The envelope over `epochs` epochs is the two churns per epoch and two caps. -/
theorem pinExitEnvelope_eq_churns (config : Config) (preset : Preset) (epochs : ℕ) :
    pinExitEnvelope config preset epochs =
      epochs * (pinExitChurn config preset + pinConsolidationChurn config preset) +
        2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
  rfl

/-- On mainnet one epoch's exit churn at `pinCoreTotal` is 2,048 ETH. -/
theorem pinExitChurn_mainnet : pinExitChurn Config.mainnet Preset.mainnet = 2048 * 10 ^ 9 := by
  decide

/-- On mainnet one epoch's consolidation churn at `pinCoreTotal` is 1,024 ETH. -/
theorem pinConsolidationChurn_mainnet :
    pinConsolidationChurn Config.mainnet Preset.mainnet = 1024 * 10 ^ 9 := by
  decide

end EthLib.Consensus.Models.Network
