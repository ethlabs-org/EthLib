module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# The queue carries that the deep pin inherits at its split

Past depth 5, exits that the counted branch books after the split land before its end.

Their window bound reads what each departure queue still carries at the split.

From PQ every churn reads the attesting-set total, at most `pinCoreTotal`.

A backlog booked before PQ carries a rate from before PQ, which nothing from PQ caps.

`PinInheritedCarries` is the open premise that such a carry fits one churn at `pinCoreTotal`.

A proved drain law for backlogs from before PQ discharges it (pq-orbit-swarm task 339).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The exit churn of one epoch at the largest PQ total: the per-epoch exit term of the envelope.
-/
def pinExitChurn (config : Config) (preset : Preset) : ℕ :=
  (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (pinCoreTotal config preset / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat

/-- The consolidation churn of one epoch at the largest PQ total: the envelope's other term. -/
def pinConsolidationChurn (config : Config) (preset : Preset) : ℕ :=
  (roundToIncrement preset
    (pinCoreTotal config preset / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat

/-- The envelope over `epochs` epochs is the two churns per epoch and two PQ caps. -/
theorem pinExitEnvelope_eq_churns (config : Config) (preset : Preset) (epochs : ℕ) :
    pinExitEnvelope config preset epochs =
      epochs * (pinExitChurn config preset + pinConsolidationChurn config preset) +
        2 * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat :=
  rfl

/-- **An assumption on runs: the departure queues' carries at a split state.**

Take a split state from PQ that a run from genesis reaches.

A queue may open no earlier than the epoch that a booking at the split would land in.

Then its carry fits one churn at `pinCoreTotal`.

The carry matters only then: a queue that opens before that epoch restarts at a booking's churn.

It is open: a backlog booked before PQ carries a rate that nothing from PQ caps. -/
def PinInheritedCarries (config : Config) (checks : SignatureChecks)
    (g : ForkedBeaconState preset) : Prop :=
  ∀ (pq : .pq ≤ fork) (split : BeaconState preset fork),
    Nonempty (Run config checks g ⟨fork, split⟩) →
    let electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    let opens := (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat
    (opens ≤ (split.earliestExitEpoch electra).toNat →
      (split.exitBalanceToConsume electra).toNat ≤ pinExitChurn config preset) ∧
    (opens ≤ (split.earliestConsolidationEpoch electra).toNat →
      (split.consolidationBalanceToConsume electra).toNat ≤ pinConsolidationChurn config preset)

/-- On mainnet one epoch's exit churn at `pinCoreTotal` is 2,048 ETH. -/
theorem pinExitChurn_mainnet : pinExitChurn Config.mainnet Preset.mainnet = 2048 * 10 ^ 9 := by
  decide

/-- On mainnet one epoch's consolidation churn at `pinCoreTotal` is 1,024 ETH. -/
theorem pinConsolidationChurn_mainnet :
    pinConsolidationChurn Config.mainnet Preset.mainnet = 1024 * 10 ^ 9 := by
  decide

end EthLib.Consensus.Models.Network
