module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Transition.ForkBoundary

/-!
# Proofs: the reserve potential across upgrades and blocks

The reserve potential is zero before PQ.

The upgrades of a slot can reach PQ, and then the potential is at most the start bound.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The upgrades of a slot raise the reserve potential by at most the start bound.

Before PQ the potential is zero.

At the first PQ state it is at most the start bound, by `reservePotential_le_start`.

That bound reads the state reached: its funding, distinct pending sources and carried churn. -/
theorem reservePotential_processUpgrades {budget high : Nat}
    {x y : ForkedBeaconState preset} (_ok : processUpgrades config checks x = .ok y)
    (funded : stakeSum y.state + pendingDepositSum y.state ≤ budget)
    (distinct : ∀ electra : .pectra ≤ y.fork,
      ((y.state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (carried : ∀ electra : .pectra ≤ y.fork,
      (y.state.consolidationBalanceToConsume electra).toNat ≤ budget) :
    preset.reservePotential config budget high y.state ≤
      preset.reservePotential config budget high x.state +
        preset.reserveStart config budget high (getCurrentEpoch y.state).toNat :=
  (reservePotential_le_start funded distinct carried).trans (Nat.le_add_left _ _)

end EthLib.Consensus
