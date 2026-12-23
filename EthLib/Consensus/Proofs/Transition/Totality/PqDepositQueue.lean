module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import Batteries.Data.UInt

/-!
# Totality of the PQ consolidation churn

From PQ the consolidation churn reads the total active balance.

So it reads the attesting set of the current epoch.
-/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

/-- PQ consolidation churn is at most the active total, including the floor of one increment. -/
theorem consolidationChurn_total {config : Config} {state : BeaconState preset fork}
    (pq : .pq ≤ fork) (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state)) :
    ∃ churn total, getConsolidationChurnLimit config state = .ok churn ∧
      getTotalActiveBalance state = .ok total ∧ churn.toNat ≤ total.toNat := by
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok within summed inRange held
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  refine ⟨roundToIncrement preset (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT),
    total, ?_, totalOk, ?_⟩
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, totalOk, liftArith, divChecked,
      quotient, Except.mapError, bind, Except.bind, pure, Except.pure]
  · rw [toNat_roundToIncrement, UInt64.toNat_div]
    exact Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)
