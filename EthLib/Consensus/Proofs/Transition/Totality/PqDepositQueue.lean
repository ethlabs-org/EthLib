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
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state)) :
    ∃ churn total, getConsolidationChurnLimit config state = .ok churn ∧
      getTotalActiveBalance state = .ok total ∧ churn.toNat ≤ total.toNat := by
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok within summed inRange held
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨churn, rounded⟩ : ∃ churn, roundToIncrement preset
      (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT) = .ok churn :=
    ⟨_, roundToIncrement_ok_iff.mpr ⟨increment, rfl⟩⟩
  refine ⟨churn, total, ?_, totalOk, ?_⟩
  rotate_left
  · rw [toNat_roundToIncrement rounded, UInt64.toNat_div]
    exact Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, totalOk, liftArith, divChecked,
      quotient, rounded, Except.mapError, bind, Except.bind]
