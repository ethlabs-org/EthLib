module

public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositQueue
import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import Batteries.Data.UInt
import EthLib.Base.Proofs.FilterM
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registry updates of an epoch succeed under bounds

From PQ the registry updates are the Electra pass, with the first epoch an activation may take.
The step succeeds under the bounds of that pass, and keeps the consolidation cursor.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- One entry of the Electra pass keeps the consolidation cursor. -/
private theorem updateRegistryEntryElectra_cursor {config : Config} {activationEpoch : Epoch}
    {s t : BeaconState preset fork} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch s index = .ok t) :
    t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    rfl
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exited
    · rfl
    · obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rfl
  split at computed
  · rw [liftAccessor_ok] at computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok computed
    rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ rfl

/-- From PQ, the registry updates succeed under the bounds of the Electra pass.

They are that pass, with the first epoch an activation may take, as before PQ.

They keep the slot, the balances, the effective balances and the consolidation cursor. -/
theorem processRegistryUpdates_total_of_pq {config : Config}
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    (ceiling : Nat)
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state < 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ after, processRegistryUpdates config state = .ok after ∧
      after.slot = state.slot ∧ after.balances = state.balances ∧
      after.validators.data.map (·.effectiveBalance) =
        state.validators.data.map (·.effectiveBalance) ∧
      after.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  let activationEpoch :=
    ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64
  have activationOk :
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok activationEpoch :=
    computeActivationExitEpoch_ok_iff.mpr ⟨by omega, by
      change (_ % 2 ^ 64) = _
      exact Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨after, pass, -, -, -, slot, balances, effective⟩ :=
    foldlM_updateRegistryEntryElectra_total state electra activationEpoch
      (by simp only [gloas, ↓reduceIte]; exact quotient) within summed increment minimum maximum
      ceiling first queued exits room carried
  have cursor : after.earliestConsolidationEpoch = state.earliestConsolidationEpoch :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
        b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => updateRegistryEntryElectra_cursor ok) pass
  refine ⟨after, ?_, slot, balances, effective, cursor⟩
  simp only [processRegistryUpdates, electra, ↓reduceIte, liftAccessor, liftArith, activationOk,
    Except.mapError, bind, Except.bind]
  exact pass

end EthLib.Consensus
