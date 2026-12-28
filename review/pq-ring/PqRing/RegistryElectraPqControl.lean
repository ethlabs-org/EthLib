import PqRing.DrawSyncControl
import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra

/-!
# The Electra registry totality needs its PQ bound

This is the control for the premise `fork < .pq` of `processRegistryUpdates_total_of_electra`.

It is written for pq-orbit-swarm task 358.

It uses one constructed PQ state `ejecting` on the mainnet preset, at slot 0.

Its one validator is active with 16 ETH, at `EJECTION_BALANCE`, so the registry stage ejects it.

Its stored attesting sets all carry epoch 7, so the attesting set of epoch 0 is not held.

- `ejecting_fails`: under the mainnet configuration the registry stage at `ejecting` is an error.
  The ejection reads the exit churn, which reads the attesting set of the current epoch.
- `old_statement_false`: the theorem without `fork < .pq` is false.
  Every other premise holds at `ejecting`, with the ceiling 5.
  So `fork < .pq` does not restate another premise: it stands for the attesting-set premises.
-/

namespace EthLib.Consensus.RegistryElectraPqControl

open Base DrawSyncControl

/-- An active validator with 16 ETH, which the registry stage ejects. -/
def ejected : Validator :=
  { pubkey := ⟨Vector.replicate 48 7⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := 16 * 10 ^ 9
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- A state at slot 0 with the validator `ejected`, and attesting sets that all carry epoch 7.

Its other fields are empty or zero. -/
noncomputable def ejecting : BeaconState Preset.mainnet .pq :=
  { anyState Preset.mainnet .pq (by decide) with
    slot := 0
    validators := .ofData #[ejected] rfl
    balances := ⟨#[16 * 10 ^ 9], rfl⟩
    attestingSets := fun _ => Vector.replicate _ (AttestingSet.empty 7) }

/-- Under the mainnet configuration the registry stage at `ejecting` is an error. -/
theorem ejecting_fails : ∀ after, processRegistryUpdates Config.mainnet ejecting ≠ .ok after := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is an error.
  have h : (match processRegistryUpdates Config.mainnet ejecting with
      | .ok _ => false | .error _ => true) = true := by
    decide +kernel
  intro after ok
  rw [ok] at h
  exact Bool.false_ne_true h

#print axioms ejecting_fails

/-- `processRegistryUpdates_total_of_electra` without `fork < .pq`, at PQ and on mainnet, is false.

Only its success conclusion is kept, which the full conclusion implies. -/
theorem old_statement_false :
    ¬ ∀ (state : BeaconState Preset.mainnet .pq) (electra : .pectra ≤ Fork.pq),
      (if .glamsterdam ≤ Fork.pq then Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS
        else Config.mainnet.CHURN_LIMIT_QUOTIENT) ≠ 0 →
      state.RegistryWithinLimit → effectiveBalanceSum state < 2 ^ 64 →
      0 < Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT →
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT ≤
        Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA →
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT ≤
        Config.mainnet.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT →
      ∀ ceiling : Nat,
      (getCurrentEpoch state).toNat + 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling →
      (state.earliestExitEpoch electra).toNat ≤ ceiling →
      (∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
        validator.exitEpoch.toNat ≤ ceiling) →
      ceiling + exitCost Preset.mainnet state +
        Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1 →
      (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling Config.mainnet state <
        2 ^ 64 →
      ∃ after, processRegistryUpdates Config.mainnet state = .ok after := by
  intro old
  have data : ejecting.validators.data = #[ejected] := rfl
  obtain ⟨after, ok⟩ := old ejecting (by decide) (by decide)
    (by unfold BeaconState.RegistryWithinLimit; decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) 5 (by decide) (by decide)
    (fun validator member => by simp [data] at member; subst member; decide)
    (by decide +kernel) (by decide +kernel)
  exact ejecting_fails after ok

#print axioms old_statement_false

end EthLib.Consensus.RegistryElectraPqControl
