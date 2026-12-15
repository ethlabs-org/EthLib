import EthLib.Consensus.Proofs.DirectSafety.CountPath
import EthLib.Consensus.Transition.Genesis

/-!
# The active count needs distinct keys only among the active validators

This is the control for the PQ-FORK entry on `CountPath`'s key premise.

It is written for pq-orbit-swarm task 360.

It uses one constructed Phase 0 state `s0` on the minimal preset, at slot 0, with three validators.

Validator 0 is active and holds key `A`.

Validators 1 and 2 are not activated, and both hold key `B`.

- `registry_collides`: the keys of `s0`'s registry are not distinct.
  So a premise that asks for distinct keys in the whole registry fails at `s0`.
- `active_keys_distinct`: the keys of the validators active at `s0` are distinct.
- `activeCount_le`: `activeCount_le_activeKeys_card` applies at `s0`.
-/

namespace EthLib.Consensus.CountPathKeysControl

open Base DirectSafety Apriori Apriori.Internal

/-- Key `A`, of the active validator. -/
def keyA : Cryptography.Bls.BLSPubkey := ⟨Vector.replicate 48 1⟩

/-- Key `B`, of both validators that are not activated. -/
def keyB : Cryptography.Bls.BLSPubkey := ⟨Vector.replicate 48 2⟩

/-- A validator with 32 ETH, the key and the activation epoch given, that has not exited. -/
def validator (key : Cryptography.Bls.BLSPubkey) (activation : Epoch) : Validator where
  pubkey := key
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := 32 * 10 ^ 9
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := activation
  exitEpoch := FAR_FUTURE_EPOCH
  withdrawableEpoch := FAR_FUTURE_EPOCH
  xmssPubkey := Vector.replicate 40 0
  vrfRoot := Vector.replicate 40 0
  sweepThreshold := 0

/-- A Phase 0 state on the minimal preset at slot 0.

Validator 0 is active from epoch 0, and validators 1 and 2 are not activated. -/
def s0 : BeaconState Preset.minimal .phase0 :=
  { emptyGenesisState Config.minimal (by decide) 0 (Vector.replicate 32 0) 3
      (Vector.replicate 32 0) with
    validators := .ofData #[validator keyA 0, validator keyB FAR_FUTURE_EPOCH,
      validator keyB FAR_FUTURE_EPOCH] fun _ => by decide
    balances := ⟨#[32 * 10 ^ 9, 32 * 10 ^ 9, 32 * 10 ^ 9], fun _ => by decide⟩ }

/-- Only validator 0 is active at `s0`. -/
theorem active_eq : getActiveValidatorIndices s0 (getCurrentEpoch s0) = [0] := by
  decide +kernel

/-- Validators 1 and 2 share key `B`, so the keys of the registry are not distinct. -/
theorem registry_collides : ¬ PubkeysDistinct s0 := by
  unfold PubkeysDistinct validatorKeys
  decide +kernel

#print axioms registry_collides

/-- The one active validator holds its own key, so the active keys are distinct.

Only index 0 is active, so two active indices are both 0. -/
theorem active_keys_distinct : ActiveKeysDistinct s0 := by
  intro i iActive j jActive _
  rw [active_eq, List.mem_singleton] at iActive jActive
  rw [iActive, jActive]

/-- The active index 0 is a position of the registry of three validators. -/
theorem active_inside : ∀ i ∈ getActiveValidatorIndices s0 (getCurrentEpoch s0),
    i.toNat < s0.validators.data.size := by
  intro i iActive
  rw [active_eq, List.mem_singleton] at iActive
  subst iActive
  exact (by decide : (0 : Nat) < 3)

/-- At `s0` the active count is at most the number of active keys. -/
theorem activeCount_le : activeCount s0 ≤ (activeKeys s0).card :=
  activeCount_le_activeKeys_card (by rw [active_eq]; decide) active_inside active_keys_distinct

#print axioms activeCount_le

end EthLib.Consensus.CountPathKeysControl
