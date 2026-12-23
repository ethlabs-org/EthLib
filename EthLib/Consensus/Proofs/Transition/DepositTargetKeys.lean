module

public import EthLib.Consensus.Proofs.Transition.RunKeysAt
public import EthLib.Consensus.Transition.Operations

/-!
# Proofs: from Izar, a deposit reaches the validator that the specification picks

From Izar, `apply_pending_deposit` looks a deposit's validator up by its XMSS key.

So does `process_pending_deposits` (izar/beacon-chain.md:2513–2516, :2611–2616, 1880af939).

That key is `compute_deposit_pubkey`, and the lookup compares it with each 40-byte `pubkey`.

EthLib keeps the 48-byte key field, and compares it with the request form of that key.

`depositTargetPosition` makes that comparison.

From Izar each validator record holds the request form of its own XMSS key (`Validator.KeysAt`).

The upgrade to Izar writes it with `IzarUpgrade.record`.

A pending deposit writes it when it appends a validator.

Every later write keeps it (`RegistryKeysAt`, `Run.validators_keysAt`).

The request form names one XMSS key, so the two lookups pick the same index.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Two tests that agree on every element of an array find the same first index. -/
private theorem findIdx?_congr_of_mem {α : Type} {p q : α → Bool} {xs : Array α}
    (same : ∀ x ∈ xs, p x = q x) : xs.findIdx? p = xs.findIdx? q := by
  have pq : ∀ x ∈ xs, p x → q x := fun x member hit => by rw [← same x member]; exact hit
  have qp : ∀ x ∈ xs, q x → p x := fun x member hit => by rw [same x member]; exact hit
  cases found : xs.findIdx? p with
  | none => exact (Array.findIdx?_eq_none_of_findIdx?_eq_none qp found).symm
  | some i =>
    -- Each search finds an index no later than the other's, so the two indices are equal.
    obtain ⟨j, ji, foundQ⟩ := Array.findIdx?_eq_some_le_of_findIdx?_eq_some pq found
    obtain ⟨k, kj, foundP⟩ := Array.findIdx?_eq_some_le_of_findIdx?_eq_some qp foundQ
    rw [found] at foundP
    have ik : i = k := Option.some.inj foundP
    rw [foundQ]
    exact congrArg some (by omega)

/-- **From Izar, a deposit reaches the first validator whose XMSS key is its deposit key.**

The registry must hold each record in request form, as every state of a run does from Izar.

The right side is the lookup of `compute_deposit_pubkey` in the spec (beacon-chain.md:2513–2516).

It finds the first 40-byte key equal to that key. -/
theorem depositTargetPosition_eq_findIdx?_xmssPubkey {fork : Fork}
    {state : BeaconState preset fork} (izar : .izar ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) :
    depositTargetPosition state pubkey withdrawalCredentials =
      state.validators.data.findIdx? (·.xmssPubkey ==
        computeValidatorDepositPubkey pubkey.bytes withdrawalCredentials) := by
  unfold depositTargetPosition validatorDepositRecordPubkey
  simp only [izar, ↓reduceIte]
  apply findIdx?_congr_of_mem
  intro validator member
  show (validator.pubkey ==
      requestPubkey (computeValidatorDepositPubkey pubkey.bytes withdrawalCredentials)) =
    (validator.xmssPubkey == computeValidatorDepositPubkey pubkey.bytes withdrawalCredentials)
  have held := keys validator member
  simp only [Validator.KeysAt, izar, ↓reduceIte] at held
  rw [held.1]
  -- The request form names one XMSS key.
  exact Bool.eq_iff_iff.mpr ⟨fun same => beq_iff_eq.mpr (requestPubkey_injective
    (beq_iff_eq.mp same)), fun same => beq_iff_eq.mpr (congrArg requestPubkey
    (beq_iff_eq.mp same))⟩

/-- On a PQ state of a run from genesis, each validator record stores `XMSS_DEPOSIT_PREFIX ++ key`.

The key is the record's own XMSS key (`Run.validators_keysAt`). -/
theorem Run.pubkey_eq_requestPubkey {g : ForkedBeaconState preset} {fork : Fork}
    {state : BeaconState preset fork} (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork) :
    ∀ validator ∈ state.validators.data, validator.pubkey = requestPubkey validator.xmssPubkey :=
  fun validator member => by
    have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
    have held := run.validators_keysAt genesis pq validator member
    simp only [Validator.KeysAt, izar, ↓reduceIte] at held
    exact held.1

/-- **On a PQ state of a run, a deposit reaches the validator that the specification picks.**

That is the first validator whose XMSS key is the deposit's `compute_deposit_pubkey`. -/
theorem Run.depositTargetPosition_eq_findIdx?_xmssPubkey {g : ForkedBeaconState preset}
    {fork : Fork} {state : BeaconState preset fork} (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) :
    depositTargetPosition state pubkey withdrawalCredentials =
      state.validators.data.findIdx? (·.xmssPubkey ==
        computeValidatorDepositPubkey pubkey.bytes withdrawalCredentials) :=
  EthLib.Consensus.depositTargetPosition_eq_findIdx?_xmssPubkey (state := state)
    (Nat.le_trans (by decide) pq) (run.validators_keysAt genesis pq) pubkey withdrawalCredentials

end EthLib.Consensus
