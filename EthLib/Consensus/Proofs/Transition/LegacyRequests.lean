module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# Proofs: from PQ, a withdrawal or consolidation request with a legacy key changes nothing

At consensus-specs 3d396fa7a, `process_withdrawal_request` returns at once on a legacy key.

So does `process_consolidation_request` (`beacon-chain.md:2862–2865`, `:2971–2979`).

Otherwise they look a validator up by the last 36 bytes of the key.

EthLib keeps the Electra rules, which compare the whole 48-byte key.

From PQ each validator holds the request form of its XMSS key there (`Validator.KeysAt`).

A legacy key is not in request form, so it matches no validator.

A key that is not legacy is the request form of its last 36 bytes.

So the two lookups agree, and a request with a legacy key changes nothing.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {state after : BeaconState preset fork}

/-- The request form of an XMSS key is not legacy: its first 12 bytes are the XMSS prefix. -/
theorem isLegacyPubkey_requestPubkey (key : Vector UInt8 36) :
    isLegacyPubkey (requestPubkey key).bytes = false := by
  have prefixLength : XMSS_DEPOSIT_PREFIX.toList.length = 12 := by simp
  have front : (requestPubkey key).bytes.extract 0 12 = XMSS_DEPOSIT_PREFIX := by
    apply Vector.toList_inj.mp
    simp only [requestPubkey, Vector.toList_extract, Vector.toList_append, List.drop_zero]
    exact List.take_left' prefixLength
  simp only [isLegacyPubkey, front, bne_self_eq_false]

/-- A key that is not legacy is the request form of its last 36 bytes, `pubkey[12:]`. -/
theorem requestPubkey_requestXmssPubkey {key : BLSPubkey}
    (current : isLegacyPubkey key.bytes = false) :
    requestPubkey (requestXmssPubkey key.bytes) = key := by
  have front : key.bytes.extract 0 12 = XMSS_DEPOSIT_PREFIX := by
    simp only [isLegacyPubkey, bne, Bool.not_eq_false', beq_iff_eq] at current
    exact current
  obtain ⟨bytes⟩ := key
  have frontList : (bytes.extract 0 12).toList = XMSS_DEPOSIT_PREFIX.toList := by rw [front]
  rw [Vector.toList_extract, List.drop_zero] at frontList
  simp only [requestPubkey, requestXmssPubkey, BLSPubkey.mk.injEq]
  apply Vector.toList_inj.mp
  rw [Vector.toList_append, Vector.toList_extract, ← frontList,
    List.take_of_length_le (l := List.drop 12 bytes.toList) (by simp), Nat.sub_zero]
  exact List.take_append_drop 12 _

/-- From PQ, a validator in request form has a key that is not legacy. -/
theorem Validator.not_legacy_of_keysAt {validator : Validator} (pq : .pq ≤ fork)
    (keys : validator.KeysAt fork) : isLegacyPubkey validator.pubkey.bytes = false := by
  simp only [Validator.KeysAt, pq, ↓reduceIte] at keys
  rw [keys]
  exact isLegacyPubkey_requestPubkey _

/-- From PQ, a legacy key names no validator of a registry in request form. -/
theorem findValidatorByPubkey_legacy (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork) {pubkey : BLSPubkey}
    (legacy : isLegacyPubkey pubkey.bytes = true) : findValidatorByPubkey state pubkey = none := by
  unfold findValidatorByPubkey
  rw [Array.findFinIdx?_eq_none_iff]
  intro validator member same
  rw [beq_iff_eq] at same
  have current := Validator.not_legacy_of_keysAt pq (keys validator member)
  rw [same, legacy] at current
  cases current

/-- From PQ, a key that is not legacy names a validator in request form by its last 36 bytes.

That is the comparison of `XMSSPubkey(pubkey[12:])` with the XMSS keys at 3d396fa7a. -/
theorem Validator.pubkey_beq_of_keysAt {validator : Validator} (pq : .pq ≤ fork)
    (keys : validator.KeysAt fork) {pubkey : BLSPubkey}
    (current : isLegacyPubkey pubkey.bytes = false) :
    (validator.pubkey == pubkey) = (validator.xmssPubkey == requestXmssPubkey pubkey.bytes) := by
  simp only [Validator.KeysAt, pq, ↓reduceIte] at keys
  have form := requestPubkey_requestXmssPubkey current
  rw [keys]
  conv => lhs; rw [← form]
  exact Bool.eq_iff_iff.mpr ⟨fun same => beq_iff_eq.mpr (requestPubkey_injective (beq_iff_eq.mp
    same)), fun same => beq_iff_eq.mpr (congrArg requestPubkey (beq_iff_eq.mp same))⟩

/-- From PQ, a withdrawal request with a legacy key changes nothing (beacon-chain.md:2862–2865).

The registry holds the request form of each XMSS key. -/
theorem processWithdrawalRequest_legacy {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (pq : .pq ≤ fork) (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork)
    (legacy : isLegacyPubkey request.validatorPubkey.bytes = true) :
    processWithdrawalRequest config state electra request = .ok state := by
  unfold processWithdrawalRequest
  simp only [findValidatorByPubkey_legacy pq keys legacy]
  split <;> rfl

/-- From PQ, a consolidation request with a legacy key changes nothing (beacon-chain.md:2971–2979).

The registry holds the request form of each XMSS key.

The rule may still fail while it computes the consolidation churn, before it looks the keys up. -/
theorem processConsolidationRequest_legacy {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (pq : .pq ≤ fork)
    (keys : ∀ validator ∈ state.validators.data, validator.KeysAt fork)
    (legacy : isLegacyPubkey request.sourcePubkey.bytes = true ∨
      isLegacyPubkey request.targetPubkey.bytes = true)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    after = state := by
  unfold processConsolidationRequest at computed
  split at computed
  -- One key for source and target: it is legacy, so it names no validator.
  · rename_i same
    have source : isLegacyPubkey request.sourcePubkey.bytes = true := by
      rcases legacy with legacy | legacy
      · exact legacy
      · rwa [beq_iff_eq.mp same]
    simp only [findValidatorByPubkey_legacy pq keys source] at computed
    exact (Except.ok.inj computed).symm
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    rcases legacy with legacy | legacy <;>
      simp only [findValidatorByPubkey_legacy pq keys legacy] at computed
    all_goals
      repeat' split at computed
      all_goals first | exact (Except.ok.inj computed).symm | cases computed

end EthLib.Consensus
