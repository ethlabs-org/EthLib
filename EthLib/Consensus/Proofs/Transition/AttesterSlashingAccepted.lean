module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.Block

/-!
# Proofs: when a block accepts an attester slashing of one validator

An attester slashing carries two indexed attestations.

Here each names one validator only, by the same index, so each carries the signature of that key.

A state checks that the two data are slashable votes, and that both signatures verify there.

The validator must also be slashable at the epoch of the state.

Each signature verifies in the attester domain that the state reads at the target epoch of its data.

Then the state accepts the slashing exactly when it can slash the validator.

That last step can fail for reasons outside the slashing, such as checked arithmetic.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- A signature of one validator verifies on an attestation data in the domain that a state reads.

The domain is the attester domain at the target epoch of the data.

Before PQ it is one BLS signature by the key `key`.

From PQ it is one XMSS signature of `XMSS_SIGNATURE_SIZE` bytes and nothing else.

Its key is the one that the state registers for `index`. -/
def SignsAttestationAt (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (index : ValidatorIndex) (key : Cryptography.Bls.BLSPubkey)
    (data : AttestationData) (signature : AttestationSignature preset fork) : Prop :=
  ∃ domain root,
    getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      if pq : .pq ≤ fork then
        ∃ size : (signature.xmss pq).data.size = XMSS_SIGNATURE_SIZE.toNat,
          checks.xmssVerify (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index) root
            (Vector.ofFn fun j => (signature.xmss pq).data[j.val]'
              (Nat.lt_of_lt_of_eq j.isLt size.symm)) = true
      else
        checks.fastAggregateVerify #[key] (packBytes root)
          (signature.bls (Nat.lt_of_not_le pq)) = true

/-- The set of one index is that index alone. -/
private theorem sortedSet_singleton (index : ValidatorIndex) : sortedSet [index] = [index] := by
  simp [sortedSet, keepNew]

/-- An indexed attestation of one validator, signed by it, is valid.

From Gloas the limit of attesters must be at least one. -/
private theorem isValidIndexedAttestation_single {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (single : attestation.attestingIndices.data.toList = [index])
    (bounded : .glamsterdam ≤ fork → 1 ≤ maxAttesters preset fork)
    (found : getValidator state index = .ok validator)
    (signs : SignsAttestationAt config checks state index validator.pubkey attestation.data
      attestation.signature) :
    isValidIndexedAttestation config checks state attestation = .ok true := by
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signs
  have passes : ¬ ([index] = [] ∨ [index] ≠ sortedSet [index] ∨
      (.glamsterdam ≤ fork ∧ maxAttesters preset fork < [index].length)) := by
    rw [sortedSet_singleton]
    rintro (empty | unsorted | ⟨gloas, over⟩)
    · exact List.cons_ne_nil _ _ empty
    · exact unsorted rfl
    · exact Nat.not_lt_of_ge (bounded gloas) over
  simp only [isValidIndexedAttestation, single]
  rw [ite_eq_right passes]
  by_cases pq : .pq ≤ fork
  · -- From PQ: one signature of `XMSS_SIGNATURE_SIZE` bytes, for the one index, verifies.
    simp only [pq, ↓reduceDIte] at verifies
    obtain ⟨size, verifies⟩ := verifies
    have length : attestation.attestingIndices.data.size = 1 := by
      simpa using congrArg List.length single
    simp [pq, size, domained, rooted, liftAccessor, liftSsz, Except.mapError, bind, Except.bind,
      pure, Except.pure, List.finRange]
    -- The one position is the first, so the signature is the whole of the bytes.
    intro position
    have first : position.val = 0 := by have := position.isLt; omega
    simpa only [first, Nat.zero_mul, Nat.zero_add] using verifies
  · -- Before PQ: the key of the one index, the domain and the signing root read as needed.
    simp only [pq, ↓reduceDIte] at verifies
    simp [pq, Array.mapM_eq_mapM_toList, found, domained, rooted, verifies, liftAccessor, liftSsz,
      Except.mapError, bind, Except.bind, pure, Except.pure, List.mapM_cons, Functor.map,
      Except.map]

/-- An attester slashing of one validator by its two signatures does what slashing it does.

The conditions are these:

- Each attestation names the validator alone, and the two data are a double or surround vote.
- Each signature verifies in the attester domain that the state reads at its target epoch.
  Before PQ it is by the validator's key, and from PQ by the XMSS key registered for its index.
- The validator is slashable at the epoch of the state.
  It is active, not slashed and not yet withdrawable.
- From Gloas, the limit of attesters of an indexed attestation is at least one.

Then the state accepts the slashing exactly when it can slash the validator.

Both then give the same result. -/
theorem processAttesterSlashing_eq_slashValidator_of_single {config : Config}
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    {index : ValidatorIndex} {validator : Validator}
    -- The first attestation names the validator alone, so it carries the signature of that key.
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    -- The second attestation names the validator alone too.
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    -- The two data are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (found : getValidator state index = .ok validator)
    -- The validator is slashable at the epoch of the state.
    --
    -- So it is not slashed, it is activated, and it is not yet withdrawable.
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    -- The first signature verifies in the attester domain that the state reads at its target epoch.
    (signedFirst : SignsAttestationAt config checks state index validator.pubkey
      slashing.attestation1.data slashing.attestation1.signature)
    -- The second signature verifies in the same way, at the target epoch of its own data.
    (signedSecond : SignsAttestationAt config checks state index validator.pubkey
      slashing.attestation2.data slashing.attestation2.signature)
    -- From Gloas, the limit of attesters of an indexed attestation is at least one.
    (bounded : .glamsterdam ≤ fork → 1 ≤ maxAttesters preset fork) :
    processAttesterSlashing config checks state slashing =
      liftAccessor (slashValidator config state index) := by
  have valid1 := isValidIndexedAttestation_single first bounded found signedFirst
  have valid2 := isValidIndexedAttestation_single second bounded found signedSecond
  -- The validators in both attestations are the one index.
  have indices : slashingIndices slashing = [index] := by
    simp [slashingIndices, first, second, sortedSet_singleton]
  -- The one step of the slashing is the slashing of the validator, which succeeds or fails.
  cases slashes : slashValidator config state index with
  | error fault =>
    have folded : [index].foldlM (slashIfSlashable config) (state, false) =
        .error (.accessor fault) := by
      simp [slashIfSlashable, found, slashable, slashes, liftAccessor, Except.mapError, bind,
        Except.bind]
    simp [processAttesterSlashing, conflict, valid1, valid2, indices, folded, ensure, bind,
      Except.bind, liftAccessor, Except.mapError]
  | ok slashed =>
    have folded : [index].foldlM (slashIfSlashable config) (state, false) =
        .ok (slashed, true) := by
      simp [slashIfSlashable, found, slashable, slashes, liftAccessor, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    simp [processAttesterSlashing, conflict, valid1, valid2, indices, folded, ensure, bind,
      Except.bind, pure, Except.pure, liftAccessor, Except.mapError]

end EthLib.Consensus
