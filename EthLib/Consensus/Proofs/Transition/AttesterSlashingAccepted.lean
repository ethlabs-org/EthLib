module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.Block
import EthLib.Consensus.Proofs.Accessors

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

Before Izar it is one BLS signature by the key `key`.

At Izar there is no signature, so it holds at once.

From PQ it is a list of one XMSS signature and nothing else.

Its key is the one that the state registers for `index`. -/
def SignsAttestationAt (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (index : ValidatorIndex) (key : Cryptography.Bls.BLSPubkey)
    (data : AttestationData) (signature : AttestationSignature preset fork) : Prop :=
  ∃ domain root,
    getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      if pq : .pq ≤ fork then
        ∃ xmss : XMSSSignature, (signature.xmss pq).data = #[xmss] ∧
          checks.xmssVerify (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index)
            (pqSigningMessage root) xmss = true
      else if izar : .izar ≤ fork then True
      else
        checks.fastAggregateVerify #[key] (packBytes root)
          (signature.bls (Nat.lt_of_not_le izar)) = true

/-- The set of one index is that index alone. -/
private theorem sortedSet_singleton (index : ValidatorIndex) : sortedSet [index] = [index] := by
  simp [sortedSet_eq, keepNew]

/-- An indexed attestation of one validator, signed by it, is valid.

The type of the indices bounds their count, so `_bounded` is not read. -/
private theorem isValidIndexedAttestation_single {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (single : attestation.attestingIndices.data.toList = [index])
    (_bounded : .glamsterdam ≤ fork → 1 ≤ maxAttesters preset fork)
    (found : getValidator state index = .ok validator)
    (signs : SignsAttestationAt config checks state index validator.pubkey attestation.data
      attestation.signature) :
    isValidIndexedAttestation config checks state attestation = .ok true := by
  obtain ⟨domain, root, domained, rooted, verifies⟩ := signs
  have passes : ¬ ([index] = [] ∨ [index] ≠ sortedSet [index]) := by
    rw [sortedSet_singleton]
    rintro (empty | unsorted)
    · exact List.cons_ne_nil _ _ empty
    · exact unsorted rfl
  simp only [isValidIndexedAttestation, single]
  rw [ite_eq_right passes]
  by_cases pq : .pq ≤ fork
  · -- From PQ: the list of one signature, for the one index, verifies.
    simp only [pq, ↓reduceDIte] at verifies
    obtain ⟨xmss, listed, verifies⟩ := verifies
    -- The index names a validator, so the check reads the registered key of that validator.
    have key : getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index =
        validator.xmssPubkey := by
      unfold getValidator at found
      unfold getValidatorXmssPubkey
      split at found <;> simp_all
    rw [key] at verifies
    simp [pq, listed, domained, rooted, found, verifies, liftAccessor, liftSsz, Except.mapError,
      bind, Except.bind, pure, Except.pure]
    -- Each entry of the list passes.
    induction List.finRange attestation.attestingIndices.data.size with
    | nil => simp [pure, Except.pure]
    | cons _ _ ih => exact List.allM_cons.trans ih
  by_cases izar : .izar ≤ fork
  · -- At Izar: the one index names a validator, and no signature is read.
    have inside : index.toNat < state.validators.data.size := by
      unfold getValidator at found
      cases h : state.validators.data[index.toNat]? with
      | none => simp [h] at found
      | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
    simp [pq, izar, inside, pure, Except.pure]
  · -- Before Izar: the key of the one index, the domain and the signing root read as needed.
    simp only [pq, izar, ↓reduceDIte] at verifies
    simp [pq, izar, Array.mapM_eq_mapM_toList, found, domained, rooted, verifies, liftAccessor,
      liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure, List.mapM_cons, Functor.map,
      Except.map]

/-- An attester slashing of one validator by its two signatures does what slashing it does.

The conditions are these:

- Each attestation names the validator alone, and the two data are a double or surround vote.
- Each signature verifies in the attester domain that the state reads at its target epoch.
  Before Izar it is by the validator's key, and at Izar there is none.
  From PQ it is by the XMSS key registered for its index.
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
