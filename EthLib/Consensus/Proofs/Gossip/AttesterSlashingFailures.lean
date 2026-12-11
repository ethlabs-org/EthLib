module

public import EthLib.Consensus.Proofs.Gossip.AttesterSlashingOrder

/-!
# Proofs: competing failures of an attester slashing at PQ

From PQ the topic checks the structure of both indexed attestations before the slashable validator
and before any signature. When several checks fail at once, the earliest failing check names it.
-/

-- For each attestation the structure checks run in this order: the indices are nonempty, they are
-- sorted and unique, and the signature has one XMSS signature for each index.
-- The first attestation comes before the second.
--
-- An attestation with no indices never reaches its own check, since the slashing then names no
-- validator in common, and the topic ignores it first.

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {state : BeaconState preset fork}
  {slashing : AttesterSlashing preset fork} {valid1 valid2 : Bool}

/-- With no indices and a wrong signature length, the attestation is rejected for having no indices.

Of the three structure checks, the first one that fails names the reason. -/
theorem indexedAttestationStructure_empty {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork}
    (empty : attestation.attestingIndices.data.toList = [])
    (_length : (attestation.signature.xmss pq).data.size ≠ 0) :
    indexedAttestationStructure pq number attestation =
      .reject s!"indexed attestation {number} has no indices" := by
  simp [indexedAttestationStructure, rejectUnless, ValidationResult.andThen, empty]

/-- With unsorted indices and a wrong signature length, the attestation is rejected for its order. -/
theorem indexedAttestationStructure_unsorted {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork}
    (nonempty : attestation.attestingIndices.data.toList ≠ [])
    (unsorted : attestation.attestingIndices.data.toList ≠
      sortedSet attestation.attestingIndices.data.toList)
    (_length : (attestation.signature.xmss pq).data.size ≠
      attestation.attestingIndices.data.toList.length * XMSS_SIGNATURE_SIZE.toNat) :
    indexedAttestationStructure pq number attestation =
      .reject s!"indexed attestation {number} indices are not sorted and unique" := by
  simp [indexedAttestationStructure, rejectUnless, ValidationResult.andThen, nonempty, unsorted]

/-- With sorted indices and a wrong signature length, the attestation is rejected for its length. -/
theorem indexedAttestationStructure_length {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork}
    (nonempty : attestation.attestingIndices.data.toList ≠ [])
    (sorted : attestation.attestingIndices.data.toList =
      sortedSet attestation.attestingIndices.data.toList)
    (length : (attestation.signature.xmss pq).data.size ≠
      attestation.attestingIndices.data.toList.length * XMSS_SIGNATURE_SIZE.toNat) :
    indexedAttestationStructure pq number attestation =
      .reject s!"indexed attestation {number} has the wrong signature length" := by
  simp only [Array.length_toList] at length
  simp [indexedAttestationStructure, rejectUnless, ValidationResult.andThen, nonempty, ← sorted,
    length]

section Chain

variable (pq : Fork.pq ≤ fork) (head : store.headState config = .ok state)
  (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
    .ok valid1)
  (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
    .ok valid2)
  (fits : attesterSlashingSignaturesFit slashing = true)
  (fresh : ∃ index ∈ slashableIndices slashing, index ∉ seen.attesterSlashingIndices)
  (data : isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
  (range1 : indicesInRange state slashing.attestation1 = true)
  (range2 : indicesInRange state slashing.attestation2 = true)

include pq head attestation1 attestation2 fits fresh data range1 range2

/-- A structure failure of the first attestation is the reason, whatever follows.

The slashable validator may be missing, and the signatures may be invalid: the structure comes first.
-/
theorem validateAttesterSlashing_structure_first {reason : String}
    (bad1 : indexedAttestationStructure pq 1 slashing.attestation1 = .reject reason) :
    validateAttesterSlashing config checks seen store slashing = .ok (.reject reason) := by
  have freshAny : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
      true := by
    obtain ⟨index, mem, unseen⟩ := fresh
    simpa [seenKeys_contains_eq_false] using ⟨index, mem, unseen⟩
  rw [validateAttesterSlashing_eq head attestation1 attestation2]
  simp [pq, fits, freshAny, data, range1, range2, bad1, ValidationResult.andThen, rejectUnless,
    ignoreUnless]

/-- A structure failure of the second attestation is the reason when the first one is well formed.

The slashable validator may be missing, and the signatures may be invalid: the structure comes first.
-/
theorem validateAttesterSlashing_structure_second {reason : String}
    (good1 : indexedAttestationStructure pq 1 slashing.attestation1 = .accept)
    (bad2 : indexedAttestationStructure pq 2 slashing.attestation2 = .reject reason) :
    validateAttesterSlashing config checks seen store slashing = .ok (.reject reason) := by
  have freshAny : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
      true := by
    obtain ⟨index, mem, unseen⟩ := fresh
    simpa [seenKeys_contains_eq_false] using ⟨index, mem, unseen⟩
  rw [validateAttesterSlashing_eq head attestation1 attestation2]
  simp [pq, fits, freshAny, data, range1, range2, good1, bad2, ValidationResult.andThen,
    rejectUnless, ignoreUnless]

/-- When both attestations fail their structure, the first one names the reason. -/
theorem validateAttesterSlashing_structure_both {reason1 reason2 : String}
    (bad1 : indexedAttestationStructure pq 1 slashing.attestation1 = .reject reason1)
    (_bad2 : indexedAttestationStructure pq 2 slashing.attestation2 = .reject reason2) :
    validateAttesterSlashing config checks seen store slashing = .ok (.reject reason1) :=
  validateAttesterSlashing_structure_first pq head attestation1 attestation2 fits fresh data
    range1 range2 bad1

end Chain

/-- An index out of range in the second attestation is the reason, before any structure failure.

Spec: `validate_attester_slashing_gossip` in `specs/_features/pq/p2p-interface.md`, consensus-specs
`3d396fa7a`, checks both ranges before the structure of either attestation. -/
theorem validateAttesterSlashing_range2_before_structure {reason : String}
    (pq : Fork.pq ≤ fork) (head : store.headState config = .ok state)
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2)
    (fits : attesterSlashingSignaturesFit slashing = true)
    (fresh : ∃ index ∈ slashableIndices slashing, index ∉ seen.attesterSlashingIndices)
    (data : isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (range1 : indicesInRange state slashing.attestation1 = true)
    (range2 : indicesInRange state slashing.attestation2 = false)
    (_bad1 : indexedAttestationStructure pq 1 slashing.attestation1 = .reject reason) :
    validateAttesterSlashing config checks seen store slashing =
      .ok (.reject "validator index out of range in indexed attestation 2") := by
  have freshAny : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
      true := by
    obtain ⟨index, mem, unseen⟩ := fresh
    simpa [seenKeys_contains_eq_false] using ⟨index, mem, unseen⟩
  rw [validateAttesterSlashing_eq head attestation1 attestation2]
  simp [pq, fits, freshAny, data, range1, range2, ValidationResult.andThen, rejectUnless,
    ignoreUnless]

/-- An attestation with no indices makes the topic ignore the slashing: no validator is in common.

So the reject for no indices is never the outcome of the topic, whatever the other attestation holds.
-/
theorem validateAttesterSlashing_of_empty
    (fits : attesterSlashingSignaturesFit slashing = true)
    (empty : slashing.attestation1.attestingIndices.data.toList = [] ∨
      slashing.attestation2.attestingIndices.data.toList = []) :
    validateAttesterSlashing config checks seen store slashing =
      .ok (.ignore "all attester slashing indices already seen") := by
  refine validateAttesterSlashing_of_seen (fun _ => fits) fun index mem => ?_
  have inBoth : index ∈ slashing.attestation1.attestingIndices.data.toList ∧
      index ∈ slashing.attestation2.attestingIndices.data.toList := by
    simp only [slashableIndices, List.mem_eraseDups, List.mem_filter, List.contains_iff_mem] at mem
    exact mem
  rcases empty with empty | empty <;> simp [empty] at inBoth

end EthLib.Consensus
