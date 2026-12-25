module

public import EthLib.Consensus.Proofs.Gossip.AttesterSlashingOrder

/-!
# Proofs: competing failures of an attester slashing at PQ

From PQ the topic checks the structure of both attestations before the slashable validator.

When several checks fail at once, the earliest one names the reason.

Each topic outcome here needs a topic that takes attester slashings at the time.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {state : BeaconState preset fork}
  {slashing : AttesterSlashing preset fork} {currentTimeMs : UInt64}

/-- With no indices and a wrong number of signatures, the attestation is rejected for no indices.

Of the three structure checks, the first one that fails names the reason. -/
theorem indexedAttestationStructure_empty {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork}
    (empty : attestation.attestingIndices.data.toList = [])
    (_length : (attestation.signature.xmss pq).data.size ≠ 0) :
    indexedAttestationStructure pq number attestation =
      .reject s!"indexed attestation {number} has no indices" := by
  simp [indexedAttestationStructure, rejectUnless, ValidationResult.andThen, empty]

/-- With unsorted indices and a wrong number of signatures, it is rejected for its order. -/
theorem indexedAttestationStructure_unsorted {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork}
    (nonempty : attestation.attestingIndices.data.toList ≠ [])
    (unsorted : attestation.attestingIndices.data.toList ≠
      sortedSet attestation.attestingIndices.data.toList)
    (_length : (attestation.signature.xmss pq).data.size ≠
      attestation.attestingIndices.data.toList.length) :
    indexedAttestationStructure pq number attestation =
      .reject s!"indexed attestation {number} indices are not sorted and unique" := by
  simp [indexedAttestationStructure, rejectUnless, ValidationResult.andThen, nonempty, unsorted]

/-- With sorted indices and a wrong number of signatures, the attestation is rejected for it. -/
theorem indexedAttestationStructure_length {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork}
    (nonempty : attestation.attestingIndices.data.toList ≠ [])
    (sorted : attestation.attestingIndices.data.toList =
      sortedSet attestation.attestingIndices.data.toList)
    (length : (attestation.signature.xmss pq).data.size ≠
      attestation.attestingIndices.data.toList.length) :
    indexedAttestationStructure pq number attestation =
      .reject s!"indexed attestation {number} has the wrong number of signatures" := by
  simp only [Array.length_toList] at length
  simp [indexedAttestationStructure, rejectUnless, ValidationResult.andThen, nonempty, ← sorted,
    length]

section Chain

variable (pq : Fork.pq ≤ fork)
  (opened : attesterSlashingsOpen config store currentTimeMs = .ok true)
  (head : store.getHeadState config = .ok state)
  (fits : attesterSlashingSignaturesFit slashing = true)
  (fresh : ∃ index ∈ slashableIndices slashing, index ∉ seen.attesterSlashingIndices)
  (data : isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
  (range1 : indicesInRange state slashing.attestation1 = true)
  (range2 : indicesInRange state slashing.attestation2 = true)

include pq opened head fits fresh data range1 range2

/-- A structure failure of the first attestation is the reason, whatever follows.

The slashable validator may be missing and the signatures invalid: the structure comes first.
-/
theorem validateAttesterSlashing_structure_first {reason : String}
    (bad1 : indexedAttestationStructure pq 1 slashing.attestation1 = .reject reason) :
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.reject reason) := by
  have freshAny : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
      true := by
    obtain ⟨index, mem, unseen⟩ := fresh
    simpa [seenKeys_contains_eq_false] using ⟨index, mem, unseen⟩
  simp [validateAttesterSlashing, bind, Except.bind, pure, Except.pure, opened, head, pq, fits,
    freshAny, data, range1, range2, bad1, ValidationResult.andThenM, rejectUnless,
    ignoreUnless]

/-- A structure failure of the second attestation is the reason when the first one is well formed.

The slashable validator may be missing and the signatures invalid: the structure comes first.
-/
theorem validateAttesterSlashing_structure_second {reason : String}
    (good1 : indexedAttestationStructure pq 1 slashing.attestation1 = .accept)
    (bad2 : indexedAttestationStructure pq 2 slashing.attestation2 = .reject reason) :
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.reject reason) := by
  have freshAny : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
      true := by
    obtain ⟨index, mem, unseen⟩ := fresh
    simpa [seenKeys_contains_eq_false] using ⟨index, mem, unseen⟩
  simp [validateAttesterSlashing, bind, Except.bind, pure, Except.pure, opened, head, pq, fits,
    freshAny, data, range1, range2, good1, bad2, ValidationResult.andThenM, rejectUnless,
    ignoreUnless]

/-- When both attestations fail their structure, the first one names the reason. -/
theorem validateAttesterSlashing_structure_both {reason1 reason2 : String}
    (bad1 : indexedAttestationStructure pq 1 slashing.attestation1 = .reject reason1)
    (_bad2 : indexedAttestationStructure pq 2 slashing.attestation2 = .reject reason2) :
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.reject reason1) :=
  validateAttesterSlashing_structure_first pq opened head fits fresh data range1 range2 bad1

end Chain

/-- An index out of range in the second attestation is the reason, before any structure failure.

Spec: `validate_attester_slashing_gossip`, `specs/_features/pq/p2p-interface.md`, at `3d396fa7a`. -/
theorem validateAttesterSlashing_range2_before_structure {reason : String}
    -- The fork is PQ or later.
    (pq : Fork.pq ≤ fork)
    -- The topic takes attester slashings at this time.
    (opened : attesterSlashingsOpen config store currentTimeMs = .ok true)
    -- The head state of the store is `state`.
    (head : store.getHeadState config = .ok state)
    -- The slashing has at most the signatures that a block carries.
    (fits : attesterSlashingSignaturesFit slashing = true)
    -- Some validator that both attestations name was not seen in a slashing before.
    (fresh : ∃ index ∈ slashableIndices slashing, index ∉ seen.attesterSlashingIndices)
    -- The two attestation data are slashable.
    (data : isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- Every index of the first attestation names a validator of the state.
    (range1 : indicesInRange state slashing.attestation1 = true)
    -- Some index of the second attestation names no validator of the state.
    (range2 : indicesInRange state slashing.attestation2 = false)
    -- The structure checks reject the first attestation.
    (_bad1 : indexedAttestationStructure pq 1 slashing.attestation1 = .reject reason) :
    -- The slashing is rejected for the index out of range in the second attestation.
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.reject "validator index out of range in indexed attestation 2") := by
  have freshAny : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
      true := by
    obtain ⟨index, mem, unseen⟩ := fresh
    simpa [seenKeys_contains_eq_false] using ⟨index, mem, unseen⟩
  simp [validateAttesterSlashing, bind, Except.bind, pure, Except.pure, opened, head, pq, fits,
    freshAny, data, range1, range2, ValidationResult.andThenM, rejectUnless,
    ignoreUnless]

/-- An attestation with no indices makes the topic ignore the slashing: no validator is in common.

This holds when the combined signature count fits. Otherwise the topic rejects for it first.

So the reject for no indices is never the outcome of the topic, whatever the other one holds.
-/
theorem validateAttesterSlashing_of_empty
    (opened : attesterSlashingsOpen config store currentTimeMs = .ok true)
    (fits : attesterSlashingSignaturesFit slashing = true)
    (empty : slashing.attestation1.attestingIndices.data.toList = [] ∨
      slashing.attestation2.attestingIndices.data.toList = []) :
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.ignore "all attester slashing indices already seen") := by
  refine validateAttesterSlashing_of_seen opened (fun _ => fits) fun index mem => ?_
  have inBoth : index ∈ slashing.attestation1.attestingIndices.data.toList ∧
      index ∈ slashing.attestation2.attestingIndices.data.toList := by
    simp only [slashableIndices, List.mem_eraseDups, List.mem_filter, List.contains_iff_mem] at mem
    exact mem
  rcases empty with empty | empty <;> simp [empty] at inBoth

end EthLib.Consensus
