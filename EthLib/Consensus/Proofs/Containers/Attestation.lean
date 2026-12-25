module

public import EthLib.Consensus.Containers.Attestation
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Serialization.Proofs.Ssz.Typed.Choice
public import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind
public import EthLib.Serialization.Proofs.Ssz.Typed.Since
public import EthLib.Serialization.Proofs.Ssz.Type.Legality

/-!
# Proofs: the attestation containers are lawful at every fork

Each container has distinct field names at every fork, and converts to and from its fields.

So its bytes decode back to it, at every fork.

The upgrade of each container to Gloas keeps all its contents, so it loses nothing.

An indexed attestation carries to any fork whose bound fits its indices.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Before Electra, an attestation covers at most the validators of one committee, as at Phase 0. -/
theorem maxAttesters_of_lt (before : fork < .pectra) :
    maxAttesters preset fork = preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
  simp [maxAttesters, show ¬Fork.pectra ≤ fork from Nat.not_le.mpr before]

/-- From Electra, an attestation covers at most the validators of all committees of a slot. -/
theorem maxAttesters_of_le (after : .pectra ≤ fork) :
    maxAttesters preset fork =
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat := by
  simp [maxAttesters, after]

/-- The bound on the attesters does not shrink from one fork to a later one.

Assume the preset allows at least one committee per slot. -/
theorem maxAttesters_mono {post : Fork} (later : fork ≤ post)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT) :
    maxAttesters preset fork ≤ maxAttesters preset post := by
  have positive : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat :=
    UInt64.lt_iff_toNat_lt.mp committeesPositive
  by_cases electra : Fork.pectra ≤ fork
  · rw [maxAttesters_of_le electra, maxAttesters_of_le (Nat.le_trans electra later)]
    exact Nat.le_refl _
  · rw [maxAttesters_of_lt (Nat.lt_of_not_le electra)]
    by_cases electraPost : Fork.pectra ≤ post
    · rw [maxAttesters_of_le electraPost]
      exact Nat.le_mul_of_pos_right _ positive
    · rw [maxAttesters_of_lt (Nat.lt_of_not_le electraPost)]
      exact Nat.le_refl _

/-- The field names of an attestation are distinct at every fork. -/
theorem Attestation.names_nodup : (Attestation.names fork).Nodup := by
  by_cases signed : AttestationSigned fork <;>
    by_cases electra : Fork.pectra ≤ fork <;>
    simp [Attestation.names, sinceNames, signed, electra]

-- Before Izar the signature is a BLS signature, and from PQ a byte list; both are lawful.
instance : LawfulSszType (AttestationSignatureValue preset fork) :=
  inferInstanceAs (LawfulSszType (if .pq ≤ fork then _ else _))

-- The signature is a field only where it is present (`AttestationSigned`), in front of others.
instance {β : Type} [SszFields β] [LawfulSszFields β] :
    LawfulSszFields (AttestationSignature preset fork × β) :=
  lawful_presentFieldsProd (AttestationSigned fork) (AttestationSignatureValue preset fork) β

-- The signature is a field only where it is present, as the last field.
instance : LawfulSszFields (AttestationSignature preset fork) :=
  lawful_presentFields (AttestationSigned fork) (AttestationSignatureValue preset fork)

-- The bit vector of committees needs at least one committee in a slot.
--
-- From Gloas the progressive layout holds every present field, so it is lawful too.
instance [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] :
    LawfulSszType (Attestation preset fork) :=
  .forkContainer
    (fun gloas => by
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
      by_cases signed : AttestationSigned fork <;>
        exact ⟨by simp [Attestation.activeFields, signed], by
          simp [Attestation.activeFields, signed, maxActiveFields], by
          simp [Attestation.activeFields, SszFields.descs, electra, signed]⟩)
    ⟨by
      by_cases signed : AttestationSigned fork <;> by_cases electra : Fork.pectra ≤ fork <;>
        simp [Attestation.names, sinceNames, SszFields.descs, electra, signed],
     by simp [Attestation.names],
     Attestation.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

-- From Gloas the progressive layout holds every present field, so it is lawful too.
instance : LawfulSszType (IndexedAttestation preset fork) :=
  .forkContainer
    (fun _ => by
      by_cases signed : AttestationSigned fork <;>
        exact ⟨by simp [IndexedAttestation.activeFields, signed], by
          simp [IndexedAttestation.activeFields, signed, maxActiveFields], by
          simp [IndexedAttestation.activeFields, SszFields.descs, signed]⟩)
    ⟨by by_cases signed : AttestationSigned fork <;>
        simp [SszFields.descs, signed],
     by simp, by by_cases signed : AttestationSigned fork <;> simp [signed]⟩
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (AttesterSlashing preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] :
    LawfulSszType (AggregateAndProof preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat] :
    LawfulSszType (SignedAggregateAndProof preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType SingleAttestation := .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType SingleAttestationPq :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- The upgrade of an attestation to Gloas keeps its bits, data, signature and committee bits. -/
theorem Attestation.upgradeToGloas_spec (pre : Attestation preset .fusaka) :
    pre.upgradeToGloas.aggregationBits.bits = pre.aggregationBits.bits ∧
      pre.upgradeToGloas.data = pre.data ∧
      pre.upgradeToGloas.signature (.inl (by decide)) = pre.signature (.inl (by decide)) ∧
      pre.upgradeToGloas.committeeBits (by decide) = pre.committeeBits (by decide) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two attestations with one upgrade are equal, so the upgrade loses nothing. -/
theorem Attestation.upgradeToGloas_injective :
    Function.Injective (Attestation.upgradeToGloas (preset := preset)) := by
  intro a b same
  have bits := congrArg (fun x => x.aggregationBits.bits) same
  have data := congrArg Attestation.data same
  have signature := congrArg Attestation.signature same
  have committees := congrArg (fun x => x.committeeBits (by decide)) same
  obtain ⟨⟨bitsA, boundA⟩, dataA, signatureA, committeesA⟩ := a
  obtain ⟨⟨bitsB, boundB⟩, dataB, signatureB, committeesB⟩ := b
  simp only [Attestation.upgradeToGloas] at bits data signature committees
  subst bits data
  have sameSignature : signatureA = signatureB :=
    funext fun signed => by simpa using congrFun signature (.inl (by decide))
  have : committeesA = committeesB := funext fun _ => committees
  subst sameSignature this
  rfl

/-- The upgrade of an indexed attestation to Gloas keeps its indices, data and signature. -/
theorem IndexedAttestation.upgradeToGloas_spec (pre : IndexedAttestation preset .fusaka) :
    pre.upgradeToGloas.attestingIndices.data = pre.attestingIndices.data ∧
      pre.upgradeToGloas.data = pre.data ∧
      pre.upgradeToGloas.signature (.inl (by decide)) = pre.signature (.inl (by decide)) :=
  ⟨rfl, rfl, rfl⟩

/-- Two indexed attestations with one upgrade are equal, so the upgrade loses nothing. -/
theorem IndexedAttestation.upgradeToGloas_injective :
    Function.Injective (IndexedAttestation.upgradeToGloas (preset := preset)) := by
  intro a b same
  have indices := congrArg (fun x => x.attestingIndices.data) same
  have data := congrArg IndexedAttestation.data same
  have signature := congrArg IndexedAttestation.signature same
  obtain ⟨⟨indicesA, boundA⟩, dataA, signatureA⟩ := a
  obtain ⟨⟨indicesB, boundB⟩, dataB, signatureB⟩ := b
  simp only [IndexedAttestation.upgradeToGloas] at indices data signature
  subst indices data
  have sameSignature : signatureA = signatureB :=
    funext fun signed => by simpa using congrFun signature (.inl (by decide))
  subst sameSignature
  rfl

/-- An indexed attestation in the form of another fork, with the same indices, data and signature.

Both forks are before Izar, where the signature is one aggregate BLS signature.

Its indices must fit the bound of the other fork. -/
def IndexedAttestation.atFork {post : Fork} (indexed : IndexedAttestation preset fork)
    (before : fork < .izar) (after : post < .izar)
    (fits : indexed.attestingIndices.data.size ≤ maxAttesters preset post) :
    IndexedAttestation preset post where
  attestingIndices := ⟨indexed.attestingIndices.data, withinBound_forkLimit_same fits⟩
  data := indexed.data
  signature := AttestationSignature.ofBls after (indexed.signature.bls before)

/-- The upgrade of an indexed attestation to Gloas is its form at Gloas. -/
theorem IndexedAttestation.upgradeToGloas_eq_atFork (pre : IndexedAttestation preset .fusaka) :
    pre.upgradeToGloas =
      pre.atFork (post := .glamsterdam) (by decide) (by decide)
        pre.attestingIndices.size_le_limit :=
  rfl

/-- The upgrade of an attester slashing to Gloas upgrades each of its two attestations. -/
theorem AttesterSlashing.upgradeToGloas_spec (pre : AttesterSlashing preset .fusaka) :
    pre.upgradeToGloas.attestation1 = pre.attestation1.upgradeToGloas ∧
      pre.upgradeToGloas.attestation2 = pre.attestation2.upgradeToGloas :=
  ⟨rfl, rfl⟩

/-- Two attester slashings with one upgrade are equal, so the upgrade loses nothing. -/
theorem AttesterSlashing.upgradeToGloas_injective :
    Function.Injective (AttesterSlashing.upgradeToGloas (preset := preset)) := by
  intro a b same
  simp only [AttesterSlashing.upgradeToGloas, AttesterSlashing.mk.injEq] at same
  cases a
  cases b
  simp only [AttesterSlashing.mk.injEq]
  exact ⟨IndexedAttestation.upgradeToGloas_injective same.1,
    IndexedAttestation.upgradeToGloas_injective same.2⟩

end EthLib.Consensus
