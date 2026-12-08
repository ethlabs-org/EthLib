module

public import EthLib.Consensus.Proofs.HonestBlockAttestations

/-! # PQ collector coverage for the requested duties of a proposal -/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Collect exactly the proposer's signed duties, with no competing prefix or suffix.

`requested` lists the slot, committee and validator of each duty. The caller supplies the
canonical vote data of each slot. `exactInput` excludes extra votes but allows repeated duties.
Coverage is by data and validator, the identity that the collector retains. -/
theorem computeBlockAttestations_requested {preset : Preset} {config : Config}
    {state : BeaconState preset .pq} (voteData : Slot → AttestationData)
    (requested : List (Slot × CommitteeIndex × ValidatorIndex)) (singles : List SingleAttestationPq)
    (exactInput : singles.map (fun s => (s.data, s.committeeIndex, s.attesterIndex)) =
      requested.map (fun d => (voteData d.1, d.2.1, d.2.2)))
    (signed : ∀ s ∈ singles, PqSignedDuty config .bls state s)
    (same : SameDataAtRoot config .bls state singles)
    (pairs : (demandPairs config .bls state singles).length ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (roots : ((demandPairs config .bls state singles).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_ELECTRA.toNat)
    (within : state.RegistryWithinLimit)
    (limitRoom : preset.VALIDATOR_REGISTRY_LIMIT.toNat *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    ∃ out groups, computeBlockAttestations config .bls state singles = .ok out ∧
      CollectedGroups config .bls state singles groups out ∧
      ∀ d ∈ requested, ∃ g ∈ groups, g.1 = voteData d.1 ∧ ∃ m ∈ g.2, m.attesterIndex = d.2.2 := by
  have eligible (s) (member : s ∈ singles) := collectCheck_of_pqSignedDuty (signed s member)
  obtain ⟨out, computed⟩ := computeBlockAttestations_ok (fun s member => by
    obtain ⟨r, _, ok⟩ := eligible s member
    exact ⟨some r, ok⟩) same budget
  obtain ⟨groups, aligned, covers⟩ := computeBlockAttestations_covers (pre := singles) (suf := [])
    (by simpa using computed) within (committeeRoom_of_within within limitRoom) pairs roots
    (by simpa using same)
  refine ⟨out, groups, computed, by simpa using aligned, fun d member => ?_⟩
  have listed : (voteData d.1, d.2.1, d.2.2) ∈
      singles.map (fun s => (s.data, s.committeeIndex, s.attesterIndex)) := by
    rw [exactInput]
    exact List.mem_map.mpr ⟨d, member, rfl⟩
  obtain ⟨s, mem, eq⟩ := List.mem_map.mp listed
  obtain ⟨r, _, ok⟩ := eligible s mem
  obtain ⟨g, gIn, data, m, mIn, index⟩ := covers s mem r ok
  exact ⟨g, gIn, data.trans (congrArg Prod.fst eq), m, mIn,
    index.trans (congrArg (fun p => p.2.2) eq)⟩

end EthLib.Consensus
