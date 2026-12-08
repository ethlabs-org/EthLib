module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.Containers.Misc

/-! # PQ collector coverage for the requested duties of a proposal -/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Collect exactly the proposer's signed duties, with no competing prefix or suffix.

`requested` lists the slot, committee and validator of each duty.

The caller supplies the canonical vote data of each slot.

`exactInput` excludes extra votes but allows repeated duties.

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

/-- Eligible roots are an image of some of the canonical data. Equal roots only shrink it. -/
theorem demandRoots_le_dataCard {preset : Preset} {config : Config} {state : BeaconState preset .pq}
    {singles : List SingleAttestationPq} (datas : List AttestationData)
    (listed : ∀ s ∈ singles, s.data ∈ datas) :
    ((demandPairs config .bls state singles).map (·.1)).dedup.length ≤ datas.toFinset.card := by
  classical
  let rootOf (d : AttestationData) := (Serialization.Ssz.SszType.hashTreeRoot d).toOption
  let roots := ((demandPairs config .bls state singles).map (·.1)).dedup
  change roots.length ≤ _
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _ : roots.Nodup)]
  have sub : roots.toFinset ⊆ datas.toFinset.image (fun d => (rootOf d).getD default) := by
    intro r mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp mem))
    obtain ⟨s, hs, ok, _⟩ := mem_demandPairs.mp hp
    exact Finset.mem_image.mpr ⟨s.data, List.mem_toFinset.mpr (listed s hs), by
      simp [rootOf, (collectCheck_some ok).2.2.2, Except.toOption]⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- Visit gap slots, committee positions and honest committee members in order. -/
def gapDuties {preset : Preset} (state : BeaconState preset .pq) (honest : Finset ValidatorIndex)
    (window : List Slot) : List (Slot × CommitteeIndex × ValidatorIndex) :=
  window.flatMap fun slot =>
    (List.range (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).flatMap fun pos =>
      (getBeaconCommittee state slot pos.toUInt64).toOption.toList.flatMap fun members =>
        (members.toList.filter (· ∈ honest)).map fun v => (slot, pos.toUInt64, v)

theorem mem_gapDuties {preset : Preset} {state : BeaconState preset .pq} {honest} {window} {d} :
    d ∈ gapDuties state honest window ↔ d.1 ∈ window ∧
      d.2.1 < getCommitteeCountPerSlot state (getCurrentEpoch state) ∧
      ∃ members, getBeaconCommittee state d.1 d.2.1 = .ok members ∧
        d.2.2 ∈ members ∧ d.2.2 ∈ honest := by
  obtain ⟨slot, i, v⟩ := d
  simp only [gapDuties, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Array.mem_toList_iff, Option.mem_toList, Prod.mk.injEq]
  constructor
  · rintro ⟨slot', hw, pos, hi, ms, read, _, ⟨seat, hv⟩, rfl, rfl, rfl⟩
    refine ⟨hw, Uint64.toUInt64_lt_of_lt hi, ms, ?_, seat, hv⟩
    cases h : getBeaconCommittee state slot' pos.toUInt64 with
    | error => simp [h, Except.toOption] at read
    | ok => simpa [h, Except.toOption] using read
  · rintro ⟨hw, hi, ms, read, seat, hv⟩
    refine ⟨slot, hw, i.toNat, UInt64.lt_iff_toNat_lt.mp hi, ms, ?_, v, ⟨seat, hv⟩,
      rfl, by simp, rfl⟩
    simp [read, Except.toOption]

/-- On either canonical preset, collect the signed duties of the honest seats of the gap.

The requested list names exactly those seats in committee order. -/
theorem computeBlockAttestations_gap {preset : Preset} {config : Config}
    {state : BeaconState preset .pq} {budget scoreBound gap : Nat}
    (canonical : preset = .mainnet ∨ preset = .minimal)
    (holds : WithinBudget budget scoreBound state)
    (window : List Slot) (windowLength : window.length ≤ gap)
    (capacity : gap ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat)
    (honest : Finset ValidatorIndex) (voteData : Slot → AttestationData)
    (slotOf : ∀ slot ∈ window, (voteData slot).slot = slot)
    (epochOf : ∀ slot ∈ window, computeEpochAtSlot preset slot = getCurrentEpoch state)
    (sig : Slot × CommitteeIndex × ValidatorIndex → XMSSSignature)
    (signed : ∀ d ∈ gapDuties state honest window, ∃ reg,
      (state.validatorPqRegistrations (by decide)).data.find? (·.validatorIndex == d.2.2) =
        some reg ∧
      ∃ domain root, getDomain config state DOMAIN_BEACON_ATTESTER
        (some (voteData d.1).target.epoch) = .ok domain ∧
        computeSigningRoot (voteData d.1) domain = .ok root ∧
        SignatureChecks.bls.xmssVerify (pqKey reg.pqData) root (sig d) = true) :
    let requested := gapDuties state honest window
    let singles := requested.map fun d =>
      (⟨d.2.1, d.2.2, voteData d.1, sig d⟩ : SingleAttestationPq)
    SameDataAtRoot config .bls state singles →
    (demandPairs config .bls state singles).length ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat →
    ∃ out groups, computeBlockAttestations config .bls state singles = .ok out ∧
      CollectedGroups config .bls state singles groups out ∧
      ∀ d ∈ requested, ∃ g ∈ groups, g.1 = voteData d.1 ∧ ∃ m ∈ g.2, m.attesterIndex = d.2.2 := by
  classical
  intro requested singles same pairs
  let occupied := window.filter fun slot => decide (∃ i : CommitteeIndex, ∃ members, ∃ v,
    i < getCommitteeCountPerSlot state (getCurrentEpoch state) ∧
    getBeaconCommittee state slot i = .ok members ∧ v ∈ members ∧ v ∈ honest)
  have listed : ∀ s ∈ singles, s.data ∈ occupied.map voteData := by
    intro s mem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    obtain ⟨hw, hi, ms, read, seated, hv⟩ := mem_gapDuties.mp hd
    exact List.mem_map.mpr ⟨d.1, List.mem_filter.mpr ⟨hw, decide_eq_true
      ⟨d.2.1, ms, d.2.2, hi, read, seated, hv⟩⟩, rfl⟩
  have dataCount : (occupied.map voteData).length ≤ gap := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans windowLength
  have rootCount := (demandRoots_le_dataCard (state := state) (config := config) _ listed).trans
    (List.toFinset_card_le _)
  refine computeBlockAttestations_requested voteData requested singles
    (by simp [singles, List.map_map]) ?_ same pairs (rootCount.trans (dataCount.trans capacity))
    holds.within ?_ ?_
  · intro s mem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    obtain ⟨hw, hi, ms, read, seated, _⟩ := mem_gapDuties.mp hd
    refine ⟨?_, ⟨ms, ?_, seated⟩, ?_, Serialization.Ssz.SszType.hashTreeRoot_total
      (Serialization.Ssz.SszType.AlwaysSized.sized (voteData d.1))⟩
    · change d.2.1 < getCommitteeCountPerSlot state (computeEpochAtSlot preset (voteData d.1).slot)
      rwa [slotOf _ hw, epochOf _ hw]
    · change getBeaconCommittee state (voteData d.1).slot d.2.1 = .ok ms
      rwa [slotOf _ hw]
    · exact signed d hd
  · rcases canonical with rfl | rfl <;> first | exact mainnet_limitRoom | exact minimal_limitRoom
  · rcases canonical with rfl | rfl
    · exact mainnet_signatureBudget
    · exact minimal_signatureBudget

end EthLib.Consensus
