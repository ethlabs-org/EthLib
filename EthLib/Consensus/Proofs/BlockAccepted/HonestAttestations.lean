module

public import EthLib.Consensus.Proofs.BlockAccepted.Operations
public import EthLib.Consensus.Proofs.HonestBlockAttestationCap
-- The proofs use the private reads of the committees of a group of single attestations.
import all EthLib.Consensus.Proofs.HonestBlockAttestations

/-!
# Proofs: the attestations that an honest proposer collects are valid

An honest proposer groups the single attestations it holds, one attestation for each data.

It keeps a single only when its data are recent and its signature is valid.

So each attestation that it emits meets the conditions of a valid block.

The caps of the collector give the caps on the signatures of the block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset .pq} {singles : List SingleAttestationPq}

/-- The seat of a member of a committee, among the seats of all the committees. -/
private theorem groupSeats_getElem? :
    ∀ {committees : List (Array ValidatorIndex)} {k : Nat} {committee : Array ValidatorIndex}
      {j : Nat}, committees[k]? = some committee → j < committee.size →
      (groupSeats committees)[((committees.take k).map (·.size)).sum + j]? = committee[j]?
  | [], _, _, _, found, _ => by simp at found
  | head :: rest, 0, committee, j, found, inside => by
    obtain rfl : head = committee := by simpa using found
    simp only [groupSeats, List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil,
      Nat.zero_add]
    rw [List.getElem?_append_left (by simpa using inside), Array.getElem?_toList]
  | head :: rest, k + 1, committee, j, found, inside => by
    have later := groupSeats_getElem? (committees := rest) (k := k) (by simpa using found) inside
    simp only [groupSeats, List.flatMap_cons, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc] at later ⊢
    rw [List.getElem?_append_right (by simp), Array.length_toList, Nat.add_sub_cancel_left]
    exact later

/-- The data of a group of the collector are recent. -/
theorem CollectedGroup.includable {data : AttestationData} {members : List SingleAttestationPq}
    {attestation : Attestation preset .pq}
    (group : CollectedGroup config checks state singles data members attestation) :
    IncludableData state data := by
  obtain ⟨member, listed⟩ := List.exists_mem_of_ne_nil _ group.2.1
  obtain ⟨-, same, _, eligible⟩ := group.2.2.2.1 member listed
  exact same ▸ collectCheck_includable eligible

/-- **An attestation that the collector emits is valid** on the state that it was collected for. -/
theorem CollectedGroup.validAttestation {data : AttestationData}
    {members : List SingleAttestationPq} {attestation : Attestation preset .pq}
    (group : CollectedGroup config checks state singles data members attestation)
    (within : state.RegistryWithinLimit)
    -- A slot has a committee position.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- One attestation has room for the signature cap of a block.
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The group has at most the signature cap of a block in members.
    (few : members.length ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    -- The attestation is valid on the state.
    ValidAttestation config checks state (by decide) attestation := by
  have recent := group.includable
  obtain ⟨committeesOk, indicesOk, -⟩ :=
    group.reads within positions budget few recent.slotEpoch recent.indexed.1
  obtain ⟨sameData, nonempty, distinct, eligible, committees, reads, -, covered, bits,
    committeeBits, signatures⟩ := group
  subst sameData
  have memberRead : ∀ m ∈ members,
      m.committeeIndex <
        getCommitteeCountPerSlot state (computeEpochAtSlot preset attestation.data.slot) ∧
      ∃ c, getBeaconCommittee state attestation.data.slot m.committeeIndex = .ok c ∧
        m.attesterIndex ∈ c := by
    intro m listed
    obtain ⟨-, same, _, ok⟩ := eligible m listed
    obtain ⟨below, ⟨c, cOk, cIn⟩, -⟩ := collectCheck_some ok
    rw [same] at below cOk
    exact ⟨below, c, cOk, cIn⟩
  -- The committee bits name the committees of the members.
  have named : getCommitteeIndices (attestation.committeeBits (by decide)) =
      sortedSet (members.map (·.committeeIndex)) := by
    have shape : attestation.committeeBits (by decide) = ⟨Vector.ofFn fun i =>
        (sortedSet (members.map (·.committeeIndex))).contains i.val.toUInt64⟩ := by
      cases h : attestation.committeeBits (by decide)
      rw [h] at committeeBits
      simp only at committeeBits
      rw [committeeBits]
    rw [shape]
    refine getCommitteeIndices_ofFn_contains (sortedSet_sorted _) fun i listed => ?_
    obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp (mem_sortedSet.mp listed)
    have atLeastOne : max (1 : UInt64) preset.MAX_COMMITTEES_PER_SLOT =
        preset.MAX_COMMITTEES_PER_SLOT := by
      simp only [max]
      split
      · rfl
      · rename_i none
        exact absurd (UInt64.le_iff_toNat_le.mpr
          (show (1 : UInt64).toNat ≤ _ from positions)) none
    have le := getCommitteeCountPerSlot_le state
      (computeEpochAtSlot preset attestation.data.slot)
    rw [atLeastOne] at le
    exact UInt64.lt_of_lt_of_le (memberRead m mIn).1 le
  obtain ⟨first, firstIn⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨-, _, firstRead, -⟩ := memberRead first firstIn
  have size : attestation.aggregationBits.bits.size = (committees.map (·.size)).sum := by
    rw [bits]
    simp [groupSeats, List.length_flatMap]
  refine ⟨recent, ⟨_, committees, by
      rw [recent.slotEpoch]; exact getCommitteeCountPerSlotChecked_of_getBeaconCommittee firstRead,
    ?_, by rw [named]; exact reads, size, ?_⟩, _, indicesOk, ?_,
    fun before => absurd before (by decide), fun _ => ⟨?_, ?_⟩⟩
  · intro index listed
    rw [named] at listed
    obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp (mem_sortedSet.mp listed)
    exact (memberRead m mIn).1
  · -- Each committee holds the member that names it, whose seat is marked.
    intro k committee found
    obtain ⟨inside, committeeEq⟩ := List.getElem?_eq_some_iff.mp found
    have indexInside : k < (sortedSet (members.map (·.committeeIndex))).length := by
      rw [reads.length_eq]; exact inside
    have read := (List.forall₂_iff_get.mp reads).2 k indexInside inside
    simp only [List.get_eq_getElem, committeeEq] at read
    obtain ⟨m, mIn, same⟩ := List.mem_map.mp (mem_sortedSet.mp (List.getElem_mem indexInside))
    obtain ⟨-, c, cOk, cIn⟩ := memberRead m mIn
    rw [same, read, Except.ok.injEq] at cOk
    subst cOk
    obtain ⟨j, jLt, seat⟩ := Array.mem_iff_getElem.mp cIn
    refine ⟨j, jLt, ?_⟩
    rw [bits, Array.getElem?_map, List.getElem?_toArray, groupSeats_getElem? found jLt,
      Array.getElem?_eq_getElem jLt, seat]
    exact congrArg some (List.any_eq_true.mpr ⟨m, mIn, by simp⟩)
  · intro empty
    have lengths := congrArg List.length empty
    simp only [List.length_map, List.length_mergeSort, List.length_nil] at lengths
    exact nonempty (List.length_eq_zero_iff.mp lengths)
  · rw [signatures]
    simp
  · intro position index signature indexAt signatureAt
    rw [signatures, List.getElem?_toArray, List.getElem?_map] at signatureAt
    rw [List.getElem?_map] at indexAt
    obtain ⟨m, at_, rfl⟩ := Option.map_eq_some_iff.mp indexAt
    rw [at_] at signatureAt
    obtain rfl := Option.some.inj signatureAt
    obtain ⟨-, same, _, ok⟩ := eligible m (List.mem_mergeSort.mp (List.mem_of_getElem? at_))
    obtain ⟨-, -, ⟨domain, root, domainOk, rootOk, verified⟩, -⟩ := collectCheck_some ok
    rw [same] at domainOk rootOk
    exact ⟨domain, root, domainOk, rootOk, verified⟩

/-- A state that the collector reads holds the attesting set of the target epoch of each group. -/
private theorem CollectedGroup.held {data : AttestationData}
    {members : List SingleAttestationPq} {attestation : Attestation preset .pq}
    (group : CollectedGroup config checks state singles data members attestation) :
    ∃ set, getAttestingSet state (by decide) data.target.epoch = .ok set := by
  obtain ⟨member, listed⟩ := List.exists_mem_of_ne_nil _ group.2.1
  obtain ⟨-, same, _, eligible⟩ := group.2.2.2.1 member listed
  obtain ⟨-, ⟨_, read, -⟩, -⟩ := collectCheck_some eligible
  have indices := getActiveValidatorIndicesChecked_of_getBeaconCommittee read
  unfold getActiveValidatorIndicesChecked at indices
  rw [dite_eq_left (show Fork.pq ≤ Fork.pq by decide)] at indices
  obtain ⟨set, setOk, -⟩ := bind_ok_iff.mp indices
  rw [same, ← group.includable.slotEpoch] at setOk
  exact ⟨set, setOk⟩

/-! ## The attestations of a block -/

section Block

variable {body : BeaconBlockBody preset .pq}
  {groups : List (AttestationData × List SingleAttestationPq)}
  {slashings : List (AttesterSlashing preset .pq)}

/-- **Each attestation of a block with the output of the collector is valid.** -/
theorem CollectedGroups.validAttestations
    (collected : CollectedGroups config checks state singles slashings groups
      body.attestations.data)
    (within : state.RegistryWithinLimit)
    -- A slot has a committee position.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- One attestation has room for the signature cap of a block.
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    -- Each attestation of the block is valid on the state.
    ∀ attestation ∈ body.attestations.data,
      ValidAttestation config checks state (by decide) attestation := by
  intro attestation member
  obtain ⟨group, listed, emitted⟩ :=
    exists_of_mem_forall₂ collected.2.2.1 (Array.mem_toList_iff.mpr member)
  exact emitted.validAttestation within positions budget (collected.length_le group listed)

/-- **The output of the collector meets the caps on the signatures of a block.**

The collector counts the signatures of the attester slashings only within the cap of the block.

Their own cap is a condition on the slashings, which the collector does not choose. -/
theorem CollectedGroups.hasValidSignatureCounts
    (collected : CollectedGroups config checks state singles
      body.attesterSlashings.data.toList groups body.attestations.data)
    (slashed : slashingSignatureCount body.attesterSlashings.data.toList ≤
      preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat) :
    hasValidSignatureCounts body = true := by
  simp only [Consensus.hasValidSignatureCounts, Bool.and_eq_true, decide_eq_true_eq,
    getAttesterSlashingSignatureCount_eq]
  exact ⟨collected.signatureCount_le, slashed⟩

/-- **The output of the collector meets the cap on the signatures of the orbit.** -/
theorem CollectedGroups.orbitCount
    (collected : CollectedGroups config checks state singles slashings groups
      body.attestations.data)
    (within : state.RegistryWithinLimit)
    -- A slot has a committee position.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- One attestation has room for the signature cap of a block.
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    -- The count of the orbit signatures of the block succeeds.
    ∃ count, getOrbitAttestationSignatureCount state (by decide) body = .ok count ∧
      -- That count is within the orbit cap of a block.
      count ≤ preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  have emitted : ∀ group ∈ groups, ∃ attestation,
      CollectedGroup config checks state singles group.1 group.2 attestation := by
    intro group listed
    obtain ⟨attestation, -, related⟩ := exists_of_mem_forall₂ collected.2.2.1.flip listed
    exact ⟨attestation, related⟩
  exact collected.orbitSignatureCount_le within positions budget
    (fun group listed => (emitted group listed).elim fun _ related => related.held)
    (fun group listed => (emitted group listed).elim fun _ related => related.includable.slotEpoch)
    (fun group listed => (emitted group listed).elim fun _ related => related.includable.indexed.1)

end Block

end EthLib.Consensus
