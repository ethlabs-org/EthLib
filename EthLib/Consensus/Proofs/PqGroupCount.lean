module

public import EthLib.Consensus.Transition.Operations
public import Mathlib.Data.Finset.Card

/-! # PQ attestation signature counts -/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset}

/-- In one PQ data group, the collector emits one set bit per distinct accepted signer.
The named committees have disjoint seats and contain every accepted signer. -/
theorem count_pqGroupBits (members : List SingleAttestationPq) (seats : List ValidatorIndex)
    (distinct : seats.Nodup)
    (covered : ∀ s ∈ members, s.attesterIndex ∈ seats) :
    (seats.map (fun v => members.any (fun m => m.attesterIndex == v))).count true =
      (members.map (·.attesterIndex)).toFinset.card := by
  let present := fun v => members.any (fun m => m.attesterIndex == v)
  have count (xs : List ValidatorIndex) : (xs.map present).count true =
      (xs.filter present).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : present x <;> simp [h, ih]
  rw [count, ← List.toFinset_card_of_nodup (distinct.filter present)]
  congr 1
  ext index
  simp only [List.mem_toFinset, List.mem_filter, present, List.any_eq_true, beq_iff_eq,
    List.mem_map]
  exact ⟨And.right, fun h => ⟨by obtain ⟨s, mem, rfl⟩ := h; exact covered s mem, h⟩⟩

/-- With no attester slashings, exact completion charges each data group separately. -/
theorem signatureCount_of_pqGroups {body : BeaconBlockBody preset .pq}
    {groups : List (List SingleAttestationPq)} (empty : body.attesterSlashings.data = #[])
    (emitted : List.Forall₂ (fun a members => a.aggregationBits.bits.count true =
      (members.map SingleAttestationPq.attesterIndex).toFinset.card)
      body.attestations.data.toList groups) :
    getAttestationSignatureCount body =
      (groups.map (fun ms => (ms.map SingleAttestationPq.attesterIndex).toFinset.card)).sum := by
  simp only [getAttestationSignatureCount, getAttesterSlashingSignatureCount, empty,
    ← Array.foldl_toList]
  generalize h : body.attestations.data.toList = attestations at emitted ⊢
  suffices ∀ k, attestations.foldl (fun acc a => acc +
      a.aggregationBits.bits.count true) k = k +
      (groups.map (fun ms => (ms.map SingleAttestationPq.attesterIndex).toFinset.card)).sum by
    simpa using this 0
  clear h
  induction emitted with
  | nil => simp
  | cons eq _ ih => intro k; simp [ih, eq, Nat.add_assoc]

end EthLib.Consensus
