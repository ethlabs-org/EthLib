module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Accounting
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.History
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The consolidations that the PQ upgrade selects

`get_consolidation_targets` reads the registrations that survive the finality filter.

See fork.md:88–109 and fork.md:178–189 at d6491af02.

With distinct owners, it selects a pair exactly when a consolidation entry names another validator.

That validator must hold a surviving self-registration with the same data and threshold.

That self-registration's key must not be derived from any validator's BLS key (fork.md:244–257).

Heze allows at most one registration per validator (heze/beacon-chain.md:86–88).

So a selected target has no entry of its own as a source.

The selected pairs then have unique sources and no path of two pairs.

Accounting's `oneHop` and History's `Ranked` take these two facts as premises.

A validator whose entry was last written after the finalized slot takes no part.

No earlier version of its entry is used in its place.

The finalized slot is the filter's cutoff as the library computes it; nothing here reads finality.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

open Base

variable {preset : Preset}

/-- Two members of a list with distinct owners and the same owner are equal. -/
private theorem eq_of_owner :
    ∀ {l : List ValidatorPQRegistration}, (l.map (·.validatorIndex)).Nodup →
      ∀ {x y}, x ∈ l → y ∈ l → x.validatorIndex = y.validatorIndex → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem inY) h.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem inX) h.1
    · exact eq_of_owner h.2 inX inY e

/-- Writing `target_of[source]` puts its pair in the dictionary. -/
private theorem mem_setConsolidationTarget_self (targetOf : List (ValidatorIndex × ValidatorIndex))
    (source target : ValidatorIndex) :
    (source, target) ∈ setConsolidationTarget targetOf source target := by
  unfold setConsolidationTarget
  split
  · rename_i found
    obtain ⟨q, member, named⟩ := List.any_eq_true.mp found
    exact List.mem_map.mpr ⟨q, member, by simp [named]⟩
  · simp

/-- Writing `target_of[source]` keeps each pair of another source. -/
private theorem mem_setConsolidationTarget_keep {targetOf : List (ValidatorIndex × ValidatorIndex)}
    {source target : ValidatorIndex} {q : ValidatorIndex × ValidatorIndex} (member : q ∈ targetOf)
    (other : q.1 ≠ source) : q ∈ setConsolidationTarget targetOf source target := by
  unfold setConsolidationTarget
  split
  · exact List.mem_map.mpr ⟨q, member, by simp [other]⟩
  · exact List.mem_append_left _ member

/-- Writing `target_of[source]` keeps the sources distinct. -/
private theorem setConsolidationTarget_nodup {targetOf : List (ValidatorIndex × ValidatorIndex)}
    (distinct : (targetOf.map Prod.fst).Nodup) (source target : ValidatorIndex) :
    ((setConsolidationTarget targetOf source target).map Prod.fst).Nodup := by
  unfold setConsolidationTarget
  split
  · rw [List.map_map]
    refine (List.map_congr_left fun p _ => ?_).symm ▸ distinct
    by_cases named : p.1 = source <;> simp [named]
  · rename_i absent
    rw [List.map_append, List.nodup_append]
    refine ⟨distinct, by simp, ?_⟩
    simp only [List.mem_map, List.mem_singleton]
    rintro _ ⟨q, member, rfl⟩ _ ⟨_, rfl, rfl⟩ same
    exact absent (List.any_eq_true.mpr ⟨q, member, by simp [same]⟩)

/-- A step of the loop keeps each pair of a source other than the entry's owner. -/
private theorem mem_consolidationTargetStep_keep {registered : Array ValidatorPQRegistration}
    {targetOf : List (ValidatorIndex × ValidatorIndex)} {r : ValidatorPQRegistration}
    {q : ValidatorIndex × ValidatorIndex} (member : q ∈ targetOf) (other : q.1 ≠ r.validatorIndex) :
    q ∈ consolidationTargetStep registered targetOf r := by
  unfold consolidationTargetStep
  split
  · exact member
  split
  · exact mem_setConsolidationTarget_keep member other
  · exact member

/-- The loop keeps a pair whose source owns no later entry. -/
private theorem mem_foldl_keep {registered : Array ValidatorPQRegistration}
    {q : ValidatorIndex × ValidatorIndex} :
    ∀ (l : List ValidatorPQRegistration) (targetOf : List (ValidatorIndex × ValidatorIndex)),
      q ∈ targetOf → q.1 ∉ l.map (·.validatorIndex) →
      q ∈ l.foldl (consolidationTargetStep registered) targetOf
  | [], _, member, _ => member
  | a :: l, targetOf, member, absent => by
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    exact mem_foldl_keep l _ (mem_consolidationTargetStep_keep member absent.1) absent.2

/-- An entry that its own step selects stays selected, when no other entry has its owner. -/
private theorem mem_foldl_add {registered : Array ValidatorPQRegistration}
    {r : ValidatorPQRegistration}
    (adds : ∀ targetOf, (r.validatorIndex, r.targetIndex) ∈
      consolidationTargetStep registered targetOf r) :
    ∀ (l : List ValidatorPQRegistration) (targetOf : List (ValidatorIndex × ValidatorIndex)),
      (l.map (·.validatorIndex)).Nodup → r ∈ l →
      (r.validatorIndex, r.targetIndex) ∈ l.foldl (consolidationTargetStep registered) targetOf
  | [], _, _, member => absurd member List.not_mem_nil
  | a :: l, targetOf, distinct, member => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with rfl | later
    · exact mem_foldl_keep l _ (adds targetOf) distinct.1
    · exact mem_foldl_add adds l _ distinct.2 later

/-- The loop keeps the sources distinct, as a dictionary does. -/
private theorem foldl_nodup {registered : Array ValidatorPQRegistration} :
    ∀ (l : List ValidatorPQRegistration) (targetOf : List (ValidatorIndex × ValidatorIndex)),
      (targetOf.map Prod.fst).Nodup →
      ((l.foldl (consolidationTargetStep registered) targetOf).map Prod.fst).Nodup
  | [], _, distinct => distinct
  | r :: l, targetOf, distinct => by
    rw [List.foldl_cons]
    refine foldl_nodup l _ ?_
    unfold consolidationTargetStep
    split
    · exact distinct
    split
    · exact setConsolidationTarget_nodup distinct _ _
    · exact distinct

/-- The self-registrations kept by `get_validator_pq_registrations`, entry by entry. -/
private theorem mem_upgradeValidatorRegistrations {s : BeaconState preset .hegota}
    {t : ValidatorPQRegistration} :
    t ∈ upgradeValidatorRegistrations s ↔ t ∈ (s.validatorPqRegistrations (by decide)).data ∧
      t.targetIndex = t.validatorIndex ∧
      ∀ v ∈ s.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey t.pqData := by
  rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter]
  simp [isConsolidationEntry]

/-- `get_consolidation_targets`, on a Heze state whose registrations have distinct owners.

A pair is selected exactly when an entry of its source names its target, another validator.

The target must hold a self-registration, with no match on data or threshold (6f8de97e2).

No validator's derived key may equal that self-registration's key, nor the source entry's key.

Both come from `get_validator_pq_registrations` (a38bf7c07, fork.md :81–97). -/
theorem mem_getConsolidationTargets_iff {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {source target : ValidatorIndex} :
    (source, target) ∈ getConsolidationTargets s ↔ source ≠ target ∧
      ∃ r ∈ (s.validatorPqRegistrations (by decide)).data,
        r.validatorIndex = source ∧ r.targetIndex = target ∧
        ∃ t ∈ (s.validatorPqRegistrations (by decide)).data,
          t.validatorIndex = target ∧ t.targetIndex = target ∧
          (∀ v ∈ s.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey t.pqData) ∧
          (∀ v ∈ s.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey r.pqData) := by
  constructor
  · intro member
    obtain ⟨r, rIn, entry, rSource, rTarget, t, tIn, tTarget⟩ :=
      getConsolidationTargets_mem_getter rfl _ member
    obtain ⟨rIn, rFresh⟩ := mem_getValidatorPqRegistrations.mp rIn
    obtain ⟨tIn, self, fresh⟩ := mem_upgradeValidatorRegistrations.mp tIn
    simp only [isConsolidationEntry, bne_iff_ne, ne_eq] at entry
    refine ⟨fun same => entry (by rw [rSource, rTarget]; exact same.symm), r, rIn, rSource, rTarget,
      t, tIn, tTarget, self.trans tTarget, fresh, rFresh⟩
  · rintro ⟨apart, r, rIn, rfl, rfl, t, tIn, tOwner, tSelf, fresh, rFresh⟩
    have kept : t ∈ upgradeValidatorRegistrations s :=
      mem_upgradeValidatorRegistrations.mpr ⟨tIn, tSelf.trans tOwner.symm, fresh⟩
    have entry : isConsolidationEntry r = true := by
      simp only [isConsolidationEntry, bne_iff_ne, ne_eq]
      exact fun same => apart same.symm
    -- The target holds a self-registration that the upgrade keeps.
    have registered : (upgradeValidatorRegistrations s).any
        (·.validatorIndex == r.targetIndex) = true :=
      Array.any_eq_true'.mpr ⟨t, kept, by simp [tOwner]⟩
    have adds : ∀ targetOf, (r.validatorIndex, r.targetIndex) ∈
        consolidationTargetStep (upgradeValidatorRegistrations s) targetOf r := by
      intro targetOf
      unfold consolidationTargetStep
      simp only [entry, Bool.not_true, Bool.false_eq_true, ↓reduceIte, registered]
      exact mem_setConsolidationTarget_self _ _ _
    unfold getConsolidationTargets
    rw [← Array.foldl_toList]
    refine mem_foldl_add adds _ _ ?_
      (Array.mem_toList_iff.mpr (mem_getValidatorPqRegistrations.mpr ⟨rIn, rFresh⟩))
    -- The getter keeps a sublist of the registrations, so their owners stay distinct.
    unfold OwnersDistinct at owners
    rw [getValidatorPqRegistrations_eq_filter, Array.toList_filter]
    exact owners.sublist (List.filter_sublist.map _)

/-- `get_consolidation_targets` returns each source once, as a dictionary does. -/
theorem getConsolidationTargets_sources_nodup (s : BeaconState preset .hegota) :
    ((getConsolidationTargets s).map Prod.fst).Nodup := by
  unfold getConsolidationTargets
  rw [← Array.foldl_toList]
  exact foldl_nodup _ _ (by simp)

/-- No selected target is also a selected source.

A target holds a self-registration, which by distinct owners is its only entry. -/
theorem getConsolidationTargets_target_not_mem_sources {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    ∀ p ∈ getConsolidationTargets s, p.2 ∉ (getConsolidationTargets s).map Prod.fst := by
  rintro ⟨source, target⟩ member named
  obtain ⟨-, -, -, -, -, t, tIn, tOwner, tSelf, -⟩ :=
    (mem_getConsolidationTargets_iff owners).mp member
  obtain ⟨⟨source', target'⟩, other, rfl⟩ := List.mem_map.mp named
  obtain ⟨apart, r, rIn, rOwner, rTarget, -⟩ := (mem_getConsolidationTargets_iff owners).mp other
  have same := eq_of_owner owners (Array.mem_toList_iff.mpr rIn) (Array.mem_toList_iff.mpr tIn)
    (rOwner.trans tOwner.symm)
  subst same
  exact apart (rTarget.symm.trans tSelf |>.symm)

/-- No two selected pairs form a path: the target of one is never the source of another. -/
theorem getConsolidationTargets_target_ne_source {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {p q : ValidatorIndex × ValidatorIndex} (first : p ∈ getConsolidationTargets s)
    (second : q ∈ getConsolidationTargets s) : p.2 ≠ q.1 := fun same =>
  getConsolidationTargets_target_not_mem_sources owners p first
    (same ▸ List.mem_map_of_mem second)

/-- The selected pairs are ranked: sources at zero and targets at one. -/
theorem ranked_getConsolidationTargets {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    Ranked fun source target => (source, target) ∈ getConsolidationTargets s := by
  refine ⟨fun i => if i ∈ (getConsolidationTargets s).map Prod.snd then 1 else 0, ?_⟩
  intro source target member
  have isTarget : target ∈ (getConsolidationTargets s).map Prod.snd :=
    List.mem_map_of_mem (f := Prod.snd) member
  have notTarget : source ∉ (getConsolidationTargets s).map Prod.snd := by
    intro named
    obtain ⟨p, inP, rfl⟩ := List.mem_map.mp named
    exact getConsolidationTargets_target_not_mem_sources owners p inP
      (List.mem_map_of_mem (f := Prod.fst) member)
  simp [isTarget, notTarget]

/-- Each selected source's balance reaches its own target in one hop of the transfer pass. -/
theorem destination_getConsolidationTargets {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {p : ValidatorIndex × ValidatorIndex} (member : p ∈ getConsolidationTargets s) :
    destination (getConsolidationTargets s) p.1 = p.2 :=
  oneHop (getConsolidationTargets_sources_nodup s)
    (getConsolidationTargets_target_not_mem_sources owners) member

/-- Each selected pair has distinct endpoints, both in any list `xs` that holds every owner.

This discharges `valid` of `weighted`, `conserved`, `credit` and `orderIndependent`.

Distinct owners alone do not: an empty registry with entries 1 → 2 and 2 → 2 selects (1, 2). -/
theorem getConsolidationTargets_valid {s : BeaconState preset .hegota} {xs : List ValidatorIndex}
    (inside : ∀ r ∈ (s.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs) :
    ∀ e ∈ getConsolidationTargets s, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 := by
  intro e member
  obtain ⟨r, rIn, entry, rSource, rTarget, t, tIn, tOwner⟩ :=
    getConsolidationTargets_mem rfl e member
  have tStored := (mem_upgradeValidatorRegistrations.mp tIn).1
  simp only [isConsolidationEntry, bne_iff_ne, ne_eq] at entry
  refine ⟨rSource ▸ inside r rIn, tOwner ▸ inside t tStored, fun same => entry ?_⟩
  rw [rTarget, rSource, same]

/-- The finality filter keeps exactly the entries written at or before its cutoff. -/
private theorem mem_removeUnfinalizedPqRegistrations {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration} :
    r ∈ ((removeUnfinalizedPqRegistrations pre).validatorPqRegistrations (by decide)).data ↔
      r ∈ (pre.validatorPqRegistrations (by decide)).data ∧
        r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  simp [Array.mem_filter]

/-- The finality filter keeps the owners distinct. -/
theorem ownersDistinct_removeUnfinalizedPqRegistrations {pre : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide)) :
    OwnersDistinct (removeUnfinalizedPqRegistrations pre) (by decide) := by
  unfold OwnersDistinct at *
  simp only [Array.toList_filter]
  exact owners.sublist (List.filter_sublist.map _)

/-- `get_consolidation_targets` on the output of `remove_unfinalized_pq_registrations`.

A pair is selected exactly when its source's entry and its target's self-registration both survive.

Each is last written at or before the finalized slot, as in the theorem above. -/
theorem mem_getConsolidationTargets_removeUnfinalizedPqRegistrations_iff
    {pre : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide)) {source target : ValidatorIndex} :
    (source, target) ∈ getConsolidationTargets (removeUnfinalizedPqRegistrations pre) ↔
      source ≠ target ∧ ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        r.validatorIndex = source ∧ r.targetIndex = target ∧
        ∃ t ∈ (pre.validatorPqRegistrations (by decide)).data,
          t.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
          t.validatorIndex = target ∧ t.targetIndex = target ∧
          (∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey t.pqData) ∧
          (∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey r.pqData) := by
  rw [mem_getConsolidationTargets_iff (ownersDistinct_removeUnfinalizedPqRegistrations owners)]
  constructor
  · rintro ⟨apart, r, rIn, rSource, rTarget, t, tIn, tail⟩
    obtain ⟨rIn, rSlot⟩ := mem_removeUnfinalizedPqRegistrations.mp rIn
    obtain ⟨tIn, tSlot⟩ := mem_removeUnfinalizedPqRegistrations.mp tIn
    exact ⟨apart, r, rIn, rSlot, rSource, rTarget, t, tIn, tSlot, tail⟩
  · rintro ⟨apart, r, rIn, rSlot, rSource, rTarget, t, tIn, tSlot, tail⟩
    exact ⟨apart, r, mem_removeUnfinalizedPqRegistrations.mpr ⟨rIn, rSlot⟩, rSource, rTarget, t,
      mem_removeUnfinalizedPqRegistrations.mpr ⟨tIn, tSlot⟩, tail⟩

/-- `getConsolidationTargets_valid` on the filtered state, from the owners of the Heze state. -/
theorem getConsolidationTargets_removeUnfinalizedPqRegistrations_valid
    {pre : BeaconState preset .hegota} {xs : List ValidatorIndex}
    (inside : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs) :
    ∀ e ∈ getConsolidationTargets (removeUnfinalizedPqRegistrations pre),
      e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 :=
  getConsolidationTargets_valid fun r member =>
    inside r (mem_removeUnfinalizedPqRegistrations.mp member).1

/-- An entry last written after the finalized slot leaves its validator out of every pair.

Its validator is neither a source nor a target, and no earlier version of its entry counts. -/
theorem getConsolidationTargets_removeUnfinalizedPqRegistrations_ne_of_late
    {pre : BeaconState preset .hegota} (owners : OwnersDistinct pre (by decide))
    {r : ValidatorPQRegistration} (stored : r ∈ (pre.validatorPqRegistrations (by decide)).data)
    (late : pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < r.slot.toNat)
    {p : ValidatorIndex × ValidatorIndex}
    (member : p ∈ getConsolidationTargets (removeUnfinalizedPqRegistrations pre)) :
    p.1 ≠ r.validatorIndex ∧ p.2 ≠ r.validatorIndex := by
  obtain ⟨-, u, uIn, uSlot, uSource, -, t, tIn, tSlot, tOwner, -⟩ :=
    (mem_getConsolidationTargets_removeUnfinalizedPqRegistrations_iff owners).mp member
  have only (x : ValidatorPQRegistration)
      (xIn : x ∈ (pre.validatorPqRegistrations (by decide)).data)
      (slot : x.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
      x.validatorIndex ≠ r.validatorIndex := fun same => by
    have := eq_of_owner owners (Array.mem_toList_iff.mpr xIn)
      (Array.mem_toList_iff.mpr stored) same
    subst this
    omega
  exact ⟨uSource ▸ only u uIn uSlot, tOwner ▸ only t tIn tSlot⟩

/-! ## An unfinalized consolidation never applies -/

/-- **Each pair that the upgrade applies rests on two finalized entries.**

`upgrade_to_pq` first drops every registration last written after the finalized slot (a38bf7c07).

Then the registration pass applies a sublist of `get_consolidation_targets` of the filtered state.

So the source's consolidation entry and the target's self-registration are finalized in `pre`.

No premise on `pre` is needed. -/
theorem appliedConsolidations_finalized {pre : BeaconState preset .hegota}
    {source target : ValidatorIndex}
    (member : (source, target) ∈ appliedConsolidations (removeUnfinalizedPqRegistrations pre)) :
    (∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
      r.validatorIndex = source ∧ r.targetIndex = target) ∧
    (∃ t ∈ (pre.validatorPqRegistrations (by decide)).data,
      t.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
      t.validatorIndex = target ∧ t.targetIndex = target) := by
  obtain ⟨r, rIn, -, rSource, rTarget, t, tIn, tOwner⟩ :=
    getConsolidationTargets_mem rfl _ ((appliedConsolidations_sublist _).subset member)
  obtain ⟨rIn, rSlot⟩ := mem_removeUnfinalizedPqRegistrations.mp rIn
  obtain ⟨tIn, tSelf, -⟩ := mem_upgradeValidatorRegistrations.mp tIn
  obtain ⟨tIn, tSlot⟩ := mem_removeUnfinalizedPqRegistrations.mp tIn
  exact ⟨⟨r, rIn, rSlot, rSource, rTarget⟩, ⟨t, tIn, tSlot, tOwner, tSelf.trans tOwner⟩⟩

/-- **An unfinalized consolidation never applies.**

Let every registration of `source` in `pre` be last written after the finalized slot.

Then the upgrade applies no pair with that source.

This holds at the level of pairs only: `source` may still receive the balance of another source. -/
theorem appliedConsolidations_unfinalized {pre : BeaconState preset .hegota}
    {source : ValidatorIndex}
    (late : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = source →
      pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < r.slot.toNat)
    (target : ValidatorIndex) :
    (source, target) ∉ appliedConsolidations (removeUnfinalizedPqRegistrations pre) := by
  intro member
  obtain ⟨⟨r, rIn, slot, named, -⟩, -⟩ := appliedConsolidations_finalized member
  exact absurd slot (Nat.not_le_of_lt (late r rIn named))

end EthLib.Consensus.MassConsolidation
