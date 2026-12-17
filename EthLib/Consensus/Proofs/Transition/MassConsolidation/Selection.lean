module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Accounting
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.History
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The consolidations that the PQ upgrade selects

At 57b4de616 the registered prefix uses nonlegacy entries and self-registered targets.
The suffix is the entire pending queue. Distinct registration owners give one-hop paths
only for the prefix: queued sources can repeat, and queued targets can be sources.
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

/-- The self-registrations kept by `get_validator_pq_registrations`, entry by entry. -/
private theorem mem_upgradeValidatorRegistrations {s : BeaconState preset .hegota}
    {t : ValidatorPQRegistration} :
    t ∈ upgradeValidatorRegistrations s ↔ t ∈ (s.validatorPqRegistrations (by decide)).data ∧
      t.targetIndex = t.validatorIndex ∧
      ∀ v ∈ s.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey t.pqData := by
  rw [upgradeValidatorRegistrations_eq_filter, Array.mem_filter]
  simp [isConsolidationEntry]

/-- The prefix before the pending queue. -/
def registeredPairs (s : BeaconState preset .hegota) : List (ValidatorIndex × ValidatorIndex) :=
  consolidationPairs (nonLegacyRegistrations s) []

/-- The suffix preserves order and multiplicity, even for ineligible targets. -/
theorem getConsolidationTargets_eq_append (s : BeaconState preset .hegota) :
    getConsolidationTargets s = registeredPairs s ++
      (s.pendingConsolidations (by decide)).data.toList.map (fun q => (q.sourceIndex, q.targetIndex)) := by
  simp [getConsolidationTargets, registeredPairs, consolidationPairs]

/-- A pair is selected when it is a registered pair or a pair of the pending queue. -/
theorem mem_getConsolidationTargets_iff {s : BeaconState preset .hegota}
    {p : ValidatorIndex × ValidatorIndex} :
    p ∈ getConsolidationTargets s ↔ p ∈ registeredPairs s ∨
      ∃ q ∈ (s.pendingConsolidations (by decide)).data, (q.sourceIndex, q.targetIndex) = p := by
  rw [getConsolidationTargets_eq_append, List.mem_append, List.mem_map]
  simp only [Array.mem_toList_iff]

/-- A pair occurs as often as in the registered prefix and in the queue together.

So a repeated pair or endpoint keeps all its occurrences, in their order. -/
theorem count_getConsolidationTargets (s : BeaconState preset .hegota)
    (p : ValidatorIndex × ValidatorIndex) :
    (getConsolidationTargets s).count p = (registeredPairs s).count p +
      ((s.pendingConsolidations (by decide)).data.toList.map
        fun q => (q.sourceIndex, q.targetIndex)).count p := by
  rw [getConsolidationTargets_eq_append, List.count_append]

/-- **The filters remove registrations, not queued pairs.**

After the finality filter, the registered prefix reads the kept entries.

The whole pending queue of the Heze state follows it, in FIFO order.

Neither the finality filter nor the legacy-key filter removes a queued pair. -/
theorem getConsolidationTargets_removeUnfinalizedRegistrations (pre : BeaconState preset .hegota) :
    getConsolidationTargets (removeUnfinalizedRegistrations pre) =
      registeredPairs (removeUnfinalizedRegistrations pre) ++
        (pre.pendingConsolidations (by decide)).data.toList.map
          (fun q => (q.sourceIndex, q.targetIndex)) :=
  getConsolidationTargets_eq_append _

theorem mem_registeredPairs_iff {s : BeaconState preset .hegota}
    {source target : ValidatorIndex} :
    (source, target) ∈ registeredPairs s ↔ source ≠ target ∧
      ∃ r ∈ nonLegacyRegistrations s, r.validatorIndex = source ∧ r.targetIndex = target ∧
        ∃ t ∈ upgradeValidatorRegistrations s, t.validatorIndex = target := by
  simp only [registeredPairs, consolidationPairs, List.map_nil, List.append_nil, List.mem_map,
    List.mem_filter, Array.mem_toList_iff, Bool.and_eq_true, Prod.mk.injEq]
  constructor
  · rintro ⟨r, ⟨rIn, entry, registered⟩, rfl, rfl⟩
    obtain ⟨t, tIn, named⟩ := Array.any_eq_true'.mp registered
    exact ⟨(bne_iff_ne.mp entry).symm, r, rIn, rfl, rfl, t, tIn, by simpa using named⟩
  · rintro ⟨apart, r, rIn, rfl, rfl, t, tIn, named⟩
    exact ⟨r, ⟨rIn, bne_iff_ne.mpr apart.symm,
      Array.any_eq_true'.mpr ⟨t, tIn, by simp [named]⟩⟩, rfl, rfl⟩

theorem registeredPairs_sources_nodup {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    ((registeredPairs s).map Prod.fst).Nodup := by
  unfold OwnersDistinct at owners
  simp only [registeredPairs, consolidationPairs, List.map_nil, List.append_nil, List.map_map,
    nonLegacyRegistrations, Array.toList_filter]
  exact owners.sublist ((List.filter_sublist.trans List.filter_sublist).map _)

/-- With distinct owners, a repeated pair has at most one occurrence in the registered prefix.

Its other occurrences come from the queue. -/
theorem count_registeredPairs_le_one {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) (p : ValidatorIndex × ValidatorIndex) :
    (registeredPairs s).count p ≤ 1 :=
  List.nodup_iff_count.mp ((registeredPairs_sources_nodup owners).of_map Prod.fst
    fun _ _ apart same => apart (congrArg Prod.fst same)) p

/-- No selected target is also a selected source.

A target holds a self-registration, which by distinct owners is its only entry. -/
theorem registeredPairs_target_not_mem_sources {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    ∀ p ∈ registeredPairs s, p.2 ∉ (registeredPairs s).map Prod.fst := by
  rintro ⟨source, target⟩ member named
  obtain ⟨-, -, -, -, -, t, kept, tOwner⟩ := mem_registeredPairs_iff.mp member
  obtain ⟨tIn, self, -⟩ := mem_upgradeValidatorRegistrations.mp kept
  have tSelf := self.trans tOwner
  obtain ⟨⟨source', target'⟩, other, rfl⟩ := List.mem_map.mp named
  obtain ⟨apart, r, keptR, rOwner, rTarget, -⟩ := mem_registeredPairs_iff.mp other
  have rIn := (Array.mem_filter.mp keptR).1
  have same := eq_of_owner owners (Array.mem_toList_iff.mpr rIn) (Array.mem_toList_iff.mpr tIn)
    (rOwner.trans tOwner.symm)
  subst same
  exact apart (rTarget.symm.trans tSelf |>.symm)

/-- No two selected pairs form a path: the target of one is never the source of another. -/
theorem registeredPairs_target_ne_source {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {p q : ValidatorIndex × ValidatorIndex} (first : p ∈ registeredPairs s)
    (second : q ∈ registeredPairs s) : p.2 ≠ q.1 := fun same =>
  registeredPairs_target_not_mem_sources owners p first
    (same ▸ List.mem_map_of_mem second)

/-- The selected pairs are ranked: sources at zero and targets at one. -/
theorem ranked_registeredPairs {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    Ranked fun source target => (source, target) ∈ registeredPairs s := by
  refine ⟨fun i => if i ∈ (registeredPairs s).map Prod.snd then 1 else 0, ?_⟩
  intro source target member
  have isTarget : target ∈ (registeredPairs s).map Prod.snd :=
    List.mem_map_of_mem (f := Prod.snd) member
  have notTarget : source ∉ (registeredPairs s).map Prod.snd := by
    intro named
    obtain ⟨p, inP, rfl⟩ := List.mem_map.mp named
    exact registeredPairs_target_not_mem_sources owners p inP
      (List.mem_map_of_mem (f := Prod.fst) member)
  simp [isTarget, notTarget]

/-- Each selected source's balance reaches its own target in one hop of the transfer pass. -/
theorem destination_registeredPairs {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {p : ValidatorIndex × ValidatorIndex} (member : p ∈ registeredPairs s) :
    destination (registeredPairs s) p.1 = p.2 :=
  oneHop (registeredPairs_sources_nodup owners)
    (registeredPairs_target_not_mem_sources owners) member

/-- Each selected pair has distinct endpoints, both in any list `xs` that holds every owner.

This discharges `valid` of `weighted`, `conserved`, `credit` and `orderIndependent`.

Distinct owners alone do not: an empty registry with entries 1 → 2 and 2 → 2 selects (1, 2). -/
theorem registeredPairs_valid {s : BeaconState preset .hegota} {xs : List ValidatorIndex}
    (inside : ∀ r ∈ (s.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs) :
    ∀ e ∈ registeredPairs s, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 := by
  rintro ⟨source, target⟩ member
  obtain ⟨apart, r, rIn, rSource, -, t, tIn, tOwner⟩ := mem_registeredPairs_iff.mp member
  exact ⟨rSource ▸ inside r (Array.mem_filter.mp rIn).1,
    tOwner ▸ inside t (mem_upgradeValidatorRegistrations.mp tIn).1, apart⟩

/-- The finality filter keeps exactly the entries written at or before its cutoff. -/
private theorem mem_removeUnfinalizedRegistrations {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration} :
    r ∈ ((removeUnfinalizedRegistrations pre).validatorPqRegistrations (by decide)).data ↔
      r ∈ (pre.validatorPqRegistrations (by decide)).data ∧
        r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  simp [Array.mem_filter]

/-- The finality filter keeps the owners distinct. -/
theorem ownersDistinct_removeUnfinalizedRegistrations {pre : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide)) :
    OwnersDistinct (removeUnfinalizedRegistrations pre) (by decide) := by
  unfold OwnersDistinct at *
  simp only [Array.toList_filter]
  exact owners.sublist (List.filter_sublist.map _)

/-- Both entries survive finality and the legacy-key filter. -/
theorem mem_registeredPairs_removeUnfinalizedRegistrations_iff
    {pre : BeaconState preset .hegota} {source target : ValidatorIndex} :
    (source, target) ∈ registeredPairs (removeUnfinalizedRegistrations pre) ↔
      source ≠ target ∧ ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        (∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey r.pqData) ∧
        r.validatorIndex = source ∧ r.targetIndex = target ∧
        ∃ t ∈ (pre.validatorPqRegistrations (by decide)).data,
          t.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
          t.validatorIndex = target ∧ t.targetIndex = target ∧
          (∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey t.pqData) := by
  rw [mem_registeredPairs_iff]
  have fresh (r : ValidatorPQRegistration) :
      r ∈ nonLegacyRegistrations (removeUnfinalizedRegistrations pre) ↔
        r ∈ ((removeUnfinalizedRegistrations pre).validatorPqRegistrations (by decide)).data ∧
        ∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey r.pqData := by
    rw [nonLegacyRegistrations_eq_filter, Array.mem_filter]
    simp
  constructor
  · rintro ⟨apart, r, rIn, rSource, rTarget, t, tIn, tOwner⟩
    obtain ⟨listed, key⟩ := (fresh r).mp rIn
    obtain ⟨stored, slot⟩ := mem_removeUnfinalizedRegistrations.mp listed
    obtain ⟨tListed, self, tKey⟩ := mem_upgradeValidatorRegistrations.mp tIn
    obtain ⟨tStored, tSlot⟩ := mem_removeUnfinalizedRegistrations.mp tListed
    exact ⟨apart, r, stored, slot, key, rSource, rTarget, t, tStored, tSlot, tOwner,
      self.trans tOwner, tKey⟩
  · rintro ⟨apart, r, stored, slot, key, rSource, rTarget, t, tStored, tSlot, tOwner, self, tKey⟩
    exact ⟨apart, r, (fresh r).mpr ⟨mem_removeUnfinalizedRegistrations.mpr ⟨stored, slot⟩, key⟩,
      rSource, rTarget, t, mem_upgradeValidatorRegistrations.mpr
        ⟨mem_removeUnfinalizedRegistrations.mpr ⟨tStored, tSlot⟩, self.trans tOwner.symm, tKey⟩,
      tOwner⟩

/-- `registeredPairs_valid` on the filtered state, from the owners of the Heze state. -/
theorem registeredPairs_removeUnfinalizedRegistrations_valid
    {pre : BeaconState preset .hegota} {xs : List ValidatorIndex}
    (inside : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs) :
    ∀ e ∈ registeredPairs (removeUnfinalizedRegistrations pre),
      e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 :=
  registeredPairs_valid fun r member =>
    inside r (mem_removeUnfinalizedRegistrations.mp member).1

/-- An entry last written after the finalized slot leaves its validator out of every pair.

Its validator is neither a source nor a target, and no earlier version of its entry counts. -/
theorem registeredPairs_removeUnfinalizedRegistrations_ne_of_late
    {pre : BeaconState preset .hegota} (owners : OwnersDistinct pre (by decide))
    {r : ValidatorPQRegistration} (stored : r ∈ (pre.validatorPqRegistrations (by decide)).data)
    (late : pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < r.slot.toNat)
    {p : ValidatorIndex × ValidatorIndex}
    (member : p ∈ registeredPairs (removeUnfinalizedRegistrations pre)) :
    p.1 ≠ r.validatorIndex ∧ p.2 ≠ r.validatorIndex := by
  obtain ⟨-, u, uIn, uSlot, -, uSource, -, t, tIn, tSlot, tOwner, -⟩ :=
    mem_registeredPairs_removeUnfinalizedRegistrations_iff.mp member
  have only (x : ValidatorPQRegistration)
      (xIn : x ∈ (pre.validatorPqRegistrations (by decide)).data)
      (slot : x.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
      x.validatorIndex ≠ r.validatorIndex := fun same => by
    have := eq_of_owner owners (Array.mem_toList_iff.mpr xIn)
      (Array.mem_toList_iff.mpr stored) same
    subst this
    omega
  exact ⟨uSource ▸ only u uIn uSlot, tOwner ▸ only t tIn tSlot⟩

end EthLib.Consensus.MassConsolidation
