module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Accounting
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.History
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The consolidations that the PQ upgrade selects

At 9950691c4 the registered prefix is every stored entry into another validator, in order.

The suffix is the entire pending queue, in FIFO order (izar/fork.md:136–142).

Neither part checks its target: the loop skips a pair whose target has no threshold.

The first loop records a threshold exactly at each kept self-registration.

So `heldPairs`, the registered pairs into such a target, are the ones the loop can apply.

Distinct registration owners give one-hop paths only for them.

Queued sources can repeat, and queued targets can be sources.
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

/-! ## Thresholds -/

/-- The first loop over some registrations adds a position exactly when one of them names it. -/
private theorem foldlM_upgradeCredentialsStep_contains :
    ∀ {l : List ValidatorPQRegistration} {b b' : BeaconState preset .hegota}
      {th th' : Std.TreeMap Nat Gwei},
      l.foldlM upgradeCredentialsStep (b, th) = .ok (b', th') → ∀ i,
        (th'.contains i = true ↔ th.contains i = true ∨ ∃ r ∈ l, r.validatorIndex.toNat = i)
  | [], b, b', th, th', ok, i => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp
  | r :: rest, b, b', th, th', ok, i => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨b1, th1⟩, step, tail⟩ := ok
    obtain ⟨v, t, -, -, rfl, rfl⟩ := upgradeCredentialsStep_ok step
    rw [foldlM_upgradeCredentialsStep_contains tail i, Std.TreeMap.contains_insert,
      List.exists_mem_cons]
    by_cases same : r.validatorIndex.toNat = i <;> simp [same]

/-- **Each kept self-registration, and nothing else, has a threshold.**

The first loop records one for every registration that `get_validator_pq_registrations` keeps.

It needs no premise on owners, credentials or balances. -/
theorem upgradeCredentials_contains_iff_kept {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds))
    (i : Nat) :
    thresholds.contains i = true ↔
      ∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  rw [foldlM_upgradeCredentialsStep_contains ok i]
  simp

/-! ## The pairs -/

/-- The prefix before the pending queue: every stored entry into another validator. -/
def registeredPairs (s : BeaconState preset .hegota) : List (ValidatorIndex × ValidatorIndex) :=
  consolidationPairs (s.validatorPqRegistrations (by decide)).data []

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

/-- **The finality filter removes registrations, not queued pairs.**

After it, the registered prefix reads the kept entries.

The whole pending queue of the Heze state follows it, in FIFO order. -/
theorem getConsolidationTargets_removeUnfinalizedRegistrations (pre : BeaconState preset .hegota) :
    getConsolidationTargets (removeUnfinalizedRegistrations pre) =
      registeredPairs (removeUnfinalizedRegistrations pre) ++
        (pre.pendingConsolidations (by decide)).data.toList.map
          (fun q => (q.sourceIndex, q.targetIndex)) :=
  getConsolidationTargets_eq_append _

/-- A registered pair is a stored entry into another validator. Its target need not hold a key. -/
theorem mem_registeredPairs_iff {s : BeaconState preset .hegota}
    {source target : ValidatorIndex} :
    (source, target) ∈ registeredPairs s ↔ source ≠ target ∧
      ∃ r ∈ (s.validatorPqRegistrations (by decide)).data,
        r.validatorIndex = source ∧ r.targetIndex = target := by
  simp only [registeredPairs, consolidationPairs, List.map_nil, List.append_nil, List.mem_map,
    List.mem_filter, Array.mem_toList_iff, Prod.mk.injEq, isConsolidationEntry]
  constructor
  · rintro ⟨r, ⟨rIn, entry⟩, rfl, rfl⟩
    exact ⟨(bne_iff_ne.mp entry).symm, r, rIn, rfl, rfl⟩
  · rintro ⟨apart, r, rIn, rfl, rfl⟩
    exact ⟨r, ⟨rIn, bne_iff_ne.mpr apart.symm⟩, rfl, rfl⟩

theorem registeredPairs_sources_nodup {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    ((registeredPairs s).map Prod.fst).Nodup := by
  unfold OwnersDistinct at owners
  simp only [registeredPairs, consolidationPairs, List.map_nil, List.append_nil, List.map_map]
  exact owners.sublist (List.filter_sublist.map _)

/-- With distinct owners, a repeated pair has at most one occurrence in the registered prefix.

Its other occurrences come from the queue. -/
theorem count_registeredPairs_le_one {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) (p : ValidatorIndex × ValidatorIndex) :
    (registeredPairs s).count p ≤ 1 :=
  List.nodup_iff_count.mp ((registeredPairs_sources_nodup owners).of_map Prod.fst
    fun _ _ apart same => apart (congrArg Prod.fst same)) p

/-- **A target with a kept self-registration is no registered source.**

By distinct owners, that self-registration is its only entry. -/
theorem not_mem_registeredSources {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) {target : ValidatorIndex}
    (held : ∃ t ∈ upgradeValidatorRegistrations s, t.validatorIndex = target) :
    target ∉ (registeredPairs s).map Prod.fst := by
  intro named
  obtain ⟨t, kept, rfl⟩ := held
  obtain ⟨tIn, self, -⟩ := mem_upgradeValidatorRegistrations.mp kept
  obtain ⟨⟨source, target⟩, other, same⟩ := List.mem_map.mp named
  obtain ⟨apart, r, rIn, rOwner, rTarget⟩ := mem_registeredPairs_iff.mp other
  have eq := eq_of_owner owners (Array.mem_toList_iff.mpr rIn) (Array.mem_toList_iff.mpr tIn)
    (rOwner.trans same)
  subst eq
  exact apart (rOwner.symm.trans (self.symm.trans rTarget))

/-! ## The registered pairs the loop can apply -/

/-- The registered pairs whose target keeps a self-registration, so has a threshold. -/
def heldPairs (s : BeaconState preset .hegota) : List (ValidatorIndex × ValidatorIndex) :=
  (registeredPairs s).filter fun p =>
    (upgradeValidatorRegistrations s).any (·.validatorIndex == p.2)

theorem mem_heldPairs_iff {s : BeaconState preset .hegota} {source target : ValidatorIndex} :
    (source, target) ∈ heldPairs s ↔ (source, target) ∈ registeredPairs s ∧
      ∃ t ∈ upgradeValidatorRegistrations s, t.validatorIndex = target := by
  simp only [heldPairs, List.mem_filter, Array.any_eq_true', beq_iff_eq]

/-- The registered pairs outside `heldPairs` name a target with no threshold. -/
theorem not_contains_of_not_held {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds))
    {p : ValidatorIndex × ValidatorIndex} (registered : p ∈ registeredPairs pre)
    (outside : p ∉ heldPairs pre) : thresholds.contains p.2.toNat = false := by
  rw [Bool.eq_false_iff]
  intro has
  obtain ⟨t, kept, named⟩ := (upgradeCredentials_contains_iff_kept ok _).mp has
  exact outside (mem_heldPairs_iff.mpr ⟨registered, t, kept, UInt64.toNat_inj.mp named⟩)

theorem heldPairs_sublist (s : BeaconState preset .hegota) :
    (heldPairs s).Sublist (registeredPairs s) :=
  List.filter_sublist

theorem heldPairs_sources_nodup {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    ((heldPairs s).map Prod.fst).Nodup :=
  (registeredPairs_sources_nodup owners).sublist ((heldPairs_sublist s).map _)

/-- No held target is a registered source, so none is a held source. -/
theorem heldPairs_target_not_mem_sources {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    ∀ p ∈ heldPairs s, p.2 ∉ (heldPairs s).map Prod.fst := by
  rintro ⟨source, target⟩ member named
  exact not_mem_registeredSources owners (mem_heldPairs_iff.mp member).2
    (((heldPairs_sublist s).map _).subset named)

/-- No two held pairs form a path: the target of one is never the source of another. -/
theorem heldPairs_target_ne_source {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {p q : ValidatorIndex × ValidatorIndex} (first : p ∈ heldPairs s)
    (second : q ∈ heldPairs s) : p.2 ≠ q.1 := fun same =>
  heldPairs_target_not_mem_sources owners p first
    (same ▸ List.mem_map_of_mem second)

/-- The held pairs are ranked: sources at zero and targets at one. -/
theorem ranked_heldPairs {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide)) :
    Ranked fun source target => (source, target) ∈ heldPairs s := by
  refine ⟨fun i => if i ∈ (heldPairs s).map Prod.snd then 1 else 0, ?_⟩
  intro source target member
  have isTarget : target ∈ (heldPairs s).map Prod.snd :=
    List.mem_map_of_mem (f := Prod.snd) member
  have notTarget : source ∉ (heldPairs s).map Prod.snd := by
    intro named
    obtain ⟨p, inP, rfl⟩ := List.mem_map.mp named
    exact heldPairs_target_not_mem_sources owners p inP
      (List.mem_map_of_mem (f := Prod.fst) member)
  simp [isTarget, notTarget]

/-- Each held source's balance reaches its own target in one hop of the transfer pass. -/
theorem destination_heldPairs {s : BeaconState preset .hegota}
    (owners : OwnersDistinct s (by decide))
    {p : ValidatorIndex × ValidatorIndex} (member : p ∈ heldPairs s) :
    destination (heldPairs s) p.1 = p.2 :=
  oneHop (heldPairs_sources_nodup owners) (heldPairs_target_not_mem_sources owners) member

/-- Each held pair has distinct endpoints, both in any list `xs` that holds every owner.

This discharges `valid` of `weighted`, `conserved`, `credit` and `orderIndependent`.

A registered pair outside `heldPairs` can name a target past the registry. -/
theorem heldPairs_valid {s : BeaconState preset .hegota} {xs : List ValidatorIndex}
    (inside : ∀ r ∈ (s.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs) :
    ∀ e ∈ heldPairs s, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 := by
  rintro ⟨source, target⟩ member
  obtain ⟨registered, t, tIn, tOwner⟩ := mem_heldPairs_iff.mp member
  obtain ⟨apart, r, rIn, rSource, -⟩ := mem_registeredPairs_iff.mp registered
  exact ⟨rSource ▸ inside r rIn,
    tOwner ▸ inside t (mem_upgradeValidatorRegistrations.mp tIn).1, apart⟩

/-! ## The finality filter -/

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

/-- A registered pair survives finality. No key filter applies to it. -/
theorem mem_registeredPairs_removeUnfinalizedRegistrations_iff
    {pre : BeaconState preset .hegota} {source target : ValidatorIndex} :
    (source, target) ∈ registeredPairs (removeUnfinalizedRegistrations pre) ↔
      source ≠ target ∧ ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        r.validatorIndex = source ∧ r.targetIndex = target := by
  rw [mem_registeredPairs_iff]
  constructor
  · rintro ⟨apart, r, rIn, rSource, rTarget⟩
    obtain ⟨stored, slot⟩ := mem_removeUnfinalizedRegistrations.mp rIn
    exact ⟨apart, r, stored, slot, rSource, rTarget⟩
  · rintro ⟨apart, r, stored, slot, rSource, rTarget⟩
    exact ⟨apart, r, mem_removeUnfinalizedRegistrations.mpr ⟨stored, slot⟩, rSource, rTarget⟩

/-- A held pair survives finality, and its target's self-registration also survives the key filter.
-/
theorem mem_heldPairs_removeUnfinalizedRegistrations_iff
    {pre : BeaconState preset .hegota} {source target : ValidatorIndex} :
    (source, target) ∈ heldPairs (removeUnfinalizedRegistrations pre) ↔
      source ≠ target ∧ (∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        r.validatorIndex = source ∧ r.targetIndex = target) ∧
        ∃ t ∈ (pre.validatorPqRegistrations (by decide)).data,
          t.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
          t.validatorIndex = target ∧ t.targetIndex = target ∧
          (∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey t.pqData) := by
  rw [mem_heldPairs_iff, mem_registeredPairs_removeUnfinalizedRegistrations_iff, and_assoc]
  apply and_congr_right
  intro -
  apply and_congr_right
  intro -
  constructor
  · rintro ⟨t, tIn, tOwner⟩
    obtain ⟨tListed, self, tKey⟩ := mem_upgradeValidatorRegistrations.mp tIn
    obtain ⟨tStored, tSlot⟩ := mem_removeUnfinalizedRegistrations.mp tListed
    exact ⟨t, tStored, tSlot, tOwner, self.trans tOwner, tKey⟩
  · rintro ⟨t, tStored, tSlot, tOwner, self, tKey⟩
    exact ⟨t, mem_upgradeValidatorRegistrations.mpr
      ⟨mem_removeUnfinalizedRegistrations.mpr ⟨tStored, tSlot⟩, self.trans tOwner.symm, tKey⟩,
      tOwner⟩

/-- `heldPairs_valid` on the filtered state, from the owners of the Heze state. -/
theorem heldPairs_removeUnfinalizedRegistrations_valid
    {pre : BeaconState preset .hegota} {xs : List ValidatorIndex}
    (inside : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs) :
    ∀ e ∈ heldPairs (removeUnfinalizedRegistrations pre),
      e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 :=
  heldPairs_valid fun r member =>
    inside r (mem_removeUnfinalizedRegistrations.mp member).1

/-- An entry last written after the finalized slot leaves its validator out of every held pair.

Its validator is neither a source nor a held target, and no earlier version of its entry counts.

It can still be the target of a registered pair, which the loop skips for want of a threshold. -/
theorem heldPairs_removeUnfinalizedRegistrations_ne_of_late
    {pre : BeaconState preset .hegota} (owners : OwnersDistinct pre (by decide))
    {r : ValidatorPQRegistration} (stored : r ∈ (pre.validatorPqRegistrations (by decide)).data)
    (late : pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < r.slot.toNat)
    {p : ValidatorIndex × ValidatorIndex}
    (member : p ∈ heldPairs (removeUnfinalizedRegistrations pre)) :
    p.1 ≠ r.validatorIndex ∧ p.2 ≠ r.validatorIndex := by
  obtain ⟨-, ⟨u, uIn, uSlot, uSource, -⟩, t, tIn, tSlot, tOwner, -⟩ :=
    mem_heldPairs_removeUnfinalizedRegistrations_iff.mp member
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
