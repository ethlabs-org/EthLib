import PqRing.Keys
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The upgrade carries keys unstamped, and starts the key invariants of PQ

Ring lane R2, rows U4 and K1, and the base of K0 and K2 (#13 r607, r640). Spec: consensus-specs
`pq-fast/gloas-min-ring` at ff6b25d3e, `specs/_features/pq/fork.md`, `upgrade_to_pq`, on the ring
model's `upgradeToPqRing`.

`upgrade_to_pq` runs `merge_consolidation_registrations(pre)`, which drops every consolidation
entry, then copies the registrations as they stand. `compute_validators` exits every validator
that is not registered and changes no other one; nothing writes an eligibility epoch. So a carried
registration keeps its Heze bytes, there is no stamp, and every validator the upgrade does not
register has exited by the upgrade epoch.

The statements, on `upgradeToPqRing config rc pre = .ok r`:
- `mergeConsolidationRegistrations_spec`: the merge keeps the registrations that are not
  consolidation entries, in order, and keeps the finalized checkpoint, the slot, the size of the
  registry and every eligibility epoch.
- U4.1 `upgradeToPqRing_registrations`, U4.2 `upgradeToPqRing_keyOf`, U4.3
  `upgradeToPqRing_eligibilityOf` (no stamp), U4.4 `upgradeToPqRing_finalized`.
- U4.5 `carried_keys_agree_ring`: PQ preserves agreement or disagreement of carried registration
  data at the two Heze tips. Writes after their last shared finalized checkpoint can make the tips
  disagree; `HezeKeyControl` shows one such case.
- U4.6 `upgradeToPqRing_distinct`: from Heze's `PqRegistrationsDistinct`, every registration after
  the upgrade holds a key, and the keys and the owners are distinct (PQ-FORK.md:1664).
- The base of K0: `upgradeToPqRing_exited`, `Exited F r.beacon` at the upgrade epoch `F`.
- The base of K2: `upgradeToPqRing_inRange_iff`, after a successful upgrade `InRange r.beacon`
  holds exactly when the Heze key entries name only existing validators (`KeyEntriesInRange`);
  consolidation entries are dropped, and an unmatched one is never read. It does not follow from
  the upgrade's success alone: the upgrade reads a key registration only through `contains`
  tests (#13/7568658659). `HezeInRange pre` is a sufficient form (`HezeInRange.keyEntries`), which
  the Heze writers keep (`HezeInRange.processValidatorPqRegistrationRequest`,
  `.removeValidatorPqRegistration`) and which `PqRing.HezeKeys` proves on a run from genesis.
- K1 `cohortKey_kept`: on a PQ segment from `r`, a validator registered at the upgrade keeps its
  Heze key.
- The K0 and K2 headlines from the upgrade: `upgrade_registered_of_active` and
  `upgrade_depositKey` (premise: no registration at the deposit's state names the new index), with
  the K2 corollaries `upgrade_depositKey_of_keyEntries` and `upgrade_depositKey_of_hezeInRange`.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## The merge (fork.md:145–206, EthLib's `mergeConsolidationRegistrations`) -/

/-- What the merge's balance and validator writes keep of a Heze state. -/
def MergeKept (pre a : BeaconState preset .hegota) : Prop :=
  (a.validatorPqRegistrations (by decide)).data = (pre.validatorPqRegistrations (by decide)).data ∧
    a.finalizedCheckpoint = pre.finalizedCheckpoint ∧ a.slot = pre.slot ∧
    a.validators.data.size = pre.validators.data.size ∧
    ∀ i : Nat, a.validators.data[i]?.map (·.activationEligibilityEpoch) =
      pre.validators.data[i]?.map (·.activationEligibilityEpoch)

theorem MergeKept.refl (pre : BeaconState preset .hegota) : MergeKept pre pre :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- A balance write keeps what `MergeKept` reads. -/
theorem MergeKept.setBalance {pre a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {balance : Gwei} (kept : MergeKept pre a) (ok : a.setBalance index balance = .ok b) :
    MergeKept pre b := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact kept

/-- An increase of a balance keeps what `MergeKept` reads. -/
theorem MergeKept.increaseBalance {pre a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {delta : Gwei} (kept : MergeKept pre a) (ok : increaseBalance a index delta = .ok b) :
    MergeKept pre b := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  exact kept.setBalance set

/-- A validator write that keeps the eligibility epoch at its index keeps what `MergeKept`
reads. -/
theorem MergeKept.setValidator {pre a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {old new : Validator} (kept : MergeKept pre a) (found : a.validators.data[index.toNat]? = some old)
    (same : new.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (ok : a.setValidator index new = .ok b) : MergeKept pre b := by
  obtain ⟨inside, rfl⟩ := setValidator_ok ok
  obtain ⟨regs, finalized, slot, size, eligible⟩ := kept
  refine ⟨regs, finalized, slot, by simpa [BeaconState.putValidator] using size, fun i => ?_⟩
  rw [← eligible i]
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.set, Array.getElem?_set]
  split
  · next hit =>
    subst hit
    rw [found]
    simp [same]
  · rfl

/-- The validators a balance write reads stay. -/
theorem setBalance_validators {a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {balance : Gwei} (ok : a.setBalance index balance = .ok b) : b.validators = a.validators := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  rfl

/-- The validators an increase of a balance reads stay. -/
theorem increaseBalance_validators {a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {delta : Gwei} (ok : increaseBalance a index delta = .ok b) : b.validators = a.validators := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  exact setBalance_validators set

set_option linter.unusedTactic false in
/-- **The merge keeps only key entries, and writes no eligibility epoch.** -/
theorem mergeConsolidationRegistrations_spec {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (merged.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) ∧
      merged.finalizedCheckpoint = pre.finalizedCheckpoint ∧ merged.slot = pre.slot ∧
      merged.validators.data.size = pre.validators.data.size ∧
      ∀ i : Nat, merged.validators.data[i]?.map (·.activationEligibilityEpoch) =
        pre.validators.data[i]?.map (·.activationEligibilityEpoch) := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next result firstOk =>
  obtain ⟨one, targetOf⟩ := result
  have keptOne : MergeKept pre one := by
    refine foldlM_invariant (P := fun acc => MergeKept pre acc.1) ?_ (MergeKept.refl pre) firstOk
    rintro ⟨a, t⟩ registration ⟨b, t'⟩ kept step
    unfold mergeConsolidationEntry at step
    simp only [bind, Except.bind, pure, Except.pure] at step
    repeat' split at step
    all_goals (first
      | (cases step; done)
      | (cases step; exact kept)
      | (cases step; skip))
    have found := getValidator_eq_ok_iff.mp
      ‹getValidator a registration.validatorIndex = Except.ok _›
    have increased := ‹increaseBalance a _ _ = Except.ok _›
    have zeroed := ‹BeaconState.setBalance _ registration.validatorIndex 0 = Except.ok _›
    have foundLater := found
    rw [← increaseBalance_validators increased, ← setBalance_validators zeroed] at foundLater
    have written := ‹BeaconState.setValidator _ registration.validatorIndex _ = Except.ok _›
    exact ((kept.increaseBalance increased).setBalance zeroed).setValidator foundLater (by rfl) written
  split at ok
  · cases ok
  next two secondOk =>
  have keptTwo : MergeKept pre two := by
    refine foldlM_invariant (P := MergeKept pre) ?_ keptOne secondOk
    intro a target b kept step
    unfold setTargetEffectiveBalance at step
    simp only [bind, Except.bind] at step
    repeat' split at step
    all_goals (first | (cases step; done) | skip)
    all_goals
      exact kept.setValidator (getValidator_eq_ok_iff.mp ‹getValidator a target = Except.ok _›)
        (by simp [setMaxEffectiveBalance]) step
  cases ok
  obtain ⟨regs, finalized, slot, size, eligible⟩ := keptTwo
  exact ⟨by rw [← regs], finalized, slot, size, eligible⟩

/-! ## The ring's upgrade -/

/-- EthLib's merged upgrade copies the registrations, the finalized checkpoint and the slot. -/
theorem upgradeToPqMerged_carries {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config pre = .ok post) :
    (post.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint ∧ post.slot = pre.slot := by
  unfold upgradeToPqMerged at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  exact ⟨rfl, rfl, rfl⟩

/-- The ring's `compute_validators` keeps the registry's size, keeps a registered validator, and
for any other one lowers the exit epoch to the upgrade epoch; it moves no activation or
eligibility epoch. -/
theorem computeValidators_ring_spec {config : Config} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : Ring.computeValidators config pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (j : Nat) (hj : j < pre.validators.data.size) (ho : j < out.size),
        (((pre.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).contains
            j.toUInt64 = true → out[j] = pre.validators.data[j]) ∧
        (((pre.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).contains
            j.toUInt64 = false →
          out[j].exitEpoch = min pre.validators.data[j].exitEpoch (getCurrentEpoch pre)) ∧
        out[j].activationEpoch = pre.validators.data[j].activationEpoch ∧
        out[j].activationEligibilityEpoch = pre.validators.data[j].activationEligibilityEpoch := by
  unfold Ring.computeValidators at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  have size : pre.validators.data.toList.zipIdx.toArray.size = pre.validators.data.size := by simp
  refine ⟨len.trans size, fun j hj ho => ?_⟩
  have step := mapped j (size ▸ hj) ho
  have read : pre.validators.data.toList.zipIdx.toArray[j]'(size ▸ hj) =
      (pre.validators.data[j], j) := by simp
  rw [read] at step
  simp only [bind, Except.bind, pure, Except.pure] at step
  by_cases c : ((pre.validatorPqRegistrations (by decide)).data.toList.map
      (·.validatorIndex)).contains j.toUInt64 = true
  · simp only [c, ↓reduceIte] at step
    rw [← Except.ok.inj step]
    refine ⟨fun _ => rfl, fun h => ?_, rfl, rfl⟩
    rw [c] at h; cases h
  · have off : ((pre.validatorPqRegistrations (by decide)).data.toList.map
        (·.validatorIndex)).contains j.toUInt64 = false := by simpa using c
    simp only [off, Bool.false_eq_true, ↓reduceIte] at step
    split at step
    · rw [← Except.ok.inj step]
      refine ⟨fun h => ?_, fun _ => rfl, rfl, rfl⟩
      rw [off] at h; cases h
    · split at step
      · cases step
      · rw [← Except.ok.inj step]
        refine ⟨fun h => ?_, fun _ => rfl, rfl, rfl⟩
        rw [off] at h; cases h

/-- The ring's upgrade sets keep the beacon state: they write only the ring, the empty set of the
epoch before the upgrade and the sets of the upgrade epoch and the next. -/
theorem upgradeAttestingSets_beacon {rc : RingConfig} {post : BeaconState preset .pq}
    {r : RingState preset} (ok : upgradeAttestingSets rc post = .ok r) : r.beacon = post := by
  unfold upgradeAttestingSets at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  -- Writing the empty set of the epoch before keeps the beacon state (48c8fb1c7).
  refine foldlM_invariant (P := fun s : RingState preset => s.beacon = post) ?_
    (by split <;> rfl) ok
  intro s e s' kept step
  simp only [pure, Except.pure] at step
  split at step
  · cases step
  · cases step; exact kept

set_option linter.unusedTactic false in
/-- What the ring's upgrade does to the registrations, the finalized checkpoint, the slot and the
validators: those of the merged Heze state, with the validators through `compute_validators`. -/
theorem upgradeToPqRing_cases {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    ∃ merged, mergeConsolidationRegistrations pre = .ok merged ∧
      Ring.computeValidators config merged = .ok r.beacon.validators.data ∧
      regsOf r.beacon = (merged.validatorPqRegistrations (by decide)).data.toList ∧
      r.beacon.finalizedCheckpoint = merged.finalizedCheckpoint ∧ r.beacon.slot = merged.slot := by
  unfold upgradeToPqRing at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals (first | (cases ok; done) | skip)
  cases ok
  have mergedOk := ‹accessor (mergeConsolidationRegistrations pre) = Except.ok _›
  have validatorsOk := ‹Ring.computeValidators config _ = Except.ok _›
  have baseOk := ‹transition (upgradeToPqMerged config _) = Except.ok _›
  have beacon := upgradeAttestingSets_beacon ‹upgradeAttestingSets rc _ = Except.ok _›
  obtain ⟨regs, finalized, slot⟩ := upgradeToPqMerged_carries (mapError_ok_iff.mp baseOk)
  refine ⟨_, mapError_ok_iff.mp mergedOk, ?_, ?_, ?_, ?_⟩
  · simp only [beacon]; exact validatorsOk
  · simp only [regsOf, beacon]; rw [regs]
  · simp only [beacon]; exact finalized
  · simp only [beacon]; exact slot

/-! ## U4 on the ring's upgrade -/

/-- The Heze key of a validator that the upgrade carries: the data of its first registration that
is not a consolidation entry. -/
def hezeKeyOf (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Option (Vector UInt8 72) :=
  ((((pre.validatorPqRegistrations (by decide)).data.toList.filter
    (!isPqConsolidation ·.pqData)).find? (·.validatorIndex == i)).map (·.pqData))

/-- **U4.1.** The registrations after the upgrade are the Heze ones that are not consolidation
entries, in order. -/
theorem upgradeToPqRing_registrations {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    regsOf r.beacon =
      (pre.validatorPqRegistrations (by decide)).data.toList.filter (!isPqConsolidation ·.pqData) := by
  obtain ⟨merged, mergedOk, -, regs, -, -⟩ := upgradeToPqRing_cases ok
  rw [regs, (mergeConsolidationRegistrations_spec mergedOk).1, Array.toList_filter]

/-- **U4.2.** A carried key is its Heze bytes, and a consolidation entry leaves no key. -/
theorem upgradeToPqRing_keyOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    keyOf r.beacon i = hezeKeyOf pre i := by
  unfold keyOf hezeKeyOf
  rw [upgradeToPqRing_registrations ok]

/-- The current epoch after the upgrade is the Heze one. -/
theorem upgradeToPqRing_epoch {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    getCurrentEpoch r.beacon = getCurrentEpoch pre := by
  obtain ⟨merged, mergedOk, -, -, -, slot⟩ := upgradeToPqRing_cases ok
  unfold getCurrentEpoch
  rw [slot, (mergeConsolidationRegistrations_spec mergedOk).2.2.1]

/-- **U4.3, no stamp.** Every eligibility epoch after the upgrade is the Heze one. -/
theorem upgradeToPqRing_eligibilityOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    eligibilityOf r.beacon i =
      (pre.validators.data[i.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH := by
  obtain ⟨merged, mergedOk, validators, -, -, -⟩ := upgradeToPqRing_cases ok
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  have mergedEligible := (mergeConsolidationRegistrations_spec mergedOk).2.2.2.2 i.toNat
  unfold eligibilityOf
  rw [← mergedEligible]
  by_cases inside : i.toNat < merged.validators.data.size
  · have outside : i.toNat < r.beacon.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inside]
    simp only [Option.map_some, Option.getD_some]
    exact (each _ inside outside).2.2.2
  · have outside : ¬ i.toNat < r.beacon.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- **U4.4.** The upgrade keeps the finalized checkpoint. -/
theorem upgradeToPqRing_finalized {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    r.beacon.finalizedCheckpoint = pre.finalizedCheckpoint := by
  obtain ⟨merged, mergedOk, -, -, finalized, -⟩ := upgradeToPqRing_cases ok
  rw [finalized, (mergeConsolidationRegistrations_spec mergedOk).2.1]

/-- **U4.5, the tie to the Heze tail.** Two branches that take the upgrade from `pre₁` and `pre₂`
and then run PQ segments to `w₁` and `w₂` count a carried key of `i` alike exactly when the two
Heze states hold the same key for `i`. PQ preserves agreement or disagreement of carried
registration data at the two Heze tips, and the upgrade stamps nothing (U4.3). Writes after their
last shared finalized checkpoint can make the tips disagree; `HezeKeyControl` shows one such
case. -/
theorem carried_keys_agree_ring {config : Config} {rc : RingConfig}
    {pre₁ pre₂ : BeaconState preset .hegota} {r₁ r₂ : RingState preset}
    {w₁ w₂ : BeaconState preset .pq} {i : ValidatorIndex}
    (ok₁ : upgradeToPqRing config rc pre₁ = .ok r₁) (ok₂ : upgradeToPqRing config rc pre₂ = .ok r₂)
    (segment₁ : KChain r₁.beacon w₁) (segment₂ : KChain r₂.beacon w₂)
    (carried₁ : (keyOf r₁.beacon i).isSome) (carried₂ : (keyOf r₂.beacon i).isSome) :
    keyOf w₁ i = keyOf w₂ i ↔ hezeKeyOf pre₁ i = hezeKeyOf pre₂ i := by
  rw [segment₁.registrationsKept carried₁, segment₂.registrationsKept carried₂,
    upgradeToPqRing_keyOf ok₁, upgradeToPqRing_keyOf ok₂]

/-- **U4.6.** If the Heze keys and owners are distinct (`PqRegistrationsDistinct`), then after the
upgrade every registration holds a key, and the keys and the owners are distinct. -/
theorem upgradeToPqRing_distinct {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (distinct : PqRegistrationsDistinct pre (by decide)) :
    (∀ reg ∈ regsOf r.beacon, isPqConsolidation reg.pqData = false) ∧
      ((regsOf r.beacon).map (pqKey ·.pqData)).Nodup ∧
      ((regsOf r.beacon).map (·.validatorIndex)).Nodup := by
  rw [upgradeToPqRing_registrations ok]
  refine ⟨fun reg member => by simpa using (List.mem_filter.mp member).2, distinct.1, ?_⟩
  exact distinct.2.1.sublist (List.filter_sublist.map _)

/-! ## The base of K0 and K2, K1, and the headlines from the upgrade -/

/-- Heze registrations name only validators of the registry. -/
def HezeInRange (pre : BeaconState preset .hegota) : Prop :=
  ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex.toNat <
    pre.validators.data.size

/-- **The base of K0.** At the upgrade epoch `F`, every validator the upgrade does not register
has exited by `F`. -/
theorem upgradeToPqRing_exited {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) : Exited (getCurrentEpoch pre) r.beacon := by
  obtain ⟨merged, mergedOk, validators, regs, -, -⟩ := upgradeToPqRing_cases ok
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  have epoch := upgradeToPqRing_epoch ok
  have mergedEpoch : getCurrentEpoch merged = getCurrentEpoch pre := by
    unfold getCurrentEpoch; rw [(mergeConsolidationRegistrations_spec mergedOk).2.2.1]
  intro i w found absent
  have outside : i.toNat < r.beacon.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have inside : i.toNat < merged.validators.data.size := size ▸ outside
  rw [Array.getElem?_eq_getElem outside] at found
  cases found
  have unregistered : ((merged.validatorPqRegistrations (by decide)).data.toList.map
      (·.validatorIndex)).contains i.toNat.toUInt64 = false := by
    cases h : ((merged.validatorPqRegistrations (by decide)).data.toList.map
        (·.validatorIndex)).contains i.toNat.toUInt64 with
    | false => rfl
    | true =>
      exfalso
      have back : i.toNat.toUInt64 = i := by simp
      rw [back] at h
      obtain ⟨reg, member, named⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      have some' := keyOf_isSome_iff.mpr ⟨reg, regs ▸ member, named⟩
      rw [absent] at some'
      cases some'
  have lowered := (each _ inside outside).2.1 unregistered
  rw [epoch, lowered, mergedEpoch]
  have le : (min merged.validators.data[i.toNat].exitEpoch (getCurrentEpoch pre)).toNat ≤
      (getCurrentEpoch pre).toNat := by
    rw [UInt64.toNat_min]; exact Nat.min_le_right _ _
  exact ⟨le, .inr (.inr le)⟩

/-- **The base of K2.** If the Heze registrations name only existing validators, so do the
upgrade's. -/
theorem upgradeToPqRing_inRange {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (range : HezeInRange pre) : InRange r.beacon := by
  obtain ⟨merged, mergedOk, validators, -, -, -⟩ := upgradeToPqRing_cases ok
  obtain ⟨size, -⟩ := computeValidators_ring_spec validators
  intro reg member
  rw [upgradeToPqRing_registrations ok] at member
  rw [size, (mergeConsolidationRegistrations_spec mergedOk).2.2.2.1]
  exact range reg (Array.mem_toList_iff.mp (List.mem_filter.mp member).1)

/-- The Heze key entries, those that are not consolidation entries, name only validators of the
registry. Consolidation entries may name anything: the upgrade drops them, and an unmatched one is
never read. -/
def KeyEntriesInRange (pre : BeaconState preset .hegota) : Prop :=
  ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, isPqConsolidation r.pqData = false →
    r.validatorIndex.toNat < pre.validators.data.size

theorem HezeInRange.keyEntries {pre : BeaconState preset .hegota} (range : HezeInRange pre) :
    KeyEntriesInRange pre := fun r member _ => range r member

/-- **The exact range law of the upgrade** (8a4e, #13/7568784055). After a successful upgrade the
registrations name only existing validators exactly when the Heze key entries do. -/
theorem upgradeToPqRing_inRange_iff {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    InRange r.beacon ↔ KeyEntriesInRange pre := by
  obtain ⟨merged, mergedOk, validators, -, -, -⟩ := upgradeToPqRing_cases ok
  obtain ⟨size, -⟩ := computeValidators_ring_spec validators
  have sizes : r.beacon.validators.data.size = pre.validators.data.size := by
    rw [size, (mergeConsolidationRegistrations_spec mergedOk).2.2.2.1]
  constructor
  · intro range reg member key
    rw [← sizes]
    apply range reg
    rw [upgradeToPqRing_registrations ok]
    exact List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr member, by simp [key]⟩
  · intro keys reg member
    rw [upgradeToPqRing_registrations ok] at member
    obtain ⟨inPre, notConsolidation⟩ := List.mem_filter.mp member
    rw [sizes]
    exact keys reg (Array.mem_toList_iff.mp inPre) (by simpa using notConsolidation)

set_option linter.unusedTactic false in
/-- The Heze registration rule keeps `HezeInRange`: it names the validator it found in the
registry, and replaces or appends one entry. -/
theorem HezeInRange.processValidatorPqRegistrationRequest {pre post : BeaconState preset .hegota}
    {request : ValidatorPQRegistrationRequest} (range : HezeInRange pre)
    (ok : EthLib.Consensus.processValidatorPqRegistrationRequest pre (by decide) request =
      .ok post) : HezeInRange post := by
  unfold EthLib.Consensus.processValidatorPqRegistrationRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  cases found : findValidatorByPubkey pre request.validatorPubkey with
  | none => simp only [found, Except.ok.injEq] at ok; subst ok; exact range
  | some position =>
  simp only [found] at ok
  cases indexOk : liftAccessor (liftArith (ofNatChecked position.val)) with
  | error e => simp only [indexOk, reduceCtorEq] at ok
  | ok index =>
  simp only [indexOk] at ok
  have named : index.toNat = position.val :=
    (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp indexOk))).2
  have bound := position.isLt
  repeat' split at ok
  all_goals first | (injection ok with h; subst h; exact range) | (cases ok; done) | skip
  all_goals
    injection ok with h
    subst h
    intro reg member
    dsimp only at member ⊢
    first
      | (rcases Array.mem_or_eq_of_mem_set member with old | rfl
         · exact range reg old
         · show index.toNat < _; omega)
      | (rcases Array.mem_push.mp member with old | rfl
         · exact range reg old
         · show index.toNat < _; omega)

/-- Heze's removal of a registration at exit or consolidation keeps `HezeInRange`: it only
filters. -/
theorem HezeInRange.removeValidatorPqRegistration {pre : BeaconState preset .hegota}
    (range : HezeInRange pre) (index : ValidatorIndex) :
    HezeInRange (removeValidatorPqRegistration pre index) := by
  intro reg member
  simp only [show ¬ (Fork.pq ≤ Fork.hegota) by decide, ↓reduceIte] at member ⊢
  exact range reg (Array.mem_filter.mp member).1

/-- **K1.** On a PQ segment from the upgrade, a validator registered at the upgrade keeps its
Heze key. -/
theorem cohortKey_kept {config : Config} {rc : RingConfig} {pre : BeaconState preset .hegota}
    {r : RingState preset} {s : BeaconState preset .pq} {i : ValidatorIndex}
    (ok : upgradeToPqRing config rc pre = .ok r) (segment : KChain r.beacon s)
    (registered : (keyOf r.beacon i).isSome) : keyOf s i = hezeKeyOf pre i := by
  rw [segment.registrationsKept registered, upgradeToPqRing_keyOf ok]

/-- **K0 from the upgrade.** On a PQ segment from the upgrade, a validator active at an epoch at or
after the upgrade epoch is registered. -/
theorem upgrade_registered_of_active {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset} {s : BeaconState preset .pq}
    (ok : upgradeToPqRing config rc pre = .ok r) (segment : KChain r.beacon s) {i : ValidatorIndex}
    {v : Validator} {e : Epoch} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : (getCurrentEpoch pre).toNat ≤ e.toNat) :
    (keyOf s i).isSome :=
  segment.registered_of_active (upgradeToPqRing_exited ok) found active late

/-- **K2 from the upgrade** (headline, r724). On a PQ segment from the upgrade, if no registration
in the state the deposit reads names the new index `n = |s₀.validators|`, the validator the
deposit creates at `n` either holds the key its deposit registered, in the one registration that
names `n`, for the rest of the segment, or stays unregistered, having exited at its creation.
Uniqueness of the key bytes across indices is not claimed.

The premise is read at `s₀`, the state the deposit reads, because a stamped step may append a
registration naming any index at or past its own registry's size. The corollaries below discharge
it from the Heze state. -/
theorem upgrade_depositKey {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {s₀ t s : BeaconState preset .pq} {deposit : PendingDeposit}
    (_ok : upgradeToPqRing config rc pre = .ok r) (_before : KChain r.beacon s₀)
    (unnamed : ∀ reg ∈ regsOf s₀, reg.validatorIndex.toNat ≠ s₀.validators.data.size)
    (created : addValidatorPq config s₀ deposit = .ok t) (after : KChain t s) :
    ∃ index : ValidatorIndex, index.toNat = s₀.validators.data.size ∧
      ((keyOf s index = some (depositPqData deposit) ∧
          (regsOf s).filter (·.validatorIndex == index) = [⟨index, depositPqData deposit⟩]) ∨
        (keyOf s index = none ∧ ∃ w, t.validators.data[index.toNat]? = some w ∧
          w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = getCurrentEpoch s₀)) := by
  obtain ⟨index, indexAt, outcome⟩ := addValidatorPq_new unnamed created
  have inside : index.toNat < t.validators.data.size := by
    obtain ⟨_, _, size, _⟩ := addValidatorPq_summary created
    omega
  refine ⟨index, indexAt, ?_⟩
  rcases outcome with ⟨key, only⟩ | ⟨absent, rest⟩
  · obtain ⟨only', same⟩ := after.depositKey_kept inside only
    exact .inl ⟨same.trans key, only'⟩
  · exact .inr ⟨after.unregistered_kept inside absent, rest⟩

/-- **K2, from the Heze key entries.** The headline's premise holds when the Heze key entries name
only existing validators: the upgrade then gives `InRange` (`upgradeToPqRing_inRange_iff`), and
every stamped step keeps it. -/
theorem upgrade_depositKey_of_keyEntries {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {s₀ t s : BeaconState preset .pq} {deposit : PendingDeposit}
    (ok : upgradeToPqRing config rc pre = .ok r) (keys : KeyEntriesInRange pre)
    (before : KChain r.beacon s₀) (created : addValidatorPq config s₀ deposit = .ok t)
    (after : KChain t s) :
    ∃ index : ValidatorIndex, index.toNat = s₀.validators.data.size ∧
      ((keyOf s index = some (depositPqData deposit) ∧
          (regsOf s).filter (·.validatorIndex == index) = [⟨index, depositPqData deposit⟩]) ∨
        (keyOf s index = none ∧ ∃ w, t.validators.data[index.toNat]? = some w ∧
          w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = getCurrentEpoch s₀)) :=
  upgrade_depositKey ok before
    (before.keeps.inRange ((upgradeToPqRing_inRange_iff ok).mpr keys)).unnamed created after

/-- **K2, from `HezeInRange`.** A sufficient form: every Heze registration in range. -/
theorem upgrade_depositKey_of_hezeInRange {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {s₀ t s : BeaconState preset .pq} {deposit : PendingDeposit}
    (ok : upgradeToPqRing config rc pre = .ok r) (range : HezeInRange pre)
    (before : KChain r.beacon s₀) (created : addValidatorPq config s₀ deposit = .ok t)
    (after : KChain t s) :
    ∃ index : ValidatorIndex, index.toNat = s₀.validators.data.size ∧
      ((keyOf s index = some (depositPqData deposit) ∧
          (regsOf s).filter (·.validatorIndex == index) = [⟨index, depositPqData deposit⟩]) ∨
        (keyOf s index = none ∧ ∃ w, t.validators.data[index.toNat]? = some w ∧
          w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = getCurrentEpoch s₀)) :=
  upgrade_depositKey_of_keyEntries ok range.keyEntries before created after

/-- EthLib's main-line `upgradeToPq` (merge, merged upgrade, queue restart) carries the key
entries and the finalized checkpoint, as the ring's does. `HezeKeyControl` reads it. -/
theorem upgradeToPq_carries {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint := by
  obtain ⟨merged, mid, mergedOk, midOk, restarted⟩ := upgradeToPq_merged ok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  obtain ⟨regs, finalized, -⟩ := upgradeToPqMerged_carries midOk
  obtain ⟨mregs, mfinalized, -⟩ := mergeConsolidationRegistrations_spec mergedOk
  exact ⟨regs.trans mregs, finalized.trans mfinalized⟩

#print axioms upgradeToPq_carries
#print axioms mergeConsolidationRegistrations_spec
#print axioms upgradeToPqRing_registrations
#print axioms upgradeToPqRing_keyOf
#print axioms upgradeToPqRing_eligibilityOf
#print axioms upgradeToPqRing_finalized
#print axioms carried_keys_agree_ring
#print axioms upgradeToPqRing_distinct
#print axioms upgradeToPqRing_exited
#print axioms upgradeToPqRing_inRange
#print axioms HezeInRange.processValidatorPqRegistrationRequest
#print axioms HezeInRange.removeValidatorPqRegistration
#print axioms cohortKey_kept
#print axioms upgrade_registered_of_active
#print axioms upgradeToPqRing_inRange_iff
#print axioms upgrade_depositKey
#print axioms upgrade_depositKey_of_keyEntries
#print axioms upgrade_depositKey_of_hezeInRange

end EthLib.Consensus.Ring
