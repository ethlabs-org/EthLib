import PqRing.Keys
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun

/-!
# The upgrade places the keys unstamped, and starts the key invariants of PQ

Ring lane R2, rows U4 and K1, and the base of K0 and K2 (#13 r607, r640).

Spec: consensus-specs `pq-orbit` at 1747ff569, `specs/_features/pq/fork.md`, `upgrade_to_pq`.

`upgradeToPqRing` is the ring model's form.

`upgrade_to_pq` runs `merge_consolidation_registrations(pre)`, which drops each consolidation entry.

`compute_validators` then gives each validator its XMSS key and VRF root.

They come from the last registration of `get_validator_pq_registrations` that names it.

Otherwise they are derived from its BLS key.

It exits every validator that is not registered and changes no other epoch.

Nothing writes an eligibility epoch.

So there is no stamp, and every validator the upgrade does not register exits by the upgrade epoch.

The statements, on `upgradeToPqRing config rc pre = .ok r`:
- `mergeConsolidationRegistrations_spec`: the merge keeps the registrations that are not
  consolidation entries, in order, and keeps the finalized checkpoint, the slot, the size of the
  registry and every eligibility epoch.
- U4.1 `upgradeToPqRing_registrations`.
- U4.2 `upgradeToPqRing_keyOf`: the record key is the one `hezeKeyOf` reads from the Heze state.
- U4.3 `upgradeToPqRing_eligibilityOf` (no stamp), and U4.4 `upgradeToPqRing_finalized`.
- U4.5 `carried_keys_agree_ring`: PQ keeps agreement or disagreement of the keys of the Heze tips.

  Writes after their last shared finalized checkpoint can make the tips disagree.

  `HezeKeyControl` shows one such case.
- U4.6 `upgradeToPqRing_distinct`: from Heze's `PqRegistrationsDistinct`, every registration after
  the upgrade holds a key, and the keys and the owners are distinct (PQ-FORK.md:1664).
- The base of K0: `upgradeLegacy`, the legacy set `L₀`, and `upgradeLegacy_complete`.

  Then `upgradeToPqRing_exited`, `LegacyExited L₀ F r.beacon` at the upgrade epoch `F`.
- K1 `cohortKey_kept`: on a PQ segment from `r`, a validator registered at the upgrade keeps its
  Heze key.
- The K0 and K2 headlines from the upgrade:
  - `upgrade_legacy_not_active` and
  - `upgrade_depositKey`, a created validator keeps the key of its record.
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

/-- The ring's `compute_validators` keeps the registry's size and places each key (`upgradePqKeys`).

It keeps the epochs of a registered validator.

For any other one it lowers the exit epoch to the upgrade epoch.

It moves no activation or eligibility epoch. -/
theorem computeValidators_ring_spec {config : Config} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : Ring.computeValidators config pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (j : Nat) (hj : j < pre.validators.data.size) (ho : j < out.size),
        ((pqRegisteredIndices pre).contains j = true →
          out[j] = upgradePqKeys (upgradePqData pre j) pre.validators.data[j]) ∧
        ((pqRegisteredIndices pre).contains j = false →
          out[j].exitEpoch = min pre.validators.data[j].exitEpoch (getCurrentEpoch pre)) ∧
        out[j].activationEpoch = pre.validators.data[j].activationEpoch ∧
        out[j].activationEligibilityEpoch = pre.validators.data[j].activationEligibilityEpoch ∧
        out[j].keyFields =
          (upgradePqKeys (upgradePqData pre j) pre.validators.data[j]).keyFields := by
  unfold Ring.computeValidators at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  have size : pre.validators.data.toList.zipIdx.toArray.size = pre.validators.data.size := by simp
  refine ⟨len.trans size, fun j hj ho => ?_⟩
  have step := mapped j (size ▸ hj) ho
  have read : pre.validators.data.toList.zipIdx.toArray[j]'(size ▸ hj) =
      (pre.validators.data[j], j) := by simp
  rw [read] at step
  simp only [bind, Except.bind, pure, Except.pure] at step
  by_cases c : (pqRegisteredIndices pre).contains j = true
  · simp only [c, ↓reduceIte] at step
    rw [← Except.ok.inj step]
    refine ⟨fun _ => rfl, fun h => ?_, rfl, rfl, rfl⟩
    rw [c] at h; cases h
  · have off : (pqRegisteredIndices pre).contains j = false := Bool.eq_false_iff.mpr c
    simp only [off, Bool.false_eq_true, ↓reduceIte] at step
    split at step
    · rw [← Except.ok.inj step]
      refine ⟨fun h => ?_, fun _ => rfl, rfl, rfl, rfl⟩
      rw [off] at h; cases h
    · split at step
      · cases step
      · rw [← Except.ok.inj step]
        refine ⟨fun h => ?_, fun _ => rfl, rfl, rfl, rfl⟩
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

/-- The PQ data that the upgrade reads for a validator of a Heze state.

It is the last registration of `get_validator_pq_registrations` that names it.

That registration is not a consolidation entry. -/
def hezePqData (pre : BeaconState preset .hegota) (i : ValidatorIndex) :
    Option (Vector UInt8 72) :=
  ((((upgradeValidatorRegistrations pre).toList.filter (!isPqConsolidation ·.pqData)).filter
    (·.validatorIndex == i)).getLast?).map (·.pqData)

/-- The PQ key that the upgrade gives a validator of a Heze state, its XMSS key then its VRF root.

It is the registered one, or the one derived from its BLS key; `none` past the registry. -/
def hezeKeyOf (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Option (Vector UInt8 72) :=
  (pre.validators.data[i.toNat]?).map fun v =>
    (upgradePqKeys (hezePqData pre i) v).xmssPubkey ++ (upgradePqKeys (hezePqData pre i) v).vrfRoot

/-- The PQ data that the upgrade reads after the merge is that of the Heze state. -/
theorem upgradePqData_merge {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) (i : ValidatorIndex) :
    upgradePqData merged i.toNat = hezePqData pre i := by
  unfold upgradePqData hezePqData
  rw [upgradeValidatorRegistrations_merge ok, Array.findRev?_eq_find?_reverse,
    ← Array.find?_toList, Array.toList_reverse, Array.toList_filter, ← List.getLast?_filter,
    List.filter_filter, List.filter_filter]
  congr 2

/-- The keys that `upgradePqKeys` places read only the data and the 48-byte key. -/
theorem upgradePqKeys_keyFields_of_pubkey (data : Option (Vector UInt8 72)) {v w : Validator}
    (same : v.pubkey = w.pubkey) :
    (upgradePqKeys data v).keyFields = (upgradePqKeys data w).keyFields := by
  unfold upgradePqKeys Validator.keyFields
  rw [same]

/-- **U4.1.** The registrations after the upgrade are the Heze ones that are not consolidation
entries, in order. -/
theorem upgradeToPqRing_registrations {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    regsOf r.beacon =
      (pre.validatorPqRegistrations (by decide)).data.toList.filter (!isPqConsolidation ·.pqData) := by
  obtain ⟨merged, mergedOk, -, regs, -, -⟩ := upgradeToPqRing_cases ok
  rw [regs, (mergeConsolidationRegistrations_spec mergedOk).1, Array.toList_filter]

/-- **U4.2.** The key of a validator after the upgrade is the one `hezeKeyOf` gives it.

That is its registered key, or the one derived from its BLS key. -/
theorem upgradeToPqRing_keyOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    keyOf r.beacon i = hezeKeyOf pre i := by
  obtain ⟨merged, mergedOk, validators, -, -, -⟩ := upgradeToPqRing_cases ok
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  have positions := mergeConsolidationRegistrations_positions mergedOk
  unfold keyOf hezeKeyOf
  by_cases inside : i.toNat < merged.validators.data.size
  · have outside : i.toNat < r.beacon.validators.data.size := size ▸ inside
    have inPre : i.toNat < pre.validators.data.size := positions.1 ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inPre]
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨w, found, keep⟩ := positions.2.2 i.toNat _ (Array.getElem?_eq_getElem inPre)
    have wEq : merged.validators.data[i.toNat] = w :=
      Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans found)
    have keys := (each _ inside outside).2.2.2.2
    rw [upgradePqKeys_keyFields_of_pubkey _ (wEq ▸ keep.1), upgradePqData_merge mergedOk] at keys
    have xmss := congrArg (fun f => f.2.1) keys
    have root := congrArg (fun f => f.2.2) keys
    simp only [Validator.keyFields] at xmss root
    rw [xmss, root]
  · have outside : ¬ i.toNat < r.beacon.validators.data.size := size ▸ inside
    have outPre : ¬ i.toNat < pre.validators.data.size := positions.1 ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt outPre)]
    rfl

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
    exact (each _ inside outside).2.2.2.1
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

/-- **U4.5, the tie to the Heze tail.**

Two branches take the upgrade from `pre₁` and `pre₂` and then run PQ segments to `w₁` and `w₂`.

They count the key of `i` alike exactly when the two Heze states give `i` the same key.

PQ keeps agreement or disagreement of the keys at the two Heze tips.

The upgrade stamps nothing (U4.3).

Writes after their last shared finalized checkpoint can make the tips disagree.

`HezeKeyControl` shows one such case. -/
theorem carried_keys_agree_ring {config : Config} {rc : RingConfig}
    {pre₁ pre₂ : BeaconState preset .hegota} {r₁ r₂ : RingState preset}
    {w₁ w₂ : BeaconState preset .pq} {i : ValidatorIndex}
    (ok₁ : upgradeToPqRing config rc pre₁ = .ok r₁) (ok₂ : upgradeToPqRing config rc pre₂ = .ok r₂)
    {L₁ L₁' L₂ L₂' : ValidatorIndex → Prop}
    (segment₁ : KChain r₁.beacon w₁ L₁ L₁') (segment₂ : KChain r₂.beacon w₂ L₂ L₂')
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

/-- `L₀`, the legacy set at the upgrade (r1108).

It holds the validators of the merged Heze state that no kept registration names.

The kept registrations are those of `get_validator_pq_registrations`.

`compute_validators` gives each of them the keys derived from its BLS key.

It exits each of them at the upgrade epoch at the latest (`upgradeLegacy_computeValidators`). -/
def upgradeLegacy (merged : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  i.toNat < merged.validators.data.size ∧ (pqRegisteredIndices merged).contains i.toNat = false

/-- An index that no kept registration names has no PQ data at the upgrade. -/
theorem upgradePqData_eq_none {pre : BeaconState preset .hegota} {i : Nat}
    (unregistered : (pqRegisteredIndices pre).contains i = false) : upgradePqData pre i = none := by
  cases found : upgradePqData pre i with
  | none => rfl
  | some d =>
    exfalso
    unfold upgradePqData at found
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp found
    rw [Array.findRev?_eq_find?_reverse] at hr
    have holds := Array.find?_some hr
    have member := Array.mem_reverse.mp (Array.mem_of_find?_eq_some hr)
    have named := pqRegisteredIndices_contains member
    simp only [beq_iff_eq] at holds
    rw [holds, unregistered] at named
    cases named

/-- What `compute_validators` writes for a validator of `L₀`.

It writes the keys derived from its BLS key, and its exit at the upgrade epoch at the latest.

Its activation and eligibility epochs stay as they were. -/
theorem upgradeLegacy_computeValidators {config : Config} {merged : BeaconState preset .hegota}
    {out : Array Validator} (ok : Ring.computeValidators config merged = .ok out)
    {i : ValidatorIndex} (legacy : upgradeLegacy merged i) :
    ∃ v w, merged.validators.data[i.toNat]? = some v ∧ out[i.toNat]? = some w ∧
      w.keyFields = (upgradePqKeys none v).keyFields ∧
      w.exitEpoch = min v.exitEpoch (getCurrentEpoch merged) ∧
      w.activationEpoch = v.activationEpoch ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch := by
  obtain ⟨inside, unregistered⟩ := legacy
  obtain ⟨size, each⟩ := computeValidators_ring_spec ok
  have ho : i.toNat < out.size := size ▸ inside
  obtain ⟨-, exit, act, elig, keys⟩ := each _ inside ho
  refine ⟨_, _, Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem ho, ?_,
    exit unregistered, act, elig⟩
  rw [keys, upgradePqData_eq_none unregistered]

/-- `L₀` is complete: an index of the merged registry outside `L₀` is registered. -/
theorem upgradeLegacy_complete {merged : BeaconState preset .hegota} {i : ValidatorIndex}
    (inside : i.toNat < merged.validators.data.size) (notLegacy : ¬ upgradeLegacy merged i) :
    (pqRegisteredIndices merged).contains i.toNat = true := by
  cases named : (pqRegisteredIndices merged).contains i.toNat with
  | true => rfl
  | false => exact absurd ⟨inside, named⟩ notLegacy

/-- **Outside `L₀`, a validator holds the key of a kept registration (r1124, r1125).**

Take an index of the registry after the upgrade that is not in `L₀`.

A registration that `get_validator_pq_registrations` keeps on the merged Heze state names it.

Its key after the upgrade is that registration's: the XMSS key, then the VRF root, of its PQ data.

It is the last kept registration naming the index, as `compute_validators` reads the dictionary.

The premise `merge` adds no assumption: `upgradeToPqRing_cases ok` supplies such a `merged`. -/
theorem upgradeLegacy_registeredKey {config : Config} {rc : RingConfig}
    {pre merged : BeaconState preset .hegota} {r : RingState preset} {i : ValidatorIndex}
    (ok : upgradeToPqRing config rc pre = .ok r)
    (merge : mergeConsolidationRegistrations pre = .ok merged)
    (inside : i.toNat < r.beacon.validators.data.size) (notLegacy : ¬ upgradeLegacy merged i) :
    ∃ reg ∈ upgradeValidatorRegistrations merged, reg.validatorIndex.toNat = i.toNat ∧
      keyOf r.beacon i = some (pqKey reg.pqData ++ reg.pqData.extract 36 72) := by
  obtain ⟨merged', mergedOk, validators, -, -, -⟩ := upgradeToPqRing_cases ok
  rw [merge] at mergedOk
  cases mergedOk
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  have hj : i.toNat < merged.validators.data.size := size ▸ inside
  have registered := upgradeLegacy_complete hj notLegacy
  -- The dictionary entry is the last kept registration that names the index.
  obtain ⟨named, namedMem, namedAt⟩ := pqRegisteredIndices_named registered
  cases found : (upgradeValidatorRegistrations merged).findRev? (·.validatorIndex.toNat == i.toNat)
    with
  | none =>
    exfalso
    rw [Array.findRev?_eq_find?_reverse, Array.find?_eq_none] at found
    have := found named (Array.mem_reverse.mpr namedMem)
    simp [namedAt] at this
  | some reg =>
    rw [Array.findRev?_eq_find?_reverse] at found
    have holds := Array.find?_some found
    have member := Array.mem_reverse.mp (Array.mem_of_find?_eq_some found)
    have at_i : reg.validatorIndex.toNat = i.toNat := by simpa using holds
    have data : upgradePqData merged i.toNat = some reg.pqData := by
      unfold upgradePqData
      rw [Array.findRev?_eq_find?_reverse, found]
      rfl
    refine ⟨reg, member, at_i, ?_⟩
    have record := (each _ hj inside).1 registered
    unfold keyOf
    rw [Array.getElem?_eq_getElem inside, record, data]
    rfl

/-- **The base of K0.** At the upgrade epoch `F`, every validator of `L₀` has exited by `F`. -/
theorem upgradeToPqRing_exited {config : Config} {rc : RingConfig}
    {pre merged : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r)
    (merge : mergeConsolidationRegistrations pre = .ok merged) :
    LegacyExited (upgradeLegacy merged) (getCurrentEpoch pre) r.beacon := by
  obtain ⟨merged', mergedOk, validators, -, -, -⟩ := upgradeToPqRing_cases ok
  rw [merge] at mergedOk
  cases mergedOk
  have epoch := upgradeToPqRing_epoch ok
  have mergedEpoch : getCurrentEpoch merged = getCurrentEpoch pre := by
    unfold getCurrentEpoch; rw [(mergeConsolidationRegistrations_spec merge).2.2.1]
  intro i legacy
  obtain ⟨v, w, -, found, -, exit, -, -⟩ := upgradeLegacy_computeValidators validators legacy
  refine ⟨(Array.getElem?_eq_some_iff.mp found).1, fun w' read => ?_⟩
  rw [found] at read
  cases read
  rw [epoch, exit, mergedEpoch]
  have le : (min v.exitEpoch (getCurrentEpoch pre)).toNat ≤ (getCurrentEpoch pre).toNat := by
    rw [UInt64.toNat_min]; exact Nat.min_le_right _ _
  exact ⟨le, .inr (.inr le)⟩

/-- **K1.** On a PQ segment from the upgrade, a validator registered at the upgrade keeps its
Heze key. -/
theorem cohortKey_kept {config : Config} {rc : RingConfig} {pre : BeaconState preset .hegota}
    {r : RingState preset} {s : BeaconState preset .pq} {i : ValidatorIndex}
    {L L' : ValidatorIndex → Prop} (ok : upgradeToPqRing config rc pre = .ok r)
    (segment : KChain r.beacon s L L') (registered : (keyOf r.beacon i).isSome) :
    keyOf s i = hezeKeyOf pre i := by
  rw [segment.registrationsKept registered, upgradeToPqRing_keyOf ok]

/-- **K0 from the upgrade.** No legacy validator is active from the upgrade epoch on.

That holds on a PQ segment from the upgrade, from `L₀ = upgradeLegacy merged`.

`L₀` is the merged Heze state's, and each step fixes the set after it (`legacyNext`).

So no caller chooses the legacy set.

The premise `merge` adds no assumption: `upgradeToPqRing_cases ok` supplies such a `merged`.

The merge is a function, so that `merged` is unique.
-/
theorem upgrade_legacy_not_active {config : Config} {rc : RingConfig}
    {pre merged : BeaconState preset .hegota} {r : RingState preset} {s : BeaconState preset .pq}
    {L : ValidatorIndex → Prop} (ok : upgradeToPqRing config rc pre = .ok r)
    (merge : mergeConsolidationRegistrations pre = .ok merged)
    (segment : KChain r.beacon s (upgradeLegacy merged) L) {i : ValidatorIndex} (legacy : L i)
    {v : Validator} {e : Epoch} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : (getCurrentEpoch pre).toNat ≤ e.toNat) :
    False :=
  segment.legacy_not_active (upgradeToPqRing_exited ok merge) legacy found active late

/-- **K2 from the upgrade** (headline, r724).

On a PQ segment from the upgrade, take the validator a deposit creates at `n = |s₀.validators|`.

It keeps the key its record holds when it is created, for the rest of the segment.

Every index of the registry has a record key, so no premise on the registrations is needed. -/
theorem upgrade_depositKey {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {s₀ t s : BeaconState preset .pq} {deposit : PendingDeposit}
    {L₁ L₁' L₂ L₂' : ValidatorIndex → Prop}
    (_ok : upgradeToPqRing config rc pre = .ok r) (_before : KChain r.beacon s₀ L₁ L₁')
    (created : addValidatorPq config s₀ deposit = .ok t) (after : KChain t s L₂ L₂') :
    ∃ index : ValidatorIndex, index.toNat = s₀.validators.data.size ∧
      ∃ w, t.validators.data[index.toNat]? = some w ∧
        keyOf s index = some (w.xmssPubkey ++ w.vrfRoot) := by
  obtain ⟨index, indexAt, size, -, -, -, w, found, -⟩ := addValidatorPq_summary created
  have inside : index.toNat < t.validators.data.size := by omega
  refine ⟨index, indexAt, w, found, ?_⟩
  rw [after.keeps.kept index inside]
  unfold keyOf
  rw [found]
  rfl

/-- EthLib's `upgradeToPq` carries the key entries and the finalized checkpoint, as the ring's does.

`HezeKeyControl` reads it. -/
theorem upgradeToPq_carries {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint := by
  obtain ⟨merged, mid, mergedOk, midOk, midPost⟩ := upgradeToPq_merged ok
  subst midPost
  obtain ⟨regs, finalized, -⟩ := upgradeToPqMerged_carries midOk
  obtain ⟨mregs, mfinalized, -⟩ := mergeConsolidationRegistrations_spec mergedOk
  exact ⟨regs.trans mregs, finalized.trans mfinalized⟩

#print axioms upgradeToPq_carries
#print axioms upgradeLegacy_computeValidators
#print axioms mergeConsolidationRegistrations_spec
#print axioms upgradeToPqRing_registrations
#print axioms upgradeToPqRing_keyOf
#print axioms upgradeToPqRing_eligibilityOf
#print axioms upgradeToPqRing_finalized
#print axioms carried_keys_agree_ring
#print axioms upgradeToPqRing_distinct
#print axioms upgradeToPqRing_exited
#print axioms cohortKey_kept
#print axioms upgradeLegacy_complete
#print axioms upgrade_legacy_not_active
#print axioms upgradeLegacy_registeredKey
#print axioms upgrade_depositKey

end EthLib.Consensus.Ring
