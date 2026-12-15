import PqRing.Keys
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun

/-!
# The upgrade places the keys unstamped, and starts the key invariants of PQ

Ring lane R2, rows U4 and K1, and the base of K0 and K2.

Spec: consensus-specs `pq-orbit` at ab9d310cc, `specs/_features/pq/fork.md`, `upgrade_to_pq`.

`upgradeToPqRing` is the ring model's form.

`upgrade_to_pq` first drops unfinalized registrations, then runs the registration pass.

That is fork.md:510–512 at a38bf7c07.

The ring reads `removeUnfinalizedPqRegistrations pre`, EthLib's filter, as `upgradeToPq` does.

So the statements below read the Heze state through that filter.

The pass keeps the registrations.

`compute_validators` then gives each validator its XMSS key and VRF root.

They come from the last registration of `get_validator_pq_registrations` that names it.

Otherwise they are derived from its BLS key.

It exits every validator that is not registered and changes no other epoch.

Nothing writes an eligibility epoch.

So there is no stamp, and every validator the upgrade does not register exits by the upgrade epoch.

Write `pre'` for the filtered state, `removeUnfinalizedPqRegistrations pre`.

The statements, on `upgradeToPqRing config rc pre = .ok r`:
- `mergeConsolidationRegistrations_spec`: the registration pass keeps every registration.
  It keeps the finalized checkpoint, the slot, the size of the registry and every eligibility epoch.
- U4.2 `upgradeToPqRing_keyOf`: the record key is the one `hezeKeyOf` reads from `pre'`.
- U4.3 `upgradeToPqRing_eligibilityOf` (no stamp), and U4.4 `upgradeToPqRing_finalized`.
- U4.5 `carried_keys_agree_ring`: PQ keeps agreement or disagreement of the keys of the Heze tips.

  Both upgrades drop each registration written after the finalized slot.
- The base of K0: `upgradeLegacy`, the legacy set `L₀`, and `upgradeLegacy_complete`.

  Then `upgradeToPqRing_exited`, `LegacyExited (upgradeLegacy pre') F r.beacon` at the epoch `F`.
- K1 `cohortKey_kept`: take a PQ segment from `r`.
  On it, a validator registered at the upgrade keeps its key of `pre'`.
- The K0 and K2 headlines from the upgrade:
  - `upgrade_legacy_not_active` and
  - `upgrade_depositKey`, a created validator keeps the key of its record.
- The agreement with EthLib's `upgradeToPq` on the crossing:
  - `upgradeToPqRing_agrees`: the ring's beacon state is that of `upgradeToPq`, but the lookahead;
  - `upgradeToPq_keyOf` and `upgradeToPq_exited`: U4.2 and the base of K0 on `upgradeToPq` itself.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## The registration pass (fork.md:206–233 at d6491af02, `mergeConsolidationRegistrations`) -/

/-- **The registration pass keeps every registration, and writes no eligibility epoch.**

At d6491af02 `process_validator_pq_registrations` leaves `validator_pq_registrations` as it is. -/
theorem mergeConsolidationRegistrations_spec {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (merged.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data ∧
      merged.finalizedCheckpoint = pre.finalizedCheckpoint ∧ merged.slot = pre.slot ∧
      merged.validators.data.size = pre.validators.data.size ∧
      ∀ i : Nat, merged.validators.data[i]?.map (·.activationEligibilityEpoch) =
        pre.validators.data[i]?.map (·.activationEligibilityEpoch) := by
  obtain ⟨size, -, each⟩ := mergeConsolidationRegistrations_positions ok
  have kept := mergeConsolidationRegistrations_registrations_eq ok
  obtain ⟨vs, bs, regs, cons, ws, rfl⟩ := mergeConsolidationRegistrations_shape ok
  refine ⟨kept, rfl, rfl, size, fun i => ?_⟩
  cases found : pre.validators.data[i]? with
  | none =>
    have outside : vs.data.size ≤ i := by
      rw [show vs.data.size = pre.validators.data.size from size]
      exact Array.getElem?_eq_none_iff.mp found
    simp [Array.getElem?_eq_none_iff.mpr outside]
  | some v =>
    obtain ⟨w, read, keep⟩ := each i v found
    simp only at read
    simp [read, keep.2.2.2.1]

/-! ## The ring's upgrade -/

/-- EthLib's merged upgrade copies the finalized checkpoint and the slot. -/
theorem upgradeToPqMerged_carries {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    post.finalizedCheckpoint = pre.finalizedCheckpoint ∧ post.slot = pre.slot := by
  -- The redraw writes only the window.
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToPqMergedLookahead at ok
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
  exact ⟨rfl, rfl⟩

/-- The ring's `compute_validators` keeps the registry's size and places each key (`upgradePqKeys`).

It keeps the epochs of a registered validator.

For any other one it lowers the exit epoch to the upgrade epoch.

It moves no activation or eligibility epoch. -/
theorem computeValidators_ring_spec {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : Ring.computeValidators config sweepThresholds pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (j : Nat) (hj : j < pre.validators.data.size) (ho : j < out.size),
        ((pqRegisteredIndices pre).contains j = true →
          out[j] = upgradeSweepThreshold preset sweepThresholds j
            (upgradePqKeys (upgradePqData pre j) pre.validators.data[j])) ∧
        ((pqRegisteredIndices pre).contains j = false →
          out[j].exitEpoch = min pre.validators.data[j].exitEpoch (getCurrentEpoch pre)) ∧
        out[j].activationEpoch = pre.validators.data[j].activationEpoch ∧
        out[j].activationEligibilityEpoch = pre.validators.data[j].activationEligibilityEpoch ∧
        out[j].keyFields = (upgradeSweepThreshold preset sweepThresholds j
          (upgradePqKeys (upgradePqData pre j) pre.validators.data[j])).keyFields := by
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

/-- The ring's upgrade sets keep the beacon state.

They write only the ring.

Past genesis, they write the empty set of the epoch before the upgrade.

They also write the sets of the upgrade epoch and the next. -/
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
/-- What the ring's upgrade does to the finalized checkpoint, the slot and the validators.

They are those of the merged Heze state, with the validators through `compute_validators`. -/
theorem upgradeToPqRing_cases {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    ∃ merged sweepThresholds,
      processValidatorPqRegistrations (removeUnfinalizedPqRegistrations pre) =
        .ok (merged, sweepThresholds) ∧
      mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok merged ∧
      Ring.computeValidators config sweepThresholds merged = .ok r.beacon.validators.data ∧
      r.beacon.finalizedCheckpoint = merged.finalizedCheckpoint ∧ r.beacon.slot = merged.slot := by
  unfold upgradeToPqRing at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals (first | (cases ok; done) | skip)
  cases ok
  have passOk := mapError_ok_iff.mp
    ‹accessor (processValidatorPqRegistrations (removeUnfinalizedPqRegistrations pre)) =
      Except.ok _›
  have validatorsOk := ‹Ring.computeValidators config _ _ = Except.ok _›
  have baseOk := ‹transition (upgradeToPqMerged config _ _) = Except.ok _›
  have beacon := upgradeAttestingSets_beacon ‹upgradeAttestingSets rc _ = Except.ok _›
  obtain ⟨finalized, slot⟩ := upgradeToPqMerged_carries (mapError_ok_iff.mp baseOk)
  refine ⟨_, _, passOk, mergeConsolidationRegistrations_eq_ok.mpr ⟨_, passOk⟩, ?_, ?_, ?_⟩
  · simp only [beacon]; exact validatorsOk
  · simp only [beacon]; exact finalized
  · simp only [beacon]; exact slot

/-! ## U4 on the ring's upgrade -/

/-- The PQ data that the upgrade reads for a validator of a Heze state.

It is the last registration of `get_validator_pq_registrations` that names it.

That list holds no consolidation entry. -/
def hezePqData (pre : BeaconState preset .hegota) (i : ValidatorIndex) :
    Option (Vector UInt8 72) :=
  (((upgradeValidatorRegistrations pre).toList.filter (·.validatorIndex == i)).getLast?).map
    (·.pqData)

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
    ← Array.find?_toList, Array.toList_reverse, ← List.getLast?_filter]
  congr 2

/-- The keys that `upgradePqKeys` places read only the data and the 48-byte key. -/
theorem upgradePqKeys_keys_of_pubkey (data : Option (Vector UInt8 72)) {v w : Validator}
    (same : v.pubkey = w.pubkey) :
    (upgradePqKeys data v).xmssPubkey = (upgradePqKeys data w).xmssPubkey ∧
      (upgradePqKeys data v).vrfRoot = (upgradePqKeys data w).vrfRoot := by
  unfold upgradePqKeys
  rw [same]
  exact ⟨rfl, rfl⟩

/-- **U4.2.** The key of a validator after the upgrade is the one `hezeKeyOf` gives it.

`hezeKeyOf` reads the filtered Heze state, which holds only the finalized registrations.

That is its registered key, or the one derived from its BLS key. -/
theorem upgradeToPqRing_keyOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    keyOf r.beacon i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i := by
  obtain ⟨merged, _, _, mergedOk, validators, -, -⟩ := upgradeToPqRing_cases ok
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
    have xmss := congrArg (fun f => f.2.1) keys
    have root := congrArg (fun f => f.2.2.1) keys
    simp only [Validator.keyFields, upgradeSweepThreshold_xmssPubkey, upgradeSweepThreshold_vrfRoot]
      at xmss root
    obtain ⟨xmssSame, rootSame⟩ := upgradePqKeys_keys_of_pubkey
      (upgradePqData merged i.toNat) (wEq ▸ keep.1)
    rw [xmssSame, upgradePqData_merge mergedOk] at xmss
    rw [rootSame, upgradePqData_merge mergedOk] at root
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
  obtain ⟨merged, _, _, mergedOk, -, -, slot⟩ := upgradeToPqRing_cases ok
  unfold getCurrentEpoch
  rw [slot, (mergeConsolidationRegistrations_spec mergedOk).2.2.1]

/-- **U4.3, no stamp.** Every eligibility epoch after the upgrade is the Heze one. -/
theorem upgradeToPqRing_eligibilityOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    eligibilityOf r.beacon i =
      (pre.validators.data[i.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH := by
  obtain ⟨merged, _, _, mergedOk, validators, -, -⟩ := upgradeToPqRing_cases ok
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
  obtain ⟨merged, _, _, mergedOk, -, finalized, -⟩ := upgradeToPqRing_cases ok
  rw [finalized, (mergeConsolidationRegistrations_spec mergedOk).2.1]

/-- **U4.5, the tie to the Heze tail.**

Two branches take the upgrade from `pre₁` and `pre₂` and then run PQ segments to `w₁` and `w₂`.

They count the key of `i` alike exactly when the two filtered Heze states give `i` the same key.

PQ keeps agreement or disagreement of the keys at the two Heze tips.

The upgrade stamps nothing (U4.3).

From pq-orbit ab9d310cc the ring's upgrade drops the registrations written after the finalized slot.

EthLib's does too, so each tip's key reads only finalized registrations. -/
theorem carried_keys_agree_ring {config : Config} {rc : RingConfig}
    {pre₁ pre₂ : BeaconState preset .hegota} {r₁ r₂ : RingState preset}
    {w₁ w₂ : BeaconState preset .pq} {i : ValidatorIndex}
    (ok₁ : upgradeToPqRing config rc pre₁ = .ok r₁) (ok₂ : upgradeToPqRing config rc pre₂ = .ok r₂)
    {L₁ L₁' L₂ L₂' : ValidatorIndex → Prop}
    (segment₁ : KChain r₁.beacon w₁ L₁ L₁') (segment₂ : KChain r₂.beacon w₂ L₂ L₂')
    (carried₁ : (keyOf r₁.beacon i).isSome) (carried₂ : (keyOf r₂.beacon i).isSome) :
    keyOf w₁ i = keyOf w₂ i ↔
      hezeKeyOf (removeUnfinalizedPqRegistrations pre₁) i =
        hezeKeyOf (removeUnfinalizedPqRegistrations pre₂) i := by
  rw [segment₁.registrationsKept carried₁, segment₂.registrationsKept carried₂,
    upgradeToPqRing_keyOf ok₁, upgradeToPqRing_keyOf ok₂]

/-! ## The base of K0 and K2, K1, and the headlines from the upgrade -/

/-- `L₀`, the legacy set at the upgrade.

It holds the validators of the merged Heze state that no kept registration names.

The kept registrations are those of `get_validator_pq_registrations`.

The upgrade reads it on `removeUnfinalizedPqRegistrations pre`.

So its `L₀` is `upgradeLegacy` there.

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
    {sweepThresholds : Std.TreeMap Nat Gwei} {out : Array Validator}
    (ok : Ring.computeValidators config sweepThresholds merged = .ok out)
    {i : ValidatorIndex} (legacy : upgradeLegacy merged i) :
    ∃ v w, merged.validators.data[i.toNat]? = some v ∧ out[i.toNat]? = some w ∧
      w.keyFields =
        (upgradeSweepThreshold preset sweepThresholds i.toNat (upgradePqKeys none v)).keyFields ∧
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

/-- **Outside `L₀`, a validator holds the key of a kept registration.**

Take an index of the registry after the upgrade that is not in `L₀`.

A registration that `get_validator_pq_registrations` keeps on the merged Heze state names it.

Its key after the upgrade is that registration's: the XMSS key, then the VRF root, of its PQ data.

It is the last kept registration naming the index, as `compute_validators` reads the dictionary.

The premise `merge` adds no assumption: `upgradeToPqRing_cases ok` supplies such a `merged`. -/
theorem upgradeLegacy_registeredKey {config : Config} {rc : RingConfig}
    {pre merged : BeaconState preset .hegota} {r : RingState preset} {i : ValidatorIndex}
    (ok : upgradeToPqRing config rc pre = .ok r)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok merged)
    (inside : i.toNat < r.beacon.validators.data.size) (notLegacy : ¬ upgradeLegacy merged i) :
    ∃ reg ∈ upgradeValidatorRegistrations merged, reg.validatorIndex.toNat = i.toNat ∧
      keyOf r.beacon i = some (pqKey reg.pqData ++ reg.pqData.extract 36 72) := by
  obtain ⟨merged', _, _, mergedOk, validators, -, -⟩ := upgradeToPqRing_cases ok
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

/-- **The base of K0.** At the upgrade epoch `F`, every validator of `L₀` has exited by `F`.

`L₀` is read on the filtered Heze state, as the upgrade reads it. -/
theorem upgradeToPqRing_exited {config : Config} {rc : RingConfig}
    {pre merged : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok merged) :
    LegacyExited (upgradeLegacy merged) (getCurrentEpoch pre) r.beacon := by
  obtain ⟨merged', _, _, mergedOk, validators, -, -⟩ := upgradeToPqRing_cases ok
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

/-- **K1.** Take a PQ segment from the upgrade.

On it, a validator registered at the upgrade keeps the key of the filtered Heze state. -/
theorem cohortKey_kept {config : Config} {rc : RingConfig} {pre : BeaconState preset .hegota}
    {r : RingState preset} {s : BeaconState preset .pq} {i : ValidatorIndex}
    {L L' : ValidatorIndex → Prop} (ok : upgradeToPqRing config rc pre = .ok r)
    (segment : KChain r.beacon s L L') (registered : (keyOf r.beacon i).isSome) :
    keyOf s i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i := by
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
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok merged)
    (segment : KChain r.beacon s (upgradeLegacy merged) L) {i : ValidatorIndex} (legacy : L i)
    {v : Validator} {e : Epoch} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : (getCurrentEpoch pre).toNat ≤ e.toNat) :
    False :=
  segment.legacy_not_active (upgradeToPqRing_exited ok merge) legacy found active late

/-- **K2 from the upgrade** (headline).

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

/-- EthLib's `upgradeToPq` carries the finalized checkpoint, as the ring's does. -/
theorem upgradeToPq_carries {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.finalizedCheckpoint = pre.finalizedCheckpoint := by
  obtain ⟨merged, mid, mergedOk, midOk, midPost⟩ := upgradeToPq_merged ok
  subst midPost
  obtain ⟨finalized, -⟩ := upgradeToPqMerged_carries midOk
  obtain ⟨-, mfinalized, -⟩ := mergeConsolidationRegistrations_spec mergedOk
  exact finalized.trans mfinalized

/-! ## Agreement with EthLib's `upgradeToPq` on the crossing -/

/-- The ring's `compute_validators` and EthLib's give the same validators when both succeed.

The ring places the keys and then the epochs, and EthLib the epochs and then the keys. -/
theorem computeValidators_ring_eq {config : Config} {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota} {out out' : Array Validator}
    (ring : Ring.computeValidators config sweepThresholds pre = .ok out)
    (lib : EthLib.Consensus.computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      pre sweepThresholds = .ok out') :
    out = out' := by
  have lenLib := (computeValidators_spec lib).1
  unfold Ring.computeValidators at ring
  obtain ⟨len, mapped⟩ := array_mapM_ok ring
  have size : pre.validators.data.toList.zipIdx.toArray.size = pre.validators.data.size := by simp
  refine Array.ext (by rw [len, size, lenLib]) fun j ho ho' => ?_
  have hj : j < pre.validators.data.size := by rw [len, size] at ho; exact ho
  have each := computeValidators_eq lib j hj ho'
  simp only at each
  rw [each]
  have step := mapped j (size ▸ hj) ho
  have read : pre.validators.data.toList.zipIdx.toArray[j]'(size ▸ hj) =
      (pre.validators.data[j], j) := by simp
  rw [read] at step
  simp only [bind, Except.bind, pure, Except.pure] at step
  by_cases c : (pqRegisteredIndices pre).contains j = true
  · simp only [c, ↓reduceIte, Except.ok.injEq] at step ⊢
    exact step.symm
  · have off : (pqRegisteredIndices pre).contains j = false := Bool.eq_false_iff.mpr c
    simp only [off, Bool.false_eq_true, ↓reduceIte] at step ⊢
    cases slashed : pre.validators.data[j].slashed
    · -- The ring's checked sum is EthLib's sum, since the ring's succeeds.
      cases sum :
          addChecked (getCurrentEpoch pre) config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY with
      | error e => simp [slashed, arith, Except.mapError, sum] at step
      | ok late =>
        have lateEq : late =
            getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY :=
          Except.ok.inj (sum.symm.trans (addChecked_of_lt (addChecked_ok_iff.mp sum).1))
        subst lateEq
        simp [slashed, arith, Except.mapError, sum] at step ⊢
        exact step.symm
    · simp [slashed] at step ⊢
      exact step.symm

/-- **Agreement on the crossing.** When the ring's upgrade succeeds, so does EthLib's `upgradeToPq`.

The ring's beacon state is then EthLib's post-state, but for the proposer lookahead.

The ring draws that lookahead itself, from its own attesting candidates.

So the ring's statements read the keys, exits, builders and payments of `upgradeToPq`. -/
theorem upgradeToPqRing_agrees {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    ∃ post lookahead, upgradeToPq config pre = .ok post ∧
      r.beacon = { post with proposerLookahead := fun _ => lookahead } := by
  unfold upgradeToPqRing at ok
  obtain ⟨start, guardOk, ok⟩ := bind_ok_iff.mp ok
  -- The registration pass of the filtered state gives the merged state and its thresholds.
  obtain ⟨⟨merged, sweepThresholds⟩, passOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  obtain ⟨validators, validatorsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨base, baseOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨s, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  -- The ring runs EthLib's checks, then EthLib's upgrade of the filtered state.
  have libBase := mapError_ok_iff.mp baseOk
  have libOk : upgradeToPq config pre = .ok base := by
    unfold upgradeToPq
    rw [bind_ok_iff]
    refine ⟨start, by rw [mapError_ok_iff.mp guardOk]; rfl, ?_⟩
    rw [bind_ok_iff]
    exact ⟨(merged, sweepThresholds), by rw [mapError_ok_iff.mp passOk]; rfl, libBase⟩
  refine ⟨base, lookahead, libOk, ?_⟩
  -- The four fields that the ring writes over EthLib's are EthLib's.
  obtain ⟨-, -, builders, paid, withdrawn, -⟩ := upgradeToPqMerged_builderFields libBase
  have paidEq : payments = base.builderPendingPayments (by decide) :=
    Except.ok.inj ((mapError_ok_iff.mp paymentsOk).symm.trans paid)
  have withdrawnEq : withdrawals = base.builderPendingWithdrawals (by decide) :=
    Except.ok.inj ((mapError_ok_iff.mp withdrawalsOk).symm.trans withdrawn)
  have validatorsEq : validators = base.validators.data :=
    computeValidators_ring_eq validatorsOk (upgradeToPqMerged_validators libBase)
  subst paidEq withdrawnEq
  dsimp only
  rw [upgradeAttestingSets_beacon setsOk]
  dsimp only
  congr 1
  all_goals first
    | exact Serialization.Ssz.RootedForkList.ext validatorsEq
    | (funext h; exact builders.symm)

/-- **U4.2 on EthLib's upgrade.** After `upgradeToPq` a validator holds the key `hezeKeyOf` gives.

`hezeKeyOf` reads the filtered Heze state, as in the ring's U4.2 (`upgradeToPqRing_keyOf`).

So the two upgrades give every index the same key, with no premise on the ring. -/
theorem upgradeToPq_keyOf {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (i : ValidatorIndex) :
    keyOf post i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  have validators := upgradeToPq_validators ok mergedOk
  obtain ⟨size, -⟩ := computeValidators_spec validators
  have positions := mergeConsolidationRegistrations_positions mergedOk
  unfold keyOf hezeKeyOf
  by_cases inside : i.toNat < merged.validators.data.size
  · have outside : i.toNat < post.validators.data.size := size ▸ inside
    have inPre : i.toNat < (removeUnfinalizedPqRegistrations pre).validators.data.size :=
      positions.1 ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inPre]
    simp only [Option.map_some, Option.some.injEq]
    obtain ⟨w, found, keep⟩ := positions.2.2 i.toNat _ (Array.getElem?_eq_getElem inPre)
    have wEq : merged.validators.data[i.toNat] = w :=
      Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans found)
    have pub : merged.validators.data[i.toNat].pubkey =
        (removeUnfinalizedPqRegistrations pre).validators.data[i.toNat].pubkey := wEq ▸ keep.1
    -- The keys read only the data and the 48-byte key, which the merge and the epochs leave.
    have keys : ∀ X : Validator,
        X.pubkey = (removeUnfinalizedPqRegistrations pre).validators.data[i.toNat].pubkey →
        (upgradePqKeys (hezePqData (removeUnfinalizedPqRegistrations pre) i) X).xmssPubkey ++
            (upgradePqKeys (hezePqData (removeUnfinalizedPqRegistrations pre) i) X).vrfRoot =
          (upgradePqKeys (hezePqData (removeUnfinalizedPqRegistrations pre) i)
              (removeUnfinalizedPqRegistrations pre).validators.data[i.toNat]).xmssPubkey ++
            (upgradePqKeys (hezePqData (removeUnfinalizedPqRegistrations pre) i)
              (removeUnfinalizedPqRegistrations pre).validators.data[i.toNat]).vrfRoot := by
      intro X same
      obtain ⟨xmss, root⟩ :=
        upgradePqKeys_keys_of_pubkey (hezePqData (removeUnfinalizedPqRegistrations pre) i) same
      rw [xmss, root]
    have each := computeValidators_eq validators _ inside outside
    simp only at each
    rw [each, upgradePqData_merge mergedOk]
    simp only [upgradeSweepThreshold_xmssPubkey, upgradeSweepThreshold_vrfRoot]
    split <;> exact keys _ pub
  · have outside : ¬ i.toNat < post.validators.data.size := size ▸ inside
    have outPre : ¬ i.toNat < (removeUnfinalizedPqRegistrations pre).validators.data.size :=
      positions.1 ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt outPre)]
    rfl

/-- **The base of K0 on EthLib's upgrade.** After `upgradeToPq`, each validator of `L₀` has exited.

It has exited by the upgrade epoch, where `L₀` is read on the merged Heze state.

That merged state is the one the upgrade computes; the only premise is the upgrade's success.

That is the ring's `upgradeToPqRing_exited`, on EthLib's post-state. -/
theorem upgradeToPq_exited {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∃ merged, mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok merged ∧
      LegacyExited (upgradeLegacy merged) (getCurrentEpoch pre) post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  refine ⟨merged, merge, ?_⟩
  have validators := upgradeToPq_validators ok merge
  obtain ⟨slot, -⟩ := upgradeToPq_builderFields ok merge
  have mergedEpoch : getCurrentEpoch merged = getCurrentEpoch pre := by
    unfold getCurrentEpoch; rw [(mergeConsolidationRegistrations_spec merge).2.2.1]
  obtain ⟨size, -⟩ := computeValidators_spec validators
  intro i legacy
  obtain ⟨inside, unregistered⟩ := legacy
  have outside : i.toNat < post.validators.data.size := size ▸ inside
  refine ⟨outside, fun w read => ?_⟩
  rw [Array.getElem?_eq_getElem outside, Option.some.injEq] at read
  subst read
  have each := computeValidators_eq validators _ inside outside
  simp only [unregistered, Bool.false_eq_true, ↓reduceIte] at each
  rw [each]
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    unfold getCurrentEpoch
    rw [slot]
  rw [epoch, mergedEpoch]
  have le : (min merged.validators.data[i.toNat].exitEpoch
      (getCurrentEpoch pre)).toNat ≤ (getCurrentEpoch pre).toNat := by
    rw [UInt64.toNat_min]; exact Nat.min_le_right _ _
  exact ⟨le, .inr (.inr le)⟩

#print axioms upgradeToPq_carries
#print axioms upgradeLegacy_computeValidators
#print axioms mergeConsolidationRegistrations_spec
#print axioms upgradeToPqRing_keyOf
#print axioms upgradeToPqRing_eligibilityOf
#print axioms upgradeToPqRing_finalized
#print axioms carried_keys_agree_ring
#print axioms upgradeToPqRing_exited
#print axioms cohortKey_kept
#print axioms upgradeLegacy_complete
#print axioms upgrade_legacy_not_active
#print axioms upgradeLegacy_registeredKey
#print axioms upgrade_depositKey
#print axioms upgradeToPqRing_cases
#print axioms computeValidators_ring_eq
#print axioms upgradeToPqRing_agrees
#print axioms upgradeToPq_keyOf
#print axioms upgradeToPq_exited

end EthLib.Consensus.Ring
