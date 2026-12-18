import PqRing.Keys
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun

/-!
# The upgrade places the keys unstamped, and starts the key invariants of PQ

Ring lane R2, rows U4 and K1, and the base of K0 and K2.

Spec: consensus-specs `pq-orbit` at ab9d310cc, `specs/_features/pq/fork.md`, `upgrade_to_pq`.

The spec upgrades a Heze state to Izar (`upgrade_to_izar`), then the Izar state to PQ.

`upgradeToIzarRing` and then `upgradeToPqRing` are the ring model's form.

From pq-orbit ab9d310cc the upgrade first drops unfinalized registrations (fork.md:353–359).

That filter is in `upgrade_to_izar` at b73d7584e.

The ring reads `removeUnfinalizedPqRegistrations pre`, as EthLib's `upgradeToIzar` does.

So the statements below read the Heze state through that filter.

From pq-orbit dcf80de99 `upgrade_to_pq` merges nothing.

`compute_validators` gives each validator its XMSS key and VRF root.

They come from the last registration of `get_validator_pq_registrations` that names it.

Otherwise they are derived from its BLS key.

It exits every validator that is not registered and changes no other epoch.

Nothing writes an eligibility epoch.

So there is no stamp, and every validator the upgrade does not register exits by the upgrade epoch.

Write `pre'` for the filtered state, `removeUnfinalizedPqRegistrations pre`.

The statements assume `upgradeToIzarRing config pre = .ok mid`.

They also assume `upgradeToPqRing config rc mid = .ok r`.

The statements are these:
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
- The agreement with EthLib's `upgradeToIzar` and `upgradeToPq` on the crossing:
  - `upgradeToIzarRing_agrees`: the ring's Izar state is that of `upgradeToIzar`;
  - `upgradeToPqRing_agrees`: the ring's PQ state is that of `upgradeToPq`, but the lookahead;
  - `upgradeToPq_keyOf` and `upgradeToPq_exited`: U4.2 and the base of K0 on EthLib's upgrades.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## The ring's upgrade -/

/-- EthLib's upgrade to Izar copies the finalized checkpoint and the slot. -/
theorem upgradeToIzar_carries {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    post.finalizedCheckpoint = pre.finalizedCheckpoint ∧ post.slot = pre.slot := by
  refine ⟨?_, upgradeToIzar_slot ok⟩
  obtain ⟨_, _, rfl, merged, rfl⟩ := upgradeToIzar_merged ok
  -- The redraw writes only the window.
  obtain ⟨_, _, step, -, rfl⟩ := upgradeToIzarMerged_redraw merged
  unfold upgradeToIzarMergedLookahead at step
  obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
  obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
  obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
  dsimp only at step
  split at step
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at step
  simp only [pure, Except.pure, bind, Except.bind] at step
  split at step
  · cases step
  simp only [Except.ok.injEq] at step
  subst step
  rfl

/-- EthLib's upgrade from Izar to PQ copies the validators, finalized checkpoint and slot. -/
theorem upgradeToPq_carries {config : Config} {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.validators.data = pre.validators.data ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint ∧ post.slot = pre.slot := by
  -- The redraw writes only the window.
  obtain ⟨mid, _, midOk, -, rfl⟩ := upgradeToPq_redraw ok
  obtain ⟨validators, slot⟩ := upgradeToPqLookahead_validators midOk
  refine ⟨validators, ?_, slot⟩
  unfold upgradeToPqLookahead at midOk
  obtain ⟨_, setsOk, midOk⟩ := bind_ok_iff.mp midOk
  obtain ⟨_, -, midOk⟩ := bind_ok_iff.mp midOk
  simp only [pure, Except.pure, Except.ok.injEq] at midOk
  subst midOk
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]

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

/-- What the ring's upgrade to Izar does to the finalized checkpoint, the slot and the validators.

They are those of the Heze state, with the validators through `compute_validators`.

`compute_validators` reads the filtered Heze state, `removeUnfinalizedPqRegistrations pre`.

From pq-orbit dcf80de99 nothing is merged before. -/
theorem upgradeToIzarRing_cases {config : Config} {pre : BeaconState preset .hegota}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid) :
    Ring.computeValidators config (removeUnfinalizedPqRegistrations pre) =
        .ok mid.validators.data ∧
      mid.finalizedCheckpoint = pre.finalizedCheckpoint ∧ mid.slot = pre.slot := by
  unfold upgradeToIzarRing at izar
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp izar
  obtain ⟨_, validatorsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, baseOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  obtain ⟨finalized, slot⟩ := upgradeToIzar_carries (mapError_ok_iff.mp baseOk)
  exact ⟨validatorsOk, finalized, slot⟩

/-- The ring's upgrade to PQ keeps the validators, the finalized checkpoint and the slot. -/
theorem upgradeToPqRing_carries {config : Config} {rc : RingConfig}
    {mid : BeaconState preset .izar} {r : RingState preset}
    (ok : upgradeToPqRing config rc mid = .ok r) :
    r.beacon.validators.data = mid.validators.data ∧
      r.beacon.finalizedCheckpoint = mid.finalizedCheckpoint ∧ r.beacon.slot = mid.slot := by
  unfold upgradeToPqRing at ok
  obtain ⟨_, baseOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have beacon := upgradeAttestingSets_beacon setsOk
  obtain ⟨validators, finalized, slot⟩ := upgradeToPq_carries (mapError_ok_iff.mp baseOk)
  simp only [beacon]
  exact ⟨validators, finalized, slot⟩

/-- What the two upgrades do to the finalized checkpoint, the slot and the validators.

The ring upgrades the Heze state to Izar, then the Izar state to PQ, as the spec does.

The validators are those of the filtered Heze state through `compute_validators`, at Izar.

The upgrade to PQ keeps them, and both upgrades keep the finalized checkpoint and the slot. -/
theorem upgradeToPqRing_cases {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {mid : BeaconState preset .izar} {r : RingState preset}
    (izar : upgradeToIzarRing config pre = .ok mid) (ok : upgradeToPqRing config rc mid = .ok r) :
    Ring.computeValidators config (removeUnfinalizedPqRegistrations pre) =
        .ok r.beacon.validators.data ∧
      r.beacon.finalizedCheckpoint = pre.finalizedCheckpoint ∧ r.beacon.slot = pre.slot := by
  obtain ⟨validators, finalized, slot⟩ := upgradeToIzarRing_cases izar
  obtain ⟨kept, finalized', slot'⟩ := upgradeToPqRing_carries ok
  rw [kept]
  exact ⟨validators, finalized'.trans finalized, slot'.trans slot⟩

/-! ## U4 on the ring's upgrade -/

/-- The PQ data that the upgrade reads for a validator of a Heze state.

It is the last registration of `get_validator_pq_registrations` that names it. -/
def hezePqData (pre : BeaconState preset .hegota) (i : ValidatorIndex) :
    Option (PQData) :=
  (((getValidatorPqRegistrations pre).toList.filter (·.validatorIndex == i)).getLast?).map
    (·.pqData)

/-- The PQ key that the upgrade gives a validator of a Heze state, its XMSS key then its VRF root.

It is the registered one, or the one derived from its BLS key; `none` past the registry. -/
def hezeKeyOf (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Option (PQData) :=
  (pre.validators.data[i.toNat]?).map fun v =>
    (upgradePqKeys (hezePqData pre i) v).xmssPubkey ++ (upgradePqKeys (hezePqData pre i) v).vrfRoot

/-- The PQ data that the upgrade reads is `hezePqData`. -/
theorem upgradePqData_eq_hezePqData (pre : BeaconState preset .hegota) (i : ValidatorIndex) :
    upgradePqData pre i.toNat = hezePqData pre i := by
  unfold upgradePqData hezePqData
  rw [Array.findRev?_eq_find?_reverse, ← Array.find?_toList, Array.toList_reverse,
    ← List.getLast?_filter]
  congr 2

/-- The keys that `upgradePqKeys` places read only the data and the 48-byte key. -/
theorem upgradePqKeys_keyFields_of_pubkey (data : Option (PQData)) {v w : Validator}
    (same : v.pubkey = w.pubkey) :
    (upgradePqKeys data v).keyFields = (upgradePqKeys data w).keyFields := by
  unfold upgradePqKeys Validator.keyFields
  rw [same]

/-- **U4.2.** The key of a validator after the upgrade is the one `hezeKeyOf` gives it.

`hezeKeyOf` reads the filtered Heze state, which holds only the finalized registrations.

That is its registered key, or the one derived from its BLS key. -/
theorem upgradeToPqRing_keyOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r) (i : ValidatorIndex) :
    keyOf r.beacon i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i := by
  obtain ⟨validators, -, -⟩ := upgradeToPqRing_cases izar ok
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  unfold keyOf hezeKeyOf
  by_cases inside : i.toNat < pre.validators.data.size
  · have outside : i.toNat < r.beacon.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inside]
    simp only [Option.map_some, Option.some.injEq]
    have keys := (each _ inside outside).2.2.2.2
    rw [upgradePqData_eq_hezePqData] at keys
    have xmss := congrArg (fun f => f.2.1) keys
    have root := congrArg (fun f => f.2.2) keys
    simp only [Validator.keyFields] at xmss root
    rw [xmss, root]
  · have outside : ¬ i.toNat < r.beacon.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
    rfl

/-- The current epoch after the upgrade is the Heze one. -/
theorem upgradeToPqRing_epoch {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r) :
    getCurrentEpoch r.beacon = getCurrentEpoch pre := by
  obtain ⟨-, -, slot⟩ := upgradeToPqRing_cases izar ok
  unfold getCurrentEpoch
  rw [slot]

/-- **U4.3, no stamp.** Every eligibility epoch after the upgrade is the Heze one. -/
theorem upgradeToPqRing_eligibilityOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r) (i : ValidatorIndex) :
    eligibilityOf r.beacon i =
      (pre.validators.data[i.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH := by
  obtain ⟨validators, -, -⟩ := upgradeToPqRing_cases izar ok
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  unfold eligibilityOf
  by_cases inside : i.toNat < pre.validators.data.size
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
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r) :
    r.beacon.finalizedCheckpoint = pre.finalizedCheckpoint := by
  exact (upgradeToPqRing_cases izar ok).2.1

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
    {mid₁ : BeaconState preset .izar} (izar₁ : upgradeToIzarRing config pre₁ = .ok mid₁)
    {mid₂ : BeaconState preset .izar} (izar₂ : upgradeToIzarRing config pre₂ = .ok mid₂)
    (ok₁ : upgradeToPqRing config rc mid₁ = .ok r₁) (ok₂ : upgradeToPqRing config rc mid₂ = .ok r₂)
    {L₁ L₁' L₂ L₂' : ValidatorIndex → Prop}
    (segment₁ : KChain r₁.beacon w₁ L₁ L₁') (segment₂ : KChain r₂.beacon w₂ L₂ L₂')
    (carried₁ : (keyOf r₁.beacon i).isSome) (carried₂ : (keyOf r₂.beacon i).isSome) :
    keyOf w₁ i = keyOf w₂ i ↔
      hezeKeyOf (removeUnfinalizedPqRegistrations pre₁) i =
        hezeKeyOf (removeUnfinalizedPqRegistrations pre₂) i := by
  rw [segment₁.registrationsKept carried₁, segment₂.registrationsKept carried₂,
    upgradeToPqRing_keyOf izar₁ ok₁, upgradeToPqRing_keyOf izar₂ ok₂]

/-! ## The base of K0 and K2, K1, and the headlines from the upgrade -/

/-- `L₀`, the legacy set at the upgrade.

It holds the validators of the Heze state that no kept registration names.

The kept registrations are those of `get_validator_pq_registrations`.

The upgrade reads it on `removeUnfinalizedPqRegistrations pre`.

So its `L₀` is `upgradeLegacy` there.

`compute_validators` gives each of them the keys derived from its BLS key.

It exits each of them at the upgrade epoch at the latest (`upgradeLegacy_computeValidators`). -/
def upgradeLegacy (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  i.toNat < pre.validators.data.size ∧ (pqRegisteredIndices pre).contains i.toNat = false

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

/-- `L₀` is complete: an index of the registry outside `L₀` is registered. -/
theorem upgradeLegacy_complete {merged : BeaconState preset .hegota} {i : ValidatorIndex}
    (inside : i.toNat < merged.validators.data.size) (notLegacy : ¬ upgradeLegacy merged i) :
    (pqRegisteredIndices merged).contains i.toNat = true := by
  cases named : (pqRegisteredIndices merged).contains i.toNat with
  | true => rfl
  | false => exact absurd ⟨inside, named⟩ notLegacy

/-- **Outside `L₀`, a validator holds the key of a kept registration.**

Take an index of the registry after the upgrade that is not in `L₀`.

A registration that `get_validator_pq_registrations` keeps on the filtered Heze state names it.

Its key after the upgrade is that registration's: the XMSS key, then the VRF root, of its PQ data.

It is the last kept registration naming the index, as `compute_validators` reads the dictionary.
-/
theorem upgradeLegacy_registeredKey {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset} {i : ValidatorIndex}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r)
    (inside : i.toNat < r.beacon.validators.data.size)
    (notLegacy : ¬ upgradeLegacy (removeUnfinalizedPqRegistrations pre) i) :
    ∃ reg ∈ getValidatorPqRegistrations (removeUnfinalizedPqRegistrations pre),
      reg.validatorIndex.toNat = i.toNat ∧
      keyOf r.beacon i = some (pqKey reg.pqData ++ reg.pqData.extract 40 80) := by
  obtain ⟨validators, -, -⟩ := upgradeToPqRing_cases izar ok
  obtain ⟨size, each⟩ := computeValidators_ring_spec validators
  have hj : i.toNat < (removeUnfinalizedPqRegistrations pre).validators.data.size := size ▸ inside
  have registered := upgradeLegacy_complete hj notLegacy
  -- The dictionary entry is the last kept registration that names the index.
  obtain ⟨named, namedMem, namedAt⟩ := pqRegisteredIndices_named registered
  cases found : (getValidatorPqRegistrations (removeUnfinalizedPqRegistrations pre)).findRev?
    (·.validatorIndex.toNat == i.toNat) with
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
    have data : upgradePqData (removeUnfinalizedPqRegistrations pre) i.toNat = some reg.pqData := by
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
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r) :
    LegacyExited (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) (getCurrentEpoch pre)
      r.beacon := by
  obtain ⟨validators, -, -⟩ := upgradeToPqRing_cases izar ok
  have epoch := upgradeToPqRing_epoch izar ok
  intro i legacy
  obtain ⟨v, w, -, found, -, exit, -, -⟩ := upgradeLegacy_computeValidators validators legacy
  refine ⟨(Array.getElem?_eq_some_iff.mp found).1, fun w' read => ?_⟩
  rw [found] at read
  cases read
  rw [epoch, exit]
  have le : (min v.exitEpoch (getCurrentEpoch pre)).toNat ≤ (getCurrentEpoch pre).toNat := by
    rw [UInt64.toNat_min]; exact Nat.min_le_right _ _
  exact ⟨le, .inr (.inr le)⟩

/-- **K1.** Take a PQ segment from the upgrade.

On it, a validator registered at the upgrade keeps the key of the filtered Heze state. -/
theorem cohortKey_kept {config : Config} {rc : RingConfig} {pre : BeaconState preset .hegota}
    {r : RingState preset} {s : BeaconState preset .pq} {i : ValidatorIndex}
    {L L' : ValidatorIndex → Prop} {mid : BeaconState preset .izar}
    (izar : upgradeToIzarRing config pre = .ok mid) (ok : upgradeToPqRing config rc mid = .ok r)
    (segment : KChain r.beacon s L L') (registered : (keyOf r.beacon i).isSome) :
    keyOf s i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i := by
  rw [segment.registrationsKept registered, upgradeToPqRing_keyOf izar ok]

/-- **K0 from the upgrade.** No legacy validator is active from the upgrade epoch on.

That holds on a PQ segment from the upgrade, from `L₀`, the legacy set of the filtered state.

`L₀` is the filtered Heze state's, and each step fixes the set after it (`legacyNext`).

So no caller chooses the legacy set.

-/
theorem upgrade_legacy_not_active {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset} {s : BeaconState preset .pq}
    {L : ValidatorIndex → Prop} {mid : BeaconState preset .izar}
    (izar : upgradeToIzarRing config pre = .ok mid) (ok : upgradeToPqRing config rc mid = .ok r)
    (segment : KChain r.beacon s (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) L)
    {i : ValidatorIndex} (legacy : L i)
    {v : Validator} {e : Epoch} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : (getCurrentEpoch pre).toNat ≤ e.toNat) :
    False :=
  segment.legacy_not_active (upgradeToPqRing_exited izar ok) legacy found active late

/-- **K2 from the upgrade** (headline).

On a PQ segment from the upgrade, take the validator a deposit creates at `n = |s₀.validators|`.

It keeps the key its record holds when it is created, for the rest of the segment.

Every index of the registry has a record key, so no premise on the registrations is needed. -/
theorem upgrade_depositKey {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    {s₀ t s : BeaconState preset .pq} {deposit : PendingDeposit}
    {L₁ L₁' L₂ L₂' : ValidatorIndex → Prop}
    {mid : BeaconState preset .izar} (_izar : upgradeToIzarRing config pre = .ok mid)
    (_ok : upgradeToPqRing config rc mid = .ok r) (_before : KChain r.beacon s₀ L₁ L₁')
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

/-! ## Agreement with EthLib's `upgradeToIzar` and `upgradeToPq` on the crossing -/

/-- The ring's `compute_validators` and EthLib's give the same validators when both succeed.

The ring places the keys and then the epochs, and EthLib the epochs and then the keys. -/
theorem computeValidators_ring_eq {config : Config} {pre : BeaconState preset .hegota}
    {out out' : Array Validator} (ring : Ring.computeValidators config pre = .ok out)
    (lib : EthLib.Consensus.computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      pre = .ok out') :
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

/-- **Agreement at the Izar upgrade.** When the ring's upgrade to Izar succeeds, so does EthLib's.

The two Izar states are equal.

The ring writes the validators, builders and builder payments over EthLib's, and they are EthLib's.

So the ring's statements read the keys, exits, builders and payments of `upgradeToIzar`. -/
theorem upgradeToIzarRing_agrees {config : Config} {pre : BeaconState preset .hegota}
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid) :
    upgradeToIzar config pre = .ok mid := by
  unfold upgradeToIzarRing at izar
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp izar
  obtain ⟨validators, validatorsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, paymentsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, withdrawalsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨base, baseOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have libOk := mapError_ok_iff.mp baseOk
  rw [libOk]
  -- The four fields that the ring writes over EthLib's are EthLib's.
  obtain ⟨_, _, rfl, mergedOk, midBase⟩ := upgradeToIzar_merged libOk
  rw [midBase] at mergedOk
  obtain ⟨-, -, builders, paid, withdrawn, -⟩ := upgradeToIzarMerged_builderFields mergedOk
  have paidEq : payments = base.builderPendingPayments (by decide) :=
    Except.ok.inj ((mapError_ok_iff.mp paymentsOk).symm.trans paid)
  have withdrawnEq : withdrawals = base.builderPendingWithdrawals (by decide) :=
    Except.ok.inj ((mapError_ok_iff.mp withdrawalsOk).symm.trans withdrawn)
  have validatorsEq : validators = base.validators.data :=
    computeValidators_ring_eq validatorsOk (upgradeToIzarMerged_validators mergedOk)
  subst paidEq withdrawnEq
  cases base
  dsimp only at builders validatorsEq ⊢
  congr 2
  all_goals first
    | exact (Serialization.Ssz.RootedForkList.ext validatorsEq).symm
    | (funext h; exact builders)

/-- **Agreement at the PQ upgrade.** When the ring's upgrade to PQ succeeds, so does EthLib's.

The ring's beacon state is then EthLib's post-state, but for the proposer lookahead.

The ring draws that lookahead itself, from its own attesting candidates.

So the ring's statements read the keys, exits, builders and payments of `upgradeToPq`. -/
theorem upgradeToPqRing_agrees {config : Config} {rc : RingConfig}
    {mid : BeaconState preset .izar} {r : RingState preset}
    (ok : upgradeToPqRing config rc mid = .ok r) :
    ∃ post lookahead, upgradeToPq config mid = .ok post ∧
      r.beacon = { post with proposerLookahead := fun _ => lookahead } := by
  unfold upgradeToPqRing at ok
  obtain ⟨base, baseOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨s, setsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  refine ⟨base, lookahead, mapError_ok_iff.mp baseOk, ?_⟩
  dsimp only
  rw [upgradeAttestingSets_beacon setsOk]

/-- **U4.2 on EthLib's upgrades.** After them a validator holds the key that `hezeKeyOf` gives.

`hezeKeyOf` reads the filtered Heze state, as in the ring's U4.2 (`upgradeToPqRing_keyOf`).

The upgrade to Izar places the keys, and the upgrade to PQ keeps the validators.

So the two models give every index the same key, with no premise on the ring. -/
theorem upgradeToPq_keyOf {config : Config} {pre : BeaconState preset .hegota}
    {mid : BeaconState preset .izar} {post : BeaconState preset .pq}
    (izar : upgradeToIzar config pre = .ok mid) (ok : upgradeToPq config mid = .ok post)
    (i : ValidatorIndex) :
    keyOf post i = hezeKeyOf (removeUnfinalizedPqRegistrations pre) i := by
  have validators := upgradeToIzar_validators izar rfl
  obtain ⟨size, -⟩ := computeValidators_spec validators
  unfold keyOf hezeKeyOf
  rw [(upgradeToPq_carries ok).1]
  by_cases inside : i.toNat < (removeUnfinalizedPqRegistrations pre).validators.data.size
  · have outside : i.toNat < mid.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inside]
    have each := computeValidators_eq validators _ inside outside
    simp only at each
    rw [each, upgradePqData_eq_hezePqData]
    simp only [Option.map_some, Option.some.injEq]
    -- The epochs that the upgrade assigns leave the 48-byte key, which the derived key reads.
    split <;> rfl
  · have outside : ¬ i.toNat < mid.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
    rfl

/-- **The base of K0 on EthLib's upgrades.** After them, each validator of `L₀` has exited.

It has exited by the upgrade epoch, where `L₀` is read on the filtered Heze state.

The upgrade to Izar exits it, and the upgrade to PQ keeps the validators and the slot.

That is the ring's `upgradeToPqRing_exited`, on EthLib's post-state. -/
theorem upgradeToPq_exited {config : Config} {pre : BeaconState preset .hegota}
    {mid : BeaconState preset .izar} {post : BeaconState preset .pq}
    (izar : upgradeToIzar config pre = .ok mid) (ok : upgradeToPq config mid = .ok post) :
    LegacyExited (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) (getCurrentEpoch pre)
      post := by
  have validators := upgradeToIzar_validators izar rfl
  obtain ⟨kept, -, slot⟩ := upgradeToPq_carries ok
  obtain ⟨size, -⟩ := computeValidators_spec validators
  intro i legacy
  obtain ⟨inside, unregistered⟩ := legacy
  have outside : i.toNat < mid.validators.data.size := size ▸ inside
  rw [kept]
  refine ⟨outside, fun w read => ?_⟩
  rw [Array.getElem?_eq_getElem outside, Option.some.injEq] at read
  subst read
  have each := computeValidators_eq validators _ inside outside
  simp only [unregistered, Bool.false_eq_true, ↓reduceIte] at each
  rw [each]
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    unfold getCurrentEpoch
    rw [slot, upgradeToIzar_slot izar]
  rw [epoch]
  have le : (min (removeUnfinalizedPqRegistrations pre).validators.data[i.toNat].exitEpoch
      (getCurrentEpoch pre)).toNat ≤ (getCurrentEpoch pre).toNat := by
    rw [UInt64.toNat_min]; exact Nat.min_le_right _ _
  exact ⟨le, .inr (.inr le)⟩

#print axioms upgradeToIzar_carries
#print axioms upgradeToPq_carries
#print axioms upgradeLegacy_computeValidators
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
#print axioms upgradeToIzarRing_cases
#print axioms upgradeToPqRing_carries
#print axioms upgradeToPqRing_cases
#print axioms computeValidators_ring_eq
#print axioms upgradeToIzarRing_agrees
#print axioms upgradeToPqRing_agrees
#print axioms upgradeToPq_keyOf
#print axioms upgradeToPq_exited

end EthLib.Consensus.Ring
