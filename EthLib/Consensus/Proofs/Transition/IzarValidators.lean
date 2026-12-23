module

public import EthLib.Consensus.Transition.IzarValidators

/-!
# Proofs: the validators at the upgrade to Izar

`upgradeValidatorsToIzar` is Izar `upgrade_validators_to_izar` (consensus-specs d3955a199, #6050).

Each validator holds the last finalized self-registration of its index, whatever its exit status.

Records written after the finalized slot and consolidations change nothing.

`isLegacyValidator` holds exactly when no such registration applies, given the contract premise.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {deriveKey : Vector UInt8 48 → XMSSPubkey}
  {deriveVrf : Vector UInt8 48 → VRFRoot} {threshold : Validator → ValidatorPQRegistration → Gwei}

/-! ## The registration that applies to an index -/

/-- The last registration of `regs` that the upgrade applies to index `i`, after `start`. -/
def lastAppliedRegistration (finalizedSlot : Slot) (regs : List ValidatorPQRegistration)
    (start : Option ValidatorPQRegistration) (i : Nat) : Option ValidatorPQRegistration :=
  regs.foldl (fun held r =>
    if isAppliedRegistration finalizedSlot r && r.validatorIndex.toNat == i then some r else held)
    start

/-- The Izar record of `v` when `held` is the registration applied to its index, if any. -/
def upgradedIzarValidator (preset : Preset) (deriveKey : Vector UInt8 48 → XMSSPubkey)
    (deriveVrf : Vector UInt8 48 → VRFRoot) (threshold : Validator → ValidatorPQRegistration → Gwei)
    (held : Option ValidatorPQRegistration) (v : Validator) : IzarValidator :=
  match held with
  | none => izarValidatorOfLegacy preset deriveKey deriveVrf v
  | some r => { izarValidatorOfLegacy preset deriveKey deriveVrf v with
      pubkey := pqKey r.pqData
      vrfRoot := r.pqData.extract 40 80
      maxEffectiveBalance := threshold v r }

/-- A registration found is in the list, applied, and for the index; or it is the start. -/
theorem lastAppliedRegistration_some {s : Slot} {regs : List ValidatorPQRegistration}
    {start : Option ValidatorPQRegistration} {i : Nat} {r : ValidatorPQRegistration}
    (found : lastAppliedRegistration s regs start i = some r) :
    start = some r ∨
      (r ∈ regs ∧ isAppliedRegistration s r = true ∧ r.validatorIndex.toNat = i) := by
  induction regs generalizing start with
  | nil => exact .inl found
  | cons x rest ih =>
    unfold lastAppliedRegistration at found
    rw [List.foldl_cons] at found
    rcases ih found with now | later
    · split at now
      · rename_i hit
        cases now
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        exact .inr ⟨List.mem_cons_self .., hit.1, hit.2⟩
      · exact .inl now
    · exact .inr ⟨List.mem_cons_of_mem _ later.1, later.2⟩

/-- No registration is found from `none` exactly when no applied registration is for the index. -/
theorem lastAppliedRegistration_eq_none_iff {s : Slot} {regs : List ValidatorPQRegistration}
    {i : Nat} :
    lastAppliedRegistration s regs none i = none ↔
      ∀ r ∈ regs, isAppliedRegistration s r = true → r.validatorIndex.toNat ≠ i := by
  -- Once a registration is held, the fold never returns to `none`.
  have stays : ∀ (l : List ValidatorPQRegistration) (r : ValidatorPQRegistration),
      lastAppliedRegistration s l (some r) i ≠ none := by
    intro l
    induction l with
    | nil => intro r; simp [lastAppliedRegistration]
    | cons x rest ih =>
      intro r
      unfold lastAppliedRegistration
      rw [List.foldl_cons]
      split
      · exact ih x
      · exact ih r
  induction regs with
  | nil => simp [lastAppliedRegistration]
  | cons x rest ih =>
    unfold lastAppliedRegistration
    rw [List.foldl_cons]
    split
    · rename_i hit
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      refine ⟨fun none => absurd none (stays rest x), fun all => ?_⟩
      exact absurd hit.2 (all x (List.mem_cons_self ..) hit.1)
    · rename_i miss
      change lastAppliedRegistration s rest none i = none ↔ _
      refine ih.trans ⟨?_, ?_⟩
      · intro rest_none r mem applied
        rcases List.mem_cons.mp mem with rfl | inRest
        · intro same
          exact miss (by simp [applied, same])
        · exact rest_none r inRest applied
      · intro all r inRest
        exact all r (List.mem_cons_of_mem _ inRest)

/-- Records that the upgrade does not apply never change the registration found. -/
theorem lastAppliedRegistration_filter (s : Slot) (regs : List ValidatorPQRegistration)
    (start : Option ValidatorPQRegistration) (i : Nat) :
    lastAppliedRegistration s (regs.filter (isAppliedRegistration s)) start i =
      lastAppliedRegistration s regs start i := by
  induction regs generalizing start with
  | nil => rfl
  | cons x rest ih =>
    by_cases applied : isAppliedRegistration s x = true
    · rw [List.filter_cons_of_pos applied]
      unfold lastAppliedRegistration at ih ⊢
      rw [List.foldl_cons, List.foldl_cons]
      exact ih _
    · rw [List.filter_cons_of_neg applied]
      unfold lastAppliedRegistration at ih ⊢
      rw [List.foldl_cons, ih]
      simp [applied]

/-! ## The loop -/

/-- Writing the three fields of a registration replaces whatever registration was held before. -/
theorem upgradedIzarValidator_write (held : Option ValidatorPQRegistration)
    (r : ValidatorPQRegistration) (v : Validator) :
    { upgradedIzarValidator preset deriveKey deriveVrf threshold held v with
      pubkey := pqKey r.pqData
      vrfRoot := r.pqData.extract 40 80
      maxEffectiveBalance := threshold v r } =
      upgradedIzarValidator preset deriveKey deriveVrf threshold (some r) v := by
  cases held <;> rfl

/-- The loop keeps the registry equal to the upgraded records of the held registrations. -/
theorem foldlM_applyIzarRegistration {legacy : Array Validator} {s : Slot}
    (regs : List ValidatorPQRegistration) (held : Nat → Option ValidatorPQRegistration)
    {acc out : Array IzarValidator}
    (invariant : ∀ i, acc[i]? =
      legacy[i]?.map (upgradedIzarValidator preset deriveKey deriveVrf threshold (held i)))
    (ok : regs.foldlM (applyIzarRegistration threshold legacy s) acc = .ok out) :
    ∀ i, out[i]? = legacy[i]?.map
      (upgradedIzarValidator preset deriveKey deriveVrf threshold
        (lastAppliedRegistration s regs (held i) i)) := by
  induction regs generalizing acc held with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact invariant
  | cons r rest ih =>
    rw [List.foldlM_cons] at ok
    cases step : applyIzarRegistration threshold legacy s acc r with
    | error e => rw [step] at ok; cases ok
    | ok mid =>
      rw [step] at ok
      -- The registration held after `r`, for each index.
      let next : Nat → Option ValidatorPQRegistration := fun i =>
        if isAppliedRegistration s r && r.validatorIndex.toNat == i then some r else held i
      have shifted : ∀ i, lastAppliedRegistration s (r :: rest) (held i) i =
          lastAppliedRegistration s rest (next i) i := by
        intro i
        rfl
      intro i
      rw [shifted]
      refine ih next ?_ ok i
      intro j
      unfold applyIzarRegistration at step
      by_cases applied : isAppliedRegistration s r = true
      · simp only [applied, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at step
        cases found : legacy[r.validatorIndex.toNat]? with
        | none =>
          simp only [found] at step
          cases step
        | some v =>
          simp only [found] at step
          split at step
          · rename_i inside
            simp only [pure, Except.pure, Except.ok.injEq] at step
            subst step
            by_cases same : r.validatorIndex.toNat = j
            · subst same
              rw [Array.getElem?_set_self inside, found]
              have before := invariant r.validatorIndex.toNat
              rw [Array.getElem?_eq_getElem inside, found] at before
              simp only [Option.map_some, Option.some.injEq] at before ⊢
              rw [before, upgradedIzarValidator_write]
              simp [next, applied]
            · rw [Array.getElem?_set_ne inside same, invariant j]
              simp [next, same]
          · cases step
      · simp only [applied, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
        subst step
        rw [invariant j]
        simp [next, applied]

/-! ## The registry after the upgrade -/

/-- **The registry after the upgrade.** The finalized slot `s` computes.

Then each index holds the upgraded record of the last applied registration of that index. -/
theorem upgradeValidatorsToIzar_getElem? {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) :
    ∃ s, computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s ∧
      ∀ i, post[i]? = pre.validators.data[i]?.map
        (upgradedIzarValidator preset deriveKey deriveVrf threshold
          (lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
            none i)) := by
  unfold upgradeValidatorsToIzar at ok
  cases slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch with
  | error e =>
    simp [slot, liftAccessor, liftArith, Except.mapError, bind, Except.bind] at ok
  | ok s =>
    simp only [slot, liftAccessor, liftArith, Except.mapError, bind, Except.bind] at ok
    refine ⟨s, rfl, ?_⟩
    rw [← Array.foldlM_toList] at ok
    refine foldlM_applyIzarRegistration _ (fun _ => none) (fun i => ?_) ok
    rw [Array.getElem?_map]
    rfl

/-- The upgrade keeps the number of validators. -/
theorem upgradeValidatorsToIzar_size {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) :
    post.size = pre.validators.data.size := by
  obtain ⟨s, -, each⟩ := upgradeValidatorsToIzar_getElem? ok
  -- An index inside one registry and past the end of the other would break `each`.
  rcases Nat.lt_trichotomy post.size pre.validators.data.size with short | same | long
  · have := each post.size
    rw [Array.getElem?_eq_none (Nat.le_refl _), Array.getElem?_eq_getElem short,
      Option.map_some] at this
    cases this
  · exact same
  · have := each pre.validators.data.size
    rw [Array.getElem?_eq_none (Nat.le_refl _), Option.map_none,
      Array.getElem?_eq_getElem long] at this
    cases this

/-- **Field assignments.** The version is 0, and the execution address comes from the credentials.

The effective balance, the slashed flag and the four epochs are those of the Heze validator.

The keys and the sweep threshold are the derived ones without an applied registration. -/
theorem upgradeValidatorsToIzar_fields {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) {i : Nat}
    {v : Validator} {w : IzarValidator} (before : pre.validators.data[i]? = some v)
    (after : post[i]? = some w) :
    w.version = 0 ∧ w.executionAddress = upgradeExecutionAddress v ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
      w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨s, -, each⟩ := upgradeValidatorsToIzar_getElem? ok
  rw [each i, before, Option.map_some, Option.some.injEq] at after
  subst after
  unfold upgradedIzarValidator
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Registered, whatever its exit status.** Take an index whose last applied registration is `r`.

The validator takes the XMSS key, the VRF root and the sweep threshold of `r`.

It keeps its exit and withdrawable epochs and its slashed flag: an exit changes none of them. -/
theorem upgradeValidatorsToIzar_registered {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) {s : Slot}
    (slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s) {i : Nat}
    {v : Validator} (before : pre.validators.data[i]? = some v) {r : ValidatorPQRegistration}
    (applied : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
      none i = some r) :
    ∃ w, post[i]? = some w ∧ w.pubkey = pqKey r.pqData ∧ w.vrfRoot = r.pqData.extract 40 80 ∧
      w.maxEffectiveBalance = threshold v r ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch ∧ w.slashed = v.slashed := by
  obtain ⟨s', slot', each⟩ := upgradeValidatorsToIzar_getElem? ok
  rw [slot] at slot'
  cases slot'
  refine ⟨upgradedIzarValidator preset deriveKey deriveVrf threshold (some r) v, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [each i, before, applied, Option.map_some]

/-- **Unregistered.** Without an applied registration, the keys and threshold are derived. -/
theorem upgradeValidatorsToIzar_unregistered {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) {s : Slot}
    (slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s) {i : Nat}
    {v : Validator} (before : pre.validators.data[i]? = some v)
    (unapplied : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
      none i = none) :
    post[i]? = some (izarValidatorOfLegacy preset deriveKey deriveVrf v) := by
  obtain ⟨s', slot', each⟩ := upgradeValidatorsToIzar_getElem? ok
  rw [slot] at slot'
  cases slot'
  rw [each i, before, unapplied]
  rfl

/-! ## What the upgrade skips -/

/-- A fold that leaves its accumulator at each skipped element folds the kept elements alone. -/
theorem foldlM_filter_of_skip {α β ε : Type} {f : β → α → Except ε β} {p : α → Bool}
    (skip : ∀ b a, p a = false → f b a = .ok b) (l : List α) (init : β) :
    (l.filter p).foldlM f init = l.foldlM f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    by_cases kept : p a = true
    · rw [List.filter_cons_of_pos kept, List.foldlM_cons, List.foldlM_cons]
      cases f init a with
      | error e => rfl
      | ok b => exact ih b
    · rw [List.filter_cons_of_neg kept, List.foldlM_cons,
        skip init a (Bool.of_not_eq_true kept)]
      exact ih init

/-- **Exclusions.** Take the state with only the registrations that the upgrade applies.

Those are written by the finalized slot `s`, each for its own validator.

The upgrade gives the same result, including the same error.

So a record written after `s`, or a consolidation, changes nothing and cannot make it fail. -/
theorem upgradeValidatorsToIzar_filter {pre : BeaconState preset .hegota} {s : Slot}
    (slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s) :
    upgradeValidatorsToIzar deriveKey deriveVrf threshold
        { pre with validatorPqRegistrations := fun _ =>
          ⟨(pre.validatorPqRegistrations (by decide)).data.filter (isAppliedRegistration s)⟩ } =
      upgradeValidatorsToIzar deriveKey deriveVrf threshold pre := by
  unfold upgradeValidatorsToIzar
  simp only [slot, liftAccessor, liftArith, Except.mapError, bind, Except.bind]
  rw [← Array.foldlM_toList, ← Array.foldlM_toList, Array.toList_filter]
  refine foldlM_filter_of_skip (fun b r skipped => ?_) _ _
  simp [applyIzarRegistration, skipped, pure, Except.pure]

/-! ## Legacy validators -/

/-- `isLegacyValidator` after a successful upgrade compares the key with the derived one. -/
theorem isLegacyValidator_eq {pre : BeaconState preset .hegota} {post : Array IzarValidator}
    {index : ValidatorIndex} {v : Validator} {w : IzarValidator}
    (before : pre.validators.data[index.toNat]? = some v) (after : post[index.toNat]? = some w) :
    isLegacyValidator deriveKey pre post index = .ok (w.pubkey == deriveKey v.pubkey.bytes) := by
  simp [isLegacyValidator, before, after, pure, Except.pure]

/-- **Without an applied registration, a validator is legacy.** This needs no premise. -/
theorem isLegacyValidator_of_unapplied {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) {s : Slot}
    (slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s)
    {index : ValidatorIndex} {v : Validator} (before : pre.validators.data[index.toNat]? = some v)
    (unapplied : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
      none index.toNat = none) :
    isLegacyValidator deriveKey pre post index = .ok true := by
  rw [isLegacyValidator_eq before (upgradeValidatorsToIzar_unregistered ok slot before unapplied)]
  simp [izarValidatorOfLegacy]

/-- **Legacy exactly when no finalized self-registration applies.**

The premise `contract` says that no self-registration holds a key derived from a BLS key.

The predeploy contract checks a proof of possession, which no derived key has.

Only the direction from an applied registration to "not legacy" uses `contract`. -/
theorem isLegacyValidator_iff {pre : BeaconState preset .hegota} {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) {s : Slot}
    (slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s)
    (contract : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.targetIndex = r.validatorIndex →
      ∀ key : Cryptography.Bls.BLSPubkey, deriveKey key.bytes ≠ pqKey r.pqData)
    {index : ValidatorIndex} {v : Validator} (before : pre.validators.data[index.toNat]? = some v) :
    ∃ legacy, isLegacyValidator deriveKey pre post index = .ok legacy ∧
      (legacy = true ↔ ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        isAppliedRegistration s r = true → r.validatorIndex.toNat ≠ index.toNat) := by
  cases found : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
    none index.toNat with
  | none =>
    have none := lastAppliedRegistration_eq_none_iff.mp found
    refine ⟨true, isLegacyValidator_of_unapplied ok slot before found, ?_⟩
    simp only [true_iff]
    exact fun r mem => none r (Array.mem_toList_iff.mpr mem)
  | some r =>
    obtain ⟨w, after, key, -⟩ := upgradeValidatorsToIzar_registered ok slot before found
    rcases lastAppliedRegistration_some found with start | ⟨mem, applied, named⟩
    · cases start
    have self : r.targetIndex = r.validatorIndex := by
      simp only [isAppliedRegistration, Bool.and_eq_true, beq_iff_eq] at applied
      exact applied.2.symm
    have differs := contract r (Array.mem_toList_iff.mp mem) self v.pubkey
    refine ⟨false, ?_, ?_⟩
    · rw [isLegacyValidator_eq before after, key]
      simpa using fun same => differs same.symm
    · simp only [Bool.false_eq_true, false_iff, Classical.not_forall]
      exact ⟨r, Array.mem_toList_iff.mp mem, applied, fun differ => differ named⟩

end EthLib.Consensus
