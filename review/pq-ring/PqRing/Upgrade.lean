import PqRing.Finality
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# The upgrade carries registrations, keys and eligibility epochs, with no stamp

Ring lane R2, row U4 (#13, taken from L8). Spec: consensus-specs `pq-fast/gloas-min-ring` at
fa80959a1, `specs/_features/pq/fork.md`, `upgrade_to_pq` (:281–345).

`upgrade_to_pq` first runs `merge_consolidation_registrations(pre)` (:145–206), which drops every
consolidation entry, then copies `pre.validator_pq_registrations` as it stands (:342). Nothing
writes `activation_eligibility_epoch`: the merge writes balances, effective balances, the
targets' caps and the sources' exit and withdrawable epochs, and `compute_validators` writes only
activation, exit and withdrawable epochs. So a carried registration keeps its Heze bytes and its
validator keeps its Heze eligibility epoch: there is no stamp (:93–99 accepts this).

The statements, on R1's `upgradeToPqRing` (the merge, then EthLib's `upgradeToPq`, then the sets):
- `mergeConsolidationRegistrations_spec`: the merge keeps the registrations that are not
  consolidation entries, in order, and keeps the finalized checkpoint and every eligibility epoch.
- U4.1 `upgradeToPqRing_registrations`, U4.2 `upgradeToPqRing_keyOf`, U4.3
  `upgradeToPqRing_eligibilityOf` (no stamp), U4.4 `upgradeToPqRing_finalized`.
- U4.5 `carried_keys_agree_ring`: for a carried key, two branches agree after their PQ segments
  exactly when their Heze states agree; with U4.3 and `HezeKeyControl`, carried registrations
  agree across branches only up to the last pre-fork finalized checkpoint.
- U4.6 `upgradeToPqRing_distinct`: from Heze's `PqRegistrationsDistinct`, every registration after
  the upgrade holds a key, and the keys and the owners are distinct (PQ-FORK.md:1664).

The `upgradeToPq_*` lemmas are the merge-free half, on EthLib's `upgradeToPq`, which has no merge
(`UpgradePq.lean:161`); `upgradeToPqRing` supplies it. The upgrade's attesting sets (U5 and the
rest of L8's rows) are not restated here.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-- A successful upgrade to PQ copies the validator registrations and the finalized
checkpoint. -/
theorem upgradeToPq_carries {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- `regsOf` after the upgrade: the Heze registrations, in order. -/
theorem upgradeToPq_regsOf {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    regsOf post = (pre.validatorPqRegistrations (by decide)).data.toList := by
  unfold regsOf
  rw [(upgradeToPq_carries ok).1]

/-- The upgrade's validator step writes no eligibility epoch. -/
theorem upgradePqValidator_eligibility {v w : Validator} {epoch finalized delay : Epoch}
    {registered : Bool} (ok : upgradePqValidator epoch finalized delay registered v = .ok w) :
    w.activationEligibilityEpoch = v.activationEligibilityEpoch := by
  rw [upgradePqValidator_eq ok]
  split
  · split <;> rfl
  · split <;> rfl

/-- **No stamp.** After a successful upgrade every eligibility epoch is the Heze one, read as
`eligibilityOf` reads it (`FAR_FUTURE_EPOCH` past the registry). -/
theorem upgradeToPq_eligibilityOf {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (i : ValidatorIndex) :
    eligibilityOf post i =
      (pre.validators.data[i.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  unfold eligibilityOf
  by_cases inside : i.toNat < pre.validators.data.size
  · have outside : i.toNat < post.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inside]
    simp only [Option.map_some, Option.getD_some]
    exact upgradePqValidator_eligibility (each _ inside outside)
  · have outside : ¬ i.toNat < post.validators.data.size := size ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- The key `keyOf` reads after the upgrade is the Heze one: the first registration that names
the validator. -/
theorem upgradeToPq_keyOf {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (i : ValidatorIndex) :
    keyOf post i = (((pre.validatorPqRegistrations (by decide)).data.toList.find?
      (·.validatorIndex == i)).map (·.pqData)) := by
  unfold keyOf
  rw [upgradeToPq_regsOf ok]

/-- **Carried keys agree exactly when the Heze states agree** (U4.5 before the merge). Two branches
that upgrade from Heze states `pre₁` and `pre₂` and then run PQ segments to `w₁` and `w₂` count a
carried registration of `i` alike exactly when the two Heze states hold the same first
registration of `i`. The PQ rule neither adds nor removes agreement for a carried key; since the
upgrade stamps nothing (`upgradeToPq_eligibilityOf`), nothing at PQ tells a key written in the
Heze tail apart (`HezeKeyControl`). -/
theorem carried_keys_agree {config : Config} {pre₁ pre₂ : BeaconState preset .hegota}
    {post₁ post₂ w₁ w₂ : BeaconState preset .pq} {i : ValidatorIndex}
    (ok₁ : upgradeToPq config pre₁ = .ok post₁) (ok₂ : upgradeToPq config pre₂ = .ok post₂)
    (segment₁ : RegChain post₁ w₁) (segment₂ : RegChain post₂ w₂)
    (carried₁ : (keyOf post₁ i).isSome) (carried₂ : (keyOf post₂ i).isSome) :
    keyOf w₁ i = keyOf w₂ i ↔
      ((pre₁.validatorPqRegistrations (by decide)).data.toList.find?
          (·.validatorIndex == i)).map (·.pqData) =
        ((pre₂.validatorPqRegistrations (by decide)).data.toList.find?
          (·.validatorIndex == i)).map (·.pqData) := by
  rw [segment₁.registrationsKept carried₁, segment₂.registrationsKept carried₂,
    upgradeToPq_keyOf ok₁, upgradeToPq_keyOf ok₂]

/-! ## The merge (fork.md:145–206, R1's `mergeConsolidationRegistrations`) -/

/-- A fold in `Except` keeps an invariant that each successful step keeps. -/
theorem foldlM_invariant {α β ε : Type} {f : β → α → Except ε β} {P : β → Prop}
    (step : ∀ b a b', P b → f b a = .ok b' → P b') :
    ∀ {l : List α} {init r : β}, P init → l.foldlM f init = .ok r → P r
  | [], init, r, holds, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ holds
  | a :: l, init, r, holds, ok => by
    rw [List.foldlM_cons] at ok
    cases first : f init a with
    | error e => simp [first, bind, Except.bind] at ok
    | ok b =>
      simp only [first, bind, Except.bind] at ok
      exact foldlM_invariant step (step init a b holds first) ok

/-- What the merge's balance and validator writes keep of a Heze state: the registrations, the
finalized checkpoint, and every eligibility epoch. -/
def MergeKept (pre a : BeaconState preset .hegota) : Prop :=
  (a.validatorPqRegistrations (by decide)).data = (pre.validatorPqRegistrations (by decide)).data ∧
    a.finalizedCheckpoint = pre.finalizedCheckpoint ∧
    ∀ i : Nat, a.validators.data[i]?.map (·.activationEligibilityEpoch) =
      pre.validators.data[i]?.map (·.activationEligibilityEpoch)

theorem MergeKept.refl (pre : BeaconState preset .hegota) : MergeKept pre pre :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A balance write keeps what `MergeKept` reads. -/
theorem MergeKept.setBalance {pre a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {balance : Gwei} (kept : MergeKept pre a) (ok : a.setBalance index balance = .ok b) :
    MergeKept pre b := by
  unfold BeaconState.setBalance at ok
  split at ok
  · cases ok; exact kept
  · cases ok

/-- An increase of a balance keeps what `MergeKept` reads. -/
theorem MergeKept.increaseBalance {pre a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {delta : Gwei} (kept : MergeKept pre a) (ok : increaseBalance a index delta = .ok b) :
    MergeKept pre b := by
  unfold _root_.EthLib.Consensus.increaseBalance at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · exact kept.setBalance ok

/-- A validator write that keeps the eligibility epoch at its index keeps what `MergeKept`
reads. -/
theorem MergeKept.setValidator {pre a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {old new : Validator} (kept : MergeKept pre a) (found : a.validators.data[index.toNat]? = some old)
    (same : new.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (ok : a.setValidator index new = .ok b) : MergeKept pre b := by
  unfold BeaconState.setValidator at ok
  split at ok
  · cases ok
    refine ⟨kept.1, kept.2.1, fun i => ?_⟩
    rw [← kept.2.2 i]
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.set, Array.getElem?_set]
    split
    · next hit =>
      subst hit
      rw [found]
      simp [same]
    · rfl
  · cases ok

/-- An accessor result read through `accessor`. -/
theorem accessor_ok {α : Type} {r : Except AccessorError α} {v : α}
    (ok : accessor r = .ok v) : r = .ok v := by
  unfold accessor at ok
  exact mapError_ok_iff.mp ok

/-- A balance write keeps the validators. -/
theorem setBalance_validators {a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {balance : Gwei} (ok : a.setBalance index balance = .ok b) : b.validators = a.validators := by
  unfold BeaconState.setBalance at ok
  split at ok
  · cases ok; rfl
  · cases ok

/-- An increase of a balance keeps the validators. -/
theorem increaseBalance_validators {a b : BeaconState preset .hegota} {index : ValidatorIndex}
    {delta : Gwei} (ok : increaseBalance a index delta = .ok b) : b.validators = a.validators := by
  unfold _root_.EthLib.Consensus.increaseBalance at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · exact setBalance_validators ok

/-- A validator read from the registry. -/
theorem getValidator_found {a : BeaconState preset .hegota} {index : ValidatorIndex} {v : Validator}
    (ok : getValidator a index = .ok v) : a.validators.data[index.toNat]? = some v := by
  unfold getValidator at ok
  split at ok
  · next found => cases ok; exact found
  · cases ok

set_option linter.unusedTactic false in
/-- **The merge keeps only key entries, and writes no eligibility epoch.** After a successful
merge the registrations are those of `pre` that are not consolidation entries, in order; the
finalized checkpoint and every eligibility epoch are those of `pre`. -/
theorem mergeConsolidationRegistrations_spec {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (merged.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) ∧
      merged.finalizedCheckpoint = pre.finalizedCheckpoint ∧
      ∀ i : Nat, merged.validators.data[i]?.map (·.activationEligibilityEpoch) =
        pre.validators.data[i]?.map (·.activationEligibilityEpoch) := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  next result firstOk =>
  obtain ⟨one, targetOf⟩ := result
  have keptOne : MergeKept pre one := by
    refine foldlM_invariant (P := fun acc => MergeKept pre acc.1) ?_ (MergeKept.refl pre) firstOk
    rintro ⟨a, t⟩ registration ⟨b, t'⟩ kept step
    repeat' split at step
    all_goals (first
      | (cases step; done)
      | (cases step; exact kept)
      | skip)
    rename_i sourceFound _ _ _ _ _ _ _ _ increased _ _ zeroed _ _ written
    cases step
    have found := getValidator_found (accessor_ok sourceFound)
    have increased := accessor_ok increased
    have zeroed := accessor_ok zeroed
    have foundLater := found
    rw [← increaseBalance_validators increased, ← setBalance_validators zeroed] at foundLater
    exact ((kept.increaseBalance increased).setBalance zeroed).setValidator foundLater (by rfl)
      (accessor_ok written)
  split at ok
  · cases ok
  next two secondOk =>
  have keptTwo : MergeKept pre two := by
    refine foldlM_invariant (P := MergeKept pre) ?_ keptOne secondOk
    intro a target b kept step
    repeat' split at step
    all_goals (first | (cases step; done) | skip)
    all_goals
      rename_i _ _ _ _ _ found _
      exact kept.setValidator (getValidator_found (accessor_ok found))
        (by simp [setMaxEffectiveBalance]) (accessor_ok step)
  cases ok
  exact ⟨by rw [← keptTwo.1], keptTwo.2.1, keptTwo.2.2⟩

/-! ## U4 on the ring's upgrade (`upgradeToPqRing`) -/

/-- The Heze key of a validator that the upgrade carries: the data of its first registration that
is not a consolidation entry. -/
def hezeKeyOf (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Option (Vector UInt8 64) :=
  ((((pre.validatorPqRegistrations (by decide)).data.toList.filter
    (!isPqConsolidation ·.pqData)).find? (·.validatorIndex == i)).map (·.pqData))

/-- The ring's upgrade sets keep the beacon state. -/
theorem upgradeAttestingSets_beacon {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {r : RingState preset}
    (ok : upgradeAttestingSets config rc post = .ok r) : r.beacon = post := by
  unfold upgradeAttestingSets at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  refine foldlM_invariant (P := fun s : RingState preset => s.beacon = post) ?_ rfl ok
  intro s e s' kept step
  simp only [pure, Except.pure] at step
  split at step
  · cases step
  · cases step; exact kept

/-- The ring's upgrade is the merge, then EthLib's `upgradeToPq`, with the sets on top. -/
theorem upgradeToPqRing_cases {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    ∃ merged post, mergeConsolidationRegistrations pre = .ok merged ∧
      upgradeToPq config merged = .ok post ∧ r.beacon = post := by
  unfold upgradeToPqRing at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  next merged mergedOk =>
  split at ok
  · cases ok
  next post postOk =>
  exact ⟨merged, post, mergedOk, mapError_ok_iff.mp postOk, upgradeAttestingSets_beacon ok⟩

/-- **U4.1.** The registrations after the ring's upgrade are the Heze ones that are not
consolidation entries, in order. -/
theorem upgradeToPqRing_registrations {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    regsOf r.beacon =
      (pre.validatorPqRegistrations (by decide)).data.toList.filter (!isPqConsolidation ·.pqData) := by
  obtain ⟨merged, post, mergedOk, postOk, rfl⟩ := upgradeToPqRing_cases ok
  rw [upgradeToPq_regsOf postOk, (mergeConsolidationRegistrations_spec mergedOk).1,
    Array.toList_filter]

/-- **U4.2.** A carried key is its Heze bytes, and a consolidation entry leaves no key. -/
theorem upgradeToPqRing_keyOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    keyOf r.beacon i = hezeKeyOf pre i := by
  unfold keyOf hezeKeyOf
  rw [upgradeToPqRing_registrations ok]

/-- **U4.3, no stamp.** Every eligibility epoch after the ring's upgrade is the Heze one. -/
theorem upgradeToPqRing_eligibilityOf {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (i : ValidatorIndex) :
    eligibilityOf r.beacon i =
      (pre.validators.data[i.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH := by
  obtain ⟨merged, post, mergedOk, postOk, rfl⟩ := upgradeToPqRing_cases ok
  rw [upgradeToPq_eligibilityOf postOk, (mergeConsolidationRegistrations_spec mergedOk).2.2]

/-- **U4.4.** The ring's upgrade keeps the finalized checkpoint. -/
theorem upgradeToPqRing_finalized {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    r.beacon.finalizedCheckpoint = pre.finalizedCheckpoint := by
  obtain ⟨merged, post, mergedOk, postOk, rfl⟩ := upgradeToPqRing_cases ok
  rw [(upgradeToPq_carries postOk).2, (mergeConsolidationRegistrations_spec mergedOk).2.1]

/-- **U4.5, the tie to the Heze tail.** Two branches that take the ring's upgrade from `pre₁` and
`pre₂` and then run PQ segments to `w₁` and `w₂` count a carried key of `i` alike exactly when the
two Heze states hold the same key for `i`. The PQ side neither adds nor removes agreement for a
carried key, and the upgrade stamps nothing (U4.3); so a carried key agrees only if no Heze step
on either branch wrote it after their last shared state, and `HezeKeyControl` shows that a key
written after the last pre-fork finalized checkpoint can differ. -/
theorem carried_keys_agree_ring {config : Config} {rc : RingConfig}
    {pre₁ pre₂ : BeaconState preset .hegota} {r₁ r₂ : RingState preset}
    {w₁ w₂ : BeaconState preset .pq} {i : ValidatorIndex}
    (ok₁ : upgradeToPqRing config rc pre₁ = .ok r₁) (ok₂ : upgradeToPqRing config rc pre₂ = .ok r₂)
    (segment₁ : RegChain r₁.beacon w₁) (segment₂ : RegChain r₂.beacon w₂)
    (carried₁ : (keyOf r₁.beacon i).isSome) (carried₂ : (keyOf r₂.beacon i).isSome) :
    keyOf w₁ i = keyOf w₂ i ↔ hezeKeyOf pre₁ i = hezeKeyOf pre₂ i := by
  rw [segment₁.registrationsKept carried₁, segment₂.registrationsKept carried₂,
    upgradeToPqRing_keyOf ok₁, upgradeToPqRing_keyOf ok₂]

/-- **U4.6.** If the Heze state's keys and owners are distinct (`PqRegistrationsDistinct`), then
after the ring's upgrade every registration holds a key, and the keys and the owners are
distinct. -/
theorem upgradeToPqRing_distinct {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) (distinct : PqRegistrationsDistinct pre (by decide)) :
    (∀ reg ∈ regsOf r.beacon, isPqConsolidation reg.pqData = false) ∧
      ((regsOf r.beacon).map (pqKey ·.pqData)).Nodup ∧
      ((regsOf r.beacon).map (·.validatorIndex)).Nodup := by
  rw [upgradeToPqRing_registrations ok]
  refine ⟨fun reg member => by simpa using (List.mem_filter.mp member).2, distinct.1, ?_⟩
  exact distinct.2.1.sublist (List.filter_sublist.map _)

#print axioms mergeConsolidationRegistrations_spec
#print axioms upgradeToPqRing_registrations
#print axioms upgradeToPqRing_keyOf
#print axioms upgradeToPqRing_eligibilityOf
#print axioms upgradeToPqRing_finalized
#print axioms carried_keys_agree_ring
#print axioms upgradeToPqRing_distinct
#print axioms upgradeToPq_carries
#print axioms upgradeToPq_regsOf
#print axioms upgradeToPq_eligibilityOf
#print axioms upgradeToPq_keyOf
#print axioms carried_keys_agree

end EthLib.Consensus.Ring
