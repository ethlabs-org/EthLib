import PqRing.Finality
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Transition.UpgradePq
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

The statements, on `upgradeToPqRing` (EthLib's `upgradeToPq`, which merges first, then the sets):
- `mergeConsolidationRegistrations_spec`: the merge keeps the registrations that are not
  consolidation entries, in order, and keeps the finalized checkpoint and every eligibility epoch.
- U4.1 `upgradeToPqRing_registrations`, U4.2 `upgradeToPqRing_keyOf`, U4.3
  `upgradeToPqRing_eligibilityOf` (no stamp), U4.4 `upgradeToPqRing_finalized`.
- U4.5 `carried_keys_agree_ring`: for a carried key, two branches agree after their PQ segments
  exactly when their Heze states agree; with U4.3 and `HezeKeyControl`, carried registrations
  agree across branches only up to the last pre-fork finalized checkpoint.
- U4.6 `upgradeToPqRing_distinct`: from Heze's `PqRegistrationsDistinct`, every registration after
  the upgrade holds a key, and the keys and the owners are distinct (PQ-FORK.md:1664).

EthLib's `upgradeToPq` runs the merge first since R1's 023306374 (`UpgradeMerge.lean`).
`upgradeToPq_parts`, `computeValidators_each` and `upgradePqValidator_eligibility` restate what
these proofs need of it, because EthLib's `Proofs/Transition/UpgradePq` is red at 023306374 (its
proofs predate the merge step). The upgrade's attesting sets (U5 and the rest of L8's rows) are
not restated here.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-- A successful upgrade to PQ merges first, then computes the validators from the merged state
and copies its registrations and finalized checkpoint. -/
theorem upgradeToPq_parts {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ∃ merged, mergeConsolidationRegistrations pre = .ok merged ∧
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged =
        .ok post.validators.data ∧
      (post.validatorPqRegistrations (by decide)).data =
        (merged.validatorPqRegistrations (by decide)).data ∧
      post.finalizedCheckpoint = merged.finalizedCheckpoint := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨merged, mergedOk, ok⟩ := ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, computed, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact ⟨merged, mapError_ok_iff.mp mergedOk, computed, rfl, rfl⟩
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS merged <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- `computeValidators` maps each validator through `upgradePqValidator` (EthLib's
`computeValidators_spec`, restated here because its module is red at 023306374). -/
theorem computeValidators_each {delay : Epoch} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : computeValidators delay pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < pre.validators.data.size) (ho : i < out.size),
        upgradePqValidator (getCurrentEpoch pre) pre.finalizedCheckpoint.epoch delay
          ((pqRegisteredIndices pre).contains i) pre.validators.data[i] = .ok out[i] := by
  unfold computeValidators at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  refine ⟨by simpa using len, fun i hi ho => ?_⟩
  have atIndex := mapped i (by simpa using hi) ho
  rw [Array.getElem_zipIdx] at atIndex
  simpa using atIndex

set_option linter.unusedTactic false in
/-- The upgrade's validator step writes no eligibility epoch. -/
theorem upgradePqValidator_eligibility {v w : Validator} {epoch finalized delay : Epoch}
    {registered : Bool} (ok : upgradePqValidator epoch finalized delay registered v = .ok w) :
    w.activationEligibilityEpoch = v.activationEligibilityEpoch := by
  unfold upgradePqValidator at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals (cases ok <;> rfl)

/-- `computeValidators` keeps every eligibility epoch, read as `eligibilityOf` reads it. -/
theorem computeValidators_eligibility {delay : Epoch} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : computeValidators delay pre = .ok out) (i : Nat) :
    out[i]?.map (·.activationEligibilityEpoch) =
      pre.validators.data[i]?.map (·.activationEligibilityEpoch) := by
  obtain ⟨size, each⟩ := computeValidators_each ok
  by_cases inside : i < pre.validators.data.size
  · have outside : i < out.size := size ▸ inside
    rw [Array.getElem?_eq_getElem outside, Array.getElem?_eq_getElem inside]
    simp only [Option.map_some]
    rw [upgradePqValidator_eligibility (each _ inside outside)]
  · have outside : ¬ i < out.size := size ▸ inside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside),
      Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-! ## The merge (fork.md:145–206, EthLib's `mergeConsolidationRegistrations`) -/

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
    have found := getValidator_found sourceFound
    have foundLater := found
    rw [← increaseBalance_validators increased, ← setBalance_validators zeroed] at foundLater
    exact ((kept.increaseBalance increased).setBalance zeroed).setValidator foundLater (by rfl)
      written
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
      exact kept.setValidator (getValidator_found found) (by simp [setMaxEffectiveBalance]) step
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

/-- The ring's upgrade is EthLib's `upgradeToPq`, which merges first, with the sets on top. -/
theorem upgradeToPqRing_cases {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    ∃ merged, mergeConsolidationRegistrations pre = .ok merged ∧
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged =
        .ok r.beacon.validators.data ∧
      (r.beacon.validatorPqRegistrations (by decide)).data =
        (merged.validatorPqRegistrations (by decide)).data ∧
      r.beacon.finalizedCheckpoint = merged.finalizedCheckpoint := by
  unfold upgradeToPqRing at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  next post postOk =>
  rw [upgradeAttestingSets_beacon ok]
  exact upgradeToPq_parts (mapError_ok_iff.mp postOk)

/-- **U4.1.** The registrations after the ring's upgrade are the Heze ones that are not
consolidation entries, in order. -/
theorem upgradeToPqRing_registrations {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    regsOf r.beacon =
      (pre.validatorPqRegistrations (by decide)).data.toList.filter (!isPqConsolidation ·.pqData) := by
  obtain ⟨merged, mergedOk, -, regs, -⟩ := upgradeToPqRing_cases ok
  unfold regsOf
  rw [regs, (mergeConsolidationRegistrations_spec mergedOk).1, Array.toList_filter]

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
  obtain ⟨merged, mergedOk, validators, -, -⟩ := upgradeToPqRing_cases ok
  unfold eligibilityOf
  have read := computeValidators_eligibility validators i.toNat
  rw [(mergeConsolidationRegistrations_spec mergedOk).2.2] at read
  rw [read]

/-- **U4.4.** The ring's upgrade keeps the finalized checkpoint. -/
theorem upgradeToPqRing_finalized {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r : RingState preset}
    (ok : upgradeToPqRing config rc pre = .ok r) :
    r.beacon.finalizedCheckpoint = pre.finalizedCheckpoint := by
  obtain ⟨merged, mergedOk, -, -, finalized⟩ := upgradeToPqRing_cases ok
  rw [finalized, (mergeConsolidationRegistrations_spec mergedOk).2.1]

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

end EthLib.Consensus.Ring
