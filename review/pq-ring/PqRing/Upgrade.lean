import PqRing.Finality
import EthLib.Consensus.Proofs.Transition.UpgradePq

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

This file holds the half that does not read the merge, on EthLib's `upgradeToPq`, which has no
merge yet (`UpgradePq.lean:161`): the registrations and the finalized checkpoint are copied, and
every eligibility epoch is kept. The merge half waits for R1's `mergeConsolidationRegistrations`.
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

#print axioms upgradeToPq_carries
#print axioms upgradeToPq_regsOf
#print axioms upgradeToPq_eligibilityOf
#print axioms upgradeToPq_keyOf
#print axioms carried_keys_agree

end EthLib.Consensus.Ring
