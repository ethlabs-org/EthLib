import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Transition.ForkBoundary

namespace EthLib.Consensus.PqLifecycleCrossing

open Base

/-- The Heze case of `upgradeNext` keeps the registry size and the selected signer's record. -/
theorem selectedAtCrossing {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeNext config checks ⟨.hegota, pre⟩ =
      .ok ⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩) :
    post.validators.data.size = pre.validators.data.size ∧
      ∀ i, (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre (pqRegisteredIndices pre)).contains i = true →
        ∀ (before : i < pre.validators.data.size) (after : i < post.validators.data.size),
          post.validators.data[i] = pre.validators.data[i] := by
  -- Read the actual role assignment from the successful crossing.
  simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨actual, upgraded, same⟩ := ok
  have eq : actual = post := eq_of_heq (ForkedBeaconState.mk.inj (Subtype.mk.inj same)).2
  subst post
  obtain ⟨size, roles⟩ := computeValidators_spec (upgradeToPq_validators upgraded)
  refine ⟨size, fun i selected before after => ?_⟩
  simpa only [selected, ite_true] using upgradePqValidator_eq (roles i before after)

private def candidate (tag : UInt8) (balance : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, balance, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

-- Only the registry, registrations and slot are read by `computeValidators`.
private def twoCandidates (pre : BeaconState Preset.minimal .hegota) :=
  { pre with
    slot := 8
    validators := .ofData #[candidate 1 1, candidate 2 2]
      (fun h => absurd h (by decide))
    validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩]⟩ }

/-- At cap one the heavier candidate signs and the lighter registered candidate loses activation.

This checks only `computeValidators`, not the proposer draw or a run from genesis. -/
theorem registeredActiveNonSigner (pre : BeaconState Preset.minimal .hegota) :
    let s := twoCandidates pre
    let keys := pqRegisteredIndices s
    let v := candidate 1 1
    isActiveValidator v (getCurrentEpoch s) = true ∧ keys.contains 0 = true ∧
      (pqSignerIndices 1 s keys).contains 0 = false ∧
      computeValidators 1 0 s = .ok #[{ v with
        activationEligibilityEpoch := 1
        activationEpoch := FAR_FUTURE_EPOCH }, candidate 2 2] := by
  have epoch : getCurrentEpoch (twoCandidates pre) = 1 := by
    change (8 : UInt64) / Preset.minimal.SLOTS_PER_EPOCH = 1
    decide
  have signers : pqSignerIndices 1 (twoCandidates pre) (pqRegisteredIndices (twoCandidates pre)) =
      (∅ : Std.TreeSet Nat).insert 1 := by
    unfold pqSignerIndices
    rw [epoch]
    cbv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [epoch]; decide
  · rfl
  · rw [signers]; rfl
  · unfold computeValidators
    dsimp only
    rw [signers, epoch, Array.mapM_eq_mapM_toList]
    cbv

#print axioms selectedAtCrossing
#print axioms registeredActiveNonSigner

end EthLib.Consensus.PqLifecycleCrossing
