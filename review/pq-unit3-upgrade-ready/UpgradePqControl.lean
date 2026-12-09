module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Proposers

/-!
# Without a PQ registration, the upgrade from Heze to PQ fails

Control for the field `RunConditions.beforePq` of Totality/RunStep.

The upgrade draws the proposers of its epoch on the upgraded state.

From PQ the candidates are the active, unslashed validators with a registered key.

So a Heze state with no validator PQ registration has no candidate, and the upgrade fails.

The theorem holds for every Heze state and every config, with at least one slot per epoch.

It is an arbitrary-state control: it does not build a run from genesis.

A run reaches such a state when its blocks carry no registration.

So `RunBounded` alone cannot give the PQ arm of `UpgradeReady`.
-/

namespace EthLib.Consensus.UpgradePqControl

open Base

variable {preset : Preset}

/-- The upgrade keeps the validator PQ registrations. -/
private theorem upgradeToPq_registrations {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.validatorPqRegistrations (by decide)).data =
      (pre.validatorPqRegistrations (by decide)).data := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    rfl
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- A Heze state with no validator PQ registration cannot upgrade to PQ. -/
theorem upgradeToPq_fails_unregistered {config : Config} {pre : BeaconState preset .hegota}
    (unregistered : (pre.validatorPqRegistrations (by decide)).data = #[])
    (slots : preset.SLOTS_PER_EPOCH ≠ 0) (post : BeaconState preset .pq) :
    upgradeToPq config pre ≠ .ok post := by
  intro ok
  have drawn := upgradeToPq_proposerLookahead ok
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | pos
    · exact absurd (UInt64.toNat_inj.mp (by rw [zero]; rfl)) slots
    · exact pos
  obtain ⟨epoch, proposers, -, computed, -⟩ :=
    initializeProposerLookahead_drawn drawn 0 (Nat.mul_pos (Nat.succ_pos _) positive)
  unfold getBeaconProposerIndices at computed
  rw [dite_eq_left (by decide : Fork.pq ≤ Fork.pq)] at computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seed, -, computed⟩ := bind_ok_iff.mp computed
  have first := mem_of_computeProposerIndices computed (proposers[0]'positive)
    (by simp)
  obtain ⟨-, -, -, -, r, member, -⟩ := pqProposerCandidates_spec (by decide) candidatesOk first
  rw [upgradeToPq_registrations ok, unregistered] at member
  simp at member

#print axioms upgradeToPq_fails_unregistered

/-- So the upgrade from Heze fails on such a state. -/
theorem upgradeNext_fails_unregistered {config : Config} {checks : SignatureChecks}
    {pre : BeaconState preset .hegota}
    (unregistered : (pre.validatorPqRegistrations (by decide)).data = #[])
    (slots : preset.SLOTS_PER_EPOCH ≠ 0) :
    ∀ next, upgradeNext config checks ⟨.hegota, pre⟩ ≠ .ok next := by
  intro next ok
  simp only [upgradeNext, bind_ok_iff] at ok
  obtain ⟨post, upgraded, -⟩ := ok
  exact upgradeToPq_fails_unregistered unregistered slots post upgraded

#print axioms upgradeNext_fails_unregistered

end EthLib.Consensus.UpgradePqControl
