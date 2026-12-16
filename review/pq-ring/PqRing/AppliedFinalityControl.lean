import PqRing.ReservedCrossingControl
import EthLib.Consensus.Proofs.Transition.MassConsolidation.Selection

/-!
# Witnesses for the finality of applied consolidations

These are controls for pq-orbit-swarm task 405.

`appliedConsolidations_finalized` takes `member`: a pair that the registration pass applies.

`appliedConsolidations_unfinalized` takes `late`: every registration of a source is unfinalized.

Each witness below holds the premise of one of them on a constructed Heze state.

The states are `ReservedCrossingControl.heze` and a copy of it, not runs from genesis.

- `applied_heze`: the pass applies the pair (8, 0) to the filtered `heze`.
  So `finalized_witness`, the conclusion of `appliedConsolidations_finalized`, is not vacuous.
- `hezeLate` is `heze` with the entry of source 8 written at slot 40.
  The finalized slot is 0, so that entry is unfinalized, and it is the only registration of 8.
- `late_hezeLate`: the premise `late` holds for source 8 on `hezeLate`.
- `unfinalized_witness`: so the pass applies no pair from 8 to the filtered `hezeLate`.
- `applied_hezeLate_unfiltered`: without the filter the pass applies (8, 0) to `hezeLate`.
  So the late entry is one the pass would apply.
- `owners_heze`: each validator of `heze` holds at most one registration (`OwnersDistinct`).
  The membership forms of `getConsolidationTargets` and `getConsolidationTargets_eq_filter` take it.

These are checks of the raw registration pass.

The entry of source 8 repeats the nonzero PQ data of its target's registration.

The Heze handler of registration requests rejects such an entry, which must carry zero data.

So no Heze run writes these registrations; pq-orbit-swarm task 441 tracks the missing witnesses.

The kernel evaluates `appliedWith`; it cannot evaluate the search tree of the registrations read.
-/

namespace EthLib.Consensus.AppliedFinalityControl

open Base
open ReservedCrossingControl (heze validators balances registrations selves hezeWith consolidation
  kept_heze got_heze kept_of_bytes got_of_bytes derived_of_keys)

/-- The pairs that the registration pass applies, with `selves` for the registrations it reads.

It is `appliedConsolidations` with the scans that the kernel evaluates. -/
def appliedWith (selves : Array ValidatorPQRegistration)
    (pre : BeaconState Preset.minimal .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  match selves.foldlM upgradeCredentialsStep (pre, ∅) with
  | .ok (creds, thresholds) =>
    match ((creds.validatorPqRegistrations (by decide)).data.foldl
        (consolidationTargetStep selves) []).foldlM (applyCappedConsolidation thresholds)
        (creds, []) with
    | .ok (_, applied) => applied
    | .error _ => []
  | .error _ => []

/-- The applied pairs are those of `appliedWith`.

That holds when the upgrade reads `selves` and the getter reads every registration. -/
theorem applied_eq {selves : Array ValidatorPQRegistration}
    {pre : BeaconState Preset.minimal .hegota}
    (kept : upgradeValidatorRegistrations pre = selves)
    (got : getValidatorPqRegistrations pre = (pre.validatorPqRegistrations (by decide)).data) :
    appliedConsolidations pre = appliedWith selves pre := by
  have loop : upgradeCredentials pre = selves.foldlM upgradeCredentialsStep (pre, ∅) := by
    unfold upgradeCredentials
    rw [kept]
  unfold appliedConsolidations appliedWith
  rw [← loop]
  cases credsOk : upgradeCredentials pre with
  | error e => rfl
  | ok step =>
    obtain ⟨creds, thresholds⟩ := step
    have frame := upgradeCredentials_frame credsOk
    -- The targets read the getter, which reads every registration here.
    have targets : getConsolidationTargets creds =
        (creds.validatorPqRegistrations (by decide)).data.foldl
          (consolidationTargetStep selves) [] := by
      rw [frame.2.2.1]
      unfold getConsolidationTargets
      rw [got, kept, frame.1]
    simp only [targets]
    split <;> simp_all

/-! ## A pair that the pass applies -/

/-- The pass applies the consolidation of source 8 into target 0 to the filtered `heze`. -/
theorem applied_heze :
    ((8, 0) : ValidatorIndex × ValidatorIndex) ∈
      appliedConsolidations (removeUnfinalizedPqRegistrations heze) := by
  rw [applied_eq kept_heze got_heze]
  decide +kernel

/-- The conclusion of `appliedConsolidations_finalized` at that pair. -/
theorem finalized_witness :
    (∃ r ∈ (heze.validatorPqRegistrations (by decide)).data,
      r.slot.toNat ≤ heze.finalizedCheckpoint.epoch.toNat * Preset.minimal.SLOTS_PER_EPOCH.toNat ∧
      r.validatorIndex = 8 ∧ r.targetIndex = 0) ∧
    (∃ t ∈ (heze.validatorPqRegistrations (by decide)).data,
      t.slot.toNat ≤ heze.finalizedCheckpoint.epoch.toNat * Preset.minimal.SLOTS_PER_EPOCH.toNat ∧
      t.validatorIndex = 0 ∧ t.targetIndex = 0) :=
  MassConsolidation.appliedConsolidations_finalized applied_heze

/-! ## A late registration -/

/-- The registrations of `heze`, with the entry of source 8 written at slot 40. -/
def lateRegistrations : Array ValidatorPQRegistration :=
  registrations.set! 8 { consolidation 8 0 with slot := 40 }

/-- `heze` with the entry of source 8 written after the finalized slot. -/
def hezeLate : BeaconState Preset.minimal .hegota :=
  hezeWith validators balances lateRegistrations

/-- Every registration of source 8 in `hezeLate` was last written after the finalized slot. -/
theorem late_hezeLate :
    ∀ r ∈ (hezeLate.validatorPqRegistrations (by decide)).data, r.validatorIndex = 8 →
      hezeLate.finalizedCheckpoint.epoch.toNat * Preset.minimal.SLOTS_PER_EPOCH.toNat <
        r.slot.toNat := by
  decide +kernel

/-- So the pass applies no pair from source 8 to the filtered `hezeLate`. -/
theorem unfinalized_witness :
    ((8, 0) : ValidatorIndex × ValidatorIndex) ∉
      appliedConsolidations (removeUnfinalizedPqRegistrations hezeLate) :=
  MassConsolidation.appliedConsolidations_unfinalized late_hezeLate 0

/-- Without the filter the pass applies the late entry of source 8 to `hezeLate`. -/
theorem applied_hezeLate_unfiltered :
    ((8, 0) : ValidatorIndex × ValidatorIndex) ∈ appliedConsolidations hezeLate := by
  have kept : upgradeValidatorRegistrations hezeLate = selves :=
    kept_of_bytes (derived_of_keys (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have got : getValidatorPqRegistrations hezeLate =
      (hezeLate.validatorPqRegistrations (by decide)).data :=
    got_of_bytes (derived_of_keys (by decide +kernel)) (by decide +kernel)
  rw [applied_eq kept got]
  decide +kernel

/-- Each validator of `heze` holds at most one registration. -/
theorem owners_heze : OwnersDistinct heze (by decide) := by
  unfold OwnersDistinct
  decide +kernel

#print axioms owners_heze
#print axioms applied_heze
#print axioms finalized_witness
#print axioms late_hezeLate
#print axioms unfinalized_witness
#print axioms applied_hezeLate_unfiltered

end EthLib.Consensus.AppliedFinalityControl
