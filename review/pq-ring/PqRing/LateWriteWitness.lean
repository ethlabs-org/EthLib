import PqRing.BoundaryControl
import PqRing.RegistrationsKeptHeze

/-!
# Witness: the upgrade succeeds and only H3's fourth arm holds

Kernel consistency check for `registration_crossing` (H3) of `PqRing.RegistrationsKeptHeze`.

It is pq-orbit-swarm task 446.

H3's fourth arm is a registration at the Heze state that the upgrade drops.

`lateWriteControl` checks the upgrade's filters only, and the upgrade fails on its state.

This file builds a state on which the upgrade succeeds and only the fourth arm holds.

The state `heze` is BoundaryControl's state with a ninth validator, index 8.

Validators 0 to 7 are registered at slot 0, the finalized slot, so the upgrade keeps them.

They keep the upgrade live, since its draws need `SLOTS_PER_EPOCH = 8` registered validators.

Validator 8 is active, and its registration was written at slot 1, one past the finalized slot.

So the upgrade drops it, and index 8 is in `L₀`.

With `x = pre = heze`, `z = t` the upgrade's output and `KChain.refl` from `L₀`:
- arm 1 fails, since index 8 is legacy at the end of the segment;
- arm 2 fails, since no registration is lost between a state and itself;
- arm 3 fails, since index 8 is active at `heze`;
- arm 4 holds, with the cause `lateWrite`.

This is a consistency check, not a run from genesis.

The nine validator BLS public keys are distinct.

All nine validators share the same 0x02 compounding withdrawal credentials.

The proof follows `BoundaryControl.upgrade_ok`, with nine validators in place of eight.
-/

namespace EthLib.Consensus.LateWriteWitness

open Base Uint64 Serialization.Ssz
open BoundaryControl (config member registration)
open EthLib.Consensus.Ring

/-- BoundaryControl's state with validator 8, whose registration was written at slot 1.

Validators 0 to 7 are registered at slot 0. -/
def heze : BeaconState Preset.minimal .hegota :=
  { BoundaryControl.heze with
    validators := .ofData #[member 1, member 2, member 3, member 4, member 5, member 6, member 7,
      member 8, member 9] (fun h => absurd h (by decide))
    balances := ⟨Array.replicate 9 2048000000000, fun h => absurd h (by decide)⟩
    previousEpochParticipation := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
    currentEpochParticipation := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
    inactivityScores := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨#[registration 0, registration 1, registration 2,
      registration 3, registration 4, registration 5, registration 6, registration 7,
      ⟨8, Vector.replicate 80 108, 1⟩]⟩ }

/-- What the upgrade reads of the state after the registration filter.

It keeps the validators and registers the first eight.

It has no payment to settle, and computes its quorum. -/
def FilteredFacts (m : BeaconState Preset.minimal .hegota) : Prop :=
  m.validators.data = heze.validators.data ∧
    (∀ i < 8, (pqRegisteredIndices m).contains i = true) ∧
    (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount = 0) ∧
    (match getBuilderPaymentQuorumThreshold m with | .ok _ => true | .error _ => false) = true

instance (m : BeaconState Preset.minimal .hegota) : Decidable (FilteredFacts m) := by
  unfold FilteredFacts
  infer_instance

/-- The state after the registration filter of `heze` has `FilteredFacts`. -/
theorem filteredFacts_heze :
    decide (FilteredFacts (removeUnfinalizedPqRegistrations heze)) = true := by
  decide +kernel

/-- Each validator of `heze` is unslashed and at the cap of the PQ draws.

It is active at epochs 10 and 11. -/
theorem heze_validators : ∀ v ∈ heze.validators.data, v.slashed = false ∧
    v.effectiveBalance.toNat = drawCap Preset.minimal .pq ∧
    isActiveValidator v 10 = true ∧ isActiveValidator v 11 = true := by
  decide +kernel

/-- The epoch of `heze` is 10. -/
theorem epoch_heze : getCurrentEpoch heze = 10 := by decide +kernel

/-- A validator of `heze` is active at the upgrade epoch and the next. -/
theorem active_offset {v : Validator} (member : v ∈ heze.validators.data) {offset : Nat}
    (within : offset ≤ 1) :
    isActiveValidator v (getCurrentEpoch heze + offset.toUInt64) = true := by
  obtain ⟨-, -, ten, eleven⟩ := heze_validators v member
  rw [epoch_heze]
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl
  · exact ten
  · exact eleven

/-- Each validator of `heze` is not exiting. -/
theorem heze_exits : ∀ v ∈ heze.validators.data, v.exitEpoch = FAR_FUTURE_EPOCH := by
  decide +kernel

/-- The upgrade to Izar from `heze` succeeds.

The first eight validators stay registered and at the cap, so the draws end. -/
theorem izar_ok : ∃ mid, upgradeToIzar config heze = .ok mid := by
  have filtered := of_decide_eq_true filteredFacts_heze
  refine upgradeToIzar_exists_ok (by decide) (by rw [epoch_heze]; decide) (by decide)
    (by rw [epoch_heze]; decide) (by decide) (by rw [epoch_heze]; decide) ?_
    (by unfold PqFinalizedNotAhead; decide +kernel)
  intro m mergeOk
  have epoch : getCurrentEpoch m = getCurrentEpoch heze :=
    removeUnfinalizedPqRegistrations_epoch mergeOk
  have facts : FilteredFacts m := mergeOk ▸ filtered
  obtain ⟨validators, registered, zero, quorum⟩ := facts
  have sameCap : drawCap Preset.minimal .izar = drawCap Preset.minimal .pq := rfl
  refine ⟨fun payment member nonzero => absurd (zero payment member) nonzero, ?_, ?_, ?_⟩
  · -- The quorum reads the total active balance, which the kernel computes.
    revert quorum
    cases getBuilderPaymentQuorumThreshold m with
    | ok q => exact fun _ => ⟨q, rfl⟩
    | error => simp
  · -- The proposers: every validator after the upgrade is at the cap, and validator 0 is active.
    intro delay out outOk post postValidators _ offset within
    have size := (computeValidators_spec outOk).1
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [postValidators, size, validators]
      decide
    have capped : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .izar := by
      intro validator member
      rw [postValidators] at member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept outOk i hi ho).2.1, sameCap]
      have inHeze : m.validators.data[i] ∈ heze.validators.data := by
        rw [← validators]
        exact Array.getElem_mem hi
      exact (heze_validators _ inHeze).2.1.le
    have found : m.validators.data[0]? = some (member 1) := by
      rw [validators]
      rfl
    have upgraded := computeValidators_registered outOk found (registered 0 (by decide))
    have inHeze : member 1 ∈ heze.validators.data := by decide +kernel
    obtain ⟨-, atCap, -⟩ := heze_validators _ inHeze
    refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .izar).2 capped
      ⟨upgradePqKeys (upgradePqData m 0) (computeRegisteredValidator m (member 1)),
        Array.mem_of_getElem? (postValidators ▸ upgraded), ?_, fun _ => rfl, atCap⟩ few⟩
    exact active_offset inHeze within
  · -- The committees: every slot of the epoch has active members, all at the cap.
    intro post ok offset within
    obtain ⟨-, -, computed, -, -, -, -, -⟩ := upgradeToIzarMergedLookahead_steps ok
    have size := (computeValidators_spec computed).1
    have offsetLe : offset ≤ 1 := within
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [size, validators]
      decide
    have atCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat = drawCap Preset.minimal .izar := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept computed i hi ho).2.1, sameCap]
      have inHeze : m.validators.data[i] ∈ heze.validators.data := by
        rw [← validators]
        exact Array.getElem_mem hi
      exact (heze_validators _ inHeze).2.1
    -- The first eight validators are registered, unslashed and active at the epoch.
    have live : IzarUpgradeLiveAt m (getCurrentEpoch heze + offset.toUInt64) := by
      refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
      have lt := List.mem_range.mp inRange
      have hi : i < heze.validators.data.size := by
        have : heze.validators.data.size = 9 := by decide +kernel
        omega
      have inHeze := Array.getElem_mem hi
      obtain ⟨unslashed, -, -⟩ := heze_validators _ inHeze
      refine ⟨heze.validators.data[i], by rw [validators]; exact Array.getElem?_eq_getElem hi,
        registered i lt, unslashed, ?_⟩
      exact active_offset inHeze offsetLe
    have enough := slots_le_active_of_upgradeToIzarMergedLookahead ok few live
    have wellFormed := AttestingSetsWellFormed.of_lt (by decide) post
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .izar).2 (fun v member => (atCap v member).le)
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        fun v member _ => atCap v member) few ?_ wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => absurd pq (by decide), few, ?_⟩
    · rw [size, validators]
      decide +kernel
    · rw [size, validators]
      decide +kernel

/-- What the upgrade to PQ reads of the Izar state that the upgrade to Izar makes from `heze`.

Its epoch is 10, its nine validators are at the cap, and the first eight keep it live.

The upgrade to Izar exits validator 8, so it is not active at epochs 10 and 11. -/
theorem izar_facts {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar config heze = .ok mid) :
    getCurrentEpoch mid = 10 ∧ mid.validators.data.size ≤ 16 ∧
      (∀ v ∈ mid.validators.data, v.effectiveBalance.toNat = drawCap Preset.minimal .pq) ∧
      ∀ {offset : Nat}, offset ≤ 1 →
        PqUpgradeLiveAt mid (getCurrentEpoch mid + offset.toUInt64) := by
  have computed := upgradeToIzar_validators izar rfl
  obtain ⟨validators, registered, -, -⟩ := of_decide_eq_true filteredFacts_heze
  obtain ⟨size, -⟩ := computeValidators_spec computed
  have nine : heze.validators.data.size = 9 := by decide +kernel
  have epoch : getCurrentEpoch mid = 10 := by
    have ten := epoch_heze
    unfold getCurrentEpoch at ten ⊢
    rw [upgradeToIzar_slot izar]
    exact ten
  refine ⟨epoch, by rw [size, validators, nine]; decide, fun v member => ?_,
    fun {offset} within => ?_⟩
  · obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < (removeUnfinalizedPqRegistrations heze).validators.data.size := size ▸ ho
    rw [(computeValidators_kept computed i hi ho).2.1]
    have inHeze : (removeUnfinalizedPqRegistrations heze).validators.data[i] ∈
        heze.validators.data := by
      rw [← validators]
      exact Array.getElem_mem hi
    exact (heze_validators _ inHeze).2.1
  · refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
    have lt := List.mem_range.mp inRange
    have hi : i < heze.validators.data.size := by omega
    have found : (removeUnfinalizedPqRegistrations heze).validators.data[i]? =
        some heze.validators.data[i] := by
      rw [validators]
      exact Array.getElem?_eq_getElem hi
    have upgraded := computeValidators_registered computed found (registered i lt)
    have inHeze := Array.getElem_mem hi
    obtain ⟨unslashed, -, ten, eleven⟩ := heze_validators _ inHeze
    have far := heze_exits _ inHeze
    refine ⟨_, upgraded, unslashed, far, ?_⟩
    have cases : offset = 0 ∨ offset = 1 := by omega
    rcases cases with rfl | rfl <;> rw [epoch] <;> assumption

/-- The upgrades from `heze` to Izar, then to PQ, succeed. -/
theorem upgrades_heze_ok :
    ∃ mid t, upgradeToIzar config heze = .ok mid ∧ upgradeToPq config mid = .ok t := by
  obtain ⟨mid, izar⟩ := izar_ok
  obtain ⟨epoch, small, atCap, live⟩ := izar_facts izar
  obtain ⟨t, ok⟩ := BoundaryControl.pq_ok epoch small atCap live
  exact ⟨mid, t, izar, ok⟩

/-- Index 8 is active at `heze`, registered there, written late, and in `L₀`. -/
theorem index8_facts :
    8 ∈ (Consensus.getActiveValidatorIndices heze (getCurrentEpoch heze)).toFinset ∧
      RegisteredAt heze 8 ∧ lateWrite heze 8 ∧
      upgradeLegacy (removeUnfinalizedPqRegistrations heze) 8 := by
  refine ⟨by decide +kernel, ⟨by decide, by decide +kernel⟩,
    ⟨⟨8, Vector.replicate 80 108, 1⟩, ?_, rfl, by decide +kernel⟩, by decide +kernel, ?_⟩
  · show _ ∈ (#[registration 0, registration 1, registration 2, registration 3, registration 4,
      registration 5, registration 6, registration 7, ⟨8, Vector.replicate 80 108, 1⟩] :
        Array ValidatorPQRegistration)
    simp
  · decide +kernel

/-- **The witness.** The upgrades from `heze` succeed, and at index 8 only H3's fourth arm holds.

The segment is `KChain.refl` from `L₀`, with `x = pre = heze` and `z = t`.

So H3's premises are met on a state where both upgrades succeed. -/
theorem only_fourth_arm :
    ∃ mid t, upgradeToIzar config heze = .ok mid ∧ upgradeToPq config mid = .ok t ∧
      KChain t t (upgradeLegacy (removeUnfinalizedPqRegistrations heze))
        (upgradeLegacy (removeUnfinalizedPqRegistrations heze)) ∧
      ¬ (¬ upgradeLegacy (removeUnfinalizedPqRegistrations heze) 8 ∧
        keyOf t 8 = hezeKeyOf (removeUnfinalizedPqRegistrations heze) 8) ∧
      8 ∉ lostRegistrations heze heze ∧
      8 ∈ (Consensus.getActiveValidatorIndices heze (getCurrentEpoch heze)).toFinset ∧
      (RegisteredAt heze 8 ∧ upgradeLegacy (removeUnfinalizedPqRegistrations heze) 8 ∧
        (lateWrite heze 8 ∨ derivedKeyRegistered heze 8)) := by
  obtain ⟨mid, t, izar, ok⟩ := upgrades_heze_ok
  obtain ⟨active, registered, late, legacy⟩ := index8_facts
  refine ⟨mid, t, izar, ok, .refl _ _, fun ⟨notLegacy, _⟩ => notLegacy legacy, ?_, active,
    registered, legacy, .inl late⟩
  rw [lostRegistrations_self]
  exact Finset.notMem_empty _

#print axioms filteredFacts_heze
#print axioms izar_ok
#print axioms upgrades_heze_ok
#print axioms index8_facts
#print axioms only_fourth_arm

end EthLib.Consensus.LateWriteWitness
