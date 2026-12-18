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
      ⟨8, Vector.replicate 80 108, 8, 0, 1⟩]⟩ }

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

/-- The upgrade from `heze` succeeds.

The first eight validators stay registered and at the cap, so the draws end. -/
theorem upgradeToPq_heze_ok : ∃ post, upgradeToPq config heze = .ok post := by
  have filtered := of_decide_eq_true filteredFacts_heze
  refine upgradeToPq_exists_ok_of_lookahead (by decide +kernel) minSeedLookahead_pos_minimal
    (by decide) (by rw [epoch_heze]; decide) (by decide) (by rw [epoch_heze]; decide) (by decide)
    (by rw [epoch_heze]; decide) (by decide) (by decide) ?_
    (by unfold PqFinalizedNotAhead; decide +kernel)
  intro m mergeOk
  have epoch : getCurrentEpoch m = getCurrentEpoch heze :=
    removeUnfinalizedPqRegistrations_epoch mergeOk
  have facts : FilteredFacts m := mergeOk ▸ filtered
  obtain ⟨validators, registered, zero, quorum⟩ := facts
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
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
      intro validator member
      rw [postValidators] at member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept outOk i hi ho).2.1]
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
    refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2 capped
      ⟨upgradePqKeys (upgradePqData m 0) (computeRegisteredValidator m (member 1)),
        Array.mem_of_getElem? (postValidators ▸ upgraded), ?_, fun _ => rfl, atCap⟩ few⟩
    exact active_offset inHeze within
  · -- The committees: every slot of the epoch has members, all at the cap.
    intro post ok offset within
    have wellFormed := upgradeToPqMergedLookahead_attestingSetsWellFormed ok
    obtain ⟨ring, -⟩ := RingHolds.of_upgradeToPqMergedLookahead (by decide) ok
    obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps ok
    have size := (computeValidators_spec computed).1
    have epochPost : getCurrentEpoch post = getCurrentEpoch heze := by
      rw [← epoch]
      simp only [getCurrentEpoch, slot]
    have offsetLe : offset ≤ 1 := within
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [size, validators]
      decide
    have atCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat = drawCap Preset.minimal .pq := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept computed i hi ho).2.1]
      have inHeze : m.validators.data[i] ∈ heze.validators.data := by
        rw [← validators]
        exact Array.getElem_mem hi
      exact (heze_validators _ inHeze).2.1
    -- The first eight validators are registered, unslashed and active at the epoch.
    have live : PqUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64) := by
      refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
      have lt := List.mem_range.mp inRange
      have hi : i < heze.validators.data.size := by
        have : heze.validators.data.size = 9 := by decide +kernel
        omega
      have inHeze := Array.getElem_mem hi
      obtain ⟨unslashed, -, -⟩ := heze_validators _ inHeze
      refine ⟨heze.validators.data[i], by rw [validators]; exact Array.getElem?_eq_getElem hi,
        registered i lt, unslashed, ?_⟩
      rw [epoch]
      exact active_offset inHeze offsetLe
    have enough := slots_le_active_of_upgradeToPqMergedLookahead (by decide) (by decide) ok
      offsetLe live
    rw [epoch] at enough
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .pq).2 (fun v member => (atCap v member).le)
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        fun v member _ => atCap v member) few ?_ wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => (ring pq _).mpr ?_, few, ?_⟩
    · rw [size, validators]
      decide +kernel
    · unfold inWindow
      rw [epochPost, epoch_heze]
      have cases : offset = 0 ∨ offset = 1 := by omega
      rcases cases with rfl | rfl <;> decide
    · rw [size, validators]
      decide +kernel

/-- Index 8 is active at `heze`, registered there, written late, and in `L₀`. -/
theorem index8_facts :
    8 ∈ (Consensus.getActiveValidatorIndices heze (getCurrentEpoch heze)).toFinset ∧
      RegisteredAt heze 8 ∧ lateWrite heze 8 ∧
      upgradeLegacy (removeUnfinalizedPqRegistrations heze) 8 := by
  refine ⟨by decide +kernel, ⟨by decide, by decide +kernel⟩,
    ⟨⟨8, Vector.replicate 80 108, 8, 0, 1⟩, ?_, rfl, by decide +kernel⟩, by decide +kernel, ?_⟩
  · show _ ∈ (#[registration 0, registration 1, registration 2, registration 3, registration 4,
      registration 5, registration 6, registration 7, ⟨8, Vector.replicate 80 108, 8, 0, 1⟩] :
        Array ValidatorPQRegistration)
    simp
  · decide +kernel

/-- **The witness.** The upgrade from `heze` succeeds, and at index 8 only H3's fourth arm holds.

The segment is `KChain.refl` from `L₀`, with `x = pre = heze` and `z = t`.

So H3's premises are met on a state where the upgrade succeeds. -/
theorem only_fourth_arm :
    ∃ t, upgradeToPq config heze = .ok t ∧
      KChain t t (upgradeLegacy (removeUnfinalizedPqRegistrations heze))
        (upgradeLegacy (removeUnfinalizedPqRegistrations heze)) ∧
      ¬ (¬ upgradeLegacy (removeUnfinalizedPqRegistrations heze) 8 ∧
        keyOf t 8 = hezeKeyOf (removeUnfinalizedPqRegistrations heze) 8) ∧
      8 ∉ lostRegistrations heze heze ∧
      8 ∈ (Consensus.getActiveValidatorIndices heze (getCurrentEpoch heze)).toFinset ∧
      (RegisteredAt heze 8 ∧ upgradeLegacy (removeUnfinalizedPqRegistrations heze) 8 ∧
        (lateWrite heze 8 ∨ derivedKeyRegistered heze 8)) := by
  obtain ⟨t, ok⟩ := upgradeToPq_heze_ok
  obtain ⟨active, registered, late, legacy⟩ := index8_facts
  refine ⟨t, ok, .refl _ _, fun ⟨notLegacy, _⟩ => notLegacy legacy, ?_, active,
    registered, legacy, .inl late⟩
  rw [lostRegistrations_self]
  exact Finset.notMem_empty _

#print axioms filteredFacts_heze
#print axioms upgradeToPq_heze_ok
#print axioms index8_facts
#print axioms only_fourth_arm

end EthLib.Consensus.LateWriteWitness
