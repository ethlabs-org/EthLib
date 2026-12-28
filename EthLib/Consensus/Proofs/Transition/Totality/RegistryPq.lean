module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import Batteries.Data.UInt
import EthLib.Base.Proofs.FilterM
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registry updates of an epoch succeed under bounds

From PQ the registry updates are the Electra pass, with the first epoch an activation may take.
The step succeeds under the bounds of that pass, and keeps the consolidation cursor.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- One entry of the Electra pass keeps the consolidation cursor. -/
private theorem updateRegistryEntryElectra_cursor {config : Config} {activationEpoch : Epoch}
    {s t : BeaconState preset fork} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch s index = .ok t) :
    t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    rfl
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exited
    · rfl
    · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rfl
  split at computed
  · rw [liftAccessor_ok] at computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok computed
    rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ rfl

/-- From PQ, the registry updates succeed under the bounds of the Electra pass.

They are that pass, with the first epoch an activation may take, as before PQ.

The exit churn reads the attesting set of the current epoch.

That set must be held with its members in the registry.

They keep the slot, the balances, the effective balances and the consolidation cursor. -/
theorem processRegistryUpdates_total_of_pq {config : Config}
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (ceiling : Nat)
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state < 2 ^ 64)
    -- The exit churn reads the attesting set of the current epoch.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state)) :
    ∃ after, processRegistryUpdates config state = .ok after ∧
      after.slot = state.slot ∧ after.balances = state.balances ∧
      after.validators.data.map (·.effectiveBalance) =
        state.validators.data.map (·.effectiveBalance) ∧
      after.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  -- The churn carried bounds the sum of the effective balances.
  have summed : effectiveBalanceSum state < 2 ^ 64 := by unfold exitChurnCeiling at carried; omega
  let activationEpoch :=
    ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64
  have activationOk :
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok activationEpoch :=
    computeActivationExitEpoch_ok_iff.mpr ⟨by omega, by
      change (_ % 2 ^ 64) = _
      exact Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨after, pass, -, -, -, slot, balances, effective⟩ :=
    foldlM_updateRegistryEntryElectra_total state electra activationEpoch
      (by simp only [gloas, ↓reduceIte]; exact quotient) within summed increment minimum
      (fun early => absurd early (Nat.not_lt_of_le gloas)) ceiling first queued exits room carried
      inRange held
  have cursor : after.earliestConsolidationEpoch = state.earliestConsolidationEpoch :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
        b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => updateRegistryEntryElectra_cursor ok) pass
  refine ⟨after, ?_, slot, balances, effective, cursor⟩
  simp only [processRegistryUpdates, electra, ↓reduceIte, liftAccessor, liftArith, activationOk,
    Except.mapError, bind, Except.bind]
  exact pass

/-! ## The registry pass keeps the attesting sets active -/

/-- A write of one validator keeps activity at an epoch where the old validator was active, when:

the written one has the same activation epoch and exits later than that epoch. -/
private theorem putValidator_active {s : BeaconState preset fork} {p : Nat}
    (inside : p < s.validators.data.size) {written : Validator} {epoch : Epoch}
    (kept : ∀ old, s.validators.data[p]? = some old → isActiveValidator old epoch = true →
      isActiveValidator written epoch = true)
    (i : Nat) (w : Validator) (found : s.validators.data[i]? = some w)
    (active : isActiveValidator w epoch = true) :
    ∃ u, (s.putValidator p inside written).validators.data[i]? = some u ∧
      isActiveValidator u epoch = true := by
  by_cases same : p = i
  · subst same
    exact ⟨written, by simp [BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set], kept w found active⟩
  · exact ⟨w, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      same] using found, active⟩

/-- From PQ, one entry of the registry pass keeps the attesting sets, the fork epoch and the slot.

It keeps each validator active at an epoch before the first epoch an exit may take. -/
private theorem updateRegistryEntryElectra_keepsActive {config : Config} (pq : .pq ≤ fork)
    {activationEpoch : Epoch} {s t : BeaconState preset fork} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch s index = .ok t) :
    t.attestingSets = s.attestingSets ∧ t.forkVersions = s.forkVersions ∧ t.slot = s.slot ∧
      ∀ (i : Nat) (w : Validator) (epoch : Epoch), s.validators.data[i]? = some w →
        isActiveValidator w epoch = true →
        epoch.toNat < (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat →
        ∃ u, t.validators.data[i]? = some u ∧ isActiveValidator u epoch = true := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  have read := getValidatorAt_eq_ok_iff.mp found
  split at computed
  · -- The eligibility epoch is not read by activity.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨rfl, rfl, rfl, fun i w epoch at_ active _ => putValidator_active inside
      (fun old seen was => ?_) i w at_ active⟩
    rw [read, Option.some.injEq] at seen
    subst seen
    simpa [isActiveValidator] using was
  split at computed
  · -- An exit lands at the first epoch an exit may take or later.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    obtain ⟨old, oldOk, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawableEpoch, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok exited
    · exact ⟨rfl, rfl, rfl, fun i w _ at_ active _ => ⟨w, at_, active⟩⟩
    obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    simp only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte] at queue
    have first := (computeExitEpochAndUpdateChurn_first queue).1
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have oldRead := getValidator_eq_ok_iff.mp oldOk
    refine ⟨rfl, rfl, rfl, fun i w epoch at_ active before => putValidator_active inside
      (fun prior seen was => ?_) i w at_ active⟩
    rw [oldRead, Option.some.injEq] at seen
    subst seen
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at was ⊢
    refine ⟨was.1, UInt64.lt_iff_toNat_lt.mpr ?_⟩
    simp only [getCurrentEpoch] at first before
    omega
  split at computed
  · -- Only a validator not yet activated is activated, and it was active at no epoch.
    rename_i _ _ eligible
    rw [liftAccessor_ok] at computed
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok computed
    refine ⟨rfl, rfl, rfl, fun i w epoch at_ active _ => putValidator_active inside
      (fun old seen was => ?_) i w at_ active⟩
    rw [read, Option.some.injEq] at seen
    subst seen
    simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, eligible.2] at was
    have top := UInt64.le_iff_toNat_le.mp was.1
    have below := UInt64.lt_iff_toNat_lt.mp was.2
    have bound := validator.exitEpoch.toNat_lt
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, rfl, fun i w _ at_ active _ => ⟨w, at_, active⟩⟩

/-- From PQ, the registry pass keeps every attesting-set member active at its epoch.

Each held non-empty set must be tagged before the first epoch an exit may take.

That epoch is the current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

The pass starts no exit earlier, and it activates only validators active at no epoch. -/
theorem AttestingSetsActive.of_processRegistryUpdates {config : Config}
    {state after : BeaconState preset fork} (pq : .pq ≤ fork)
    (computed : processRegistryUpdates config state = .ok after)
    (active : AttestingSetsActive state)
    (tagged : ∀ (epoch : Epoch) (attestingSet : AttestingSet preset),
      getAttestingSet state pq epoch = .ok attestingSet → attestingSet.members ≠ [] →
        epoch.toNat < (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) :
    AttestingSetsActive after := by
  obtain ⟨_, _, pass⟩ := processRegistryUpdates_ok_of_pq pq computed
  -- Along the pass the sets, the fork epoch and the slot stay, and activity stays before the bound.
  have kept := foldlM_ok_rel (fun a b : BeaconState preset fork =>
      b.attestingSets = a.attestingSets ∧ b.forkVersions = a.forkVersions ∧ b.slot = a.slot ∧
      ∀ (i : Nat) (w : Validator) (epoch : Epoch), a.validators.data[i]? = some w →
        isActiveValidator w epoch = true →
        epoch.toNat < (getCurrentEpoch a).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat →
        ∃ u, b.validators.data[i]? = some u ∧ isActiveValidator u epoch = true)
    (fun _ => ⟨rfl, rfl, rfl, fun _ w _ at_ active _ => ⟨w, at_, active⟩⟩)
    (fun {a b _} one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      fun i w epoch at_ active before => by
        obtain ⟨u, read, still⟩ := one.2.2.2 i w epoch at_ active before
        have epochs : getCurrentEpoch b = getCurrentEpoch a := by
          simp only [getCurrentEpoch, one.2.2.1]
        exact two.2.2.2 i u epoch read still (by rw [epochs]; exact before)⟩)
    (fun _ _ _ ok => updateRegistryEntryElectra_keepsActive pq ok) pass
  obtain ⟨sets, -, slot, stays⟩ := kept
  have same : ∀ epoch, getAttestingSet after pq epoch = getAttestingSet state pq epoch := by
    intro epoch
    simp only [getAttestingSet, sets]
  intro pq' epoch attestingSet read index member validator located
  have read' : getAttestingSet state pq epoch = .ok attestingSet := by
    rw [← same]; exact read
  obtain ⟨w, at_, was⟩ : ∃ w, state.validators.data[index.toNat]? = some w ∧
      isActiveValidator w epoch = true := by
    have inside : index.toNat < state.validators.data.size := by
      rw [← (sameSizes_processRegistryUpdates computed).1]
      exact (Array.getElem?_eq_some_iff.mp located).1
    exact ⟨_, Array.getElem?_eq_getElem inside,
      active pq epoch attestingSet read' index member _ (Array.getElem?_eq_getElem inside)⟩
  obtain ⟨u, read'', still⟩ := stays index.toNat w epoch at_ was
    (tagged epoch attestingSet read' (List.ne_nil_of_mem member))
  rw [located, Option.some.injEq] at read''
  exact read'' ▸ still

/-- The seed lookaheads of a preset are ordered: the least is below the largest.

Take a set that the epoch update writes `MIN_SEED_LOOKAHEAD + 1` epochs ahead.

It is then tagged before the first epoch an exit may take. -/
abbrev Preset.SeedLookaheadsOrdered (preset : Preset) : Prop :=
  preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat

/-- The mainnet preset orders its seed lookaheads, 1 below 4. -/
theorem Preset.seedLookaheadsOrdered_mainnet : Preset.mainnet.SeedLookaheadsOrdered := by
  decide

/-- The minimal preset orders its seed lookaheads, 1 below 4. -/
theorem Preset.seedLookaheadsOrdered_minimal : Preset.minimal.SeedLookaheadsOrdered := by
  decide

/-- From PQ, the registry pass keeps every attesting-set member active at its epoch.

Each held non-empty set is tagged at most `MIN_SEED_LOOKAHEAD + 1` epochs after the current one.

That is the window of the epoch update.

The preset orders its seed lookaheads. -/
theorem AttestingSetsActive.of_processRegistryUpdates_of_window {config : Config}
    {state after : BeaconState preset fork} (pq : .pq ≤ fork)
    (computed : processRegistryUpdates config state = .ok after)
    (active : AttestingSetsActive state) (lookaheads : preset.SeedLookaheadsOrdered)
    (window : ∀ (pq : .pq ≤ fork) (epoch : Epoch) (attestingSet : AttestingSet preset),
      getAttestingSet state pq epoch = .ok attestingSet → attestingSet.members ≠ [] →
        epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) :
    AttestingSetsActive after :=
  AttestingSetsActive.of_processRegistryUpdates pq computed active fun epoch attestingSet read
      nonempty => by
    have := window pq epoch attestingSet read nonempty
    unfold Preset.SeedLookaheadsOrdered at lookaheads
    omega

end EthLib.Consensus
