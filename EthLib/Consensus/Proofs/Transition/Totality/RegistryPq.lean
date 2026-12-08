module

public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositQueue

/-!
# Proofs: the PQ registry updates of an epoch succeed under bounds

From PQ the registry updates run the Electra pass with activation epoch 0, then refill the seats.

The refill books each entrant in the consolidation churn, which moves its cursor.

The step succeeds under the bounds of the Electra pass and a headroom of that cursor.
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
    · obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rfl
  split at computed
  · rw [liftAccessor_ok] at computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok computed
    rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ rfl

/-- The refill keeps the slot, the balances and every effective balance. -/
private theorem refill_frame {config : Config} {churn : Gwei} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (ok : PqDeposits.refill config churn s electra = .ok t) :
    t.slot = s.slot ∧ t.balances = s.balances ∧
      t.validators.data.map (·.effectiveBalance) = s.validators.data.map (·.effectiveBalance) := by
  unfold PqDeposits.refill at ok
  split at ok
  · cases ok
    exact ⟨rfl, rfl, rfl⟩
  apply foldlM_ok_rel (fun a b : BeaconState preset fork => b.slot = a.slot ∧
      b.balances = a.balances ∧
      b.validators.data.map (·.effectiveBalance) = a.validators.data.map (·.effectiveBalance))
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩) _ ok
  intro a entry b step
  rcases entry with ⟨v, i⟩
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, _, ⟨_, _⟩, scheduled, rfl⟩ := step
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at scheduled
  obtain ⟨_, _, _, _, entrant, found, _, set, rfl, _⟩ := scheduled
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  obtain ⟨_, read⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  refine ⟨rfl, rfl, ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  subst read
  apply Array.ext (by simp)
  intro j _ _
  simp only [Array.getElem_map, Array.getElem_set]
  split
  · subst_vars
    rfl
  · rfl

/-- A refill entry is a validator of the registry. -/
private theorem mem_of_mem_refillEntries {config : Config} {s : BeaconState preset fork}
    {entry : Validator × Nat} (member : entry ∈ PqDeposits.refillEntries config s) :
    entry.1 ∈ s.validators.data := by
  rcases entry with ⟨v, i⟩
  unfold PqDeposits.refillEntries at member
  dsimp only at member
  split at member
  · cases member
  have := List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take member))
  obtain ⟨-, below, eq⟩ := List.mem_zipIdx this.1
  rw [eq]
  exact Array.mem_toList_iff.mp (List.getElem_mem _)

/-- From PQ, the registry updates succeed under the bounds of the Electra pass and a headroom.

The headroom of the consolidation cursor covers one booking of the largest bid per open seat.

It also covers a reserve that the step leaves for the bookings after it. -/
theorem processRegistryUpdates_total_of_pq {config : Config}
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    -- The churn quotients of exits and of consolidations are not 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (consolidation : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The bounds of the Electra pass.
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    (ceiling : Nat)
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state < 2 ^ 64)
    -- Each effective balance is within its cap, which is at most the compounding cap.
    (capped : EffectiveBalancesCapped state)
    (activationCap : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The effective balances plus one increment, times three, fit in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- The first epoch that an activation can take.
    {firstEpoch : Epoch}
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok firstEpoch)
    -- The cursor leaves room for the refill and for a reserve after it.
    {remaining : Nat}
    (headroom : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
      firstEpoch).toNat + min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size *
        (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) +
          1) + remaining < 2 ^ 64) :
    ∃ after, processRegistryUpdates config state = .ok after ∧
      after.slot = state.slot ∧ after.balances = state.balances ∧
      after.validators.data.map (·.effectiveBalance) =
        state.validators.data.map (·.effectiveBalance) ∧
      -- The reserve is left on the cursor.
      (max (after.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) firstEpoch).toNat +
        remaining < 2 ^ 64 := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have summed : effectiveBalanceSum state < 2 ^ 64 := by omega
  -- The Electra pass, with activation epoch 0, keeps the effective balances and the cursor.
  obtain ⟨updated, pass, -, -, -, slot1, balances1, effective1⟩ :=
    foldlM_updateRegistryEntryElectra_total state electra 0
      (by simp only [gloas, ↓reduceIte]; exact quotient) within summed increment minimum maximum
      ceiling first queued exits room carried
  have sum1 : effectiveBalanceSum updated = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    have := congrArg (fun data => (data.toList.map UInt64.toNat).sum) effective1
    simpa [List.map_map, Function.comp_def] using this
  have size1 : updated.validators.data.size = state.validators.data.size := by
    simpa using congrArg Array.size effective1
  have cursor1 : updated.earliestConsolidationEpoch = state.earliestConsolidationEpoch :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
        b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => updateRegistryEntryElectra_cursor ok) pass
  have epoch1 : getCurrentEpoch updated = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot1]
  have within1 : updated.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [size1]
    exact within
  -- The churn of the refill is at most the increment plus the effective balances.
  obtain ⟨churn, total, churnOk, totalOk, churnLe⟩ :=
    PqDeposits.consolidationChurn_total pq consolidation within1 (by rw [sum1]; exact summed)
  obtain ⟨total', totalOk', -, floor⟩ :=
    getTotalActiveBalance_exists_ok within1 (by rw [sum1]; exact summed)
  rw [totalOk] at totalOk'
  cases totalOk'
  have totalLe : total.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      effectiveBalanceSum state := by
    rcases floor with same | le
    · rw [same]; omega
    · omega
  -- Each refill entry is a validator with an effective balance at most the compounding cap.
  have bid : ∀ v ∈ updated.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
        v.effectiveBalance.toNat ≤ effectiveBalanceSum state := by
    intro v member
    have mapped : v.effectiveBalance ∈ state.validators.data.map (·.effectiveBalance) :=
      effective1 ▸ Array.mem_map_of_mem member
    obtain ⟨old, oldMember, same⟩ := Array.mem_map.mp mapped
    have cap := UInt64.le_iff_toNat_le.mp (capped old oldMember)
    have largest : (withdrawalMaxEffectiveBalance preset fork old).toNat ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
      simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, electra, ↓reduceIte]
      split
      · exact Nat.le_refl _
      · exact UInt64.le_iff_toNat_le.mp activationCap
    have inSum : old.effectiveBalance.toNat ≤ effectiveBalanceSum state :=
      List.le_sum_of_mem (List.mem_map_of_mem (Array.mem_toList_iff.mpr oldMember))
    rw [← same]
    exact ⟨cap.trans largest, inSum⟩
  have small : updated.validators.data.size < 2 ^ 64 := by
    unfold BeaconState.RegistryWithinLimit at within1
    exact Nat.lt_of_le_of_lt within1 preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  obtain ⟨after, refilled, held⟩ := PqDeposits.refill_total_of_input (config := config)
    (cap := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) (remaining := remaining)
    (electra := electra) (perEpoch := churn) (by rw [epoch1]; exact start) small
    (by
      rw [cursor1]
      have := Nat.zero_le (min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size *
        (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
          (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1))
      omega)
    (fun _ => ⟨by rw [cursor1, size1]; exact headroom, fun e member => by
      obtain ⟨capped', inSum⟩ := bid e.1 (mem_of_mem_refillEntries member)
      exact ⟨capped', by omega⟩⟩)
  obtain ⟨slot2, balances2, effective2⟩ := refill_frame refilled
  refine ⟨after, ?_, slot2.trans slot1, balances2.trans balances1, effective2.trans effective1,
    held⟩
  simp only [processRegistryUpdates, pq, ↓reduceDIte, liftAccessor, Except.mapError, bind,
    Except.bind, pass, churnOk, refilled]

end EthLib.Consensus
