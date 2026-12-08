module

public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits

/-!
# Proofs: the PQ pending deposits of an epoch succeed under bounds

From PQ the epoch step reads the queue of pending deposits with the PQ applicator.

A credit can book one activation in the consolidation churn, which moves its cursor.

The step succeeds under the bounds of the Electra step and a reserve of that cursor.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- From PQ, the pending deposits of an epoch succeed under bounds.

The bounds are those of the Electra step and a reserve of the consolidation cursor.

Afterwards the registry stays within its limit and keeps its shape and its caps. -/
theorem processPendingDepositsPq_total (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    -- The churn quotient of deposits must not be 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- Each list of the registry has one entry for each validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state)
    -- Each effective balance is within its cap.
    (capped : EffectiveBalancesCapped state)
    -- Each effective balance is below `2^63`, which bounds each seat bid.
    (small : ∀ v ∈ state.validators.data, v.effectiveBalance.toNat < 2 ^ 63)
    -- The balances plus the amounts in the queue must be below `2^63`, which bounds each bid.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 63)
    -- So must the effective balances plus those amounts.
    (summed : effectiveBalanceSum state + pendingDepositSum state < 2 ^ 64)
    -- The churn carried from the last epoch plus the cap on the churn of deposits must fit.
    (churned : (state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      depositChurnCap config fork < 2 ^ 64)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The churn quotient of consolidations must not be 0.
    (consolidation : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The current epoch plus the withdrawability delay must fit in 64 bits.
    (delay : (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64)
    -- The first epoch that an activation can take.
    {first : Epoch} (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The cursor leaves room for one booking of the larger cap per deposit read in an epoch.
    (reserve : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
      first).toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat preset.MIN_ACTIVATION_BALANCE.toNat /
          (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) < 2 ^ 64)
    -- A bid below `2^63` plus the consolidation churn of the active stake fits in 64 bits.
    (rates : 2 ^ 63 + max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) /
      config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ after, processPendingDepositsAtFork config checks state (Nat.le_trans (by decide) pq) =
        .ok after ∧
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      BalancesMatch after ∧ ParticipationMatches after ∧ InactivityScoresMatch after ∧
      EffectiveBalancesCapped after ∧
      -- The registry does not shrink, and the slot and the pending consolidations stay.
      MutatorFrame state after ∧ after.pendingConsolidations = state.pendingConsolidations := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have load := loaded
  unfold registryLoad at load
  simp only [electra, ↓reduceDIte] at load
  have within : state.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    omega
  unfold pendingDepositSum at funded summed
  simp only [electra, ↓reduceDIte] at funded summed
  -- The Electra reads of the step: the next epoch, the churn and the first finalized slot.
  obtain ⟨churn, churnOk, churnLe⟩ := depositChurnLimit_exists_ok config
    (by simp only [gloas, ↓reduceIte]; exact quotient) within (by omega)
  have nextOk : liftAccessor (liftArith (addChecked (getCurrentEpoch state) 1)) =
      .ok (getCurrentEpoch state + 1) := by
    have added : addChecked (getCurrentEpoch state) 1 = .ok (getCurrentEpoch state + 1) :=
      addChecked_of_lt (by simpa using fits)
    simp [added, liftAccessor, liftArith, Except.mapError]
  have churnOk' : liftAccessor (depositChurnLimit config state) = .ok churn := by
    simp [churnOk, liftAccessor, Except.mapError]
  have availableOk : liftAccessor (liftArith (addChecked (state.depositBalanceToConsume electra)
      churn)) = .ok (state.depositBalanceToConsume electra + churn) := by
    have added : addChecked (state.depositBalanceToConsume electra) churn =
        .ok (state.depositBalanceToConsume electra + churn) := addChecked_of_lt (by omega)
    simp [added, liftAccessor, liftArith, Except.mapError]
  have slotOk : liftAccessor (liftArith (computeStartSlotAtEpoch preset
      state.finalizedCheckpoint.epoch)) =
      .ok (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH) := by
    simp [computeStartSlotAtEpoch, mulChecked_of_lt finalized, liftAccessor, liftArith,
      Except.mapError]
  -- Every validator has a cap of at most the larger of the two caps.
  have caps : ∀ validator, (getMaxEffectiveBalance preset validator).toNat ≤
      max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat preset.MIN_ACTIVATION_BALANCE.toNat := by
    intro validator
    unfold getMaxEffectiveBalance
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  -- The pass reads at most the deposits per epoch, so the reserve covers each of their bookings.
  have read := Nat.mul_le_mul_right
    (max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat preset.MIN_ACTIVATION_BALANCE.toNat /
      (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)
    (Nat.min_le_right (state.pendingDeposits electra).data.toList.length
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
  obtain ⟨pass, passOk⟩ := passPendingDepositsPq_total_of_bids checks state pq
    (state.pendingDeposits electra).data.toList
    (depositWaits state (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH))
    (getCurrentEpoch state + 1) (state.depositBalanceToConsume electra + churn)
    matched sized scored capped small (by simpa using load) funded summed consolidation delay
    start caps (Nat.le_refl _) (by omega) rates
  have used := passPendingDeposits_processed_le passOk (UInt64.zero_le)
  obtain ⟨after, computed⟩ : ∃ after, processPendingDepositsAtFork config checks state electra =
      .ok after := by
    unfold processPendingDepositsAtFork processPendingDeposits
    simp only [pq, ↓reduceDIte, nextOk, churnOk', availableOk, slotOk, bind, Except.bind,
      passOk, pure, Except.pure]
    have subtracted : subChecked (state.depositBalanceToConsume electra + churn) pass.1.processed =
        .ok (state.depositBalanceToConsume electra + churn - pass.1.processed) :=
      subChecked_ok_iff.mpr ⟨UInt64.le_iff_toNat_le.mp used,
        UInt64.toNat_sub_of_le _ _ used⟩
    split
    · simp only [subtracted, liftAccessor, liftArith, Except.mapError]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have frame := mutatorEpochFrameLaws.toEpochFrameBaseLaws.processPendingDepositsAtFork computed
  -- Each credit keeps the shape and the caps of the registry, and the pending consolidations.
  have pqComputed := computed
  unfold processPendingDepositsAtFork at pqComputed
  simp only [pq, ↓reduceDIte] at pqComputed
  have kept := processPendingDeposits_of
    (fun s t : BeaconState preset fork =>
      BalancesMatch s ∧ ParticipationMatches s ∧ InactivityScoresMatch s ∧
        EffectiveBalancesCapped s →
      (BalancesMatch t ∧ ParticipationMatches t ∧ InactivityScoresMatch t ∧
        EffectiveBalancesCapped t) ∧ t.pendingConsolidations = s.pendingConsolidations)
    (fun _ holds => ⟨holds, rfl⟩)
    (fun one two holds => ⟨(two (one holds).1).1, (two (one holds).1).2.trans (one holds).2⟩)
    (fun ok ⟨m, p, i, c⟩ => by
      obtain ⟨m', p', i', c', -, -, -, -, consolidations, -⟩ :=
        applyPendingDepositPq_prefix_fields ok m p i c
      exact ⟨⟨m', p', i', c'⟩, funext consolidations⟩)
    (fun _ _ _ holds => ⟨holds, rfl⟩) pqComputed ⟨matched, sized, scored, capped⟩
  exact ⟨after, computed, (processPendingDepositsAtFork_registryLoad_le computed).trans loaded,
    kept.1.1, kept.1.2.1, kept.1.2.2.1, kept.1.2.2.2, frame, kept.2⟩

/-- PQ deposits applied in order raise the effective balances by at most their amounts. -/
private theorem foldlM_applyPendingDepositPq_effectiveBalanceSum_le {config : Config}
    {checks : SignatureChecks} {pq : .pq ≤ fork} :
    ∀ {deposits : List PendingDeposit} {s t : BeaconState preset fork},
      deposits.foldlM (fun s => applyPendingDepositPq config checks s pq) s = .ok t →
      BalancesMatch s → ParticipationMatches s → InactivityScoresMatch s →
      EffectiveBalancesCapped s →
      effectiveBalanceSum t ≤ effectiveBalanceSum s + (deposits.map (·.amount.toNat)).sum
  | [], _, _, computed, _, _, _, _ => by cases computed; simp
  | d :: rest, s, t, computed, matched, sized, scored, capped => by
    rw [List.foldlM_cons] at computed
    obtain ⟨middle, step, folded⟩ := bind_ok_iff.mp computed
    obtain ⟨m, p, i, c, -, -, -, raised, -, -⟩ :=
      applyPendingDepositPq_prefix_fields step matched sized scored capped
    have later := foldlM_applyPendingDepositPq_effectiveBalanceSum_le folded m p i c
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From PQ, the pending deposits never raise the effective balances plus the queue. -/
theorem processPendingDepositsPq_effectiveSupply_le {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state) (capped : EffectiveBalancesCapped state) :
    effectiveBalanceSum after + pendingDepositSum after ≤
      effectiveBalanceSum state + pendingDepositSum state := by
  unfold processPendingDepositsAtFork at computed
  simp only [pq, ↓reduceDIte] at computed
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have raised := foldlM_applyPendingDepositPq_effectiveBalanceSum_le run.applies matched sized
    scored capped
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change effectiveBalanceSum run.next + pendingDepositSum { run.next with
    pendingDeposits := fun _ => run.pending, depositBalanceToConsume := fun _ => run.carried } ≤ _
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte]
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

end EthLib.Consensus
