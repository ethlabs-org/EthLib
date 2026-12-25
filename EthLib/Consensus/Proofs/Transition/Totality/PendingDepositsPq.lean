module

public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositPostconditions

/-!
# Proofs: the PQ pending deposits of an epoch succeed under bounds

From PQ the epoch step takes a prefix of the queue, and each deposit there adds one validator.

The step succeeds under the bounds of the Electra step.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- New validators succeed one after the other in a registry with room for all of them.

Each list of the registry must have one entry for each validator. -/
private theorem foldlM_addPendingValidator_exists_ok
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork},
      BalancesMatch state → ParticipationMatches state → InactivityScoresMatch state →
      state.validators.data.size + deposits.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat →
      ∃ after, deposits.foldlM addPendingValidator state = .ok after
  | [], state, _, _, _, _ => ⟨state, rfl⟩
  | deposit :: rest, state, matched, sized, scored, room => by
    rw [List.length_cons] at room
    obtain ⟨next, added⟩ : ∃ next, addPendingValidator state deposit = .ok next :=
      addValidatorToRegistry_exists_ok increment matched sized scored (by omega) _ _ _
    obtain ⟨sized', scored'⟩ := addValidatorToRegistry_matches added sized scored
    obtain ⟨after, folded⟩ := foldlM_addPendingValidator_exists_ok increment
      (deposits := rest) (balancesMatch_addValidatorToRegistry added matched) sized' scored' (by
        rw [addValidatorToRegistry_validators_eq_push added, Array.size_push]
        omega)
    exact ⟨after, by rw [List.foldlM_cons, added]; exact folded⟩

-- The premises keep the form of the Electra step, so existing readers keep their arguments.
--
-- From PQ no deposit reads the churn, the attesting sets or the room for an exit.
set_option linter.unusedVariables false in
/-- From PQ, the pending deposits of an epoch succeed under the bounds of the Electra step.

Afterwards the registry stays within its limit and keeps its shape and its caps. -/
theorem processPendingDepositsPq_total (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    -- The churn quotient of deposits must not be 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    -- The increment must not be 0, since new effective balances are rounded to it.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- Each list of the registry has one entry for each validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state)
    -- Each effective balance is within its cap.
    (capped : EffectiveBalancesCapped state)
    -- The balances plus the amounts in the queue must be below `2^63`.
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
    -- The churn reads the total active balance once, at the current epoch.
    --
    -- That attesting set must be held, with each member a registry position.
    (active : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    -- The current epoch plus the withdrawability delay must fit in 64 bits.
    (exitRoom :
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    ∃ after, processPendingDepositsAtFork config checks state (Nat.le_trans (by decide) pq) =
        .ok after ∧
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      BalancesMatch after ∧ ParticipationMatches after ∧ InactivityScoresMatch after ∧
      EffectiveBalancesCapped after ∧
      -- The registry does not shrink, and the slot and the pending consolidations stay.
      MutatorFrame state after ∧ after.pendingConsolidations = state.pendingConsolidations := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have load := loaded
  unfold registryLoad at load
  simp only [electra, ↓reduceDIte] at load
  have start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch =
      .ok (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH) := by
    simp [computeStartSlotAtEpoch, mulChecked_of_lt finalized]
  -- The step adds one validator for each deposit that it takes from the queue.
  have taken := (readyPendingDeposits_prefix (state := state) (electra := electra)
    (finalizedSlot := state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH)).length_le
  simp only [Array.length_toList] at taken
  obtain ⟨applied, folded⟩ := foldlM_addPendingValidator_exists_ok increment
    (deposits := readyPendingDeposits state electra
      (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH))
    matched sized scored (by omega)
  obtain ⟨after, izarOk⟩ : ∃ after, processPendingDepositsIzar state electra = .ok after := by
    unfold addPendingValidator at folded
    simp only [processPendingDepositsIzar, start, liftArith, liftAccessor, Except.mapError, bind,
      Except.bind, folded, pure, Except.pure]
    exact ⟨_, rfl⟩
  have computed := (processPendingDepositsAtFork_of_pq config checks state electra pq).trans izarOk
  have frame := mutatorEpochFrameLaws.toEpochFrameBaseLaws.processPendingDepositsAtFork
    (electra := electra) computed
  have shape := processPendingDepositsIzar_frame izarOk
  obtain ⟨ready, split, registry⟩ := shape.registry
  refine ⟨after, computed, ?_, balancesMatch_processPendingDepositsIzar izarOk matched,
    fun altair => ⟨(shape.previous altair).size (sized altair).1,
      (shape.current altair).size (sized altair).2⟩,
    fun altair => (shape.scores altair).size (scored altair), ?_, frame, by rw [shape.rest]⟩
  · have queue := congrArg List.length split
    simp only [List.length_append, Array.length_toList] at queue
    unfold registryLoad
    simp only [electra, ↓reduceDIte, registry, Array.size_append, List.size_toArray,
      List.length_map]
    omega
  · intro validator member
    rw [registry, Array.mem_append] at member
    rcases member with old | new
    · exact capped validator old
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp new)
      exact UInt64.le_trans
        (validatorOfDeposit_effectiveBalance_le_maxEffectiveBalanceAtFork _ _ _)
        (maxEffectiveBalanceAtFork_le_capBoundAt fun izar =>
          getValidatorFromDeposit_maxEffectiveBalance_le_izar izar)

-- The premises on the shape of the registry stay, so existing readers keep their arguments.
set_option linter.unusedVariables false in
/-- From PQ, the pending deposits never raise the effective balances plus the queue. -/
theorem processPendingDepositsPq_effectiveSupply_le {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state) (capped : EffectiveBalancesCapped state) :
    effectiveBalanceSum after + pendingDepositSum after ≤
      effectiveBalanceSum state + pendingDepositSum state := by
  rw [processPendingDepositsAtFork_of_pq _ _ _ _ pq] at computed
  refine processPendingDepositsIzar_sum_le effectiveBalanceSum (fun _ => True)
    (fun added _ => ⟨trivial, ?_⟩) (fun _ _ => rfl) computed trivial
  unfold effectiveBalanceSum
  rw [addValidatorToRegistry_validators_eq_push added, Array.toList_push, List.map_append,
    List.sum_append_nat]
  refine Nat.add_le_add_left ?_ _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le _ _ _)

end EthLib.Consensus
