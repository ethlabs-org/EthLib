module

public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits

/-!
# Proofs: the PQ pending deposits of an epoch succeed under bounds

From PQ the epoch step reads the queue of pending deposits with the one `applyPendingDeposit`.

The step succeeds under the bounds of the Electra step.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- From PQ, the pending deposits of an epoch succeed under the bounds of the Electra step.

From b002504af a deposit books no consolidation churn, so the cursor needs no reserve.

Afterwards the registry stays within its limit and keeps its shape and its caps. -/
theorem processPendingDepositsPq_total (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    -- The churn quotient of deposits must not be 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    -- The increment must not be 0.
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
    -- A new validator that the deposit does not register exits at once.
    --
    -- Its withdrawable epoch must then fit in 64 bits.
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
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  -- From PQ the stage is the pass over the queue with the one `applyPendingDeposit`.
  obtain ⟨after, computed, loaded', matched', -, -, consolidations, -, sized', scored', -,
    capped'⟩ := processPendingDeposits_total config checks state electra
      (by simp only [gloas, ↓reduceIte]; exact quotient) increment loaded matched sized scored
      capped (by omega) (by omega) churned fits finalized active held (fun _ => exitRoom)
  have frame := mutatorEpochFrameLaws.toEpochFrameBaseLaws.processPendingDepositsAtFork
    (electra := electra) computed
  exact ⟨after, computed, loaded', matched', sized', scored', capped', frame,
    funext fun _ => consolidations⟩

/-- From Altair, deposits applied in order raise the effective balances by at most their amounts.
-/
private theorem foldlM_applyPendingDeposit_effectiveBalanceSum_le {config : Config}
    {checks : SignatureChecks} (altair : .altair ≤ fork) :
    ∀ {deposits : List PendingDeposit} {s t : BeaconState preset fork},
      deposits.foldlM (fun s => applyPendingDeposit config checks s) s = .ok t →
      BalancesMatch s → ParticipationMatches s → InactivityScoresMatch s →
      EffectiveBalancesCapped s →
      effectiveBalanceSum t ≤ effectiveBalanceSum s + (deposits.map (·.amount.toNat)).sum
  | [], _, _, computed, _, _, _, _ => by cases computed; simp
  | d :: rest, s, t, computed, matched, sized, scored, capped => by
    rw [List.foldlM_cons] at computed
    obtain ⟨middle, step, folded⟩ := bind_ok_iff.mp computed
    obtain ⟨m, p, i, c, -, -, -, raised, -, -⟩ :=
      applyPendingDeposit_prefix_fields altair step matched sized scored capped
    have later := foldlM_applyPendingDeposit_effectiveBalanceSum_le altair folded m p i c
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
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have raised := foldlM_applyPendingDeposit_effectiveBalanceSum_le (Nat.le_trans (by decide) pq)
    run.applies matched sized scored capped
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change effectiveBalanceSum run.next + pendingDepositSum { run.next with
    pendingDeposits := fun _ => run.pending, depositBalanceToConsume := fun _ => run.carried } ≤ _
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte]
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

end EthLib.Consensus
