module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialEpochSteps
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: an epoch raises the supply potential by at most its issuance

The epoch transition raises the supply potential only through the rewards.

Before PQ the rewards are at most the issuance, which bounds the rise of the supply too.

From PQ a bound of the issuance plus `extra` is an open assumption.

`extra` is there because the orbit rewards can add to the issuance.

The bound holds for any state that meets its premises, not only for states reached from genesis.

The other steps move amounts within the potential, or out of it.

- A pending deposit moves its amount from the queue to a balance.
- A pending consolidation moves a balance from its source to its target.
  - Its source has an exit and is withdrawable at the next epoch.
  - So the share of its source is its balance there.
- An update of an effective balance sets it to at most the balance, or lowers it.
- The penalties only lower the balances of slashed validators, which have no share.

The reset of the slashings lowers the potential, and the bound keeps that fall on its right side.

The potential after the epoch is read at the next epoch, where the slot of the state lands.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- An epoch raises the supply potential without the slashed balances by at most a sum.

The sum is the issuance before Altair of the budget, which is the larger one, plus `extra`.

Before PQ it assumes the signers of the previous epoch hold at most the total active balance.

From PQ the rise of the rewards is an open assumption, `pqRewards`:

the orbit rewards can add to the issuance.

The count-form bound closes it only with an orbit-aware budget.

The potential after it is read at the next epoch. -/
theorem processEpoch_supplyPotential_le {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    {budget extra : Nat} (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum of the effective balances fits in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must be at least one increment and at least the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- The sources of the pending consolidations keep their invariant.
    (consolidations : PendingConsolidationInvariant config state)
    -- The participation lists must match the registry.
    --
    -- The pending attestations must resolve.
    (sized : ParticipationMatches state) (resolved : PendingResolved state)
    -- Before PQ the signers of the previous epoch hold at most the total active balance.
    (signers : fork < .pq → SignersWithinActive state)
    -- Open assumption: from PQ the rewards raise the potential by at most a sum.
    --
    -- The sum is the issuance of the budget plus `extra`.
    --
    -- Together, the budget's issuance and `extra` cover a sum (`PqIssuanceFits`).
    --
    -- That sum is the slack issuance plus the smaller orbit bound.
    (pqRewards : .pq ≤ fork → ∀ rewarded,
      EpochTrace (action config checks) [.justification, .inactivity, .rewards] state rewarded →
        sharedPotential rewarded ((getCurrentEpoch state).toNat + 1) ≤
          sharedPotential state ((getCurrentEpoch state).toNat + 1) +
            preset.epochIssuanceBeforeAltair budget + extra)
    (computed : processEpoch config checks state = .ok after) :
    supplyPotential after ((getCurrentEpoch state).toNat + 1) + slashedBalanceSum state ≤
      supplyPotential state (getCurrentEpoch state).toNat + slashedBalanceSum after +
        preset.epochIssuanceBeforeAltair budget + extra := by
  obtain ⟨scored, rewarded, before, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  have head : EpochTrace (action config checks) [.justification, .inactivity, .rewards] state
      rewarded := EpochTrace.append_iff.mpr ⟨scored, before, .cons rewardedOk .nil⟩
  -- The rewards raise the potential without the slashed balances by at most a sum.
  --
  -- The sum is the issuance plus `extra`.
  have raised : sharedPotential rewarded ((getCurrentEpoch state).toNat + 1) ≤
      sharedPotential state ((getCurrentEpoch state).toNat + 1) +
        preset.epochIssuanceBeforeAltair budget + extra := by
    by_cases early : fork < .pq
    · exact (measure_le_of_head_of_signers (deltasRaise_shared _) (readsSupply_shared _) within
        early increment perIncrement summed budgeted sized resolved (signers early) head).trans
          (Nat.le_add_right _ _)
    · exact pqRewards (Nat.le_of_not_lt early) rewarded head
  -- The other steps do not raise it, read at the next epoch.
  have shape := EpochShape.head head
    (⟨consolidations, matched, rfl⟩ : EpochShape config (getCurrentEpoch state) state)
  have lowered := sharedPotential_tail shape (Nat.le_refl _) tail
  -- The shares do not grow with the epoch.
  have anti := supplyPotential_anti state (Nat.le_add_right (getCurrentEpoch state).toNat 1)
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at anti
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared]
  omega

/-- An epoch raises the supply potential by at most the issuance, under the same assumptions. -/
theorem processEpoch_supplyPotential_le_issuance {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    {budget : Nat} (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum of the effective balances fits in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must be at least one increment and at least the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- The sources of the pending consolidations keep their invariant.
    (consolidations : PendingConsolidationInvariant config state)
    -- The participation lists must match the registry.
    --
    -- The pending attestations must resolve.
    (sized : ParticipationMatches state) (resolved : PendingResolved state)
    -- Before PQ the signers of the previous epoch hold at most the total active balance.
    (signers : fork < .pq → SignersWithinActive state)
    -- Open assumption: from PQ the rewards raise the potential by at most the issuance.
    (pqRewards : .pq ≤ fork → ∀ rewarded,
      EpochTrace (action config checks) [.justification, .inactivity, .rewards] state rewarded →
        sharedPotential rewarded ((getCurrentEpoch state).toNat + 1) ≤
          sharedPotential state ((getCurrentEpoch state).toNat + 1) +
            preset.epochIssuanceBeforeAltair budget)
    (computed : processEpoch config checks state = .ok after) :
    supplyPotential after ((getCurrentEpoch state).toNat + 1) ≤
      supplyPotential state (getCurrentEpoch state).toNat +
        preset.epochIssuanceBeforeAltair budget := by
  have bound := processEpoch_supplyPotential_le (extra := 0) within increment perIncrement summed
    budgeted matched consolidations sized resolved signers pqRewards computed
  -- The epoch does not raise the slashed balances.
  have slashed := processEpoch_slashedBalanceSum_le computed
  omega

end EthLib.Consensus
