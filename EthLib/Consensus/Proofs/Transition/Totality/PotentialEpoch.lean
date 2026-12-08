module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialEpochSteps
public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: an epoch raises the supply potential by at most its issuance

The epoch transition raises the supply potential only through the rewards and, from PQ, the
reserve rewards.

The rewards are at most the issuance, which bounds the rise of the supply too.

The reserve rewards are at most the reserve issuance: the reserve of the previous epoch, in whole
increments, times the base reward per increment of the curve that reads the active set and the
reserve together, times 54/64.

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

/-- An epoch raises the supply potential without the slashed balances by at most the issuance and
the reserve issuance.

The bound is the issuance before Altair of the budget, which is the larger one.

From PQ the reserve issuance pays the reserve of the previous epoch at the rate of the curve.

Before PQ the reserve rewards credit nothing, and the reserve issuance only loosens the bound.

It assumes the signers of the previous epoch hold at most the total active balance.

The potential after it is read at the next epoch. -/
theorem processEpoch_supplyPotential_le {config : Config} {checks : SignatureChecks}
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
    -- The signers of the previous epoch hold at most the total active balance.
    (signers : SignersWithinActive state)
    -- The curve of the base reward and its reward per increment.
    {curve perIncrement : Gwei} (curved : getBaseRewardTotal config state = .ok curve)
    (per : getBaseRewardPerIncrement preset curve = .ok perIncrement)
    (computed : processEpoch config checks state = .ok after) :
    supplyPotential after ((getCurrentEpoch state).toNat + 1) + slashedBalanceSum state ≤
      supplyPotential state (getCurrentEpoch state).toNat + slashedBalanceSum after +
        preset.epochIssuanceBeforeAltair budget +
        preset.reserveIssuance
          (reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state))
          perIncrement.toNat := by
  obtain ⟨rewarded, reserved, head, reservedOk, tail⟩ := processEpoch_cut .reserveRewards computed
  have edge := action_cases.mp reservedOk
  -- The rewards raise the potential without the slashed balances by at most the issuance.
  have raised : sharedPotential rewarded ((getCurrentEpoch state).toNat + 1) ≤
      sharedPotential state ((getCurrentEpoch state).toNat + 1) +
        preset.epochIssuanceBeforeAltair budget :=
    measure_le_of_head_of_signers (deltasRaise_shared _) (readsSupply_shared _) within increment
      perIncrement summed budgeted sized resolved signers head
  -- The reserve rewards raise it by at most the balances they credit.
  have reserveShared := sharedPotential_reserveRewards
    (epoch := (getCurrentEpoch state).toNat + 1) edge
  -- Those credits are at most the reserve issuance.
  have credits : balanceSum reserved ≤ balanceSum rewarded + preset.reserveIssuance
      (reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state))
      perIncrement.toNat := by
    by_cases altair : Fork.altair ≤ fork
    · obtain ⟨total, active, _, -⟩ := getTotalActiveBalance_exists_ok within summed
      exact le_add_reserveIssuance (reserveRewards_balanceSum_le_of_head altair within active
        (signers total active).2 curved per head edge).2.2
    · -- Before Altair the reserve rewards keep the state.
      simp only [Edge] at edge
      split at edge
      · exact absurd (Nat.le_trans (by decide) ‹Fork.pq ≤ fork›) altair
      · subst edge
        exact Nat.le_add_right _ _
  -- The other steps do not raise it, read at the next epoch.
  have shape := (EpochShape.head head
    (⟨consolidations, matched, rfl⟩ : EpochShape config (getCurrentEpoch state) state)).of_edge
      edge nofun
  have lowered := sharedPotential_tail shape (Nat.le_refl _) tail
  -- The shares do not grow with the epoch.
  have anti := supplyPotential_anti state (Nat.le_add_right (getCurrentEpoch state).toNat 1)
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at anti
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared]
  omega

/-- An epoch raises the supply potential by at most the issuance and the reserve issuance, under
the same assumptions. -/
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
    -- The signers of the previous epoch hold at most the total active balance.
    (signers : SignersWithinActive state)
    -- The curve of the base reward and its reward per increment.
    {curve perIncrement : Gwei} (curved : getBaseRewardTotal config state = .ok curve)
    (per : getBaseRewardPerIncrement preset curve = .ok perIncrement)
    (computed : processEpoch config checks state = .ok after) :
    supplyPotential after ((getCurrentEpoch state).toNat + 1) ≤
      supplyPotential state (getCurrentEpoch state).toNat +
        preset.epochIssuanceBeforeAltair budget +
        preset.reserveIssuance
          (reserveEffectiveSum config.PQ_FORK_EPOCH state (getPreviousEpoch state))
          perIncrement.toNat := by
  have bound := processEpoch_supplyPotential_le within increment perIncrement summed budgeted
    matched consolidations sized resolved signers curved per computed
  -- The epoch does not raise the slashed balances.
  have slashed := processEpoch_slashedBalanceSum_le computed
  omega

end EthLib.Consensus
