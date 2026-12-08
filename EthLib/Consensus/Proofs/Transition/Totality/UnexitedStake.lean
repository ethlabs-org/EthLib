module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Transition.UpgradePq

/-!
# Proofs: how far each step raises the stake that has not exited

The stake that has not exited at an epoch, `unexitedStake`, sums the effective balances of the
validators whose exit epoch is after that epoch.

A step raises it only where it raises an effective balance, adds a validator, or moves an exit
epoch past the epoch. This file bounds the rise of each step, as a measure on the states. It says
nothing about where the stake comes from.

- A step that keeps each effective balance and each assigned exit epoch does not raise it.
- The pending deposits raise it by at most the amounts of the deposits they apply.
- The update of the effective balances raises it by at most the rises of the effective balances of
  the validators that have not exited.
- The upgrade to PQ does not raise it, since it only lowers exit epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- The rises of the effective balances from one registry to another, at the same indices, over
the validators of the first whose exit epoch is after an epoch. -/
def effectiveRise {fork' : Fork} (state : BeaconState preset fork)
    (after : BeaconState preset fork') (epoch : Nat) : Nat :=
  (((state.validators.data.toList.zip after.validators.data.toList).filter
      fun pair => epoch < pair.1.exitEpoch.toNat).map
    fun pair => pair.2.effectiveBalance.toNat - pair.1.effectiveBalance.toNat).sum

/-- A step that keeps the size of the registry, each effective balance and each assigned exit epoch
does not raise the stake that has not exited at an epoch below `2^64 - 1`.

An exit epoch that was not assigned may become one; it then only removes stake. -/
theorem unexitedStake_le_of_finiteExit {fork' : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset fork'} (lifecycle : FiniteExitLifecycle state after)
    (size : after.validators.data.size = state.validators.data.size)
    (balances : ∀ (index : Nat) (validator later : Validator),
      state.validators.data[index]? = some validator →
        after.validators.data[index]? = some later →
          later.effectiveBalance = validator.effectiveBalance)
    {epoch : Nat} (room : epoch + 1 < 2 ^ 64) :
    unexitedStake after epoch ≤ unexitedStake state epoch := by
  sorry

/-- The pending deposits of an epoch raise the stake that has not exited by at most the amounts of
the deposits that they apply, which are some of the deposits of the queue, in order. -/
theorem unexitedStake_processPendingDepositsAtFork_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (epoch : Nat) :
    ∃ applied : List PendingDeposit, applied.Sublist (state.pendingDeposits electra).data.toList ∧
      unexitedStake after epoch ≤
        unexitedStake state epoch + (applied.map (·.amount.toNat)).sum := by
  sorry

/-- The update of the effective balances raises the stake that has not exited by at most the rises
of the effective balances of the validators that have not exited. -/
theorem unexitedStake_processEffectiveBalanceUpdates_le {state after : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates state = .ok after) (epoch : Nat) :
    unexitedStake after epoch ≤ unexitedStake state epoch + effectiveRise state after epoch := by
  sorry

/-- The upgrade to PQ does not raise the stake that has not exited. -/
theorem unexitedStake_upgradeToPq_le {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok post) (epoch : Nat) :
    unexitedStake post epoch ≤ unexitedStake pre epoch := by
  sorry

end EthLib.Consensus
