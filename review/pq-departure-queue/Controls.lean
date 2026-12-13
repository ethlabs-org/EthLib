module

public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Transition.PqDeposits

/-!
# Kernel controls for the departure-queue statements across PQ

Each control is arbitrary-state.

It evaluates one PQ rule on a constructed record or on constructed queue values.

None builds a run from genesis, so none is reached-run.

`upgradePqValidator` takes the upgrade epoch, the finalized epoch, the delay and registration.

The finalized epoch 0 does not matter for an unregistered validator.

The controls were written against an older signature and are in no build target.
-/

namespace EthLib.Consensus.PqDepartureControls

open Base

/-- An unslashed validator with the given credential byte, activation, exit and withdrawal. -/
def record (credential : UInt8) (activation exit withdrawable : Epoch) : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 credential, 32000000000, false, 0, activation,
    exit, withdrawable⟩

/-- Arbitrary-state (constructed record): the upgrade to PQ at epoch 10 lowers an assigned exit.

The exit 14 of an unregistered validator becomes 10.

The old exit is assigned, so the departure-charge rule records no charge for this change.

A charge recorded when the exit 14 was assigned keeps epoch 14, while the endpoint reads 10.

This refutes the equalities of three theorems on any run that crosses into PQ with this record:

- `Run.departure_charge_exit`;
- `Run.departure_charge_of_assigned`;
- `Run.departure_baseline`.

It also changes the registry, which two theorems claim the upgrades keep:

- `processUpgrades_validators_of_electra`;
- `processUpgrades_retained_data`. -/
theorem upgrade_lowers_assigned_exit :
    upgradePqValidator 10 0 4 false (record 2 0 14 14) = .ok (record 2 0 10 14) ∧
      (record 2 0 14 14).exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      record 2 0 10 14 ≠ record 2 0 14 14 :=
  ⟨rfl, by decide, by decide⟩

/-- Arbitrary-state (constructed record): the upgrade to PQ at epoch 10 assigns exit 10.

The validator is active with BLS credentials, and the upgrade makes no call to the exit queue.

The departure-charge rule records a charge for it, with no churn spent.

Enough such validators exceed the per-epoch churn.

`departure_charges_le_window_electra_cap` charges that churn for the window. -/
theorem upgrade_assigns_exit_without_churn :
    upgradePqValidator 10 0 4 false (record 0 0 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH) =
        .ok (record 0 0 10 14) ∧
      (record 0 0 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH).exitEpoch = FAR_FUTURE_EPOCH ∧
      (record 0 0 10 14).exitEpoch ≠ FAR_FUTURE_EPOCH :=
  ⟨rfl, rfl, by decide⟩

/-- Arbitrary-state (constructed queue values): a PQ admission books consolidation churn.

`PqDeposits.moveToAttestingSet` books the consolidation queue.

It calls `computeConsolidationEpochAndUpdateChurn`, which writes the result of `churnQueue`.

Take an empty queue at epoch 10, with first epoch 15.

An amount of 32 at churn 100 moves the queue to epoch 15 with 68 left.

So an epoch with an admission changes the consolidation queue.

`advanceSlotAcross_consolidationQueue` claims that a slot keeps that queue.

The rate it reads is not a consolidation site.

So the `rates` premise of `queueCarry_le_of_tail` does not bound it. -/
theorem admission_moves_consolidation_queue :
    churnQueue 10 15 100 0 32 = .ok (15, 68) ∧ ((15, 68) : Epoch × Gwei) ≠ (10, 0) :=
  ⟨rfl, by decide⟩

#print axioms upgrade_lowers_assigned_exit
#print axioms upgrade_assigns_exit_without_churn
#print axioms admission_moves_consolidation_queue

end EthLib.Consensus.PqDepartureControls
