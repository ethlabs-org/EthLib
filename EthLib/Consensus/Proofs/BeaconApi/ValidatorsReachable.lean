module

public import EthLib.Consensus.Proofs.BeaconApi.Registries
public import EthLib.Consensus.Proofs.BeaconApi.Validators
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder

/-!
# Proofs: one status per validator of a state that a run from genesis reaches

On such a state every validator activates no later than it exits.

It also exits no later than it can withdraw.

So the status of each validator is the only one whose condition holds.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Before PQ, on a state of a run from a genesis, each validator of the state has one status.

It holds at every epoch and for every balance.

The genesis is built from deposits.

From PQ an unactivated validator may exit outside the queue, before its activation epoch. -/
theorem validatorStatus_unique_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) (beforePq : x.fork < .pq)
    {validator : Validator} (member : validator ∈ x.state.validators.data) (balance : Gwei)
    (epoch : Epoch) (status : ValidatorStatus) :
    status.Holds validator balance epoch ↔ validatorStatus validator balance epoch = status :=
  -- Before PQ no exit is assigned outside the queue.
  validatorStatus_unique ((run.activationExitOrder genesis validator member).resolve_right
      fun pq => absurd pq.1 (Nat.not_le_of_lt beforePq))
    (run.exitWithdrawableOrder_of_lt_pq genesis beforePq validator member) status

/-- Before PQ, on a state of a run from a genesis, an entry of the validators answer has one status.

It is the only status whose condition holds at the current epoch.

The genesis is built from deposits. -/
theorem stateValidators_status_unique_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) (beforePq : x.fork < .pq)
    {ids : List ValidatorId} {filter : StatusFilter} {entry : ValidatorResponse}
    (answered : entry ∈ stateValidators x.state ids filter) (status : ValidatorStatus) :
    status.Holds entry.validator entry.balance (getCurrentEpoch x.state) ↔
      entry.status = status := by
  obtain ⟨-, found, -, current, -⟩ := stateValidators_mem.mp answered
  rw [current]
  exact validatorStatus_unique_of_run genesis run beforePq (Array.mem_of_getElem? found) _ _ status

/-- From PQ, a validator with an exit outside the queue can have two statuses.

It is never activated, and exits at the PQ fork epoch, so it is both queued and exited. -/
theorem validatorStatus_pqUnqueuedExit_overlap (config : Config) :
    ∃ (validator : Validator) (epoch : Epoch), PqUnqueuedExit config validator ∧
      ValidatorStatus.pendingQueued.Holds validator 32 epoch ∧
        ValidatorStatus.exitedUnslashed.Holds validator 32 epoch := by
  refine ⟨Validator.mk default default 0 false 9 FAR_FUTURE_EPOCH 5 300, 7, .inl rfl, ?_, ?_⟩
  · simp only [ValidatorStatus.Holds, FAR_FUTURE_EPOCH]
    decide
  · simp only [ValidatorStatus.Holds]
    decide

end EthLib.Consensus.BeaconApi
