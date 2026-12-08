module

public import EthLib.Consensus.Proofs.BeaconApi.Registries
public import EthLib.Consensus.Proofs.BeaconApi.Validators
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots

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

/-- On a state of a run from a genesis, a validator has exactly one status.

It holds at every epoch and for every balance.

The genesis is built from deposits.

From PQ an exit outside the queue may come before the activation, which the premise excludes. -/
theorem validatorStatus_unique_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) {validator : Validator}
    (member : validator ∈ x.state.validators.data)
    (pqOrder : .pq ≤ x.fork ∧ PqUnqueuedExit config validator →
      validator.activationEpoch ≤ validator.exitEpoch)
    (balance : Gwei) (epoch : Epoch) (status : ValidatorStatus) :
    status.Holds validator balance epoch ↔ validatorStatus validator balance epoch = status :=
  -- A queued exit comes after the activation; the premise covers the other exits.
  validatorStatus_unique ((run.activationExitOrder genesis validator member).elim id pqOrder)
    -- Every valid block keeps each exit no later than its withdrawable epoch.
    ((run.invariant genesis.invariant).exitsOrdered validator member) status

/-- On a state of a run from a genesis, an entry of the validators answer has one status.

It is the only status whose condition holds at the current epoch.

The genesis is built from deposits.

From PQ an exit outside the queue may come before the activation, which the premise excludes. -/
theorem stateValidators_status_unique_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    {ids : List ValidatorId} {filter : StatusFilter} {entry : ValidatorResponse}
    (answered : entry ∈ stateValidators x.state ids filter)
    (pqOrder : .pq ≤ x.fork ∧ PqUnqueuedExit config entry.validator →
      entry.validator.activationEpoch ≤ entry.validator.exitEpoch)
    (status : ValidatorStatus) :
    status.Holds entry.validator entry.balance (getCurrentEpoch x.state) ↔
      entry.status = status := by
  obtain ⟨-, found, -, current, -⟩ := stateValidators_mem.mp answered
  rw [current]
  exact validatorStatus_unique_of_run genesis run (Array.mem_of_getElem? found) pqOrder _ _ status

/-- From PQ, an exit outside the queue can come before the activation, and two statuses hold.

The witness exits at epoch 5 with its activation at the far future epoch. -/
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
