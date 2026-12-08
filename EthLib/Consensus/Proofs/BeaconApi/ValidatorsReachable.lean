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

/-- On a state of a run from a genesis, a validator whose exit was queued has exactly one status.

It holds at every epoch and for every balance.

The genesis is built from deposits, and the withdrawal delays fit the upgrade to PQ.

From PQ a validator may exit outside the queue, and then two statuses can hold. -/
theorem validatorStatus_unique_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (fits : config.UpgradeDelayFits) {validator : Validator}
    (member : validator ∈ x.state.validators.data)
    (queued : ¬(.pq ≤ x.fork ∧ PqUnqueuedExit config validator)) (balance : Gwei)
    (epoch : Epoch) (status : ValidatorStatus) :
    status.Holds validator balance epoch ↔ validatorStatus validator balance epoch = status :=
  validatorStatus_unique ((run.activationExitOrder genesis validator member).resolve_right queued)
    ((run.exitWithdrawableOrder genesis fits validator member).resolve_right queued) status

/-- On a state of a run from a genesis, an entry whose exit was queued has one status.

It is the only status whose condition holds at the current epoch.

The genesis is built from deposits, and the withdrawal delays fit the upgrade to PQ. -/
theorem stateValidators_status_unique_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (fits : config.UpgradeDelayFits) {ids : List ValidatorId} {filter : StatusFilter}
    {entry : ValidatorResponse} (answered : entry ∈ stateValidators x.state ids filter)
    (queued : ¬(.pq ≤ x.fork ∧ PqUnqueuedExit config entry.validator))
    (status : ValidatorStatus) :
    status.Holds entry.validator entry.balance (getCurrentEpoch x.state) ↔
      entry.status = status := by
  obtain ⟨-, found, -, current, -⟩ := stateValidators_mem.mp answered
  rw [current]
  exact validatorStatus_unique_of_run genesis run fits (Array.mem_of_getElem? found) queued _ _
    status

/-- From PQ, a validator with an exit outside the queue can have two statuses.

It is never activated but has an exit, so it is both queued and exited. -/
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
