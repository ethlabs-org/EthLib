module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.Requests

/-!
# Proofs: an exit and a consolidation keep the PQ registrations of validators

From Heze a validator keeps its PQ registrations when it starts to exit or becomes the source of
a pending consolidation (ethereum/consensus-specs PR 6037, at ethlabs-org/consensus-specs
`45f5866cb`).

`initiateValidatorExit_validatorPqRegistrations`, in `Proofs/Mutators.lean`, states this for an
exit, and `queueConsolidation_validatorPqRegistrations` for a consolidation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- The consolidation queue keeps the PQ registrations of validators. -/
theorem computeConsolidationEpochAndUpdateChurn_validatorPqRegistrations
    {electra : .pectra ≤ fork} {balance : Gwei} {queued : BeaconState preset fork × Epoch}
    (computed : computeConsolidationEpochAndUpdateChurn config state electra balance =
      .ok queued) :
    queued.1.validatorPqRegistrations = state.validatorPqRegistrations := by
  unfold computeConsolidationEpochAndUpdateChurn at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals (cases computed <;> rfl)

/-- From Heze, the source of a consolidation keeps its PQ registrations. -/
theorem queueConsolidation_validatorPqRegistrations {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations := by
  -- A step lifted into the errors of the transition succeeds with the value of the step.
  have lifted : ∀ {α : Type} {result : Except AccessorError α} {value : α},
      liftAccessor result = .ok value → result = .ok value := by
    intro _ result _ ok
    cases result <;> simp_all [liftAccessor, Except.mapError]
  simp only [queueConsolidation, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨queued, churned, _, _, written, set, _, _, rfl⟩ := computed
  -- The final state is the written one with the consolidation queued.
  change written.validatorPqRegistrations = _
  rw [setValidator_validatorPqRegistrations (lifted set),
    computeConsolidationEpochAndUpdateChurn_validatorPqRegistrations (lifted churned)]

end EthLib.Consensus
