import PqRing.EnterCoreControl
import EthLib.Consensus.Transition.ParentPayload

/-!
# Control: a PQ late registration writes an eligibility epoch (r582, r592)

Kernel-checked counterexample to "a block keeps every eligibility epoch" from PQ, the old
`marksKept_processBlock`. It is why the readers state `MarksKeptExcept` (spec b002504af,
pq/beacon-chain.md:2658–2713: `validator.activation_eligibility_epoch = current_epoch + 1`).

One constructed PQ state on the minimal preset, not a run from genesis: the state of
`PqRing.EnterCoreControl` at slot 80 (epoch 10), with validator 2 (active since epoch 0, no exit,
execution credentials) left unregistered. A late registration of validator 2 with a fresh key
moves its eligibility epoch from 0 to 11, the epoch after the current one, and keeps its
activation epoch 0. That is the exception `MarksKeptExcept 10` names.
-/

namespace EthLib.Consensus.LateRegistrationMarksControl

open Base Ring.EnterCoreControl

/-- `s0` with only validators 0 and 1 registered. -/
def unregistered : BeaconState Preset.minimal .pq :=
  { s0 with validatorPqRegistrations := fun _ =>
      ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩]⟩ }

/-- A late registration of validator 2, from its withdrawal address, with a fresh key. -/
def request : ValidatorPQRegistrationRequest where
  sourceAddress := Vector.replicate 20 2
  validatorPubkey := ⟨Vector.replicate 48 9⟩
  pqData := Vector.replicate 64 6

/-- Before: validator 2 has eligibility epoch 0 and activation epoch 0. -/
theorem before_marks :
    unregistered.validators.data[2]?.map
        (fun v => (v.activationEligibilityEpoch, v.activationEpoch)) = some (0, 0) := by
  decide +kernel

/-- After the late registration: eligibility epoch 11, activation epoch 0. -/
theorem lateRegistration_writes_eligibility :
    (processValidatorPqRegistrationRequestPq unregistered (by decide) request).toOption.map
        (fun t => t.validators.data[2]?.map
          (fun v => (v.activationEligibilityEpoch, v.activationEpoch))) =
      some (some (11, 0)) := by
  decide +kernel

end EthLib.Consensus.LateRegistrationMarksControl
