import PqRing.EnterCoreControl
import EthLib.Consensus.Transition.ParentPayload

/-!
# Control: one PQ late registration writes an eligibility epoch (r582, r592)

A one-request control, kernel-checked.

A single late registration request moves a validator's (eligibility, activation) epochs.

They go from (0, 0) to (11, 0).

It is not a whole-block run and not a state reached from genesis.

It shows the write that the old "a block keeps every eligibility epoch" misses.

That old statement is `marksKept_processBlock`; `MarksKeptExcept` names the exception.

The write is spec b002504af, pq/beacon-chain.md:2658–2713.

There `validator.activation_eligibility_epoch = current_epoch + 1`.

The state is that of `PqRing.EnterCoreControl` on the minimal preset at slot 80 (epoch 10).

In it validator 2 is left unregistered: active since epoch 0, no exit, execution credentials.

The request registers validator 2, from its withdrawal address, with a fresh key.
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
