module

public import EthLib.Consensus.Transition.PqDeposits
import EthLib.Consensus.Proofs.Mutators

/-!
# Proofs: the fast exit of a reserve validator

The fast exit of PQ writes one validator, so the frames of the exit requests need no epoch proofs.
-/

public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

variable {preset : Preset} {fork : Fork} {s t : BeaconState preset fork} {index : ValidatorIndex}
  {forkEpoch : Epoch}

/-- The fast exit writes the same next epoch in both fields and changes nothing else. -/
theorem initiateReserveExit_success
    (step : initiateReserveExit forkEpoch s index = .ok (t, true)) :
    ∃ v next, getValidator s index = .ok v ∧ addChecked (getCurrentEpoch s) 1 = .ok next ∧
      s.setValidator index { v with exitEpoch := next, withdrawableEpoch := next } = .ok t := by
  unfold initiateReserveExit at step
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  dsimp only at step
  split at step
  · simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at step
    obtain ⟨next, nextOk, _, set, rfl, _⟩ := step
    exact ⟨v, next, found, nextOk, set⟩
  · cases step

end EthLib.Consensus.PqDeposits

namespace EthLib.Consensus

/-- At `epoch`, a PQ reserve exit took this validator from `old` to `new`.

The validator was never activated, and it exits and can withdraw at the next epoch.

The next epoch is counted in `Nat`, so it does not wrap near the far future epoch. -/
@[expose] def ReserveExitWrote (epoch : Epoch) (old new : Validator) : Prop :=
  old.activationEpoch = FAR_FUTURE_EPOCH ∧ new.activationEpoch = FAR_FUTURE_EPOCH ∧
    new.exitEpoch.toNat = epoch.toNat + 1 ∧ new.withdrawableEpoch.toNat = epoch.toNat + 1

/-- A reserve exit followed by a step that keeps the three epochs of the validator.

A validated block operation keeps them: its guards admit no slashing or exit of a validator that
was never activated. The equalities come from that frame, not from a lifecycle relation alone. -/
theorem ReserveExitWrote.then {epoch : Epoch} {old middle new : Validator}
    (wrote : ReserveExitWrote epoch old middle)
    (activation : new.activationEpoch = middle.activationEpoch)
    (exit : new.exitEpoch = middle.exitEpoch)
    (withdrawable : new.withdrawableEpoch = middle.withdrawableEpoch) :
    ReserveExitWrote epoch old new := by
  obtain ⟨far, unassigned, exited, withdrawn⟩ := wrote
  exact ⟨far, activation.trans unassigned, exit ▸ exited, withdrawable ▸ withdrawn⟩

/-- A step that keeps the activation epoch, followed by a reserve exit. -/
theorem ReserveExitWrote.after {epoch : Epoch} {old middle new : Validator}
    (activation : middle.activationEpoch = old.activationEpoch)
    (wrote : ReserveExitWrote epoch middle new) : ReserveExitWrote epoch old new := by
  obtain ⟨far, unassigned, exited, withdrawn⟩ := wrote
  exact ⟨activation ▸ far, unassigned, exited, withdrawn⟩

end EthLib.Consensus
