module

public import EthLib.Consensus.Transition.PqDeposits
import EthLib.Consensus.Proofs.Mutators

/-!
# Proofs: the endpoint shape of a PQ reserve exit

The attester-record design has no reserve exit, so nothing writes this shape any more.

It stays until the readers of the shape move to that design.
-/

public section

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
