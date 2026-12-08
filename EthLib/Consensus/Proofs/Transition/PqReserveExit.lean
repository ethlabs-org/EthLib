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
