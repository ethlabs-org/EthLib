module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: from PQ, an exit lands after the fixed epoch of the step that sets it

A step's fixed epoch is its current epoch plus `MAX_SEED_LOOKAHEAD`.

On a run from PQ, an exit that a step sets lands after that epoch, or its validator is unactivated.

`ChainStep.exitEpoch_late_of_pq` proves it for one step.

A validator that a step appends with an exit has a late exit, or one at or before its activation.

Exits, slashings and ejections set an exit through `initiateValidatorExit`.

The consolidation queue and a legacy deposit, which exits at once, also set one.

The validator of a legacy deposit has no activation.

The upgrade to PQ lowers exits to its epoch, but it is not a step of a run from PQ.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, an exit that a step of a run sets lands after the step's fixed epoch.**

Take a step of a run from PQ that sets the exit of a validator.

The exit is at least the step's current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

Otherwise the validator had no activation before the step. -/
theorem Run.exitEpoch_late_of_pq {x y u z : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {step : Step config checks u z}
    (member : run.Contains step) {i : Nat} {v w : Validator}
    (before : u.state.validators.data[i]? = some v)
    (later : z.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch u.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        w.exitEpoch.toNat ∨
      v.activationEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨pre, -, -⟩ := run.contains_split step member
  exact step.chainStep.exitEpoch_late_of_pq (Nat.le_trans pq (fork_le_of_chainSteps
    pre.chainSteps)) before later unset set

/-- **From PQ, a validator that a step of a run appends with an exit is late or never active.**

Take a step of a run from PQ that appends a validator whose exit is set.

The exit is at least the step's current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

Otherwise the exit is at or before the activation, so the validator is active in no epoch. -/
theorem Run.exitEpoch_late_of_pq_appended {x y u z : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {step : Step config checks u z}
    (member : run.Contains step) {i : Nat} {w : Validator}
    (appended : u.state.validators.data.size ≤ i)
    (later : z.state.validators.data[i]? = some w) (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch u.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        w.exitEpoch.toNat ∨
      w.exitEpoch ≤ w.activationEpoch := by
  obtain ⟨pre, -, -⟩ := run.contains_split step member
  exact step.chainStep.exitEpoch_late_of_pq_appended (Nat.le_trans pq (fork_le_of_chainSteps
    pre.chainSteps)) appended later set

end EthLib.Consensus
