import KernelControls.LeakWitnessStates
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# The steps of the leaking-run witness, from checks the kernel reduces

The lemmas that turn a kernel check of one step into the equation of that step.

A step's result is checked with `stateEq`, which leaves out the state roots.

Each written-out state keeps its state roots as the term `processSlot` computes, so they agree.

- `ok_of_stateEq`: a checked step returns the written-out state.
- `advanceSlot_inside`, `advanceSlot_boundary`: one slot from its cached and epoch steps.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

/-- A step whose result agrees with `b` by `stateEq`, and on the state roots, returns `b`. -/
theorem ok_of_stateEq {r : Except TransitionError (BeaconState Preset.minimal .pq)}
    {b d : BeaconState Preset.minimal .pq} (checked : r.toOption.map (stateEq · b) = some true)
    (roots : b.stateRoots = (r.toOption.getD d).stateRoots) : r = .ok b := by
  cases r with
  | error => simp [Except.toOption] at checked
  | ok a =>
    simp only [Except.toOption, Option.map_some, Option.some.injEq, Option.getD_some]
      at checked roots
    rw [eq_of_stateEq checked roots.symm]

/-- A slot that ends no epoch: the cached state, at the next slot. -/
theorem advanceSlot_inside {s c : BeaconState Preset.minimal .pq} {next : Slot}
    (cachedOk : processSlot s = .ok c) (nextOk : addChecked s.slot 1 = .ok next)
    (inside : next % Preset.minimal.SLOTS_PER_EPOCH ≠ 0) :
    advanceSlot config .acceptAll s = .ok { c with slot := next } :=
  advanceSlot_eq_result ⟨next, nextOk, c, cachedOk, c, processEpochIfLastSlot_of_inside inside⟩

/-- A slot that ends an epoch: the cached state after the epoch transition, at the next slot. -/
theorem advanceSlot_boundary {s c e : BeaconState Preset.minimal .pq} {next : Slot}
    (cachedOk : processSlot s = .ok c) (epochOk : processEpoch config .acceptAll c = .ok e)
    (nextOk : addChecked s.slot 1 = .ok next)
    (boundary : next % Preset.minimal.SLOTS_PER_EPOCH = 0) :
    advanceSlot config .acceptAll s = .ok { e with slot := next } :=
  advanceSlot_eq_result
    ⟨next, nextOk, c, cachedOk, e, (processEpochIfLastSlot_of_boundary boundary).trans epochOk⟩

end EthLib.Consensus.LeakWitness
