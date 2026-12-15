import PqRing.EnterCoreControl
import EthLib.Consensus.Proofs.CoreDisplacementOrder

/-!
# Control: a ranked core update displaces its last-ranked non-target member

Controls for pq-orbit-swarm task 410.

They check the order of `compute_core_indices_and_update_churn` (pq-orbit 5f07d0fe8).

**The real update.** `state` is a constructed PQ state on the minimal preset, with two core seats.

It is not a run from genesis.

Its core for epoch 11 is `[0, 1]`, with 32 and 2048 ETH.

Validator 2, with 64 ETH, is a candidate outside it.

The update for epoch 12 is ranked: there is no leak.

Its target is `[1, 2]`, and it displaces exactly validator 0, the last-ranked retained member.

It admits validator 2, which outranks it.

The kernel does not reduce the rank's seeded hash in reasonable time.

So an executable check runs the update in compiled code at every `lake build PqRing`.

That check is a regression test, not a kernel witness.

**The separators.** A list model of the walk at the rank level.

Its ranks are natural numbers, smaller first.

The model's correct walk meets properties 1 to 5 of `CoreDisplacementOrder.lean`.

It does so on each instance below.

Each property fails on a plausible wrong walk, checked by `decide`:
- popping the best-ranked staying member breaks 1, 2 and 3;
- never displacing breaks 4;
- admitting exiting candidates breaks 5.
-/

namespace EthLib.Consensus.CoreDisplacementOrderControl

open Base Uint64

/-! ## The real update -/

/-- A configuration with two core seats. -/
def config : Config := { Config.minimal with CORE_SIZE := 2 }

/-- A PQ state in epoch 11 whose core for epoch 11 is `[0, 1]`, with 32 and 2048 ETH.

Validator 2, with 64 ETH, is a candidate outside it, and 2048 ETH of entry credit is carried. -/
def state : BeaconState Preset.minimal .pq := { Ring.EnterCoreControl.s0 with
  slot := 88
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  attestingSets := fun _ => Vector.replicate _ ⟨11, ⟨#[0, 1], by decide⟩, ⟨#[], by decide⟩, 0⟩
  coreEntryBalance := fun _ => 2048000000000 }

/-! The executable check, not a kernel witness: compiled code runs the update.

It reads the candidates, the leak flag, the retained core, the target and the new core.

`#guard_msgs` fails the build unless the update is ranked, keeps 1, displaces 0 and admits 2. -/

/-- info: Except.ok ([0, 1, 2], false, [0, 1], [1, 2], [1, 2]) -/
#guard_msgs in
#eval (do
  let candidates ← getAttestingCandidates state 12
  let leak ← inInactivityLeak state
  let (_, core) ← computeCoreIndicesFrom config state (by decide) 12 candidates
  let retained ← coreRetained state (by decide) 12
  let target ← coreTarget config state (by decide) 12 candidates
  return (candidates, leak, retained, target, core) : Except AccessorError _)

/-! ## The list model and its wrong walks -/

/-- How a model walk can go wrong. -/
structure Faults where
  /-- Pop the best-ranked staying member, not the last-ranked. -/
  popBest : Bool := false
  /-- Never displace: every entrant takes a seat. -/
  noDisplace : Bool := false
  /-- Admit candidates that are exiting. -/
  keepExiting : Bool := false

/-- The model walk: each entrant enters, displacing a staying member once `seats` are full. -/
def walk (faults : Faults) (seats : Nat) : List Nat → List Nat → List Nat → List Nat × List Nat
  | staying, admitted, [] => (staying, admitted)
  | staying, admitted, e :: rest =>
    if !faults.noDisplace && seats ≤ staying.length + admitted.length then
      walk faults seats (if faults.popBest then staying.tail else staying.dropLast)
        (admitted ++ [e]) rest
    else walk faults seats staying (admitted ++ [e]) rest

/-- The model update: the retained core and the candidates, each with an exiting flag.

It returns the target, the staying members and the admitted entrants. -/
def update (faults : Faults) (seats : Nat) (retained : List Nat)
    (candidates : List (Nat × Bool)) : List Nat × List Nat × List Nat :=
  let eligible := retained ++ ((candidates.filter fun c => faults.keepExiting || !c.2).map
    (·.1)).filter (· ∉ retained)
  let target := (eligible.insertionSort (· ≤ ·)).take seats
  let entrants := target.filter (· ∉ retained)
  let (staying, admitted) := walk faults seats (retained.insertionSort (· ≤ ·)) [] entrants
  (target, staying, admitted)

/-- A model weight: the better the rank, the heavier. -/
def weight (x : Nat) : Nat := 100 - x

/-- Properties 1 to 5 on one model update, as booleans. -/
def holds (faults : Faults) (seats : Nat) (retained : List Nat)
    (candidates : List (Nat × Bool)) : Bool × Bool × Bool × Bool × Bool :=
  let (target, staying, admitted) := update faults seats retained candidates
  let core := staying ++ admitted
  let displaced := retained.filter (· ∉ core)
  let entrants := target.filter (· ∉ retained)
  -- 1. No displaced member is in the target.
  (displaced.all (· ∉ target),
  -- 2. Each admitted entrant ranks before each displaced member.
  admitted.all (fun a => displaced.all (a < ·)),
  -- 3. The new core weighs at least the retained core.
  decide ((retained.map weight).sum ≤ (core.map weight).sum),
  -- 4. When every entrant is admitted, the new core is the target as a set.
  !(entrants.all (· ∈ admitted)) || (core.all (· ∈ target) && target.all (· ∈ core)),
  -- 5. No admitted entrant is exiting.
  admitted.all fun a => !(candidates.any fun c => c.1 == a && c.2))

/-- The correct walk meets all five properties on each instance, with two seats and three. -/
theorem correct_holds :
    holds {} 2 [0, 3] [(1, false)] = (true, true, true, true, true) ∧
    holds {} 2 [3, 1] [(0, false), (2, false)] = (true, true, true, true, true) ∧
    holds {} 2 [2, 3] [(0, false), (1, false)] = (true, true, true, true, true) ∧
    holds {} 2 [1] [(0, true)] = (true, true, true, true, true) ∧
    holds {} 3 [4, 2, 0] [(1, false), (3, true), (5, false)] = (true, true, true, true, true) := by
  decide

/-- Popping the best-ranked staying member displaces a target member that outranks the entrant.

It also lowers the core's weight. -/
theorem popBest_fails :
    (holds { popBest := true } 2 [0, 3] [(1, false)]).1 = false ∧
    (holds { popBest := true } 2 [0, 3] [(1, false)]).2.1 = false ∧
    (holds { popBest := true } 2 [0, 3] [(1, false)]).2.2.1 = false := by
  decide

/-- Never displacing keeps a non-target member beside every admitted entrant. -/
theorem noDisplace_fails :
    (holds { noDisplace := true } 2 [2, 3] [(0, false), (1, false)]).2.2.2.1 = false := by
  decide

/-- Admitting exiting candidates admits one. -/
theorem keepExiting_fails : (holds { keepExiting := true } 2 [1] [(0, true)]).2.2.2.2 = false := by
  decide

end EthLib.Consensus.CoreDisplacementOrderControl
