import KernelControls.LeakWitnessBlockSteps
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# The steps of the leaking-run witness keep the state roots

Each crossing and block stage of the witness keeps `stateRoots`, by the frame lemmas of the library.

So a module checks a step's result with `stateEq`, which leaves out the state roots.

The kernel then never compares a state root, and never hashes a whole state.

- `ok_of_stateEq_kept`: a checked step whose roots are kept returns the written-out state.
- One lemma for each frame stage of a block: the stage keeps the roots.
  The epoch transition and the operations use the library's lemmas.
  They are `processEpoch_stateRoots` and `processOperations_stateRoots`.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

/-- A step that keeps the state roots of `d`, checked by `stateEq` against `b`, returns `b`.

`b` must have the roots of `d`, as each written-out state after a crossing or a stage does. -/
theorem ok_of_stateEq_kept {r : Except TransitionError (BeaconState Preset.minimal .pq)}
    {b d : BeaconState Preset.minimal .pq} (checked : r.toOption.map (stateEq · b) = some true)
    (kept : ∀ a, r = .ok a → a.stateRoots = d.stateRoots) (roots : b.stateRoots = d.stateRoots) :
    r = .ok b := by
  cases r with
  | error => simp [Except.toOption] at checked
  | ok a =>
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at checked
    rw [eq_of_stateEq checked ((kept a rfl).trans roots.symm)]

/-- The parent payload step keeps the state roots. -/
theorem parentPayload_keeps {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processParentExecutionPayload config .acceptAll s gloasPq body = .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processParentExecutionPayload computed).stateRoots

/-- The header step keeps the state roots. -/
theorem blockHeader_keeps {s a : BeaconState Preset.minimal .pq}
    {blk : BeaconBlock Preset.minimal .pq} (computed : processBlockHeader s blk = .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processBlockHeader computed).stateRoots

/-- The execution step, the withdrawals and the bid, keeps the state roots. -/
theorem blockExecution_keeps {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processBlockExecution config .acceptAll (.constant true) s body bellatrixPq =
      .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processBlockExecution computed).stateRoots

/-- The RANDAO step keeps the state roots. -/
theorem randao_keeps {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processRandao config .acceptAll s body = .ok a) : a.stateRoots = s.stateRoots :=
  (frame_processRandao computed).stateRoots


/-! ## The latest block header, carried by lemmas -/

/-- A header of zeros, which a masked check puts in place of a state's latest header. -/
def zeroHeader : BeaconBlockHeader :=
  ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩

/-- A state with its latest header replaced by zeros, so a check never reads its body root. -/
def withoutHeader (s : BeaconState Preset.minimal .pq) : BeaconState Preset.minimal .pq :=
  { s with latestBlockHeader := zeroHeader }

/-- A state with the body root of its latest header replaced by zeros. -/
def withoutBodyRoot (s : BeaconState Preset.minimal .pq) : BeaconState Preset.minimal .pq :=
  { s with latestBlockHeader := { s.latestBlockHeader with bodyRoot := Vector.replicate 32 0 } }

/-- Two states equal but for their latest headers, with equal headers, are equal. -/
theorem eq_of_withoutHeader {a b : BeaconState Preset.minimal .pq}
    (same : withoutHeader a = withoutHeader b)
    (header : a.latestBlockHeader = b.latestBlockHeader) :
    a = b := by
  cases a
  cases b
  simp only [withoutHeader, BeaconState.mk.injEq] at same header ⊢
  exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1, header, same.2.2.2.2.2⟩

/-- A step that keeps the state roots and the latest header of `d` returns `b`.

The check is `stateEq` with the headers left out. -/
theorem ok_of_stateEq_withoutHeader {r : Except TransitionError (BeaconState Preset.minimal .pq)}
    {b d : BeaconState Preset.minimal .pq}
    (checked : r.toOption.map (fun a => stateEq (withoutHeader a) (withoutHeader b)) = some true)
    (rootsKept : ∀ a, r = .ok a → a.stateRoots = d.stateRoots)
    (headerKept : ∀ a, r = .ok a → a.latestBlockHeader = d.latestBlockHeader)
    (roots : b.stateRoots = d.stateRoots) (header : b.latestBlockHeader = d.latestBlockHeader) :
    r = .ok b := by
  cases r with
  | error => simp [Except.toOption] at checked
  | ok a =>
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at checked
    have same := eq_of_stateEq checked ((rootsKept a rfl).trans roots.symm)
    rw [eq_of_withoutHeader same ((headerKept a rfl).trans header.symm)]

/-- The execution step keeps the latest header. -/
theorem blockExecution_header {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processBlockExecution config .acceptAll (.constant true) s body bellatrixPq =
      .ok a) :
    a.latestBlockHeader = s.latestBlockHeader :=
  processBlockExecution_of_writes (fun s t => t.latestBlockHeader = s.latestBlockHeader) rfl
    (fun one two => two.trans one)
    (fun ok => (payloadInputs_processWithdrawals ok).latestBlockHeader) (fun _ _ => rfl) computed

/-- The RANDAO step keeps the latest header. -/
theorem randao_header {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processRandao config .acceptAll s body = .ok a) :
    a.latestBlockHeader = s.latestBlockHeader :=
  (payloadInputs_processRandao computed).latestBlockHeader

/-- The operations keep the latest header. -/
theorem operations_header {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq} {parentSlot : Slot}
    (computed : processOperations config .acceptAll s body parentSlot = .ok a) :
    a.latestBlockHeader = s.latestBlockHeader :=
  (payloadInputs_processOperations computed).latestBlockHeader

end EthLib.Consensus.LeakWitness
