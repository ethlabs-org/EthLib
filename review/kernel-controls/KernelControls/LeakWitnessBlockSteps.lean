import Lean
import KernelControls.LeakWitnessSteps

/-!
# The block and crossing lemmas of the leaking-run witness

- `processBlock_of_stages`: a PQ block from its five stages, each checked in its own module.
- `kernel_rfl`: a command that adds `Eq.refl` of an equation as a theorem.
  The kernel alone checks it, by its definitional equality.
  The elaborator does not see the bodies of library definitions, so it cannot check it.
  The kernel compares unevaluated terms where they agree.
  So carrying a state root through a crossing does not make it hash the state.
-/

open Lean Elab Command Term Meta in
/-- `kernel_rfl name : lhs = rhs` adds the theorem `name`, proved by `Eq.refl lhs`.

The kernel checks it when the declaration is added; nothing else does. -/
elab "kernel_rfl " id:ident " : " stx:term : command => do
  let (type, value) ← liftTermElabM do
    let type ← elabType stx
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    let some (_, lhs, _) := type.eq? | throwError "kernel_rfl expects an equation"
    let value ← mkEqRefl lhs
    return (type, ← instantiateMVars value)
  liftCoreM <| addDecl
    (.thmDecl { name := (← getCurrNamespace) ++ id.getId, levelParams := [], type, value })

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

/-- A PQ block from its five stages.

They are the parent payload, the header, the bid, the reveal and the operations. -/
theorem processBlock_of_stages {engine : ExecutionEngine Preset.minimal .pq}
    {s p h x r o : BeaconState Preset.minimal .pq} {blk : BeaconBlock Preset.minimal .pq}
    (parentOk : processParentExecutionPayload config .acceptAll s (by decide) blk.body = .ok p)
    (headOk : processBlockHeader p blk = .ok h)
    (executedOk : processBlockExecution config .acceptAll engine h blk.body (by decide) = .ok x)
    (revealedOk : processRandao config .acceptAll x blk.body = .ok r)
    (operatedOk : processOperations config .acceptAll r blk.body s.latestBlockHeader.slot = .ok o) :
    processBlock config .acceptAll engine s blk = .ok o := by
  have before := stateBeforeOperations_eq_result (config := config) (checks := .acceptAll)
    (engine := engine) (state := s) (block := blk)
    ⟨p, fun _ => parentOk, fun early => absurd early (by decide), h, headOk, x,
      fun _ => executedOk, fun early => absurd early (by decide), r, revealedOk, r,
      fun early => absurd early (by decide), fun _ => rfl⟩
  simp only [processBlock, processBlockAltair, show Base.Fork.altair ≤ .pq by decide, ↓reduceDIte,
    before, bind, Except.bind, operatedOk, show ¬ Base.Fork.pq < .izar by decide, pure, Except.pure]

end EthLib.Consensus.LeakWitness
