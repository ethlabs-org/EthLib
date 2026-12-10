module

public import EthLib.Consensus.Proofs.Transition.AttesterRecordsWellFormed
public import EthLib.Consensus.Proofs.Transition.LookaheadActive
import EthLib.Consensus.Proofs.Transition.ConsolidationSplit

/-!
# Proofs: well-formed attester records under the run ceiling

A run whose ceiling, read from its last state before PQ, is below `FAR_FUTURE_EPOCH` ends with
well-formed attester records: the end of the consolidation queue at its last state is below
`FAR_FUTURE_EPOCH`, which is the only booking `Run.recordsWellFormed` reads.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Under the run ceiling, the last state of a run that crosses into PQ has well-formed attester
records. -/
theorem Run.recordsWellFormed_of_pqRunCeiling {g y : ForkedBeaconState preset}
    (holds : Invariant g.state) (ceiling : PqRunCeiling config checks g y)
    (pq : .pq ≤ y.fork) : RecordsWellFormed config y.state pq := by
  obtain ⟨-, epochCharge, law, x, p, pre, step, suffix, before, pqp, below⟩ := ceiling
  have run : Run config checks g y := (pre.snoc step).append suffix
  have early : g.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps pre.chainSteps) before
  -- A block keeps the fork, so the step into PQ is a slot.
  have crossing : RunCharged epochCharge 0 x p := by
    cases step with
    | slot ok =>
      exact runCharged_advanceSlotAcross_into law (fun pq => absurd pq (Nat.not_le_of_lt before))
        ok pqp
    | block _ _ _ _ => exact absurd pqp (Nat.not_le_of_lt before)
  have charged : RunCharged epochCharge suffix.blocks x y := by
    simpa using crossing.trans
      (Run.runCharged law pqp (Run.invariant holds (pre.snoc step)) suffix)
  refine Run.recordsWellFormed holds (.inl early) run pq fun far => ?_
  have upper := charged.upper
  have last : queueEnd y = (y.state.earliestConsolidationEpoch
      (Nat.le_trans (by decide) pq)).toNat := by
    unfold queueEnd; exact dite_eq_left (Nat.le_trans (by decide) pq)
  rw [last, far] at upper
  unfold runCeiling at below
  omega

end EthLib.Consensus
