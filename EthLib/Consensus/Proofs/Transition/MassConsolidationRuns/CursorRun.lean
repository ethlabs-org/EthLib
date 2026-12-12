module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.CursorBlock
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.CursorSlots
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.WithdrawalCursor
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Withdrawal indices along a run from Gloas

An empty parent can leave an old batch in the state (gloas/beacon-chain.md:2102–2126 at d6491af02).

Count only newly applied withdrawals, in order, even across the Heze and PQ upgrades.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {x y : ForkedBeaconState preset}

/-- Read the recorded batch only when the step moved the next withdrawal index. -/
def freshBatch (start finish : WithdrawalIndex) (record : Array Withdrawal) : Array Withdrawal :=
  if finish.toNat = start.toNat then #[] else record

/-- In a successful block from Gloas the fresh batch is exactly what the withdrawal step applies. -/
theorem processBlock_freshBatch {fork : Fork} {state after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork) (ok : processBlock config checks engine state block = .ok after) :
    let capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
    ∃ parented headed withdrawn payload,
      processParentExecutionPayload config checks state gloas block.body = .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      processWithdrawals headed capella payload = .ok withdrawn ∧
      headed.nextWithdrawalIndex capella = state.nextWithdrawalIndex capella ∧
      after.nextWithdrawalIndex capella = withdrawn.nextWithdrawalIndex capella ∧
      freshBatch (state.nextWithdrawalIndex capella) (after.nextWithdrawalIndex capella)
        (after.payloadExpectedWithdrawals gloas).data =
          withdrawalBatch headed withdrawn capella payload := by
  obtain ⟨parented, headed, withdrawn, payload, parent, header, step, head, _, tail, record⟩ :=
    processBlock_cursorBlock gloas ok
  refine ⟨parented, headed, withdrawn, payload, parent, header, step, head, tail, ?_⟩
  rw [← head, tail, record]
  unfold freshBatch
  rw [processWithdrawals_nextWithdrawalIndex step]
  split
  · exact (Array.eq_empty_of_size_eq_zero (by omega)).symm
  · rename_i moved
    simp only [withdrawalBatch, dite_eq_left gloas] at moved ⊢
    split
    · rfl
    · rename_i empty
      simp [empty] at moved

/-- From Gloas, a step applies consecutive withdrawals and advances by their count. -/
theorem Step.withdrawalIndices (step : Step config checks x y) (start : .glamsterdam ≤ x.fork)
    (finish : .glamsterdam ≤ y.fork) :
    let a := (cursorAt x start).1
    let b := cursorAt y finish
    let batch := freshBatch a b.1 b.2
    ConsecutiveFrom a.toNat batch ∧ b.1.toNat = a.toNat + batch.size := by
  cases step with
  | slot ok =>
    obtain ⟨_, same⟩ := advanceSlotAcross_cursorAt start ok
    simp only [same, freshBatch, ite_true, Array.size_empty, Nat.add_zero, and_true]
    exact consecutiveFrom_empty _
  | block _ _ _ ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨_, _, _, _, _, _, applied, head, tail, batch⟩ :=
      processBlock_freshBatch start run.processedOk
    dsimp only [cursorAt]
    rw [batch, ← head, tail]
    exact ⟨processWithdrawals_batch_index applied, processWithdrawals_nextWithdrawalIndex applied⟩

/-- The batches newly applied along a run from Gloas, in step order. -/
def Run.withdrawals (start : .glamsterdam ≤ x.fork) :
    ∀ {y}, Run config checks x y → Array Withdrawal
  | _, .nil => #[]
  | y, .snoc pre step =>
    let a := cursorAt _ (Nat.le_trans start (fork_le_of_chainSteps pre.chainSteps))
    let b := cursorAt y (Nat.le_trans start (fork_le_of_chainSteps (pre.snoc step).chainSteps))
    Run.withdrawals start pre ++ freshBatch a.1 b.1 b.2

/-- The withdrawals fill the interval from the opening index up to the closing index, exclusive. -/
theorem Run.withdrawalIndices (start : .glamsterdam ≤ x.fork) (run : Run config checks x y) :
    ConsecutiveFrom (cursorAt x start).1.toNat (Run.withdrawals start run) ∧
      (cursorAt y (Nat.le_trans start (fork_le_of_chainSteps run.chainSteps))).1.toNat =
        (cursorAt x start).1.toNat + (Run.withdrawals start run).size := by
  induction run with
  | nil => exact ⟨consecutiveFrom_empty _, rfl⟩
  | snoc pre step ih =>
    obtain ⟨prior, count⟩ := ih
    obtain ⟨batch, next⟩ := Step.withdrawalIndices step
      (Nat.le_trans start (fork_le_of_chainSteps pre.chainSteps))
      (Nat.le_trans start (fork_le_of_chainSteps (pre.snoc step).chainSteps))
    rw [count] at batch next
    rw [Run.withdrawals, Array.size_append, ← Nat.add_assoc]
    exact ⟨prior.append batch, next⟩

/-- No two withdrawals newly applied in one run from Gloas share an index. -/
theorem Run.withdrawalIndices_nodup (start : .glamsterdam ≤ x.fork) (run : Run config checks x y) :
    ((Run.withdrawals start run).toList.map (·.index)).Nodup :=
  (Run.withdrawalIndices start run).1.nodup

end EthLib.Consensus.MassConsolidation.Ranked
