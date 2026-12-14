import PqRing.DrawSyncControl
import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead

/-!
# From PQ the proposers are drawn from the active validators

This is the control for the proposer draw of the PQ-FORK section "Fork-aware draw contracts".

It is written for pq-orbit-swarm task 358.

It reuses the states of `DrawSyncControl`, on the mainnet preset, with draws queried for epoch 5.

Its state has one validator, active, unslashed and at the PQ cap.

Every stored attesting set of that state is the empty set of epoch 5.

- `proposers_pq_draw`: at PQ the proposer candidates are the active unslashed validators.
  So on that state the proposer draws end, through `ProposersDrawEnd.of_atCap`.
  The sync draw of the same state does not end, since it reads the empty attesting set.
-/

namespace EthLib.Consensus.DrawProposerControl

open Base DrawSyncControl

/-- The PQ state with `pqV`. -/
noncomputable abbrev pqCapState := drawState .pq (by decide) #[pqV]

/-- At PQ the proposer candidates of epoch 5 are validator 0, though the attesting set is empty. -/
theorem proposer_candidates : proposerDrawCandidates pqCapState 5 = .ok #[0] := by
  decide +kernel

/-- At PQ the proposer draws of epoch 5 end: `pqV` is active, unslashed and at the cap. -/
theorem pq_ends : ProposersDrawEnd pqCapState 5 := by
  have data : pqCapState.validators.data = #[pqV] := rfl
  refine ProposersDrawEnd.of_atCap (by unfold DrawFits; decide) ?_
    ⟨pqV, by simp [data], by decide, fun _ => rfl, by decide⟩ (by simp [data])
  intro validator member
  simp [data] at member
  subst member
  decide

/-- The current contract at PQ: the proposers are drawn from the active unslashed validators.

On a state whose attesting set is empty, the proposer draws end and the sync draw does not. -/
theorem proposers_pq_draw :
    getActiveValidatorIndices pqCapState 5 = [] ∧
      proposerDrawCandidates pqCapState 5 = .ok #[0] ∧
      ProposersDrawEnd pqCapState 5 ∧ ¬ SyncDrawEnds pqCapState 5 :=
  ⟨DrawSyncControl.pq_candidates _, proposer_candidates, pq_ends, pq_not_ends _⟩

#print axioms proposers_pq_draw

end EthLib.Consensus.DrawProposerControl
