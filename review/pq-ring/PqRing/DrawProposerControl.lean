import PqRing.DrawSyncControl
import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead

/-!
# From PQ the proposers are drawn from the active validators

This is the control for the proposer draw of the PQ-FORK section "Fork-aware draw contracts".

It is written for pq-orbit-swarm task 358.

It reuses the mainnet-preset state builder of `DrawSyncControl` and queries the draw for epoch 5.

Its state has one validator, active, unslashed and at the PQ cap `MAX_EFFECTIVE_BALANCE_IZAR`.

Every stored attesting set of that state is the empty set of epoch 5.

- `proposers_pq_draw`: at PQ the proposer candidates are the active unslashed validators.
  So on that state the proposer draws end, through `ProposersDrawEnd.of_atCap`.
-/

namespace EthLib.Consensus.DrawProposerControl

open Base DrawSyncControl

/-- The validator at the PQ cap of the draws, `MAX_EFFECTIVE_BALANCE_IZAR`.

At spec 3c2f7efb5 the weighted draw compares against that cap (izar/beacon-chain.md:1270).

Its value is 8,192 ETH (izar/beacon-chain.md:432).

Its stored maximum is set explicitly to 8,192 ETH, so `pqV` is a synthetic draw witness.

The upgrade copies a different default: `heze.get_max_effective_balance` (izar/fork.md:107).

That gives 2,048 ETH for 0x02 credentials, and a finalized self-registration can overwrite it (127).

The witness does not show that the upgrade reaches this state. -/
def pqV : Validator :=
  { activeAt Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR with
    maxEffectiveBalance := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR }

/-- The PQ state with `pqV`. -/
noncomputable abbrev pqCapState := drawState .pq (by decide) #[pqV]

/-- At PQ the attesting set of epoch 5 is empty, so it has no active validator. -/
theorem active_empty : getActiveValidatorIndices pqCapState 5 = [] := by
  have held : getAttestingSet pqCapState (by decide) 5 = .ok (AttestingSet.empty 5) := rfl
  unfold getActiveValidatorIndices
  rw [dite_eq_left (by decide), held]
  simp [AttestingSet.members, AttestingSet.empty]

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

On a state whose attesting set is empty, the proposer draws end.

The statement had a fourth conjunct, that the sync draw of the same state does not end:

```text
before: getActiveValidatorIndices pqCapState 5 = [] ∧
          proposerDrawCandidates pqCapState 5 = .ok #[0] ∧
          ProposersDrawEnd pqCapState 5 ∧ ¬ SyncDrawEnds pqCapState 5
after:  getActiveValidatorIndices pqCapState 5 = [] ∧
          proposerDrawCandidates pqCapState 5 = .ok #[0] ∧
          ProposersDrawEnd pqCapState 5
```

It is dropped because no state at Izar or later draws a sync committee.

EIP-8390 removes it (izar/beacon-chain.md:150 and 597-600 at spec 3c2f7efb5).

The model runs `processSyncCommitteeUpdates` only while `fork < .izar` (StateTransition.lean:148).
-/
theorem proposers_pq_draw :
    getActiveValidatorIndices pqCapState 5 = [] ∧
      proposerDrawCandidates pqCapState 5 = .ok #[0] ∧
      ProposersDrawEnd pqCapState 5 :=
  ⟨active_empty, proposer_candidates, pq_ends⟩

#print axioms proposers_pq_draw

end EthLib.Consensus.DrawProposerControl
