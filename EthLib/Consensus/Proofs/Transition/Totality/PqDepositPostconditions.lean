module

public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame

/-!
# Proofs: what the PQ pending deposits of an epoch leave unchanged
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From PQ, the pending deposits of an epoch keep the slashed balances and the historical roots.

They also keep the historical summaries. -/
theorem processPendingDepositsPq_history {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries := by
  unfold processPendingDepositsAtFork at computed
  simp only [pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (fun a b => b.slashings = a.slashings ∧
      b.historicalRoots = a.historicalRoots ∧ b.historicalSummaries = a.historicalSummaries)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    (fun ok => applyPendingDepositPq_history ok) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) computed

/-- From PQ, the pending deposits keep each effective balance below a bound.

The bound must be above each effective balance and above the sum of the queue. -/
theorem processPendingDepositsPq_effectiveBalance_lt {electra : .pectra ≤ fork}
    (pq : .pq ≤ fork) {bound : Nat}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (old : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < bound)
    (queued : pendingDepositSum state < bound) :
    ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < bound := by
  unfold processPendingDepositsAtFork at computed
  simp only [pq, ↓reduceDIte] at computed
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Each deposit that the pass applies is in the queue, so its amount is below the sum.
  have bounded : ∀ v ∈ run.next.validators.data, v.effectiveBalance.toNat < bound :=
    foldlM_ok_invariant_of_mem
      (fun s : BeaconState preset fork => ∀ v ∈ s.validators.data,
        v.effectiveBalance.toNat < bound)
      (fun _ deposit _ member held applied => by
        have inQueue : deposit ∈ (state.pendingDeposits electra).data.toList := by
          rw [run.split]
          exact List.mem_append_left _ (run.appliedSublist.subset member)
        have le : deposit.amount.toNat ≤ pendingDepositSum state := by
          unfold pendingDepositSum
          simp only [electra, ↓reduceDIte, pendingAmount]
          exact List.le_sum_of_mem (List.mem_map_of_mem inQueue)
        exact applyPendingDepositPq_effectiveBalance_lt applied held (by omega))
      old run.applies
  exact bounded

end EthLib.Consensus
