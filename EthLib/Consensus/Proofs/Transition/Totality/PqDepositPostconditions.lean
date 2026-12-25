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
  rw [processPendingDepositsAtFork, ite_eq_left pq] at computed
  rw [(processPendingDepositsIzar_frame computed).rest]
  exact ⟨rfl, rfl, rfl⟩

/-- From PQ, the pending deposits keep each effective balance below a bound.

The bound must be above each effective balance and above the sum of the queue. -/
theorem processPendingDepositsPq_effectiveBalance_lt {electra : .pectra ≤ fork}
    (pq : .pq ≤ fork) {bound : Nat}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (old : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < bound)
    (queued : pendingDepositSum state < bound) :
    ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < bound := by
  rw [processPendingDepositsAtFork, ite_eq_left pq] at computed
  obtain ⟨ready, split, registry⟩ := (processPendingDepositsIzar_frame computed).registry
  intro v member
  rw [registry, Array.mem_append] at member
  rcases member with kept | new
  · exact old v kept
  obtain ⟨deposit, applied, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp new)
  -- Each deposit that the step applies is in the queue, so its amount is below the sum.
  have inQueue : deposit ∈ (state.pendingDeposits electra).data.toList :=
    split ▸ List.mem_append_left _ applied
  have le : deposit.amount.toNat ≤ pendingDepositSum state := by
    unfold pendingDepositSum
    simp only [electra, ↓reduceDIte, pendingAmount]
    exact List.le_sum_of_mem (List.mem_map_of_mem inQueue)
  have effective : (pendingValidator preset fork deposit).effectiveBalance.toNat ≤
      deposit.amount.toNat :=
    UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le _ _ _)
  omega

/-- From Izar, the pending deposits never raise a sum plus the amounts in the queue.

A new validator must raise the sum by at most the amount of its deposit.

It may need a fact `holds` that it keeps, such as one balance for each validator.

The write of the queue must keep the sum. -/
theorem processPendingDepositsIzar_sum_le {electra : .pectra ≤ fork}
    -- The sum and the fact `holds` are any functions of a state.
    (sum : BeaconState preset fork → Nat) (holds : BeaconState preset fork → Prop)
    -- Adding a validator keeps `holds` and raises the sum by at most the amount of the deposit.
    (add : ∀ {s t : BeaconState preset fork} {deposit : PendingDeposit},
      addPendingValidator s deposit = .ok t → holds s →
        holds t ∧ sum t ≤ sum s + deposit.amount.toNat)
    -- A write of the queue keeps the sum.
    (queue : ∀ s pending, sum { s with pendingDeposits := pending } = sum s)
    -- The pending-deposits step of Izar takes `state` to `after`, and `state` has the fact `holds`.
    (computed : processPendingDepositsIzar state electra = .ok after) (start : holds state) :
    -- The sum plus the pending deposits does not rise.
    sum after + pendingDepositSum after ≤ sum state + pendingDepositSum state := by
  obtain ⟨finalizedSlot, applied, pending, -, fold, rest, rfl⟩ :=
    processPendingDepositsIzar_ok computed
  have raised := (foldlM_ok_weighted (fun s c => holds s ∧ sum s ≤ sum state + c)
    (·.amount.toNat)
    (fun _ _ _ _ ⟨held, bound⟩ step => ⟨(add step held).1, by
      have := (add step held).2; omega⟩)
    (c := 0) ⟨start, Nat.le_refl _⟩ fold).2
  -- The amounts of the queue are those of the ready deposits, then those that stay.
  have amounts := congrArg (fun deposits => (deposits.map (·.amount.toNat)).sum)
    (readyPendingDeposits_append (state := state) (electra := electra)
      (finalizedSlot := finalizedSlot))
  have kept := queue applied fun _ => pending
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte, pendingAmount, rest, List.map_append, List.sum_append_nat]
    at amounts raised ⊢
  omega

end EthLib.Consensus
