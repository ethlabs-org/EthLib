module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationSpend
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowForest
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# The charged sources of the finalized queue fit one consolidation window

From PQ, take a run from a split with an empty queue of pending consolidations to `fin`.

Every source that `fin`'s charged entries name was booked on the run by the consolidation queue.

So `Run.pinConsolidationSpend_le` bounds their bookings, and those bookings price the inflow charge.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The charged sources of `fin`'s queue fit one consolidation window, and price its inflow.**

The run from `split`, whose queue is empty, to `fin` books every charged source of `fin`.

Their bookings fit `M + (H - c) * C + X`, and the inflow charge is at most them plus the rest. -/
theorem Run.pinChargedSpend_le (pq : .pq ≤ fork) {split fin : BeaconState preset fork}
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (invariant : PendingConsolidationInvariant config fin) (C : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ C)
    (c H M X : Nat)
    (window : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        c < charge.epoch ∧ charge.epoch ≤ H ∧ charge.amount ≤ M)
    (carry : c < (split.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat →
      (split.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤ C + X) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + (H - c) * C + X ∧
      pinConsolidationInflow 1 call fin ≤
        stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset +
          ∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
            (pinInflowMass fin v.toNat - booked v) := by
  classical
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set queue := (fin.pendingConsolidations electra).data.toList with queueEq
  have charged : pinInflowQueue call fin = pinInflowEntries call fin queue := by
    simp only [pinInflowQueue, electra, ↓reduceDIte, queueEq]
  set S := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset with SEq
  -- Each charged source names an entry of `fin`'s queue.
  have queued : ∀ v ∈ S, ∃ entry ∈ queue, entry.sourceIndex = v := by
    intro v member
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    rw [charged] at present
    exact ⟨entry, List.mem_of_mem_filter present, rfl⟩
  -- The queue at `split` is empty, so no source was queued there.
  have fresh : ∀ v ∈ S, ∀ entry ∈ (split.pendingConsolidations electra).data.toList,
      entry.sourceIndex ≠ v := by
    intro v _ entry present
    rw [empty] at present
    exact absurd present List.not_mem_nil
  obtain ⟨booked, posted, spent⟩ :=
    Run.pinConsolidationSpend_le pq run delay C rates S fresh queued c H M X window carry
  refine ⟨booked, posted, spent, ?_⟩
  -- The invariant keeps the sources of `fin`'s queue distinct, so the charged ones are too.
  have distinct : ((pinInflowQueue call fin).map (·.sourceIndex)).Nodup := by
    rw [charged]
    exact (invariant electra).1.sublist (List.filter_sublist.map _)
  have inflow : pinConsolidationInflow 1 call fin = ∑ v ∈ S, pinInflowMass fin v.toNat := by
    rw [SEq, List.sum_toFinset _ distinct, List.map_map]
    simp only [pinConsolidationInflow, electra, ↓reduceDIte, Nat.one_mul, ← queueEq, ← charged]
    rfl
  rw [inflow]
  unfold stake
  rw [← Finset.sum_add_distrib]
  -- Each source's mass is at most its booking plus what the booking leaves out.
  exact Finset.sum_le_sum fun v _ => by omega

end EthLib.Consensus.Models.Network
