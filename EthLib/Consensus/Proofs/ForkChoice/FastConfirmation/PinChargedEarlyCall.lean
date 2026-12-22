module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowForest
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqBookingEndpoint
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# A call within the delay of the split's lookahead charges no source

From PQ, each source queued since a split with an empty queue was booked after its lookahead.

From genesis, an unslashed source can withdraw exactly the withdrawal delay after that exit.

So a call no later than that charges no source, and the inflow charge is `0`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **A call by the split's lookahead plus the delay charges no source of `fin`'s queue.**

The split is reached from genesis, and its queue of pending consolidations is empty.

Then the charged sources are none, and the inflow charge is `0`. -/
theorem Run.pinChargedEarlyCall (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (fits : config.UpgradeDelayFits)
    {split fin : BeaconState preset fork} (history : Run config checks g ⟨fork, split⟩)
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (early : (getCurrentEpoch call).toNat ≤ (getCurrentEpoch split).toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = ∅ ∧
      pinConsolidationInflow 1 call fin = 0 := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Every rate fits in 64 bits, so the bookings need no churn bound.
  obtain ⟨cons, -, from_, -, bookings⟩ := Run.firstExits_consolidationBookings run pq (2 ^ 64)
    (fun _ _ rate _ => Nat.le_of_lt rate.toNat_lt) delay
  -- From genesis the split has reached the PQ fork epoch.
  have forkLe : config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (history.pqForkEpoch_le genesis pq)
  have none : ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v member
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    simp only [pinInflowQueue, electra, ↓reduceDIte, pinInflowEntries] at present
    obtain ⟨inQueue, due⟩ := List.mem_filter.mp present
    -- The due test reads an unslashed source, withdrawable by the call's epoch.
    simp only [pinInflowDue, pinInflowCutoff, Option.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true] at due
    obtain ⟨w, found, unslashed, withdrawn⟩ := due
    -- The source's booking is a charge of the run, landing after the split's lookahead.
    obtain ⟨x, xIn, -, -, charged, -, -⟩ := bookings entry.sourceIndex.toNat
      (fun other old => by rw [empty] at old; exact absurd old List.not_mem_nil)
      ⟨entry, inQueue, rfl⟩
    have first : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        x.call.first.toNat := from_ x xIn
    have placed := UInt64.le_iff_toNat_le.mp (churnQueue_spend x.call.computed).1
    rw [UInt64.toNat_max] at placed
    -- From PQ the source still exits at its booking at `fin`.
    obtain ⟨w', found', assigned, exit⟩ := run.departure_charge_exit_of_pq pq _ charged
    obtain rfl : w' = w := Option.some.inj (found'.symm.trans found)
    dsimp only at exit
    -- The exit is after the split, so after the fork epoch: the delay is exact.
    have off : w'.exitEpoch ≠ config.PQ_FORK_EPOCH := by
      intro atFork
      rw [atFork] at exit
      omega
    have exact := (history.append run).withdrawable_eq_exit_delay_of_ne_fork genesis fits
      entry.sourceIndex.toNat w' found' unslashed assigned off
    have withdrawnNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true withdrawn)
    omega
  refine ⟨none, ?_⟩
  -- No source is charged, so the queue of charged entries and its sum are empty.
  have nil : pinInflowQueue call fin = [] :=
    List.map_eq_nil_iff.mp ((List.toFinset_eq_empty_iff _).mp none)
  have entries :
      pinInflowEntries call fin (fin.pendingConsolidations electra).data.toList = [] := by
    simpa only [pinInflowQueue, electra, ↓reduceDIte] using nil
  simp only [pinConsolidationInflow, electra, ↓reduceDIte, entries, List.map_nil, List.sum_nil,
    Nat.mul_zero]

end EthLib.Consensus.Models.Network
