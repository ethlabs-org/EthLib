module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedEmptyWindow
import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# A window that ends by its start has no charged sources, from the bookings alone

`Run.pinChargedEmptyWindow` reads the charged sources' bookings through the full envelope.

The bookings alone already place each source's charge after the window's raised start.

So the result needs neither the queue invariant nor any bound on churns or balances.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **A window that ends by its raised start has no charged source, and no inflow charge.**

It is `Run.pinChargedEmptyWindow` with only the empty queue, the delay and the window. -/
theorem Run.pinChargedEmptyWindow_direct (pq : .pq ≤ fork) {split fin : BeaconState preset fork}
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (c H : Nat)
    (window : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        c < charge.epoch ∧ charge.epoch ≤ H)
    (short : H ≤ max c ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) :
    ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = ∅ ∧
      pinConsolidationInflow 1 call fin = 0 := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set e := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  -- Every rate fits in 64 bits, so the bookings need no churn bound.
  obtain ⟨cons, -, from_, -, bookings⟩ := Run.firstExits_consolidationBookings run pq (2 ^ 64)
    (fun _ _ rate _ => Nat.le_of_lt rate.toNat_lt) delay
  have none : ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v member
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have inQueue : entry ∈ (fin.pendingConsolidations electra).data.toList := by
      simp only [pinInflowQueue, electra, ↓reduceDIte, pinInflowEntries] at present
      exact List.mem_of_mem_filter present
    -- The source's booking is the charge that `find?` selects for it.
    obtain ⟨x, xIn, -, -, -, found, -⟩ := bookings entry.sourceIndex.toNat
      (fun other old => by rw [empty] at old; exact absurd old List.not_mem_nil)
      ⟨entry, inQueue, rfl⟩
    obtain ⟨after, within⟩ := window _ member _ (List.mem_of_find?_eq_some found) rfl
    -- The booking's call starts after `e`, and lands at or after its start.
    have first : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        x.call.first.toNat := from_ x xIn
    have placed := UInt64.le_iff_toNat_le.mp (churnQueue_spend x.call.computed).1
    rw [UInt64.toNat_max] at placed
    -- So it lands after both starts and by `H`, which is at most the later one.
    dsimp only at after within
    have := le_max_left c e
    have := le_max_right c e
    omega
  refine ⟨none, ?_⟩
  -- No source is charged, so the queue of charged entries and its sum are empty.
  have nil : pinInflowQueue call fin = [] := by
    have mapped := (List.toFinset_eq_empty_iff _).mp none
    exact List.map_eq_nil_iff.mp mapped
  have entries :
      pinInflowEntries call fin (fin.pendingConsolidations electra).data.toList = [] := by
    simpa only [pinInflowQueue, electra, ↓reduceDIte] using nil
  simp only [pinConsolidationInflow, electra, ↓reduceDIte, entries, List.map_nil, List.sum_nil,
    Nat.mul_zero]

end EthLib.Consensus.Models.Network
