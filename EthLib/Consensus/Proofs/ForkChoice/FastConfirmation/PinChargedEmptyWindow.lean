module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedClippedEnvelope
import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# A window that ends by its start has no charged sources

Each charged source of `fin`'s queue has a booking, which lands after the window's raised start.

So a window that ends at or before that start holds no charged source, and the inflow charge is `0`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **A window that ends by its raised start has no charged source, and no inflow charge.**

The hypotheses are those of `Run.pinChargedClippedEnvelope_le`, with `H` at most its start. -/
theorem Run.pinChargedEmptyWindow (pq : .pq ≤ fork) {split fin : BeaconState preset fork}
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (invariant : PendingConsolidationInvariant config fin) (order : ExitChurnOrder config)
    (T : Gwei) (M : Nat)
    (totals : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ total : Gwei,
        getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat)
    (effective : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ (i : Nat) (v : Validator),
        u.state.validators.data[i]? = some v → v.effectiveBalance.toNat ≤ M)
    (c H : Nat)
    (window : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        c < charge.epoch ∧ charge.epoch ≤ H)
    (short : H ≤ max c ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) :
    ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = ∅ ∧
      pinConsolidationInflow 1 call fin = 0 := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set e := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  obtain ⟨booked, posted, -, inflow⟩ := Run.pinChargedClippedEnvelope_le pq call run empty delay
    invariant order T M totals effective c H window
  obtain ⟨cons, -, from_, -, bookings⟩ :=
    Run.firstExits_consolidationBookings run pq (consolidationCapAt config preset T)
      (fun step contained _ computed =>
        consolidationChurnLimit_le_capAt order (totals step contained) computed) delay
  have none : ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v member
    -- The booking of `v` is a charge of the run, by `PinPostBooked`.
    obtain ⟨charge, charged, index, -⟩ := posted v member
    obtain ⟨after, within⟩ := window v member charge charged index
    -- That charge is the booking's call, which lands after `e`.
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have inQueue : entry ∈ (fin.pendingConsolidations electra).data.toList := by
      simp only [pinInflowQueue, electra, ↓reduceDIte, pinInflowEntries] at present
      exact List.mem_of_mem_filter present
    obtain ⟨x, xIn, -, -, -, -, unique⟩ := bookings entry.sourceIndex.toNat
      (fun other old => by rw [empty] at old; exact absurd old List.not_mem_nil)
      ⟨entry, inQueue, rfl⟩
    have same := unique charge charged index
    have first : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        x.call.first.toNat := from_ x xIn
    have placed := UInt64.le_iff_toNat_le.mp (churnQueue_spend x.call.computed).1
    rw [UInt64.toNat_max] at placed
    have landed : charge.epoch = x.call.epoch.toNat := by rw [same]
    -- So the charge lands after both starts and by `H`, which is at most the later one.
    have := le_max_left c e
    have := le_max_right c e
    omega
  refine ⟨none, Nat.le_zero.mp ?_⟩
  simpa [none, stake] using inflow

end EthLib.Consensus.Models.Network
