module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedEnvelope
import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# The charged sources' window, clipped at the split's lookahead

Every booking of a charged source lands after the split's epoch plus the seed lookahead.

So the window of `Run.pinChargedEnvelope_le` can start there whenever `c` is earlier.

The width then counts only the epochs from the later of the two starts.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The charged sources of `fin`'s queue fit the window from the later start.**

The start is `max(c, epoch(split) + MAX_SEED_LOOKAHEAD)`, since every booking lands after both.

If `H` is at most that start, the width is `0`. -/
theorem Run.pinChargedClippedEnvelope_le (pq : .pq ≤ fork) {split fin : BeaconState preset fork}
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
        c < charge.epoch ∧ charge.epoch ≤ H) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + (H - max c ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          consolidationCapAt config preset T +
          consolidationCarryExcess (consolidationCapAt config preset T) split ∧
      pinConsolidationInflow 1 call fin ≤
        stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset +
          ∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
            (pinInflowMass fin v.toNat - booked v) := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set e := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  obtain ⟨cons, -, from_, -, bookings⟩ :=
    Run.firstExits_consolidationBookings run pq (consolidationCapAt config preset T)
      (fun step contained _ computed =>
        consolidationChurnLimit_le_capAt order (totals step contained) computed) delay
  -- Every charge of a charged source is its booking, which lands after `e`.
  have late : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat → e < charge.epoch := by
    intro v member charge charged index
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have inQueue : entry ∈ (fin.pendingConsolidations electra).data.toList := by
      simp only [pinInflowQueue, electra, ↓reduceDIte, pinInflowEntries] at present
      exact List.mem_of_mem_filter present
    obtain ⟨x, xIn, -, -, -, -, unique⟩ := bookings entry.sourceIndex.toNat
      (fun other old => by rw [empty] at old; exact absurd old List.not_mem_nil)
      ⟨entry, inQueue, rfl⟩
    rw [unique charge charged index]
    -- The call starts after `e`, and lands at or after its start.
    have first : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        x.call.first.toNat := from_ x xIn
    have placed := UInt64.le_iff_toNat_le.mp (churnQueue_spend x.call.computed).1
    rw [UInt64.toNat_max] at placed
    show e < x.call.epoch.toNat
    omega
  -- The window holds from the later start, and PR 318's bound applies there.
  exact Run.pinChargedEnvelope_le pq call run empty delay invariant order T M totals effective
    (max c e) H (fun v member charge charged index => by
      obtain ⟨after, within⟩ := window v member charge charged index
      exact ⟨max_lt after (late v member charge charged index), within⟩)

end EthLib.Consensus.Models.Network
