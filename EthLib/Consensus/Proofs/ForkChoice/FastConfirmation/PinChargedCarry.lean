module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedSpend
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# The charged sources of the finalized queue, with the split's carry excess

`Run.pinChargedSpend_le` takes the split's consolidation carry as a premise.

Every booking of the run lands after the split's epoch plus the seed lookahead.

So the carry counts only where `consolidationCarryExcess` reads it, and the premise holds.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The charged sources of `fin`'s queue fit one window and the split's carry excess.**

It is `Run.pinChargedSpend_le` with `X = consolidationCarryExcess C split` and no carry premise. -/
theorem Run.pinChargedSpend_carryExcess_le (pq : .pq ≤ fork) {split fin : BeaconState preset fork}
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (invariant : PendingConsolidationInvariant config fin) (C : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ C)
    (c H M : Nat)
    (window : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        c < charge.epoch ∧ charge.epoch ≤ H ∧ charge.amount ≤ M) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + (H - c) * C + consolidationCarryExcess C split ∧
      pinConsolidationInflow 1 call fin ≤
        stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset +
          ∑ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
            (pinInflowMass fin v.toNat - booked v) := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set S := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset with SEq
  set e := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  -- The window starts no earlier than the split's epoch plus the seed lookahead.
  set c' := max c e
  obtain ⟨cons, -, from_, -, bookings⟩ :=
    Run.firstExits_consolidationBookings run pq C rates delay
  -- Every charge of a source of `S` is its booking, which lands after `e`.
  have late : ∀ v ∈ S, ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
      e < charge.epoch := by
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
  have window' : ∀ v ∈ S, ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
      c' < charge.epoch ∧ charge.epoch ≤ H ∧ charge.amount ≤ M := by
    intro v member charge charged index
    obtain ⟨after, within, bounded⟩ := window v member charge charged index
    exact ⟨max_lt after (late v member charge charged index), within, bounded⟩
  -- A queue that opens after `c'` opens after `e`, where the excess reads the carry.
  have carry : c' < (split.earliestConsolidationEpoch electra).toNat →
      (split.consolidationBalanceToConsume electra).toNat ≤
        C + consolidationCarryExcess C split := by
    intro opens
    have reads : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (split.earliestConsolidationEpoch electra).toNat := by
      have := le_max_right c e
      omega
    simp only [consolidationCarryExcess, electra, ↓reduceDIte, reads, ↓reduceIte]
    omega
  obtain ⟨booked, posted, spent, inflow⟩ :=
    Run.pinChargedSpend_le pq call run empty delay invariant C rates c' H M _ window' carry
  refine ⟨booked, posted, spent.trans ?_, inflow⟩
  -- Raising `c` to `c'` only shrinks the window.
  have shrink : (H - c') * C ≤ (H - c) * C :=
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (le_max_left c e) H)
  omega

end EthLib.Consensus.Models.Network
