module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedEarlyCall
import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# The booking interval of each charged source

From PQ, each source of the charged queue has one charge on a run from a split with an empty queue.

The charge lands after the split's lookahead, and its source withdraws by the call's epoch.

From genesis that withdrawal comes exactly the delay after the charge.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **Each charged source of `fin`'s queue is charged on the run, within one interval.**

Every charge of it lands after `epoch(split) + MAX_SEED_LOOKAHEAD`, and `D` or more before the call.

The premises are those of `Run.pinChargedEarlyCall`, without its bound on the call's epoch. -/
theorem Run.pinChargedBookingInterval (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (fits : config.UpgradeDelayFits)
    {split fin : BeaconState preset fork} (history : Run config checks g ⟨fork, split⟩)
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      (∃ charge ∈ run.departureCharges, charge.index = v.toNat) ∧
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
        charge.epoch + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          (getCurrentEpoch call).toNat := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Every rate fits in 64 bits, so the bookings need no churn bound.
  obtain ⟨cons, -, from_, -, bookings⟩ := Run.firstExits_consolidationBookings run pq (2 ^ 64)
    (fun _ _ rate _ => Nat.le_of_lt rate.toNat_lt) delay
  -- From genesis the split has reached the PQ fork epoch.
  have forkLe : config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (history.pqForkEpoch_le genesis pq)
  intro v member
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  simp only [pinInflowQueue, electra, ↓reduceDIte, pinInflowEntries] at present
  obtain ⟨inQueue, due⟩ := List.mem_filter.mp present
  -- The due test reads an unslashed source, withdrawable by the call's epoch.
  simp only [pinInflowDue, pinInflowCutoff, Option.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at due
  obtain ⟨w, found, unslashed, withdrawn⟩ := due
  have withdrawnNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true withdrawn)
  -- The source's booking is its only charge on the run.
  obtain ⟨x, xIn, -, -, charged, -, unique⟩ := bookings entry.sourceIndex.toNat
    (fun other old => by rw [empty] at old; exact absurd old List.not_mem_nil)
    ⟨entry, inQueue, rfl⟩
  refine ⟨⟨_, charged, rfl⟩, fun charge other index => ?_⟩
  rw [unique charge other index]
  dsimp only
  -- The booking lands after the split's lookahead.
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
  omega

end EthLib.Consensus.Models.Network
