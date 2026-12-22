module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationInflow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationQueue
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqBookingEndpoint

/-!
# The booking epochs of the pin's charged consolidation sources

On a run from PQ whose queue starts empty, each charged source was booked within one window.

Its departure charge lies after the end's epoch less the delay, and by the call's epoch less it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base EthLib.Consensus.DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, each charged source's departure charge lies in one window of epochs.**

The run's queue starts empty, and the queue at `fin` is ordered at `fin`'s epoch.

Each charged source withdraws exactly the delay `D` after its exit.

Then its charge's epoch is after `epoch(fin) − D` and at most `epoch(call) − D`. -/
theorem _root_.EthLib.Consensus.Run.pinInflowCharge_epoch_window
    {split fin : ForkedBeaconState preset} (tail : Run config checks split fin)
    (pq : .pq ≤ split.fork) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (empty : (split.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (ordered : PendingConsolidationsOrdered config (getCurrentEpoch fin.state).toNat fin.state)
    (call : BeaconState preset fin.fork)
    (exact : ∀ electra : .pectra ≤ fin.fork, ∀ c ∈ pinInflowEntries call fin.state
        (fin.state.pendingConsolidations electra).data.toList, ∀ v,
      fin.state.validators.data[c.sourceIndex.toNat]? = some v →
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ electra : .pectra ≤ fin.fork, ∀ c ∈ pinInflowEntries call fin.state
        (fin.state.pendingConsolidations electra).data.toList,
      ∀ charge ∈ tail.departureCharges, charge.index = c.sourceIndex.toNat →
        (getCurrentEpoch fin.state).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
            charge.epoch ∧
          charge.epoch ≤
            (getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  intro electra c member charge charged index
  have queued := (List.mem_filter.mp member).1
  have due := (List.mem_filter.mp member).2
  simp only [pinInflowDue, pinInflowCutoff, Option.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at due
  obtain ⟨v, found, -, early⟩ := due
  -- The charge is the source's exit at `fin` (PR 311's exact endpoint).
  obtain ⟨w, read, -, epoch⟩ := tail.departure_charge_exit_of_pq pq charge charged
  rw [index, found, Option.some.injEq] at read
  subst read
  have withdraws := exact electra c member v found
  -- The queue at `fin` can withdraw only after `fin`'s epoch.
  have late := ((ordered.2 electra).2.1 c queued v found).2.2
  -- The queue at `split` is empty, so the source exits after `split`'s epoch, at least at 1.
  have positive : 0 < v.exitEpoch.toNat := by
    rcases tail.consolidationsInherited_of_pq pq delay electra c queued with listed | inherited
    · rw [empty] at listed
      cases listed
    · obtain ⟨u, at_i, after, -⟩ := inherited
      rw [found, Option.some.injEq] at at_i
      subst at_i
      have := UInt64.lt_iff_toNat_lt.mp after
      omega
  have cutoff := UInt64.le_iff_toNat_le.mp (of_decide_eq_true early)
  omega

end EthLib.Consensus.Models.Network
