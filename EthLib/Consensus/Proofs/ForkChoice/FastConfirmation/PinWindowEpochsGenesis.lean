module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinWindowEpochs
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# The pin's booking window, from a run that starts at the PQ fork epoch

`Run.pinInflowCharge_epoch_window` assumes that each charged source withdraws `D` after its exit.

On a history from genesis whose split is at the PQ fork epoch, that premise holds, so it is dropped.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base EthLib.Consensus.DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From the PQ fork epoch, each charged source's departure charge lies in one window of epochs.**

The run's queue starts empty at `split`, which is at the PQ fork epoch and reached from genesis.

Then each charge's epoch is after `epoch(fin) − D` and at most `epoch(call) − D`. -/
theorem _root_.EthLib.Consensus.Run.pinInflowCharge_epoch_window_of_genesis
    {g split fin : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g split) (tail : Run config checks split fin)
    (fits : config.UpgradeDelayFits) (pq : .pq ≤ split.fork)
    (atFork : getCurrentEpoch split.state = config.PQ_FORK_EPOCH)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (empty : (split.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (ordered : PendingConsolidationsOrdered config (getCurrentEpoch fin.state).toNat fin.state)
    (call : BeaconState preset fin.fork) :
    ∀ electra : .pectra ≤ fin.fork, ∀ c ∈ pinInflowEntries call fin.state
        (fin.state.pendingConsolidations electra).data.toList,
      ∀ charge ∈ tail.departureCharges, charge.index = c.sourceIndex.toNat →
        (getCurrentEpoch fin.state).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
            charge.epoch ∧
          charge.epoch ≤
            (getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  refine tail.pinInflowCharge_epoch_window pq delay empty ordered call ?_
  intro electra c member v found
  -- A charged source is unslashed at `fin`.
  have due := (List.mem_filter.mp member).2
  simp only [pinInflowDue, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at due
  obtain ⟨w, read, unslashed, -⟩ := due
  rw [found, Option.some.injEq] at read
  subst read
  -- The queue at `split` is empty, so the source exits after `split`'s epoch, the fork epoch.
  rcases tail.consolidationsInherited_of_pq pq delay electra c (List.mem_filter.mp member).1 with
    listed | ⟨u, at_i, after, assigned⟩
  · rw [empty] at listed
    cases listed
  rw [found, Option.some.injEq] at at_i
  subst at_i
  have offFork : v.exitEpoch ≠ config.PQ_FORK_EPOCH := by
    rw [← atFork]
    intro same
    rw [same] at after
    exact UInt64.lt_irrefl _ after
  -- On a history from genesis, such an exit withdraws exactly the delay after it.
  exact (history.append tail).withdrawable_eq_exit_delay_of_ne_fork genesis fits _ v found
    unslashed assigned offFork

end EthLib.Consensus.Models.Network
