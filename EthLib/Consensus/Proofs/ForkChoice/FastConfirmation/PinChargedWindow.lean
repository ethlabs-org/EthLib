module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinWindowEpochsGenesis
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowForest

/-!
# The pin's charged sources, booked within one window of epochs

`Run.pinInflowCharge_epoch_window_of_genesis` bounds the charge of each entry of the charged queue.

This lifts it to the set of the charged sources, and bounds the window's width by the call's lag.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base EthLib.Consensus.DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The window `(c, H]` with `c = a − D` and `H = b − D` is at most `b − a` wide, in `Nat`.

It needs no order between `a` and `b`, nor between either of them and `D`. -/
theorem pinChargedWindow_width (a b d : Nat) : (b - d) - (a - d) ≤ b - a := by
  omega

/-- **From the PQ fork epoch, every charged source's departure charge lies in one window.**

`S` is the set of the sources of the charged queue at `fin`, including sources appended on the tail.

For `c = epoch(fin) − D` and `H = epoch(call) − D`, each charge of a source in `S` lies in `(c, H]`.

The window is at most `epoch(call) − epoch(fin)` wide. -/
theorem _root_.EthLib.Consensus.Run.pinChargedWindow
    {g split fin : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g split) (tail : Run config checks split fin)
    (fits : config.UpgradeDelayFits) (pq : .pq ≤ split.fork)
    (atFork : getCurrentEpoch split.state = config.PQ_FORK_EPOCH)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (empty : (split.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (ordered : PendingConsolidationsOrdered config (getCurrentEpoch fin.state).toNat fin.state)
    (call : BeaconState preset fin.fork) :
    (∀ v ∈ ((pinInflowQueue call fin.state).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ tail.departureCharges, charge.index = v.toNat →
        (getCurrentEpoch fin.state).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
            charge.epoch ∧
          charge.epoch ≤
            (getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
    ((getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) -
        ((getCurrentEpoch fin.state).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ≤
      (getCurrentEpoch call).toNat - (getCurrentEpoch fin.state).toNat := by
  refine ⟨fun v member charge charged index => ?_, pinChargedWindow_width _ _ _⟩
  have electra : .pectra ≤ fin.fork :=
    Nat.le_trans (Nat.le_trans (by decide) pq) (fork_le_of_chainSteps tail.chainSteps)
  -- A source in `S` names an entry of the charged queue at `fin`.
  obtain ⟨c, entry, source⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  simp only [pinInflowQueue, electra, ↓reduceDIte] at entry
  exact Run.pinInflowCharge_epoch_window_of_genesis genesis history tail fits pq atFork delay
    empty ordered call electra c entry charge charged (by rw [index, source])

end EthLib.Consensus.Models.Network
