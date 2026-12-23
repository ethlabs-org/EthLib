module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepTransport
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinIdleEnd
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepProducer

/-!
# A gated idle key does not fall at a reachable crossing

Leaf 3 of pq-orbit-swarm task 496: `gatedIdleFall` is `0` at an epoch end after the PQ fork epoch.

It assumes that the queue pays an idle key nothing within the epoch, which leaf 2 proves.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, a gated idle key does not fall at a crossing after the fork epoch.**

Its exit may already be scheduled after the end's epoch. -/
theorem gatedIdleFall_eq_zero_of_unpaid {g : ForkedBeaconState preset}
    {z : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (toZ : Run config checks g ⟨.pq, z⟩) (postFork : config.PQ_FORK_EPOCH < getCurrentEpoch z)
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (cross : getCurrentEpoch z < getCurrentEpoch w.state) {v : ValidatorIndex}
    -- The queue pays an idle key nothing within the epoch: leaf 2 of pq-orbit-swarm task 496.
    (unpaid : ∀ old : Validator, z.validators.data[v.toNat]? = some old →
      getCurrentEpoch z < old.exitEpoch → isActiveAt z (getPreviousEpoch z) v.toNat = false →
      ∀ b : BeaconState preset .pq, Nonempty (Run config checks g ⟨.pq, b⟩) →
        b.slot % preset.SLOTS_PER_EPOCH = 0 → getCurrentEpoch b = getCurrentEpoch z →
        ∀ r : Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩, r.pinPartialPaid v = 0) :
    gatedIdleFall v ⟨.pq, z⟩ w = 0 := by
  -- The first state of `z`'s epoch is a slot step's output (`boundary_crossing_of_run`).
  --
  -- The premise asks for no queue payment only at an idle key present at `z` that exits later.
  --
  -- It asks for it only from such a first state reached from genesis, as leaf 2 needs.
  --
  -- So the epoch charges the key nothing (`effectiveAt_le_at_crossing_of_idle_uncharged`).
  unfold gatedIdleFall
  split
  · rename_i gate
    obtain ⟨-, within, idle, old, found, exits, unslashed⟩ := gate
    -- The first state `b` of `z`'s epoch, within the bands, with runs to it and from it to `z`.
    obtain ⟨b, start, epochB, banded, -, ⟨toB⟩, ⟨bz⟩⟩ :=
      boundary_crossing_of_run genesis bands caps activation toZ (Nat.le_refl _) postFork
    have same : getCurrentEpoch z = getCurrentEpoch b := epochB.symm
    obtain ⟨events, replayed⟩ := bz.balanceEvents_ok_any_fork (getCurrentEpoch b).toNat
    have clean : (slashedFlagAt z v.toNat).getD false = false := by
      simp [slashedFlagAt, found, unslashed]
    have charged := bz.charged_eq_zero_of_same_epoch (Nat.le_refl _) same _ replayed clean
      (unpaid old found exits idle b ⟨toB⟩ start epochB bz)
    have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
    have crossNat := UInt64.lt_iff_toNat_lt.mp cross
    have next : (getCurrentEpoch w.state).toNat = (getCurrentEpoch z).toNat + 1 := by
      dsimp only at stepSucc crossNat
      omega
    have kept := effectiveAt_le_at_crossing_of_idle_uncharged genesis toB bz (Nat.le_refl _) caps
      banded same computed within next bands withdrawDelay delays lookahead found exits unslashed
      (capped_of_run genesis toZ caps found) idle (effectiveAt_le_capAt_of_run genesis toB caps _)
      replayed charged
    exact Nat.sub_eq_zero_of_le kept
  · rfl

/-- **From PQ, the gated idle falls at a crossing in or after `fin`'s epoch are `0`.**

The run reaches `fin` from genesis, and `fin`'s epoch is after `PQ_FORK_EPOCH`. -/
theorem gatedIdleFall_eq_zero_of_fin {g : ForkedBeaconState preset}
    {fin z : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (toFin : Run config checks g ⟨.pq, fin⟩) (postFork : config.PQ_FORK_EPOCH < getCurrentEpoch fin)
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, z⟩)
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (cross : getCurrentEpoch z < getCurrentEpoch w.state) {v : ValidatorIndex}
    (unpaid : ∀ old : Validator, z.validators.data[v.toNat]? = some old →
      getCurrentEpoch z < old.exitEpoch → isActiveAt z (getPreviousEpoch z) v.toNat = false →
      ∀ b : BeaconState preset .pq, Nonempty (Run config checks g ⟨.pq, b⟩) →
        b.slot % preset.SLOTS_PER_EPOCH = 0 → getCurrentEpoch b = getCurrentEpoch z →
        ∀ r : Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩, r.pinPartialPaid v = 0) :
    gatedIdleFall v ⟨.pq, z⟩ w = 0 :=
  gatedIdleFall_eq_zero_of_unpaid genesis bands caps activation withdrawDelay delays lookahead
    (toFin.append fromFin)
    (UInt64.lt_of_lt_of_le postFork (currentEpoch_le_of_chainSteps fromFin.chainSteps))
    computed cross unpaid

end EthLib.Consensus.Models.Network
