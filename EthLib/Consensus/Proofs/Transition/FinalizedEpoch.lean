module

public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses

/-!
# Proofs: the finalized epoch never passes the current epoch

Each state that a run reaches has its finalized epoch at most its current epoch, at every fork.

So the first slot of the finalized epoch fits in 64 bits, also at the states that an upgrade reads.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Under the invariant of the transition, the finalized epoch is at most the current epoch. -/
theorem Invariant.finalized_le_currentEpoch {state : BeaconState preset fork}
    (holds : Invariant state) : state.finalizedCheckpoint.epoch ≤ getCurrentEpoch state :=
  -- Finalized, then previous justified, then current justified, then the previous epoch.
  UInt64.le_trans holds.ordered.1 (UInt64.le_trans holds.ordered.2
    (UInt64.le_trans holds.settled (getPreviousEpoch_le state)))

/-- Under the invariant of the transition, the first slot of the finalized epoch fits in 64 bits.

It is at most the slot of the state. -/
theorem Invariant.finalizedSlot_lt {state : BeaconState preset fork} (holds : Invariant state) :
    state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have epoch := UInt64.le_iff_toNat_le.mp holds.finalized_le_currentEpoch
  rw [getCurrentEpoch_toNat] at epoch
  -- The first slot of the current epoch is at most the slot.
  have start := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have slot := UInt64.toNat_lt state.slot
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_right _ epoch) start) slot

/-- The last state of a run has its finalized epoch at most its current epoch.

The first state of the run holds the invariant of the transition. -/
theorem Run.finalized_le_currentEpoch {first last : ForkedBeaconState preset}
    (holds : Invariant first.state) (run : Run config checks first last) :
    last.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch last.state :=
  (run.invariant holds).finalized_le_currentEpoch

/-- Each state reached from genesis has its finalized epoch at most its current epoch. -/
theorem reachable_finalized_le_currentEpoch {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g) :
    x.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch x.state :=
  run.finalized_le_currentEpoch genesis.invariant

/-- The states that the upgrades of a slot pass through keep the invariant. -/
theorem UpgradesPass.invariant {forked reached : ForkedBeaconState preset}
    (holds : Invariant forked.state) (pass : UpgradesPass config checks forked reached) :
    Invariant reached.state := by
  induction pass with
  | refl => exact holds
  | step _ computed _ ih => exact ih (upgradeNext_invariant holds computed).1

/-- Each state that an upgrade of a slot reads has its finalized epoch at most its current epoch.

The slot ends a run of slots from a state with the invariant of the transition.

At the upgrade to PQ, the first part is the premise that the finalized epoch is not ahead. -/
theorem finalized_le_currentEpoch_of_upgradesPass {steps : Nat}
    {forked reached upgrading : ForkedBeaconState preset}
    {advanced : BeaconState preset reached.fork}
    (holds : Invariant forked.state)
    (reachedOk : advanceSlotsAcross config checks steps forked = .ok reached)
    (advancedOk : advanceSlot config checks reached.state = .ok advanced)
    (pass : UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading) :
    upgrading.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch upgrading.state ∧
      upgrading.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have atReached := (advanceSlotsAcross_invariant holds reachedOk).1
  have atAdvanced := (advanceSlot_invariant atReached advancedOk).1
  have atUpgrading := pass.invariant (forked := ⟨reached.fork, advanced⟩) atAdvanced
  exact ⟨atUpgrading.finalized_le_currentEpoch, atUpgrading.finalizedSlot_lt⟩

end EthLib.Consensus
