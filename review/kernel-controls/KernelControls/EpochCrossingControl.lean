import PqRing.EnterCoreControl
import EthLib.Consensus.Transition.StateTransition

/-!
# Control: one PQ slot that crosses an epoch boundary reduces in the kernel

Control for pq-orbit-swarm task 443.

Lean core's `List.merge` recurses well-foundedly, so its `Acc.rec` never reduces in the kernel.

The transition sorted through `List.mergeSort`, so no epoch boundary of a PQ state reduced.

It now sorts through `Base.mergeSort`, which recurses on decreasing list length.

Its merge, `Base.merge`, recurses structurally on a fuel.

`state` is a constructed PQ state on the minimal preset, at slot 87, the last slot of epoch 10.

It is not a run from genesis, and not a reachable PQ snapshot: it is only consistent in shape.

Its justified epoch is 0 while its finalized epoch is 8, and its XMSS keys and VRF roots are zero.

`crosses` proves only that one step with `.acceptAll` from slot 87 succeeds through `processEpoch`.

It has eight validators, all active from epoch 0, not exiting, at 2048 ETH each.

Its ring holds the sets of epochs 9, 10 and 11, each with all eight validators in the core.

Its finalized epoch is 8, so it does not leak, and the core update ranks the candidates.

Why eight: the PTC of each slot is drawn from the committees of that slot.

With three validators, five of the eight slots of a minimal epoch have an empty committee.

There `compute_balance_weighted_selection` asserts a positive total, so the PTC draw fails.

That assertion is at gloas/beacon-chain.md:1254 at consensus-specs c9ff9d9a8.

With eight validators every slot has a committee of one.

- `epoch_state`, `lastSlot`: the state is at epoch 10, and its next slot starts epoch 11.
- `crosses`: one slot from `state`, which runs `processEpoch`, succeeds.

`crosses` is the costly part.

In the landing gate, on this change merged into pq-ring (47ac871ab), it took 2 min 33 s.

Its peak there was 22.8 GiB in one process.

So it sits in `KernelControls`, outside the `PqRing` glob; `lake build KernelControls` builds it.
-/

namespace EthLib.Consensus.EpochCrossingControl

open Base Uint64

/-- The set of an epoch, with all eight validators in the core and an empty orbit. -/
def set (epoch : Epoch) : AttestingSet Preset.minimal :=
  ⟨epoch, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩

/-- The PQ state at slot 87 with eight validators at 2048 ETH. -/
def state : BeaconState Preset.minimal .pq := { Ring.EnterCoreControl.s0 with
  slot := 87
  validators := .ofData ((List.range 8).map fun i =>
      Ring.EnterCoreControl.validatorWith (i + 1).toUInt8 2048000000000).toArray
    (fun h => absurd h (by decide))
  balances := ⟨Array.replicate 8 2048000000000, fun h => absurd h (by decide)⟩
  previousEpochParticipation := fun _ => ⟨Array.replicate 8 7, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  inactivityScores := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  validatorPqRegistrations := fun _ => ⟨((List.range 8).map fun i =>
    (⟨i.toUInt64, Vector.replicate _ (i + 1).toUInt8, i.toUInt64, 0, 0⟩ :
      ValidatorPQRegistration)).toArray⟩
  -- The ring holds epoch 9 in slot 0, epoch 10 in slot 1 and epoch 11 in slot 2.
  attestingSets := fun _ => #v[set 9, set 10, set 11] }

theorem epoch_state : getCurrentEpoch state = 10 := by decide +kernel

theorem lastSlot : (state.slot + 1) % Preset.minimal.SLOTS_PER_EPOCH = 0 := by decide +kernel

/-- One slot from `state` crosses into epoch 11 and succeeds. -/
theorem crosses : (advanceSlot Config.minimal .acceptAll state).toOption.isSome = true := by
  decide +kernel

end EthLib.Consensus.EpochCrossingControl
