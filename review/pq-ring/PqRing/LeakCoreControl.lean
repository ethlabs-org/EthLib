import PqRing.EnterCoreControl
import EthLib.Consensus.Proofs.Transition.InactivityLeakCore

/-!
# Local checks: single premises of the core leak run at one leaking PQ state, half online

Local checks for `twoThirds_of_coreTarget_leakRun` (pq-orbit-swarm task 430).

They are not a premise witness in the sense of pq-orbit-swarm task 438.

The state does not meet the run's joint premises: at slot 88 the slot does not end an epoch.

The run would need 5,789 transitions, and the 1,024 ETH state is built by hand.

`Config.minimal` schedules no PQ fork.

`state` is a constructed PQ state on the minimal preset, at slot 88 of epoch 11.

It is not a run from genesis.

Its finalized epoch is 2, so the finality delay is 8, above 4, and the state leaks.

Its cores for epochs 10, 11 and 12 are all `[0, 1]`, so they are nested (`CoreNested`).

Validators 0 and 1 hold 2,048 ETH each.

Validator 0 set the target flag in the previous epoch and is the voter.

Validator 1 did not and is the absent member, so half of the core is online.

Validator 2, with 64 ETH, is a candidate outside the core.

- `leaks`, `nested`: the state leaks, and its cores are nested.
- `absent_eligible`, `absent_misses`: the absent member is eligible and lacks the target flag.
- `strong_at_half`: at a threshold of 1,024 ETH, twice the absents times it is the voters' stake.
- `frozen_in_leak`: the core for epoch 13 stays `[0, 1]`, though validator 2 waits.
- `not_yet_two_thirds`: at 2,048 ETH the voters do not hold two thirds of the core.
- `two_thirds_at_threshold`: once the absent member is at 1,024 ETH, they do.
-/

namespace EthLib.Consensus.LeakCoreControl

open Base Uint64

/-- The core `[0, 1]` for an epoch. -/
def coreAt (epoch : Epoch) : AttestingSet Preset.minimal :=
  ⟨epoch, ⟨#[0, 1], by decide⟩, ⟨#[], by decide⟩, 0⟩

/-- The leaking state, with an absent member of effective balance `absent`. -/
def stateWith (absent : Gwei) : BeaconState Preset.minimal .pq := { Ring.EnterCoreControl.s0 with
  slot := 88
  finalizedCheckpoint := ⟨2, Vector.replicate 32 0⟩
  validators := .ofData #[Ring.EnterCoreControl.validatorWith 7 2048000000000,
    Ring.EnterCoreControl.validatorWith 8 absent,
    Ring.EnterCoreControl.validatorWith 9 64000000000] (fun h => absurd h (by decide))
  balances := ⟨#[2048000000000, absent, 64000000000], fun h => absurd h (by decide)⟩
  -- Validator 0 set every flag in the previous epoch; validator 1 set none.
  previousEpochParticipation := fun _ => ⟨#[7, 0, 0], fun h => absurd h (by decide)⟩
  -- The ring holds epoch 12 in slot 0, epoch 10 in slot 1 and epoch 11 in slot 2.
  attestingSets := fun _ => #v[coreAt 12, coreAt 10, coreAt 11] }

/-- The state at the start of the leak's count: both members at 2,048 ETH. -/
def state : BeaconState Preset.minimal .pq := stateWith 2048000000000

theorem leaks : isInInactivityLeak state = .ok true := by decide +kernel

theorem nested : CoreNested (by decide) state :=
  ⟨coreAt 10, coreAt 11, coreAt 12, by decide +kernel, by decide +kernel, by decide +kernel,
    List.Sublist.refl _, List.Sublist.refl _⟩

theorem absent_eligible :
    eligibleAtPosition state state.validators.data[1] 1 = true :=
  eligibleAtPosition_of_mem_core (by decide) (show state.validators.data.size ≤ 2 ^ 64 by decide)
    (attestingSet := coreAt 10) (by decide +kernel) (by decide) (by decide) _

theorem absent_misses :
    hasFlag ((state.previousEpochParticipation (by decide)).data[1]!) TIMELY_TARGET_FLAG_INDEX =
      false := by decide +kernel

theorem strong_at_half :
    getTotalBalance state [0] = .ok 2048000000000 ∧
      2 * [1].length * 1024000000000 ≤ (2048000000000 : Gwei).toNat := by decide +kernel

theorem frozen_in_leak :
    (computeCoreIndicesFrom Config.minimal state (by decide) 13 [0, 1, 2]).map (·.2) =
      .ok [0, 1] := by decide +kernel

theorem not_yet_two_thirds :
    getTotalCoreBalance state (by decide) = .ok 4096000000000 ∧
      ¬ 2 * (4096000000000 : Gwei).toNat ≤ 3 * (2048000000000 : Gwei).toNat := by decide +kernel

theorem two_thirds_at_threshold :
    getTotalCoreBalance (stateWith 1024000000000) (by decide) = .ok 3072000000000 ∧
      2 * (3072000000000 : Gwei).toNat ≤ 3 * (2048000000000 : Gwei).toNat := by decide +kernel

#print axioms nested
#print axioms frozen_in_leak
#print axioms two_thirds_at_threshold

end EthLib.Consensus.LeakCoreControl
