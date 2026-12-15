import PqRing.ReservedCrossingControl

/-!
# A builder registration written after the finalized slot leaves its builder unregistered

Control for the builder half of pq-orbit ab9d310cc (pq-orbit-swarm task 403).

From ab9d310cc `upgrade_to_pq` drops each builder registration written after the finalized slot.

It already did so for validators.

`hezeBuilders` is BoundaryControl's Heze state, finalized at slot 0, with two builders.

- Builder 0 registered at slot 0, the finalized slot: it keeps its registration.
- Builder 1 registered at slot 1, one slot later: it counts as unregistered.

After any successful upgrade builder 0 has no withdrawable epoch.

Builder 1 is withdrawable at the upgrade epoch, 10.

`unfinalized_builder_exited_exists` shows such an upgrade.

It reads the upgrade from `ReservedCrossingControl.upgrade_ok`.

The facts that lemma reads after the merge name no state.

Before ab9d310cc the filter left builder registrations alone.

There builder 1 kept its registration and its withdrawable epoch.

So there `unfinalized_builder_exited` is false.

The state is constructed, not a run from genesis.
-/

namespace EthLib.Consensus.BuilderFinalityControl

open Base Uint64 Serialization.Ssz
open BoundaryControl (config)

/-- A builder with the key bytes `key` and no withdrawable epoch. -/
def builder (key : UInt8) : Builder :=
  ⟨⟨Vector.replicate 48 key⟩, 0, Vector.replicate 20 key, 1000000000, 0, FAR_FUTURE_EPOCH,
    Validator.zeroKey⟩

/-- The registration of builder `key`, last written at `slot`. -/
def builderRegistration (key : UInt8) (slot : Slot) : BuilderPQRegistration :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 36 (key + 1), slot⟩

/-- BoundaryControl's Heze state with builder 0 registered at slot 0 and builder 1 at slot 1. -/
def hezeBuilders : BeaconState Preset.minimal .hegota :=
  { BoundaryControl.heze with
    builders := fun _ => ⟨#[builder 50, builder 51]⟩
    builderPqRegistrations := fun _ => ⟨#[builderRegistration 50 0, builderRegistration 51 1]⟩ }

/-- The finalized slot of `hezeBuilders` is 0, and the two registrations are at slots 0 and 1. -/
theorem slots_hezeBuilders :
    hezeBuilders.finalizedCheckpoint.epoch = 0 ∧
      ((hezeBuilders.builderPqRegistrations (by decide)).data.map (·.slot)) = #[0, 1] := by
  decide +kernel

/-- The upgrade reads every registration of the filtered `hezeBuilders`.

Each is a self-registration.

No derived key equals a registration's key (`ReservedCrossingControl.kept_of_bytes`). -/
theorem kept_hezeBuilders :
    upgradeValidatorRegistrations (removeUnfinalizedPqRegistrations hezeBuilders) =
      ((removeUnfinalizedPqRegistrations hezeBuilders).validatorPqRegistrations
        (by decide)).data :=
  ReservedCrossingControl.kept_of_bytes
    (ReservedCrossingControl.derived_of_keys (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- The getter reads every registration of the filtered `hezeBuilders`. -/
theorem got_hezeBuilders :
    getValidatorPqRegistrations (removeUnfinalizedPqRegistrations hezeBuilders) =
      ((removeUnfinalizedPqRegistrations hezeBuilders).validatorPqRegistrations
        (by decide)).data :=
  ReservedCrossingControl.got_of_bytes
    (ReservedCrossingControl.derived_of_keys (by decide +kernel)) (by decide +kernel)

/-- The builders that the upgrade computes from the merged `hezeBuilders`.

Builder 0 keeps no withdrawable epoch, and builder 1 exits at 10.

The kernel evaluates the merge through `ReservedCrossingControl.passWith`. -/
theorem builders_merged :
    (match mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations hezeBuilders) with
      | .ok m => decide ((((computeBuilders m).data[0]?).map (·.withdrawableEpoch) =
          some FAR_FUTURE_EPOCH) ∧
          (((computeBuilders m).data[1]?).map (·.withdrawableEpoch) = some 10))
      | .error _ => false) = true := by
  rw [ReservedCrossingControl.merge_eq kept_hezeBuilders got_hezeBuilders]
  decide +kernel

/-- After a successful upgrade, builder 0 keeps no withdrawable epoch, and builder 1 exits at 10.
-/
theorem unfinalized_builder_exited {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config hezeBuilders = .ok post) :
    ((post.builders (by decide)).data[0]?).map (·.withdrawableEpoch) = some FAR_FUTURE_EPOCH ∧
      ((post.builders (by decide)).data[1]?).map (·.withdrawableEpoch) = some 10 := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨-, -, builders, -, -, -⟩ := upgradeToPq_builderFields ok mergeOk
  have facts := builders_merged
  rw [mergeOk] at facts
  rw [builders]
  exact of_decide_eq_true facts

/-- Such an upgrade exists, so `unfinalized_builder_exited` is not vacuous. -/
theorem unfinalized_builder_exited_exists :
    ∃ post, upgradeToPq config hezeBuilders = .ok post ∧
      ((post.builders (by decide)).data[1]?).map (·.withdrawableEpoch) = some 10 := by
  obtain ⟨post, ok⟩ := ReservedCrossingControl.upgrade_ok (pre := hezeBuilders)
    (by decide +kernel) (by decide +kernel) (by unfold BalancesMatch; decide +kernel)
    (by rw [kept_hezeBuilders]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold PqFinalizedNotAhead; decide +kernel)
    (by rw [ReservedCrossingControl.merge_eq kept_hezeBuilders got_hezeBuilders]; decide +kernel)
  exact ⟨post, ok, (unfinalized_builder_exited ok).2⟩

#print axioms unfinalized_builder_exited
#print axioms unfinalized_builder_exited_exists

end EthLib.Consensus.BuilderFinalityControl
