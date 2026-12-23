import PqRing.BoundaryControl

/-!
# A builder registration written after the finalized slot leaves its builder unregistered

Control for the builder half of pq-orbit ab9d310cc (pq-orbit-swarm task 403).

From ab9d310cc `upgrade_to_pq` drops each builder registration written after the finalized slot.

From b73d7584e that filter is in `upgrade_to_izar`, and `upgrade_to_pq` keeps the builders.

It already did so for validators.

`hezeBuilders` is BoundaryControl's Heze state, finalized at slot 0, with two builders.

- Builder 0 registered at slot 0, the finalized slot: it keeps its registration.
- Builder 1 registered at slot 1, one slot later: it counts as unregistered.

After any successful upgrades to Izar and then PQ builder 0 has no withdrawable epoch.

Builder 1 is withdrawable at the upgrade epoch, 10.

`unfinalized_builder_exited_exists` shows such upgrades.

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
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 40 (key + 1), slot⟩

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

/-- After successful upgrades, builder 0 keeps no withdrawable epoch, and builder 1 exits at 10.
-/
theorem unfinalized_builder_exited {mid : BeaconState Preset.minimal .izar}
    {post : BeaconState Preset.minimal .pq} (izar : upgradeToIzar config hezeBuilders = .ok mid)
    (ok : upgradeToPq config mid = .ok post) :
    ((post.builders (by decide)).data[0]?).map (·.withdrawableEpoch) = some FAR_FUTURE_EPOCH ∧
      ((post.builders (by decide)).data[1]?).map (·.withdrawableEpoch) = some 10 := by
  -- The upgrade to Izar computes the builders, and the upgrade to PQ keeps them.
  obtain ⟨-, -, builders, -⟩ := upgradeToIzar_builderFields izar rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kept, -⟩ := upgradeToPq_carry ok
  rw [kept, builders]
  decide +kernel

/-- Such upgrades exist, so `unfinalized_builder_exited` is not vacuous. -/
theorem unfinalized_builder_exited_exists :
    ∃ mid post, upgradeToIzar config hezeBuilders = .ok mid ∧ upgradeToPq config mid = .ok post ∧
      ((post.builders (by decide)).data[1]?).map (·.withdrawableEpoch) = some 10 := by
  obtain ⟨mid, post, izar, ok⟩ := BoundaryControl.upgrade_ok (pre := hezeBuilders)
    (by decide +kernel) (by unfold PqFinalizedNotAhead; decide +kernel)
    (of_decide_eq_true (by decide +kernel))
  exact ⟨mid, post, izar, ok, (unfinalized_builder_exited izar ok).2⟩

#print axioms unfinalized_builder_exited
#print axioms unfinalized_builder_exited_exists

end EthLib.Consensus.BuilderFinalityControl
