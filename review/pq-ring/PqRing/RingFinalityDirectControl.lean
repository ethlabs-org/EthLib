import PqRing.BuilderFinalityDirectControl
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock

/-!
# The direct upgrade keeps a builder with an unfinalized registration registered

It ports `RingFinalityControl` to the direct upgrade of spec `3c2f7efb5`.

`RingFinalityControl` was the control of the ring model's two upgrades.

It is removed from the tree.

Its last public commit is d2aa130ba (PQ-FORK.md, "Review files that are removed").

There `upgradeToIzarRing` dropped a builder registration written after the finalized slot.

This port states the rule on `upgradeToIzar1880` itself, with no ring mirror.

At `3c2f7efb5` the upgrade uses the latest builder registration even if it is unfinalized.

That is the note of `get_eligible_builder_pq_registrations` (izar/fork.md:406-408).

`upgrade_builders_to_izar` keeps a registered builder's withdrawable epoch (izar/fork.md:434-462).

An unregistered builder gets `min(withdrawable_epoch, epoch)` (izar/fork.md:451).

`builder_withdrawable` states this for every successful upgrade and every builder.

It reads off `upgradeToIzar1880_builderFields` and `buildersAndPayments_ok`.

The slot of a registration does not appear in it: `IzarUpgrade.builderKeys` reads no slot.

The `#eval` checks it on the spec's fork case `builders`, as `BuilderFinalityDirectControl` does.

Builder 0 registered at slot 15, after the finalized slot 8, and builder 1 did not register.
-/

namespace EthLib.Consensus.RingFinalityDirectControl

open Base DirectBoundaryControl BuilderFinalityDirectControl

variable {preset : Preset} {config : Config}

/-- After a successful direct upgrade, a builder with a registered key keeps its withdrawable epoch.

The registration may be at any slot.

Any other builder becomes withdrawable by the upgrade epoch. -/
theorem builder_withdrawable {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat} {b : Builder}
    (found : (pre.builders (by decide)).data[i]? = some b) :
    ((post.builders (by decide)).data[i]?).map (·.withdrawableEpoch) =
      some (if ((IzarUpgrade.builderKeys pre)[b.pubkey]?).isSome then b.withdrawableEpoch
        else min b.withdrawableEpoch (getCurrentEpoch pre)) := by
  obtain ⟨-, -, paid, -⟩ := upgradeToIzar1880_builderFields ok
  obtain ⟨-, -, builders, -⟩ := buildersAndPayments_ok paid
  rw [builders, Array.getElem?_map, found]
  rfl

#print axioms builder_withdrawable

/-- Check on the spec's case `builders` that builder 0's key counts and builder 1's does not.

Then the theorem gives `FAR_FUTURE_EPOCH` and the upgrade epoch 2, as the spec's post-state has. -/
def ringRun : IO Unit := do
  let config := { izarConfig with CORE_SIZE := 40, ORBIT_SIZE := 16 }
  let pre ← readState .hegota (buildersPath / "pre.ssz_snappy")
  let spec ← readState .pq (buildersPath / "post.ssz_snappy")
  let builders := (pre.builders (by decide)).data
  let some first := builders[0]? | throw (IO.userError "the case has no builder 0")
  let some second := builders[1]? | throw (IO.userError "the case has no builder 1")
  let keys := IzarUpgrade.builderKeys pre
  check (keys.contains first.pubkey && !keys.contains second.pubkey)
    "builder 0's unfinalized registration counts, and builder 1 has none"
  let predicted := [first, second].map fun b =>
    if (keys[b.pubkey]?).isSome then b.withdrawableEpoch
    else min b.withdrawableEpoch (getCurrentEpoch pre)
  IO.println s!"withdrawable epochs that the theorem gives: {predicted}"
  check (predicted == [FAR_FUTURE_EPOCH, getCurrentEpoch pre])
    "builder 0 keeps FAR_FUTURE_EPOCH, and builder 1 gets the upgrade epoch"
  let .ok post := upgradeToIzar1880 config pre | throw (IO.userError "the upgrade fails")
  let epochs (s : BeaconState Preset.minimal .pq) : List Epoch :=
    ((s.builders (by decide)).data.toList.map (·.withdrawableEpoch)).take 2
  check (epochs post == predicted && epochs spec == predicted)
    "the upgrade and the spec's post-state give those epochs"

#eval ringRun

end EthLib.Consensus.RingFinalityDirectControl
