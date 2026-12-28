import PqRing.DirectBoundaryControl

/-!
# An unfinalized builder registration still registers its builder at the direct upgrade

Control for the builder half of the registration filter, at the direct upgrade of spec `3c2f7efb5`.

It asks the question of `BuilderFinalityControl`.

That control is removed from the tree.

Its last public commit is d2aa130ba (PQ-FORK.md, "Review files that are removed").

The answer is the opposite of that control's.

There a builder registration written after the finalized slot left its builder unregistered.

At `3c2f7efb5` the upgrade uses the latest builder registration even if it is unfinalized.

That is the note of `get_eligible_builder_pq_registrations` (izar/fork.md:406-408).

That function keeps the registrations of builders that have not started to exit.

It is izar/fork.md:415-428.

`upgrade_builders_to_izar` keeps the withdrawable epoch of a registered builder.

It sets an unregistered builder's withdrawable epoch to `min(withdrawable_epoch, epoch)`.

That is izar/fork.md:434-462.

The `#eval` runs the spec's fork case `builders`, which the spec gives at `3c2f7efb5`.

Its finalized epoch is 1, so its finalized slot is 8, and the upgrade epoch is 2.

Builder 0 registered at slot 15, after the finalized slot, and builder 1 did not register.

So builder 0 keeps its withdrawable epoch `FAR_FUTURE_EPOCH`, and builder 1 gets epoch 2.

Validators keep the finalized filter (izar/fork.md:119-120).
-/

namespace EthLib.Consensus.BuilderFinalityDirectControl

open Base DirectBoundaryControl

/-- The spec's fork case `builders`. -/
def buildersPath : System.FilePath :=
  "tests/consensus/pq/minimal/izar/fork/fork/pyspec_tests/builders"

/-- Run the case and check the two builders against the rule and the spec's post-state. -/
def buildersRun : IO Unit := do
  -- The case's `config.yaml` sets these two sizes.
  let config := { izarConfig with CORE_SIZE := 40, ORBIT_SIZE := 16 }
  let pre ← readState .hegota (buildersPath / "pre.ssz_snappy")
  let spec ← readState .pq (buildersPath / "post.ssz_snappy")
  let finalizedSlot := pre.finalizedCheckpoint.epoch * Preset.minimal.SLOTS_PER_EPOCH
  let builders := (pre.builders (by decide)).data
  let registrations := (pre.builderPqRegistrations (by decide)).data
  let some first := builders[0]? | throw (IO.userError "the case has no builder 0")
  let some second := builders[1]? | throw (IO.userError "the case has no builder 1")
  let slotOf (b : Builder) : Option Slot :=
    (registrations.find? (·.builderPubkey.bytes == b.pubkey.bytes)).map (·.slot)
  IO.println s!"finalized slot {finalizedSlot}, upgrade epoch {getCurrentEpoch pre}"
  IO.println s!"builder 0 registered at {slotOf first}, builder 1 at {slotOf second}"
  check (slotOf first |>.any (finalizedSlot < ·)) "builder 0 registered after the finalized slot"
  check (slotOf second).isNone "builder 1 did not register"
  check (first.withdrawableEpoch == FAR_FUTURE_EPOCH &&
      second.withdrawableEpoch == FAR_FUTURE_EPOCH)
    "neither builder has started to exit"
  let .ok post := upgradeToIzar1880 config pre | throw (IO.userError "the upgrade fails")
  let epochs (s : BeaconState Preset.minimal .pq) : List Epoch :=
    (s.builders (by decide)).data.toList.map (·.withdrawableEpoch)
  IO.println s!"withdrawable epochs after the upgrade: {epochs post}"
  check ((epochs post).take 2 == [FAR_FUTURE_EPOCH, getCurrentEpoch pre])
    "builder 0 keeps its registration, and builder 1 exits at the upgrade epoch"
  check (epochs post == epochs spec) "the builders' withdrawable epochs equal the spec's"

#eval buildersRun

end EthLib.Consensus.BuilderFinalityDirectControl
