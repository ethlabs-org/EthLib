import PqRing.BuilderFinalityControl
import PqRing.Upgrade

/-!
# The ring's upgrade leaves a builder with an unfinalized registration unregistered

Control for the finality filter of the ring model's upgrade (pq-orbit-swarm task 421).

From pq-orbit ab9d310cc `upgrade_to_pq` drops each registration written after the finalized slot.

The ring's `upgradeToPqRing` now applies EthLib's `removeUnfinalizedPqRegistrations` first.

`hezeBuilders` is BuilderFinalityControl's Heze state, finalized at slot 0, with two builders.

- Builder 0 registered at slot 0, the finalized slot: it keeps its registration.
- Builder 1 registered at slot 1, one slot later: it counts as unregistered.

After any successful ring upgrade builder 0 has no withdrawable epoch.

Builder 1 is withdrawable at the upgrade epoch, 10.

`ring_unfinalized_builder_exited` reads it off `upgradeToPqRing_agrees`.

Before task 421 the ring read the unfiltered registrations.

There builder 1 kept its registration and its withdrawable epoch, so the statement was false.

The theorem holds vacuously if the ring upgrade of `hezeBuilders` fails.

The kernel does not reduce that upgrade, so no kernel-checked witness of its success is given.

An executable check below runs it in compiled code at every `lake build PqRing` instead.

It fails the build when the upgrade errors, or when builder 0 or 1 has another withdrawable epoch.

That check is a regression test, not a kernel witness.

The state is constructed, not a run from genesis.
-/

namespace EthLib.Consensus.RingFinalityControl

open Base Uint64 EthLib.Consensus.Ring
open BoundaryControl (config)
open BuilderFinalityControl (hezeBuilders)

/-- After a successful ring upgrade, builder 0 has no withdrawable epoch, and builder 1 exits at 10.
-/
theorem ring_unfinalized_builder_exited {r : RingState Preset.minimal}
    (ok : upgradeToPqRing config RingConfig.minimal hezeBuilders = .ok r) :
    ((r.beacon.builders (by decide)).data[0]?).map (·.withdrawableEpoch) = some FAR_FUTURE_EPOCH ∧
      ((r.beacon.builders (by decide)).data[1]?).map (·.withdrawableEpoch) = some 10 := by
  obtain ⟨post, lookahead, libOk, beacon⟩ := upgradeToPqRing_agrees ok
  rw [beacon]
  exact BuilderFinalityControl.unfinalized_builder_exited (post := post) libOk

#print axioms ring_unfinalized_builder_exited

/-! The executable check, not a kernel witness: compiled code runs the ring upgrade.

`#guard_msgs` fails the build unless it succeeds with withdrawable epochs `FAR_FUTURE_EPOCH`, 10. -/

/-- info: true -/
#guard_msgs in
#eval match upgradeToPqRing config RingConfig.minimal hezeBuilders with
  | .ok r =>
    ((r.beacon.builders (by decide)).data.map Builder.withdrawableEpoch).toList ==
      [FAR_FUTURE_EPOCH, 10]
  | .error _ => false

end EthLib.Consensus.RingFinalityControl
