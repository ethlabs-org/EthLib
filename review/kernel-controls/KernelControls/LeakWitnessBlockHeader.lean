import KernelControls.LeakWitnessRoots

/-!
# The header stage of the block of slot 98 in the leaking-run witness

Checked in the kernel for pq-orbit-swarm task 442.

The header stage hashes the body of the block, and that hash ran out of 30 GiB in the kernel.

No later step of the run reads the body root, so `h98` holds it as the term `bodyRootOf`.

The check leaves out the header's body root, and `processBlockHeader_eq` gives it.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

/-- Two states equal but for the body roots of their latest headers are equal when those agree. -/
theorem eq_of_withoutBodyRoot {a b : BeaconState Preset.minimal .pq}
    (same : withoutBodyRoot a = withoutBodyRoot b)
    (root : a.latestBlockHeader.bodyRoot = b.latestBlockHeader.bodyRoot) : a = b := by
  have header : a.latestBlockHeader = b.latestBlockHeader := by
    have heads := congrArg BeaconState.latestBlockHeader same
    simp only [withoutBodyRoot] at heads
    revert heads root
    generalize a.latestBlockHeader = x
    generalize b.latestBlockHeader = y
    cases x
    cases y
    simp_all
  have rest := congrArg withoutHeader same
  simp only [withoutHeader, withoutBodyRoot] at rest
  exact eq_of_withoutHeader rest header

set_option maxHeartbeats 0 in
/-- The header stage of the block of slot 98, with the body roots left out. -/
theorem header98_checked : (processBlockHeader s98 block98).toOption.map
    (fun a => stateEq (withoutBodyRoot a) (withoutBodyRoot h98)) = some true := by
  decide +kernel

/-- The header of the block of slot 98. -/
theorem header98 : processBlockHeader s98 block98 = .ok h98 := by
  have checked := header98_checked
  cases computed : processBlockHeader s98 block98 with
  | error => simp [computed, Except.toOption] at checked
  | ok a =>
    simp only [computed, Except.toOption, Option.map_some, Option.some.injEq] at checked
    obtain ⟨root, rooted, rfl⟩ := processBlockHeader_eq computed
    refine congrArg Except.ok
      (eq_of_withoutBodyRoot (eq_of_stateEq checked (by unfold h98; rfl)) ?_)
    unfold h98 bodyRootOf
    simp only [rooted]

end EthLib.Consensus.LeakWitness
