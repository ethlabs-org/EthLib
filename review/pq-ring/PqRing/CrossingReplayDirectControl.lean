import PqRing.DirectBoundaryControl
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Assembly

/-!
# The replay of the direct upgrade into Izar lists no crossing

Control for `within : PqUncrossed u.fork v.fork`.

It was a premise of `upgradeBalanceReplay_electra_nil`.

That theorem no longer takes it (Apriori/Assembly.lean:1536).

The control shows why an empty replay does not imply unchanged balances.

It asks the question of `CrossingReplayControl` for the direct upgrade of spec `3c2f7efb5`.

That control is removed from the tree.

Its last public commit is d2aa130ba (PQ-FORK.md, "Review files that are removed").

There the replay listed the crossing from the Izar state to the PQ state, so its conclusion failed.

From Electra onward, `upgradeBalanceReplay` records a crossing only from `.izar`.

It also records one from Deneb (DirectSafety/IntervalFunding.lean:1366).

The direct upgrade has no Izar state, so its replay lists nothing, and `crossings = []` holds.

The span still fails `PqUncrossed`, since the upgrades cross from Heze into `.pq`.

The replay leaves out the balances that the direct upgrade moves by consolidations.

That is `process_consolidations` (izar/fork.md:233), which the replay does not record.

A separate funding bound still takes `within` for that reason (DirectSafety/FundingSlot.lean:197).

`upgrades_crossing` covers every Heze state whose upgrade is due and succeeds.

There the upgrades reach the `.pq` state, the span is not `PqUncrossed`, and the replay is empty.

The `#eval` runs the same on the spec's fork case `consolidations`, whose upgrade moves balances.
-/

namespace EthLib.Consensus.CrossingReplayDirectControl

open Base DirectSafety DirectBoundaryControl

variable {preset : Preset} {config : Config}

/-- The upgrades due at a Heze state reach the `.pq` state, cross into it, and replay nothing. -/
theorem upgrades_crossing (checks : SignatureChecks) {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (due : upgradeDue config ⟨.hegota, pre⟩ = true)
    (ok : upgradeToIzar1880 config pre = .ok post) :
    processUpgrades config checks ⟨.hegota, pre⟩ = .ok ⟨.pq, post⟩ ∧
      ¬ PqUncrossed Fork.hegota Fork.pq ∧
      upgradeBalanceReplay (config := config) (checks := checks) ⟨.hegota, pre⟩ = .ok [] := by
  have notDue := upgradeDue_pq (config := config) post
  refine ⟨processUpgrades_hegota due ok, by decide, ?_⟩
  rw [upgradeBalanceReplay]
  simp only [due, ↓reduceIte, upgradeNext_hegota (checks := checks) ok, bind, Except.bind]
  rw [upgradeBalanceReplay]
  simp [notDue, pure, Except.pure]

#print axioms upgrades_crossing

/-- The spec's fork case `consolidations`, whose upgrade moves balances between validators. -/
def consolidationsPath : System.FilePath :=
  "tests/consensus/pq/minimal/izar/fork/fork/pyspec_tests/consolidations"

/-- Run the upgrades and the replay on the case, and check the crossing and the empty replay. -/
def crossingRun : IO Unit := do
  -- The case's `config.yaml` sets these two sizes.
  let config := { izarConfig with CORE_SIZE := 40, ORBIT_SIZE := 16 }
  let pre ← readState .hegota (consolidationsPath / "pre.ssz_snappy")
  let spec ← readState .pq (consolidationsPath / "post.ssz_snappy")
  check (upgradeDue config ⟨.hegota, pre⟩) "the upgrade is due at the Heze state"
  let .ok after := processUpgrades config .bls ⟨.hegota, pre⟩
    | throw (IO.userError "the upgrades of the slot fail")
  check (after.fork == .pq) "the upgrades of the slot reach the .pq state"
  -- Balances move: validator 10 gains, as the spec's post-state shows.
  let moved := (List.range pre.balances.data.size).filter fun i =>
    pre.balances.data[i]? != spec.balances.data[i]?
  IO.println s!"balances that the spec's upgrade changes: {moved}"
  check (!moved.isEmpty) "the spec's upgrade moves balances"
  let .ok events := upgradeBalanceReplay (config := config) (checks := .bls) ⟨.hegota, pre⟩
    | throw (IO.userError "the replay fails")
  IO.println s!"replayed events: {events.length}"
  check events.isEmpty "the replay of the direct upgrade lists no event"

#eval crossingRun

end EthLib.Consensus.CrossingReplayDirectControl
