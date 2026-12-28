import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Networking.Snappy.Block

/-!
# At `IZAR_FORK_EPOCH`, the Heze and Izar justifying steps read different sets

Control for the direct Heze-to-Izar upgrade of ethlabs-org/consensus-specs `3c2f7efb5`.

It asks the question of `BoundaryControl`, the control of the two upgrades.

That control is removed from the tree.

Its last public commit is d2aa130ba (PQ-FORK.md, "Review files that are removed").

The question is which set the justifying steps read for the epoch `IZAR_FORK_EPOCH - 1`.

Heze keeps the Altair `process_justification_and_finalization` (altair/beacon-chain.md:730).

Its target indices come from `get_unslashed_participating_indices` (altair/beacon-chain.md:397).

Those read the active validators, `get_active_validator_indices` (phase0/beacon-chain.md:1469).

The upgrade is due at the first slot of `IZAR_FORK_EPOCH` (izar/fork.md:523-532).

It is one step, `upgrade_to_izar` (izar/fork.md:552), which calls `initialize_attesting_sets` (630).

After that it writes the proposer lookahead (636) and the PTC window (646), which hold no set.

That function writes an empty set for the epoch before the current one (izar/fork.md:362-375).

From Izar the justifying step counts only the core of the epoch's attesting set.

That is `get_core_target_balance` (izar/beacon-chain.md:1950-1957).

`process_justification_and_finalization` reads it at izar/beacon-chain.md:2279-2280.

In EthLib the complete Izar state has the tag `.pq`, and `upgradeToIzar1880` is `upgrade_to_izar`.

The `#eval` at the end runs the spec's fork case `every_validator_registered`.

The spec at `3c2f7efb5` gives it, at slot 16 of the minimal preset with `IZAR_FORK_EPOCH = 2`.

At slot 16 we compare the two voter selectors for epoch 1.

Heze skips justification at slot 15; Izar reads epoch 1 at slot 23.
-/

namespace EthLib.Consensus.DirectBoundaryControl

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The upgrade is one step -/

/-- After Heze the next fork is the Izar state, tagged `.pq`, at `IZAR_FORK_EPOCH`. -/
theorem nextFork_hegota :
    config.nextConsensusFork .hegota = some (.pq, config.IZAR_FORK_EPOCH) := rfl

#print axioms nextFork_hegota

/-- The Izar state has no next fork, so no upgrade is due at it. -/
theorem upgradeDue_pq (post : BeaconState preset .pq) : upgradeDue config ⟨.pq, post⟩ = false := by
  have none : config.nextConsensusFork .pq = none := rfl
  simp [upgradeDue, none]

#print axioms upgradeDue_pq

/-- A Heze state upgrades in one step, to the `.pq` state that `upgradeToIzar1880` gives. -/
theorem upgradeNext_hegota {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) :
    upgradeNext config checks ⟨.hegota, pre⟩ =
      .ok ⟨⟨.pq, post⟩, (by decide : Fork.hegota < Fork.pq)⟩ := by
  simp only [upgradeNext, ok, bind, Except.bind, pure, Except.pure]

#print axioms upgradeNext_hegota

/-- When the upgrade is due at a Heze state, the upgrades of its slot end at the `.pq` state.

No intermediate state is reached between Heze and Izar. -/
theorem processUpgrades_hegota {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (due : upgradeDue config ⟨.hegota, pre⟩ = true) (ok : upgradeToIzar1880 config pre = .ok post) :
    processUpgrades config checks ⟨.hegota, pre⟩ = .ok ⟨.pq, post⟩ := by
  have last : ¬ upgradeDue config (⟨.pq, post⟩ : ForkedBeaconState preset) = true := by
    rw [upgradeDue_pq]
    decide
  rw [processUpgrades, if_pos due, upgradeNext_hegota ok]
  show processUpgrades config checks ⟨.pq, post⟩ = _
  rw [processUpgrades, if_neg last]
  rfl

#print axioms processUpgrades_hegota

/-! ## The two reads -/

/-- The Heze step reads the validators active at the epoch. -/
theorem heze_reads_active (pre : BeaconState preset .hegota) (epoch : Epoch) :
    justificationVoters pre epoch = getActiveValidatorIndices pre epoch := by
  simp only [justificationVoters, (show ¬ Fork.pq ≤ .hegota by decide), ↓reduceDIte]

#print axioms heze_reads_active

/-- After the direct upgrade, a successful read of the epoch before it is the empty set.

`initialize_attesting_sets` writes that set first.

The proposer lookahead and the payload timeliness committees, which come last, write no set. -/
theorem upgradeToIzar1880_previousSet {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet post (by decide) (getCurrentEpoch post - 1) = .ok attestingSet) :
    attestingSet = .empty (getCurrentEpoch post - 1) := by
  obtain ⟨p, q, setsOk, fresh, eq⟩ := upgradeToIzar1880_attestingSets ok
  have versions : post.forkVersions = q.forkVersions := by rw [eq]
  have sets : post.attestingSets = q.attestingSets := by rw [eq]
  have epoch : getCurrentEpoch post = getCurrentEpoch q := by
    rw [eq]
    rfl
  rw [SetsKept.getAttestingSet_eq
    (SetsKept.of_eq (state := q) (after := post) versions sets)] at read
  rw [epoch] at read ⊢
  exact upgradeAttestingSets_previousSet setsOk (fun _ => fresh) read

#print axioms upgradeToIzar1880_previousSet

/-- The upgrade keeps the slot, so the Izar state has the epoch of the Heze state. -/
theorem epoch_post {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) :
    getCurrentEpoch post = getCurrentEpoch pre := by
  simp only [getCurrentEpoch, (upgradeFrame_upgradeToIzar1880 ok).slot]

#print axioms epoch_post

/-- After every successful upgrade, the Izar step reads no validator for the epoch before it.

A failed read gives no validator either. -/
theorem pq_reads_empty {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) :
    justificationVoters post (getCurrentEpoch pre - 1) = [] := by
  rw [← epoch_post ok]
  simp only [justificationVoters, (show Fork.pq ≤ .pq by decide), ↓reduceDIte]
  cases read : getAttestingSet post (by decide) (getCurrentEpoch post - 1) with
  | error _ => rfl
  | ok attestingSet =>
    rw [upgradeToIzar1880_previousSet ok read]
    rfl

#print axioms pq_reads_empty

/-! ## The run on the spec's fork case -/

/-- The configuration of the spec's Izar cases: every fork before Izar at epoch 0, Izar at 2.

These are the values of tests/consensus/pq/README.md. The case has no `config.yaml`. -/
def izarConfig : Config :=
  { Config.minimal with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0, GLOAS_FORK_EPOCH := 0,
    HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := 2 }

/-- The spec's fork case, relative to the root of the repository. -/
def casePath : System.FilePath :=
  "tests/consensus/pq/minimal/izar/fork/fork/pyspec_tests/every_validator_registered"

/-- A state of the minimal preset from an `ssz_snappy` file. -/
def readState (fork : Fork) (path : System.FilePath) : IO (BeaconState Preset.minimal fork) := do
  let .ok bytes := Networking.Snappy.decompress (← IO.FS.readBinFile path)
    | throw (IO.userError s!"{path} does not decompress")
  let .ok state := Serialization.Ssz.SszType.deserialize (BeaconState Preset.minimal fork) bytes
    | throw (IO.userError s!"{path} does not decode")
  return state

/-- Stop with a message unless a check holds. -/
def check (holds : Bool) (what : String) : IO Unit := do
  unless holds do throw (IO.userError s!"check failed: {what}")
  IO.println s!"ok: {what}"

/-- Run the case, print the two reads, and check them against the case's own data. -/
def run : IO Unit := do
  let pre ← readState .hegota (casePath / "pre.ssz_snappy")
  let spec ← readState .pq (casePath / "post.ssz_snappy")
  let epoch := getCurrentEpoch pre
  let before := epoch - 1
  IO.println s!"Heze state: slot {pre.slot}, epoch {epoch}, {pre.validators.data.size} validators"
  check (epoch == izarConfig.IZAR_FORK_EPOCH && pre.slot % Preset.minimal.SLOTS_PER_EPOCH == 0)
    s!"the state is at the first slot of IZAR_FORK_EPOCH = {izarConfig.IZAR_FORK_EPOCH}"
  -- The Heze read, against `is_active_validator` (phase0/beacon-chain.md:1091) on the records.
  let hezeRead := justificationVoters pre before
  let active := (List.range pre.validators.data.size).filter fun i =>
    match pre.validators.data[i]? with
    | some v => v.activationEpoch ≤ before && before < v.exitEpoch
    | none => false
  IO.println s!"Heze read of epoch {before}: {hezeRead.length} validators {hezeRead}"
  check (hezeRead.map (·.toNat) == active)
    s!"the Heze read is the {active.length} validators that the records make active at {before}"
  -- The upgrades of the slot.
  check (upgradeDue izarConfig ⟨.hegota, pre⟩) "the upgrade is due at the Heze state"
  let .ok after := processUpgrades izarConfig .bls ⟨.hegota, pre⟩
    | throw (IO.userError "the upgrades of the slot fail")
  IO.println s!"the upgrades of the slot end at fork {repr after.fork}"
  let .ok next := upgradeNext izarConfig .bls ⟨.hegota, pre⟩
    | throw (IO.userError "the upgrade from Heze fails")
  check (next.val.fork == .pq && !upgradeDue izarConfig next.val)
    "one upgrade reaches the .pq state, and no upgrade follows it"
  if h : after.fork = .pq then
    let post : BeaconState Preset.minimal .pq := h ▸ after.state
    -- The Izar read, against `attesting_sets[epoch % ATTESTING_SET_EPOCHS]` of the spec's state.
    let pqRead := justificationVoters post before
    IO.println s!"Izar read of epoch {before}: {pqRead.length} validators {pqRead}"
    let ring := (spec.attestingSets (by decide)).toArray
    let some written := ring[before.toNat % ring.size]?
      | throw (IO.userError "the spec's ring has no slot for the epoch")
    IO.println (s!"spec set at slot {before.toNat % ring.size}: epoch {written.epoch}, " ++
      s!"core {written.core.data.size}, orbit {written.orbit.data.size}")
    check (written == AttestingSet.empty before) s!"the spec wrote the empty set of epoch {before}"
    check (pqRead.isEmpty) s!"the Izar read of epoch {before} is empty"
    check (post.attestingSets (by decide) == spec.attestingSets (by decide))
      "EthLib's attesting sets equal the spec's"
    let current := justificationVoters post epoch
    IO.println s!"Izar read of epoch {epoch}: {current.length} validators in the core"
    check (hezeRead != pqRead) s!"the two reads of epoch {before} differ"
  else throw (IO.userError "the upgrades of the slot end at another fork")

#eval run

end EthLib.Consensus.DirectBoundaryControl
