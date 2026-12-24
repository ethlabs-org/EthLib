import EthLib.Consensus.Transition.Basic
import EthLib.Consensus.Transition.Payload
import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Transition.Withdrawals
import EthLib.Consensus.Exports.Transition

/-!
# Replay of seeded Izar cases through EthLib's specification

It runs each case of `generate.py` as `izarStep` of `scripts/KnownAnswers.lean` runs a fixed vector.

It writes what EthLib gives next to each case, and `replay.py` compares.
-/

-- It calls the same definitions with the same configuration and the same signature checks.
--
-- Run it as `lake env lean --run scripts/izar_seeded_replay/Replay.lean <cases>`.
--
-- Each case directory receives `ethlib.txt`, and `ethlib.ssz` when the step succeeds.
--
-- The first line of `ethlib.txt` is `post`, `rejected` or `harness`, then a reason or a flag.
--
-- `harness` marks a case that this program could not run, which is never a rejection.

open EthLib

namespace IzarSeededReplay

/-- The configuration of the Heze cases of `known-answers`: every fork at epoch 0. -/
def pqTestConfig : Consensus.Config :=
  { Consensus.Config.minimal with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0, GLOAS_FORK_EPOCH := 0,
    HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := 0 }

/-- The configuration of the Izar cases of `known-answers`: Izar at epoch 2, earlier forks at 0.

The generator sets the same schedule through the fixed generators that it imports. -/
def izarTestConfig : Consensus.Config :=
  { pqTestConfig with IZAR_FORK_EPOCH := 2 }

/-- The configuration of a case: `izarTestConfig` with the values of its `config.yaml`.

The keys are the seven that `reftestConfig` of `known-answers` reads.

Any other key, or a value that is not a number, is an error of the harness. -/
def caseConfig (text : String) : Except String Consensus.Config := do
  let mut config := izarTestConfig
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let [key, raw] := line.splitOn ": " | throw s!"malformed configuration line {line}"
    let some number := raw.toNat? | throw s!"the value of {key} is not a number"
    let value := number.toUInt64
    config ← match key with
      | "CORE_SIZE" => pure { config with CORE_SIZE := value }
      | "ORBIT_SIZE" => pure { config with ORBIT_SIZE := value }
      | "CONSOLIDATION_CHURN_LIMIT_QUOTIENT" =>
        pure { config with CONSOLIDATION_CHURN_LIMIT_QUOTIENT := value }
      | "CHURN_LIMIT_QUOTIENT_GLOAS" => pure { config with CHURN_LIMIT_QUOTIENT_GLOAS := value }
      | "MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA" =>
        pure { config with MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := value }
      | "MIN_VALIDATOR_WITHDRAWABILITY_DELAY" =>
        pure { config with MIN_VALIDATOR_WITHDRAWABILITY_DELAY := value }
      | "SHARD_COMMITTEE_PERIOD" => pure { config with SHARD_COMMITTEE_PERIOD := value }
      | key => throw s!"unsupported configuration key {key}"
  return config

/-- What EthLib gives for a case. -/
inductive Outcome where
  /-- The step succeeds, with the bytes of the state after it. -/
  | post (bytes : ByteArray)
  /-- The step rejects; for a block, whether its processing fails without the checks too. -/
  | rejected (processingFails : Option Bool)
  /-- The case could not run, so it says nothing about the specification. -/
  | harness (reason : String)

/-- The bytes of a file, or none when it is absent. -/
def readBytes? (path : System.FilePath) : IO (Option ByteArray) := do
  if !(← path.pathExists) then return none
  return some (← IO.FS.readBinFile path)

/-- The Izar state of some bytes, or none when they do not decode. -/
def izarState (bytes : ByteArray) : Option (Consensus.BeaconState Consensus.Preset.minimal .pq) :=
  (Serialization.Ssz.SszType.deserialize _ bytes).toOption

/-- The outcome of a step, as `stepOutcome` of `known-answers` reads it.

An error with code 0, such as an input that does not decode, is an error of the harness. -/
def stepOutcome {fork : Base.Fork}
    (result : EthLib.Exports.Result (Consensus.BeaconState Consensus.Preset.minimal fork)) :
    Outcome :=
  match result with
  | .ok state => match Serialization.Ssz.SszType.serialize state with
    | .ok bytes => .post bytes
    | .error _ => .harness "the state after the step has no encoding"
  | .error (0, reason) => .harness reason
  | .error _ => .rejected none

/-- The state after the signed blocks of a case, as `izarBlocks` of `known-answers` runs them.

Only the last block may be rejected.

Its processing then runs again without the checks of its signature and state root.

The outcome records whether that fails too. -/
def blocks (config : Consensus.Config) (case : System.FilePath)
    (pre : Consensus.BeaconState Consensus.Preset.minimal .pq) : IO Outcome := do
  let mut state := pre
  let mut number := 0
  while ← (case / s!"blocks_{number}.ssz").pathExists do
    let some block := (← readBytes? (case / s!"blocks_{number}.ssz")).bind fun bytes =>
        (Serialization.Ssz.SszType.deserialize
          (Consensus.SignedBeaconBlock Consensus.Preset.minimal .pq) bytes).toOption
      | return .harness "a block does not decode"
    number := number + 1
    match Consensus.stateTransition config .bls (.constant true) state block with
    | .ok after => state := after
    | .error _ =>
      if ← (case / s!"blocks_{number}.ssz").pathExists then
        return .harness "a block before the last one is rejected"
      let processed := Consensus.stateTransition config .bls (.constant true) state block
        (validateResult := false)
      return .rejected (some !processed.isOk)
  if number == 0 then return .harness "the case has no block"
  return stepOutcome (.ok state)

/-- The outcome of one case, by its group and handler, as `izarStep` of `known-answers`. -/
def step (group handler : String) (case : System.FilePath) : IO Outcome := do
  let config ← match caseConfig (← IO.FS.readFile (case / "config.yaml")) with
    | .ok config => pure config
    | .error reason => return .harness reason
  let some pre ← readBytes? (case / "pre.ssz") | return .harness "the case has no state"
  if group == "fork" then
    -- Heze upgrades directly to the complete Izar state, tagged `.pq`.
    let some state := (Serialization.Ssz.SszType.deserialize
      (Consensus.BeaconState Consensus.Preset.minimal .hegota) pre).toOption
      | return .harness "the state does not decode"
    match Consensus.upgradeNext config .bls ⟨.hegota, state⟩ with
    | .ok post =>
      if h : post.val.fork = .pq then return stepOutcome (.ok (h ▸ post.val.state))
      else return .harness "the upgrade gives another fork"
    | .error _ => return .rejected none
  let some state := izarState pre | return .harness "the state does not decode"
  match group, handler with
  | "operations", _ =>
    let operation := (← readBytes? (case / s!"{handler}.ssz")).getD ByteArray.empty
    return stepOutcome (Consensus.Exports.runOperation config .bls true handler state operation)
  | "epoch_processing", _ =>
    return stepOutcome (Consensus.Exports.runEpochStep config handler state)
  | "sanity", "slots" =>
    let text ← IO.FS.readFile (case / "slots.txt")
    let some slots := ((text.splitOn "\n").headD "").trimAscii.toString.toNat?
      | return .harness "the case has no count of slots"
    return stepOutcome (EthLib.Exports.toResult none
      (Consensus.processSlots config .bls state (state.slot + slots.toUInt64)))
  | "sanity", "blocks" => blocks config case state
  | _, _ => return .harness s!"no step for {group}/{handler}"

/-- The subdirectories of a directory, in order. -/
def subdirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let dirs ← entries.filterM fun e => e.path.isDir
  return (dirs.map (·.path)).qsort (·.toString < ·.toString)

/-- Write the outcome of a case next to it. -/
def record (case : System.FilePath) (outcome : Outcome) : IO Unit := do
  match outcome with
  | .post bytes =>
    IO.FS.writeBinFile (case / "ethlib.ssz") bytes
    IO.FS.writeFile (case / "ethlib.txt") "post\n"
  | .rejected none => IO.FS.writeFile (case / "ethlib.txt") "rejected\n"
  | .rejected (some fails) =>
    IO.FS.writeFile (case / "ethlib.txt") s!"rejected\nprocessing_fails: {fails}\n"
  | .harness reason => IO.FS.writeFile (case / "ethlib.txt") s!"harness\n{reason}\n"

end IzarSeededReplay

/-- Run every case under the directory: `<seed>/<group>/<handler>/<case>`. -/
def main (args : List String) : IO UInt32 := do
  let some root := args.head? | do
    IO.eprintln "usage: Replay.lean <cases>"
    return 2
  for seed in ← IzarSeededReplay.subdirs root do
    for group in ← IzarSeededReplay.subdirs seed do
      for handler in ← IzarSeededReplay.subdirs group do
        for case in ← IzarSeededReplay.subdirs handler do
          let start ← IO.monoMsNow
          let outcome ← IzarSeededReplay.step (group.fileName.getD "")
            (handler.fileName.getD "") case
          IzarSeededReplay.record case outcome
          IO.println s!"ran {case} in {(← IO.monoMsNow) - start} ms"
  return 0
