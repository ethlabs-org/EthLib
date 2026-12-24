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
-- `replay.py` runs it as `lake env lean --run scripts/izar_seeded_replay/Replay.lean`.
--
-- It reads one case directory from each line of its input, runs it, and prints `done` with it.
--
-- It reads the next line only after that, so `replay.py` stops it before the next case.
--
-- Each case directory receives `ethlib.txt`, and `ethlib.ssz` when the step succeeds.
--
-- `ethlib.txt` is `post`, `rejected` with the code and message of the error, or `harness`.
--
-- A rejected block also gives whether, and why, it fails without its signature and root checks.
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

Any other key, a value that is not a number or one of `2^64` or more is an error of the harness. -/
def caseConfig (text : String) : Except String Consensus.Config := do
  let mut config := izarTestConfig
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let [key, raw] := line.splitOn ": " | throw s!"malformed configuration line {line}"
    let some number := raw.toNat? | throw s!"the value of {key} is not a number"
    if number ≥ 2 ^ 64 then throw s!"the value of {key} does not fit 64 bits"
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

/-- The handlers of the block operations that the generator writes. -/
def operations : List String :=
  ["deposit_request", "withdrawal_request", "consolidation_request", "builder_deposit_request",
    "builder_exit_request", "attestation", "proposer_slashing", "attester_slashing", "withdrawals"]

/-- The steps of the epoch transition that the generator writes. -/
def epochSteps : List String :=
  ["justification_and_finalization", "inactivity_updates", "rewards_and_penalties",
    "registry_updates", "slashings", "pending_deposits", "pending_consolidations",
    "builder_pending_payments", "effective_balance_updates", "slashings_reset",
    "randao_mixes_reset", "historical_summaries_update", "participation_flag_updates",
    "proposer_lookahead", "attesting_set_update", "ptc_window"]

/-- Whether a group and a handler name a step that the generator writes. -/
def knownStep (group handler : String) : Bool :=
  match group with
  | "fork" => handler == "fork"
  | "operations" => operations.contains handler
  | "epoch_processing" => epochSteps.contains handler
  | "sanity" => handler == "slots" || handler == "blocks"
  | _ => false

/-- What EthLib gives for a case. -/
inductive Outcome where
  /-- The step succeeds, with the bytes of the state after it. -/
  | post (bytes : ByteArray)
  /-- The specification rejects the step, with the code and the message of its error.

  For a block, `unchecked` is the run without the checks of its signature and state root.

  It is `some none` when that run passes, and holds its error when it fails. -/
  | rejected (code : UInt32) (message : String) (unchecked : Option (Option (UInt32 × String)))
  /-- The case could not run, so it says nothing about the specification. -/
  | harness (reason : String)

/-- Whether a message holds a text. -/
def mentions (message text : String) : Bool :=
  (message.splitOn text).length > 1

/-- Whether an error is internal, not a rejection by the specification's rules.

Code 0 is an argument that does not read, and code 2 a root with no value.

An accessor error, code 1, is internal when its root has no value or its rule is missing. -/
def internal (code : UInt32) (message : String) : Bool :=
  code == 0 || code == 2 ||
    (code == 1 && (mentions message "AccessorError.ssz" ||
      mentions message "AccessorError.forkNotYetSpecified"))

/-- The bytes of a file, or none when it is absent. -/
def readBytes? (path : System.FilePath) : IO (Option ByteArray) := do
  if !(← path.pathExists) then return none
  return some (← IO.FS.readBinFile path)

/-- The Izar state of some bytes, or none when they do not decode. -/
def izarState (bytes : ByteArray) : Option (Consensus.BeaconState Consensus.Preset.minimal .pq) :=
  (Serialization.Ssz.SszType.deserialize _ bytes).toOption

/-- The outcome of a step, as `stepOutcome` of `known-answers` reads it, with internal errors apart.
-/
def stepOutcome {fork : Base.Fork}
    (result : EthLib.Exports.Result (Consensus.BeaconState Consensus.Preset.minimal fork)) :
    Outcome :=
  match result with
  | .ok state => match Serialization.Ssz.SszType.serialize state with
    | .ok bytes => .post bytes
    | .error _ => .harness "the state after the step has no encoding"
  | .error (code, message) =>
    if internal code message then .harness s!"internal error {code}: {message}"
    else .rejected code message none

/-- The outcome of a transition of the specification, its error read as the exports read it. -/
def transitionOutcome {fork : Base.Fork}
    (result : Except Consensus.TransitionError
      (Consensus.BeaconState Consensus.Preset.minimal fork)) : Outcome :=
  stepOutcome (EthLib.Exports.toResult none result)

/-- The state after the signed blocks of a case, as `izarBlocks` of `known-answers` runs them.

Only the last block may be rejected.

Its processing then runs again without the checks of its signature and state root.

The outcome records whether that fails too, unless that run fails with an internal error. -/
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
    | .error error =>
      match transitionOutcome (fork := .pq) (.error error) with
      | .harness reason => return .harness reason
      | .post _ => return .harness "an error gives a state"
      | .rejected code message _ =>
        if ← (case / s!"blocks_{number}.ssz").pathExists then
          return .harness "a block before the last one is rejected"
        let unchecked := transitionOutcome
          (Consensus.stateTransition config .bls (.constant true) state block
            (validateResult := false))
        match unchecked with
        | .harness reason => return .harness reason
        | .post _ => return .rejected code message (some none)
        | .rejected again reason _ => return .rejected code message (some (some (again, reason)))
  if number == 0 then return .harness "the case has no block"
  return transitionOutcome (.ok state)

/-- The outcome of one case, by its group and handler, as `izarStep` of `known-answers`. -/
def step (group handler : String) (case : System.FilePath) : IO Outcome := do
  if !knownStep group handler then return .harness s!"no step for {group}/{handler}"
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
      if h : post.val.fork = .pq then return transitionOutcome (.ok (h ▸ post.val.state))
      else return .harness "the upgrade gives another fork"
    | .error error =>
      return transitionOutcome (fork := .pq) (.error error)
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
    if slots ≥ 2 ^ 64 then return .harness "the count of slots does not fit 64 bits"
    let target := state.slot + slots.toUInt64
    return transitionOutcome (Consensus.processSlots config .bls state target)
  | "sanity", "blocks" => blocks config case state
  | _, _ => return .harness s!"no step for {group}/{handler}"

/-- A message on one line, so that a record keeps its shape. -/
def oneLine (message : String) : String :=
  message.replace "\n" " "

/-- Write the outcome of a case next to it, as one complete record. -/
def record (case : System.FilePath) (outcome : Outcome) : IO Unit := do
  match outcome with
  | .post bytes =>
    IO.FS.writeBinFile (case / "ethlib.ssz") bytes
    IO.FS.writeFile (case / "ethlib.txt") "post\n"
  | .rejected code message unchecked =>
    let head := s!"rejected\ncode: {code}\nerror: {oneLine message}\n"
    let tail := match unchecked with
      | none => ""
      | some none => "processing_fails: false\n"
      | some (some (again, reason)) =>
        s!"processing_fails: true\nunchecked: {again} {oneLine reason}\n"
    IO.FS.writeFile (case / "ethlib.txt") (head ++ tail)
  | .harness reason => IO.FS.writeFile (case / "ethlib.txt") s!"harness\n{oneLine reason}\n"

end IzarSeededReplay

/-- Run the case directory of each line of the input, in order, until the input ends. -/
def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line := (← stdin.getLine).trimAscii.toString
    if line.isEmpty then break
    let case : System.FilePath := line
    let handler := case.parent.bind (·.fileName) |>.getD ""
    let group := case.parent.bind (·.parent) |>.bind (·.fileName) |>.getD ""
    let start ← IO.monoMsNow
    let outcome ← IzarSeededReplay.step group handler case
    IzarSeededReplay.record case outcome
    -- The acknowledgement is the whole line `done <milliseconds> ms <case>`.
    stdout.putStrLn s!"done {(← IO.monoMsNow) - start} ms {line}"
    stdout.flush
  return 0
