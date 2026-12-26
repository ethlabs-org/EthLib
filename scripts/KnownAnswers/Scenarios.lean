module

public import KnownAnswers.UnitTests

/-!
# Scenarios that the specification's own tests leave out

The test functions of `tests/consensus/pq/generator/scenarios` run on the specification.

Each writes its case in the layout of the reference tests.

Each expected value is an answer of the specification, which a test may also state.

A step has more keys here than in a reference test, so these cases have a reader of their own.
-/

open EthLib

public section

namespace KnownAnswers.Scenarios

open KnownAnswers.Reftests (arr checksOf configOf forkChoiceInputs forkOfDirectory get?
  hexOf nat? notARejection objectOf readAgrees str? yamlOf)
open KnownAnswers.UnitTests (claim must some!)
open Serialization.Ssz (SszType)

/-- One preset and one fork. -/
structure Suite where
  presetName : String
  preset : Consensus.Preset
  config : Consensus.Config
  fork : Base.Fork

/-- The keys of a call or of a step, which must be these, so that none goes unread. -/
def keysAre (json : Lean.Json) (keys : List String) : IO Unit := do
  let entries ← must "the keys" json.getObj?
  claim ((entries.toArray.toList.map (·.1)).isPerm keys) s!"the keys are {keys}: {json.compress}"

/-- The store after steps that must all succeed, from the anchor of a case.

Each value in the `checks` of a step is compared, as for a reference test. -/
def Suite.storeOf (s : Suite) (case : System.FilePath) (config : Consensus.Config)
    (checks : Consensus.SignatureChecks) (steps : List Lean.Json) :
    IO (Consensus.Store s.preset s.fork) := do
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "anchor_state"
  let block ← objectOf (Consensus.BeaconBlock s.preset s.fork) case "anchor_block"
  let inputs ← steps.mapM (forkChoiceInputs case)
  let (store, outcomes) ← must "the replay"
    ((Consensus.Exports.replayForkChoice config checks state block inputs.flatten).mapError (·.2))
  let mut rest := outcomes
  for (step, own) in steps.zip inputs do
    let results := (rest.take own.length).flatten
    rest := rest.drop own.length
    claim (!results.isEmpty && results.all (·.isOk)) s!"the step is accepted: {step.compress}"
    if let some wanted := get? step "checks" then
      let read := results.findSome? fun
        | .ok (some (.store read)) => some read
        | _ => none
      let entries ← must "checks" wanted.getObj?
      claim (!entries.isEmpty) "the step has a check"
      for (key, want) in entries.toArray do
        claim (readAgrees read none key want) s!"{key} agrees with {want.compress}"
  claim rest.isEmpty "each outcome belongs to a step"
  return store

/-- The head of a store against the head that a step gives. -/
def headIs {preset : Consensus.Preset} {fork : Base.Fork} (config : Consensus.Config)
    (store : Consensus.Store preset fork) (want : Lean.Json) : IO Unit := do
  keysAre want ["slot", "root", "payload_status"]
  let head ← must "get_head" (store.getHead config)
  claim ((get? want "root").bind hexOf == some (Base.bytesOfVector head.root))
    "the head has the root"
  claim (nat? want "payload_status" == some head.payloadStatus.code.toNat)
    "the head has the payload status"
  let block ← must "the block of the head" (store.block head.root)
  claim (nat? want "slot" == some block.slot.toNat) "the head has the slot"

/-! ## `fork_choice/payload_columns` -/

/-- Give a store an envelope, while the node holds the columns of the step.

The node samples the columns that the step lists.

It holds them for the block of the envelope, and none for any other block. -/
def Suite.payloadColumnsStep (s : Suite) (gloas : .glamsterdam ≤ s.fork) (case : System.FilePath)
    (config : Consensus.Config) (checks : Consensus.SignatureChecks)
    (setup : Cryptography.Kzg.TrustedSetup)
    (store : Consensus.Store s.preset s.fork) (step : Lean.Json) :
    IO (Consensus.Store s.preset s.fork) := do
  keysAre step ["execution_payload", "sampled", "columns", "valid"]
  let name ← some! "the file of the envelope" (str? step "execution_payload")
  let signed ← objectOf (Consensus.SignedExecutionPayloadEnvelope s.preset s.fork) case name
  let columns ← (arr step "columns").mapM fun file => do
    objectOf (Consensus.DataColumnSidecar s.preset s.fork) case (← must "a column" file.getStr?)
  let sampled ← (arr step "sampled").toList.mapM fun index => must "an index" index.getNat?
  claim (!columns.isEmpty && !sampled.isEmpty) "the step has columns"
  let sources : Consensus.BlockSources s.preset s.fork := {
    engine := .constant true
    powBlock := fun _ => none
    blobsAndProofs := fun _ => none
    columns := fun root => if root = signed.message.beaconBlockRoot then some columns else none
    sampled := fun _ => sampled.map (·.toUInt64)
    setup }
  match store.onExecutionPayloadEnvelope config checks sources gloas signed,
      get? step "valid" with
  | .ok after, some (.bool true) => return after
  | .error error, some (.bool false) =>
    claim (!notARejection (toString error)) s!"the failure is a rejection: {error}"
    return store
  | .ok _, _ => throw (IO.userError "accepted, and the specification rejects")
  | .error error, _ => throw (IO.userError s!"rejected: {error}")

/-- A case of `fork_choice/payload_columns`: the envelope of one block, once or twice.

The steps before the first envelope build the store, and the head is read after each envelope. -/
def Suite.payloadColumns (s : Suite) (gloas : .glamsterdam ≤ s.fork) (case : System.FilePath) :
    IO Unit := do
  let steps ← must "steps.yaml" (← yamlOf case "steps").getArr?
  let config ← configOf s.presetName case s.config
  let checks := checksOf (← yamlOf case "meta")
  let isEnvelope (step : Lean.Json) : Bool := (get? step "execution_payload").isSome
  let before := steps.toList.takeWhile (!isEnvelope ·)
  let after := steps.toList.dropWhile (!isEnvelope ·)
  claim (!after.isEmpty) "the case has an envelope"
  let setup ← must "the KZG setup"
    ((Cryptography.Kzg.Exports.embeddedSetup ()).mapError (·.message))
  let mut store ← s.storeOf case config checks before
  let mut rest := after
  while !rest.isEmpty do
    let step :: read :: others := rest
      | throw (IO.userError "an envelope has no check after it")
    store ← s.payloadColumnsStep gloas case config checks setup store step
    keysAre read ["checks"]
    let wanted ← some! "checks" (get? read "checks")
    keysAre wanted ["head"]
    headIs config store (← some! "the head" (get? wanted "head"))
    rest := others

/-! ## The family -/

/-- Run one case, which raises when EthLib gives another answer than the specification. -/
def Suite.run (s : Suite) (handler : String) (case : System.FilePath) : IO Unit := do
  if gloas : .glamsterdam ≤ s.fork then
    match handler with
    | "fork_choice/payload_columns" => s.payloadColumns gloas case
    | _ => throw (IO.userError s!"no runner for {handler}")
  else throw (IO.userError s!"no runner for {handler} before Gloas")

/-- Each case of the scenarios, with whether EthLib gives the answers of the specification. -/
def family (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (presetName, preset, config) in [
      ("minimal", Consensus.Preset.minimal, Consensus.Config.minimal)] do
    for forkDir in ← caseDirs (root / "tests/consensus/pq/scenarios" / presetName) do
      let some fork := (forkDir.fileName).bind forkOfDirectory
        | throw (IO.userError s!"no fork {forkDir}")
      let suite : Suite := { presetName, preset, config, fork }
      for runnerDir in ← caseDirs forkDir do
        for handlerDir in ← caseDirs runnerDir do
          let handler := s!"{runnerDir.fileName.getD ""}/{handlerDir.fileName.getD ""}"
          for case in ← caseDirs (handlerDir / "pyspec_tests") do
            let reason ← try suite.run handler case; pure none
              catch error => pure (some (toString error))
            tally := tally.add s!"{case}{(reason.map (": " ++ ·)).getD ""}" reason.isNone
  return tally

end KnownAnswers.Scenarios
