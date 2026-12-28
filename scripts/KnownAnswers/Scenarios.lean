module

public import EthLib.Consensus.ForkChoice.ProposerHead
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.ReqResp.Serving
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

open KnownAnswers.Reftests (arr bytesOf checksOf configOf forkChoiceInputs forkOfDirectory get?
  hexOf nat? notARejection objectOf readAgrees str? yamlOf)
open KnownAnswers.UnitTests (claim must some!)
open Serialization.Ssz (SszType)

/-- One preset and one fork. -/
structure Suite where
  presetName : String
  preset : Consensus.Preset
  config : Consensus.Config
  fork : Base.Fork

/-- The value of a key of a call or of a step, read by a function. -/
def value {α : Type} (json : Lean.Json) (key : String) (read : Lean.Json → Option α) : IO α :=
  some! key ((get? json key).bind read)

/-- The bytes of a number of `n` bytes, as `0x` and hexadecimal digits. -/
def fixedHex (n : Nat) (json : Lean.Json) : Option (Vector UInt8 n) :=
  (hexOf json).bind (Base.exactBytes? n)

/-- A `uint64` of a call. -/
def uint64 (json : Lean.Json) (key : String) : IO UInt64 := do
  let number ← some! key (nat? json key)
  claim (number < 2 ^ 64) s!"{key} is a uint64"
  return number.toUInt64

/-- A verdict of a call, which must be there. -/
def verdict (json : Lean.Json) (key : String) : IO Bool :=
  value json key (·.getBool?.toOption)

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

/-- The calls of a case, each run under its name. -/
def calls (case : System.FilePath) (run : Lean.Json → IO Unit) : IO Unit := do
  let calls ← must "calls.yaml" (← yamlOf case "calls").getArr?
  claim (!calls.isEmpty) "the case has a call"
  for call in calls do
    try run call
    catch error => throw (IO.userError s!"{(str? call "name").getD "a call"}: {error}")

/-- A check against the verdict of the specification.

An error that is no rejection, such as a root that cannot be computed, never agrees. -/
def verdictIs {ε : Type} [Repr ε] (result : Except ε Unit) (rejects : ε → Bool)
    (valid : Bool) : IO Unit :=
  match result with
  | .ok () => unless valid do throw (IO.userError "accepted, and the specification rejects")
  | .error error => unless !valid && rejects error do
      throw (IO.userError s!"rejected, and the specification does not reject so: {repr error}")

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

/-! ## `fork_choice/deadlines` -/

/-- A case of `fork_choice/deadlines`: each deadline of a slot, in milliseconds. -/
def Suite.deadlines (s : Suite) (case : System.FilePath) : IO Unit := do
  let config ← configOf s.presetName case s.config
  let .ok deadlines := (← yamlOf case "deadlines").getObj?
    | throw (IO.userError "deadlines.yaml is not a mapping")
  -- Izar has no aggregates and no sync committee, and the payload has deadlines from Gloas.
  let expected := ["get_proposer_reorg_cutoff_ms", "get_attestation_due_ms"] ++
    (if .izar ≤ s.fork then [] else
      ["get_aggregate_due_ms", "get_sync_message_due_ms", "get_contribution_due_ms"]) ++
    (if .glamsterdam ≤ s.fork then ["get_payload_due_ms", "get_payload_attestation_due_ms"] else [])
  claim (deadlines.toArray.toList.map (·.1) |>.isPerm expected) "each deadline of the fork is there"
  for (name, want) in deadlines.toArray do
    let got ← match name with
      | "get_proposer_reorg_cutoff_ms" => pure (Consensus.getProposerReorgCutoffMs config)
      | "get_attestation_due_ms" => pure (Consensus.getAttestationDueMs config s.fork)
      | "get_aggregate_due_ms" => pure (Consensus.getAggregateDueMs config s.fork)
      | "get_sync_message_due_ms" => pure (Consensus.getSyncMessageDueMs config s.fork)
      | "get_contribution_due_ms" => pure (Consensus.getContributionDueMs config s.fork)
      | "get_payload_due_ms" => pure (Consensus.getPayloadDueMs config)
      | "get_payload_attestation_due_ms" => pure (Consensus.getPayloadAttestationDueMs config)
      | _ => throw (IO.userError s!"no deadline {name}")
    let got ← must name (got.mapError fun _ => "arithmetic")
    claim (got.toNat == (← must name want.getNat?)) name

/-! ## `fork_choice/signed_proposer_preferences` -/

/-- A case of `fork_choice/signed_proposer_preferences`: the signed preferences, byte for byte. -/
def Suite.signedProposerPreferences (s : Suite) (case : System.FilePath) : IO Unit := do
  let config ← configOf s.presetName case s.config
  let steps ← must "steps.yaml" (← yamlOf case "steps").getArr?
  let store ← s.storeOf case config (checksOf (← yamlOf case "meta")) steps.toList
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "state"
  calls case fun call => do
    keysAre call (["name", "head_root", "proposal_slot", "validator_index", "fee_recipient",
      "target_gas_limit", "privkey", "signed"] ++
      if .izar ≤ s.fork then ["leaf_index", "last_leaf"] else [])
    let head ← value call "head_root" (fixedHex 32)
    let slot ← uint64 call "proposal_slot"
    let validator ← uint64 call "validator_index"
    let recipient ← value call "fee_recipient" (fixedHex 20)
    let gasLimit ← uint64 call "target_gas_limit"
    let privkey ← value call "privkey" (fixedHex 32)
    let result ← if izar : .izar ≤ s.fork then do
        let leaf ← uint64 call "leaf_index"
        let last := (← uint64 call "last_leaf").toUInt32
        let leaves := { first := 0, last, ordered := UInt32.zero_le }
        pure (Consensus.getSignedProposerPreferencesXmss config store state izar head slot validator
          recipient gasLimit leaves privkey leaf)
      else do
        let key ← must "the key" ((Cryptography.Bls.Signatures.SecretKey.fromBytes
          (Base.bytesOfVector privkey)).mapError fun _ => "not a BLS key")
        pure (Consensus.getSignedProposerPreferences config store state head slot validator
          recipient gasLimit key)
    let signed ← must "signing" (result.mapError fun _ => "a duty error")
    let bytes ← must "the encoding" ((SszType.serialize signed).mapError fun _ => "ssz")
    claim (bytes == (← bytesOf case (← some! "signed" (str? call "signed"))))
      "the signed preferences are those of the specification"

/-! ## `fork_choice/proposer_head` -/

/-- The root and the number of the payload status of a node of a case. -/
def nodeOf (json : Lean.Json) (key : String) : IO (Consensus.Root × Nat) := do
  let node ← some! key (get? json key)
  keysAre node ["root", "payload_status"]
  return (← value node "root" (fixedHex 32), ← some! "payload_status" (nat? node "payload_status"))

/-- A case of `fork_choice/proposer_head`: calls of `get_proposer_head` on one store.

The node of the answer must have the root and the payload status of the specification's node. -/
def Suite.proposerHead (s : Suite) (case : System.FilePath) : IO Unit := do
  let config ← configOf s.presetName case s.config
  let steps ← must "steps.yaml" (← yamlOf case "steps").getArr?
  let store ← s.storeOf case config (checksOf (← yamlOf case "meta")) steps.toList
  calls case fun call => do
    let raises := (get? call "proposer_head").isNone
    -- A call has an answer or raises, and never both.
    keysAre call ["name", "head", "slot", if raises then "raises" else "proposer_head"]
    let (root, status) ← nodeOf call "head"
    let statuses : List Consensus.PayloadStatus := [.empty, .full, .pending]
    let payloadStatus ← some! "the payload status" (statuses.find? (·.code.toNat == status))
    let got := store.getProposerHead config { root, payloadStatus } (← uint64 call "slot")
    if raises then
      claim (← verdict call "raises") "the call has an answer"
      match got with
      | .error (.boostNotWornOff boosted) => claim (boosted == root) "the head has the boost"
      | .error error => throw (IO.userError s!"rejected for another reason: {error}")
      | .ok _ => throw (IO.userError "accepted, and the specification rejects")
    else
      let node ← must "get_proposer_head" got
      claim ((node.root, node.payloadStatus.code.toNat) == (← nodeOf call "proposer_head"))
        "the node is that of the specification"

/-! ## `networking/backfilled_envelope` -/

/-- The case `envelope`: calls of `verify_backfilled_execution_payload_envelope`.

The execution layer must get the payload, with the parent root and requests of the block. -/
def Suite.backfilledEnvelope (s : Suite) (gloas : .glamsterdam ≤ s.fork) (case : System.FilePath) :
    IO Unit := do
  let block ← objectOf (Consensus.BeaconBlock s.preset s.fork) case "block"
  let requests ← (← must "requests_list.yaml" (← yamlOf case "requests_list").getArr?).toList.mapM
    fun item => some! "a request" (hexOf item)
  claim (!requests.isEmpty) "the envelope has requests"
  calls case fun call => do
    keysAre call ["name", "child", "envelope", "valid_block_hash", "valid"]
    let child ← objectOf (Consensus.BeaconBlock s.preset s.fork) case
      (← some! "child" (str? call "child"))
    let envelope ← objectOf (Consensus.ExecutionPayloadEnvelope s.preset s.fork) case
      (← some! "envelope" (str? call "envelope"))
    let valid ← verdict call "valid"
    let validBlockHash ← verdict call "valid_block_hash"
    let encoded ← must "the payload" ((SszType.serialize envelope.payload).mapError fun _ => "ssz")
    let accepts : Consensus.ExecutionEngine s.preset s.fork := .constant true
    let engine := { accepts with
      isValidBlockHash := fun payload parentRoot list =>
        validBlockHash && (SszType.serialize payload).toOption == some encoded &&
          parentRoot (Nat.le_trans (by decide) gloas) == block.parentRoot &&
          list (Nat.le_trans (by decide) gloas) == requests }
    let rejects : Consensus.BackfillEnvelopeError → Bool
      | .notCanonicalChild .. | .mismatch _ => validBlockHash
      | .invalidBlockHash _ => !validBlockHash
      | _ => false
    verdictIs (Consensus.verifyBackfilledExecutionPayloadEnvelope gloas gloas block child envelope
      engine) rejects valid

/-- The other cases: calls of `verify_backfilled_execution_payload_envelope_signature`.

The state is of the fork of the case, and a block is of that fork or of an earlier one. -/
def Suite.backfilledSignature (s : Suite) (case : System.FilePath) : IO Unit := do
  let config ← configOf s.presetName case s.config
  let checks := checksOf (← yamlOf case "meta")
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "state"
  calls case fun call => do
    keysAre call ["name", "block", "block_fork", "envelope", "valid"]
    let blockFork ← some! "the fork of the block" ((str? call "block_fork").bind forkOfDirectory)
    if h : .glamsterdam ≤ blockFork ∧ blockFork ≤ s.fork then
      let block ← objectOf (Consensus.BeaconBlock s.preset blockFork) case
        (← some! "block" (str? call "block"))
      let signed ← objectOf (Consensus.SignedExecutionPayloadEnvelope s.preset blockFork) case
        (← some! "envelope" (str? call "envelope"))
      let rejects : Consensus.BackfillEnvelopeError → Bool
        | .invalidSignature .. => true
        | _ => false
      verdictIs (Consensus.verifyBackfilledExecutionPayloadEnvelopeSignature config checks state h.2
        h.1 block signed) rejects (← verdict call "valid")
    else throw (IO.userError "the block is before Gloas or after the state")

/-! ## The family -/

/-- Run one case, which raises when EthLib gives another answer than the specification. -/
def Suite.run (s : Suite) (handler : String) (case : System.FilePath) : IO Unit := do
  if handler == "fork_choice/deadlines" then return ← s.deadlines case
  if gloas : .glamsterdam ≤ s.fork then
    match handler, case.fileName with
    | "fork_choice/payload_columns", _ => s.payloadColumns gloas case
    | "fork_choice/signed_proposer_preferences", _ => s.signedProposerPreferences case
    | "fork_choice/proposer_head", _ => s.proposerHead case
    | "networking/backfilled_envelope", some "envelope" => s.backfilledEnvelope gloas case
    | "networking/backfilled_envelope", _ => s.backfilledSignature case
    | _, _ => throw (IO.userError s!"no runner for {handler}")
  else throw (IO.userError s!"no runner for {handler} before Gloas")

/-- Each case of the scenarios, with whether EthLib gives the answers of the specification. -/
def family (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (presetName, preset, config) in [
      ("minimal", Consensus.Preset.minimal, Consensus.Config.minimal),
      ("mainnet", Consensus.Preset.mainnet, Consensus.Config.mainnet)] do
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
