module

public import EthLib.Consensus.Exports.ForkChoice
public import EthLib.Consensus.Exports.GossipValidation
public import EthLib.Consensus.Exports.Rewards
public import EthLib.Consensus.Exports.Ssz
public import EthLib.Consensus.Exports.Custody
public import EthLib.Consensus.Exports.Transition
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Engine.ExecutionEngine
public import KnownAnswers.Common
public import KnownAnswers.Yaml

/-!
# The reference tests of the specification

The cases under `tests/consensus/pq/pyspec` are the files that the specification's own tests write.

Their layout is that of consensus-specs:

```text
    <preset>/<fork>/<runner>/<handler>/<suite>/<case>/
```

Each runner reads its files as the format of consensus-specs says, and runs EthLib's definitions.

A case agrees when EthLib gives what the files give.

Where the files give no state after a step, EthLib must reject the step.

The format does not say why the specification rejects.

Its test helper records a case only when the specification raises an assert or an index error.

So a rejection for an arithmetic error, or for a rule that EthLib does not hold, disagrees.
-/

open EthLib

public section

namespace KnownAnswers.Reftests

open Lean (Json)
open EthLib.Exports (Result)
open Consensus.Exports (ForkChoiceStep StepRead StoreRead FastConfirmationRead CheckpointRead
  GossipInput GossipBlockInput)
open Serialization.Ssz (SszType)

/-- What a case checks: nothing when EthLib agrees, or else why it does not. -/
abbrev Verdict := IO (Except String Unit)

/-- The verdict of a case that agrees exactly when a condition holds. -/
def check (ok : Bool) (reason : String) : Except String Unit :=
  if ok then .ok () else .error reason

/-- The bytes of a file of a case, without the Snappy framing. -/
def bytesOf (case : System.FilePath) (name : String) : IO ByteArray := do
  let some bytes ← snappyFile (case / s!"{name}.ssz_snappy")
    | throw (IO.userError s!"{name} is missing or does not decompress")
  return bytes

/-- The object of a file of a case. -/
def objectOf (α : Type) [SszType α] (case : System.FilePath) (name : String) : IO α := do
  let .ok object := SszType.deserialize α (← bytesOf case name)
    | throw (IO.userError s!"{name} does not decode")
  return object

/-- The state after a step, or none when the case has none. -/
def postOf (case : System.FilePath) (name : String := "post") : IO (Option ByteArray) := do
  if !(← (case / s!"{name}.ssz_snappy").pathExists) then return none
  some <$> bytesOf case name

/-- A YAML file of a case as JSON, or an empty mapping when the case has none. -/
def yamlOf (case : System.FilePath) (name : String) : IO Json := do
  let path := case / s!"{name}.yaml"
  if !(← path.pathExists) then return Json.mkObj []
  match Yaml.parse (← IO.FS.readFile path) with
  | .ok json => return json
  | .error reason => throw (IO.userError s!"{name}.yaml does not read: {reason}")

def get? (json : Json) (key : String) : Option Json :=
  (json.getObjVal? key).toOption

def nat? (json : Json) (key : String) : Option Nat :=
  (get? json key).bind fun v => v.getNat?.toOption

def str? (json : Json) (key : String) : Option String :=
  (get? json key).bind fun v => v.getStr?.toOption

def flag (json : Json) (key : String) : Bool :=
  get? json key == some (.bool true)

def arr (json : Json) (key : String) : Array Json :=
  ((get? json key).bind fun v => v.getArr?.toOption).getD #[]

/-- The bytes of a hex string with `0x`, or none for another value. -/
def hexOf (value : Json) : Option ByteArray := do
  let text ← value.getStr?.toOption
  let ['0', 'x'] := text.toList.take 2 | none
  Base.hexBytes? (text.toList.drop 2)

/-- The signature checks of a case: setting 2 marks placeholder signatures, which none reads. -/
def checksOf (info : Json) : Consensus.SignatureChecks :=
  if nat? info "bls_setting" = some 2 then .acceptAll else .bls

/-- The configuration of a case: its `config.yaml` over the preset's, or else `base`. -/
def configOf (preset : String) (case : System.FilePath) (base : Consensus.Config) :
    IO Consensus.Config := do
  if !(← (case / "config.yaml").pathExists) then return base
  let yaml ← yamlOf case "config"
  match Consensus.Exports.configWith preset.toUTF8 yaml.compress.toUTF8 with
  | .ok config => return config
  | .error (_, reason) => throw (IO.userError s!"config.yaml is refused: {reason}")

/-- Whether an error of EthLib is one that the specification's test would not record.

The test helper catches asserts and index errors, and no error of `uint64` arithmetic. -/
def notARejection (reason : String) : Bool :=
  (reason.splitOn "ArithError").length > 1

/-- A step that the specification rejects: EthLib must reject it too. -/
def rejected (code : UInt32) (reason : String) : Except String Unit :=
  if code = 0 then .error s!"not run: {reason}"
  else if notARejection reason then .error s!"rejected for an arithmetic error: {reason}"
  else .ok ()

/-- The result of a step against the state after it, none for a step that the case rejects. -/
def stateAgrees {preset : Consensus.Preset} {fork : Base.Fork}
    (result : Result (Consensus.BeaconState preset fork)) (post : Option ByteArray) :
    Except String Unit :=
  match result, post with
  | .ok state, some bytes =>
    match SszType.serialize state with
    | .ok got => check (got == bytes) "another state after the step"
    | .error _ => .error "the state after the step has no encoding"
  | .ok _, none => .error "accepted, and the specification rejects"
  | .error (code, reason), none => rejected code reason
  | .error (_, reason), some _ => .error s!"rejected: {reason}"

/-- The preset and fork of a part of the tree of cases. -/
structure Suite where
  presetName : String
  preset : Consensus.Preset
  config : Consensus.Config
  fork : Base.Fork

/-! ## Block operations and epoch steps -/

/-- The file of the operation of a handler, or none when the step reads no operation. -/
def operationFile : String → Option String
  | "block_header" | "parent_execution_payload" => some "block"
  | "randao" => some "body"
  | "withdrawals" => none
  | handler => some handler

def operations (s : Suite) (handler : String) (case : System.FilePath) : Verdict := do
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "pre"
  let config ← configOf s.presetName case s.config
  let checks := checksOf (← yamlOf case "meta")
  let post ← postOf case
  let valid := get? (← yamlOf case "execution") "execution_valid" != some (.bool false)
  let operation ← match operationFile handler with
    | some name => bytesOf case name
    | none => pure ByteArray.empty
  if handler == "randao" then
    let body ← objectOf (Consensus.BeaconBlockBody s.preset s.fork) case "body"
    return stateAgrees
      (EthLib.Exports.toResult none (Consensus.processRandao config checks state body)) post
  return stateAgrees
    (Consensus.Exports.runOperation config checks valid handler state operation) post

/-- One epoch step, and where the case holds them the states around the whole epoch transition. -/
def epochProcessing (s : Suite) (handler : String) (case : System.FilePath) : Verdict := do
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "pre"
  let config ← configOf s.presetName case s.config
  let post ← postOf case
  -- One test of the specification catches the overflow of a withdrawable epoch, on purpose.
  let overflows :=
    handler == "registry_updates" && case.fileName == some "invalid_large_withdrawable_epoch"
  let agrees (result : Result (Consensus.BeaconState s.preset s.fork)) (post : Option ByteArray) :
      Except String Unit :=
    if overflows then match result, post with
      | .error (code, reason), none =>
        check (code != 0 && notARejection reason) s!"rejected otherwise: {reason}"
      | _, _ => .error "the step must overflow"
    else stateAgrees result post
  let step := agrees (Consensus.Exports.runEpochStep config handler state) post
  if !(← (case / "pre_epoch.ssz_snappy").pathExists) then return step
  let before ← objectOf (Consensus.BeaconState s.preset s.fork) case "pre_epoch"
  let checks := checksOf (← yamlOf case "meta")
  let whole := agrees
    (EthLib.Exports.toResult none (Consensus.processEpoch config checks before))
    (← postOf case "post_epoch")
  return step.bind fun _ => whole.mapError fun reason => s!"the whole epoch: {reason}"

/-- The reward and penalty deltas of each component whose file the case holds. -/
def rewards (s : Suite) (case : System.FilePath) : Verdict := do
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "pre"
  let config ← configOf s.presetName case s.config
  for component in ["source_deltas", "target_deltas", "head_deltas",
      "inactivity_penalty_deltas"] do
    let expected ← bytesOf case component
    let got := (Consensus.Exports.runDeltas config component state).bind
      (Consensus.Exports.encodeDeltas s.preset)
    match got with
    | .ok bytes =>
      unless bytes == expected do return .error s!"other {component}"
    | .error (_, reason) => return .error reason
  return .ok ()

/-! ## Whole blocks, slots and upgrades -/

/-- The blocks of a `sanity` or `random` case, each through the full state transition.

The specification stops a rejected case at the block that fails, which is its last. -/
def blocks (s : Suite) (case : System.FilePath) : Verdict := do
  let mut state ← objectOf (Consensus.BeaconState s.preset s.fork) case "pre"
  let config ← configOf s.presetName case s.config
  let info ← yamlOf case "meta"
  let checks := checksOf info
  let post ← postOf case
  let some count := nat? info "blocks_count" | return .error "the case has no count of blocks"
  for number in List.range count do
    let block ← objectOf (Consensus.SignedBeaconBlock s.preset s.fork) case s!"blocks_{number}"
    match EthLib.Exports.toResult none
        (Consensus.stateTransition config checks (.constant true) state block) with
    | .ok after => state := after
    | .error (code, reason) =>
      if post.isNone && number + 1 = count then return rejected code reason
      else return .error s!"block {number} is rejected: {reason}"
  return stateAgrees (.ok state) post

def slots (s : Suite) (case : System.FilePath) : Verdict := do
  let state ← objectOf (Consensus.BeaconState s.preset s.fork) case "pre"
  let config ← configOf s.presetName case s.config
  let some count := (← yamlOf case "slots").getNat?.toOption
    | return .error "the case has no count of slots"
  return stateAgrees (EthLib.Exports.toResult none
    (Consensus.processSlots config .bls state (state.slot + count.toUInt64))) (← postOf case)

/-- The upgrade from Heze to Izar. -/
def upgrade (s : Suite) (case : System.FilePath) : Verdict := do
  unless s.fork = .pq do return .error "no runner for the upgrade to this fork"
  let state ← objectOf (Consensus.BeaconState s.preset .hegota) case "pre"
  let config ← configOf s.presetName case s.config
  let checks := checksOf (← yamlOf case "meta")
  let post ← postOf case
  match Consensus.upgradeNext config checks ⟨.hegota, state⟩ with
  | .ok upgraded =>
    if h : upgraded.val.fork = .pq then return stateAgrees (.ok (h ▸ upgraded.val.state)) post
    else return .error "the upgrade gives another fork"
  | .error e =>
    let result : Result (Consensus.BeaconState s.preset .pq) :=
      EthLib.Exports.toResult none (.error e)
    return stateAgrees result post

/-- The blocks of a transition from Heze to Izar.

`meta.yaml` gives Izar's epoch and the count of blocks.

It gives the index of the last Heze block, or nothing when every block is an Izar block. -/
def transition (s : Suite) (case : System.FilePath) : Verdict := do
  unless s.fork = .pq do return .error "no runner for a transition to this fork"
  let state ← objectOf (Consensus.BeaconState s.preset .hegota) case "pre"
  let info ← yamlOf case "meta"
  unless str? info "post_fork" == some "izar" do return .error "the fork after is not Izar"
  let some epoch := nat? info "fork_epoch" | return .error "the case has no fork epoch"
  let some count := nat? info "blocks_count" | return .error "the case has no count of blocks"
  -- A transition test starts every earlier fork at epoch 0.
  let base := { s.config with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0, GLOAS_FORK_EPOCH := 0,
    HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := epoch.toUInt64 }
  let config ← configOf s.presetName case base
  let checks := checksOf info
  let post ← postOf case
  let heze := match nat? info "fork_block" with
    | some last => last + 1
    | none => 0
  let mut forked : Consensus.ForkedBeaconState s.preset := ⟨.hegota, state⟩
  for number in List.range count do
    let result ← if number < heze then
        let block ← objectOf (Consensus.SignedBeaconBlock s.preset .hegota) case s!"blocks_{number}"
        pure <| (Consensus.stateTransitionAcross config checks (.constant true) forked block).map
          fun after => (⟨.hegota, after⟩ : Consensus.ForkedBeaconState s.preset)
      else
        let block ← objectOf (Consensus.SignedBeaconBlock s.preset .pq) case s!"blocks_{number}"
        pure <| (Consensus.stateTransitionAcross config checks (.constant true) forked block).map
          fun after => (⟨.pq, after⟩ : Consensus.ForkedBeaconState s.preset)
    match result with
    | .ok after => forked := after
    | .error e =>
      let failed : Result Unit := EthLib.Exports.toResult none (.error e)
      match failed with
      | .error (code, reason) =>
        if post.isNone && number + 1 = count then return rejected code reason
        else return .error s!"block {number} is rejected: {reason}"
      | .ok _ => return .error "unreachable"
  if h : forked.fork = .pq then return stateAgrees (.ok (h ▸ forked.state)) post
  else return .error "the state after the blocks is not an Izar state"

/-! ## Fork choice -/

/-- The step of EthLib's runner for a step of a fork choice case.

A check of the fast confirmation implies a run of that rule first. -/
def forkChoiceInputs (case : System.FilePath) (step : Json) : IO (List ForkChoiceStep) := do
  let file (key : String) : IO (Option ByteArray) := do
    match str? step key with
    | some name => some <$> bytesOf case name
    | none => return none
  if let some seconds := nat? step "tick" then return [.tick seconds.toUInt64]
  if let some checks := get? step "checks" then
    let root ← match get? checks "payload_timeliness_vote" with
      | some vote =>
        let some bytes := (get? vote "block_root").bind hexOf |>.bind (Base.exactBytes? 32)
          | throw (IO.userError "a check of votes has no block root")
        pure (some bytes)
      | none => pure none
    let read : ForkChoiceStep := .checks
      ⟨(get? checks "get_proposer_head").isSome,
        (get? checks "viable_for_head_roots_and_weights").isSome, root⟩
    if (get? checks "previous_epoch_observed_justified_checkpoint").isSome then
      return [.fastConfirmation (), read]
    return [read]
  -- A block with blobs or columns has a step of its own in EthLib, and no case here holds one.
  if (get? step "blobs").isSome || (get? step "columns").isSome then
    throw (IO.userError "a block with data is not read here")
  if let some block ← file "block" then return [.block (.plain block)]
  if let some data ← file "attestation" then return [.attestation data]
  if let some data ← file "attester_slashing" then return [.attesterSlashing data]
  if let some data ← file "execution_payload" then return [.executionPayload data]
  if let some data ← file "payload_attestation_message" then
    return [.payloadAttestationMessage data]
  throw (IO.userError s!"no runner for the step {step.compress}")

def checkpointAgrees (read : CheckpointRead) (want : Json) : Bool :=
  nat? want "epoch" == some read.epoch.toNat &&
    (get? want "root").bind hexOf == some (Base.packBytes read.root)

def rootAgrees (read : Vector UInt8 32) (want : Json) : Bool :=
  hexOf want == some (Base.packBytes read)

/-- The viable leaves as sorted lines, so that the order of the walk does not count. -/
def leafLines (leaves : List (String × Nat × Nat)) : List String :=
  (leaves.map fun (root, weight, status) => s!"{root} {weight} {status}").mergeSort

/-- Compare one check of a step with the reads of that step.

A key with no comparison here disagrees. -/
def readAgrees (store : Option StoreRead) (confirmation : Option FastConfirmationRead)
    (key : String) (want : Json) : Bool :=
  let ofStore (f : StoreRead → Bool) : Bool := store.elim false f
  let ofRule (f : FastConfirmationRead → Bool) : Bool := confirmation.elim false f
  let votes (read : Option (List (Option Bool))) : Bool :=
    read.map (·.map fun v => v.elim Json.null Json.bool) == some (arr want "votes").toList
  match key with
  | "previous_epoch_observed_justified_checkpoint" =>
    ofRule fun r => checkpointAgrees r.previousEpochObservedJustifiedCheckpoint want
  | "current_epoch_observed_justified_checkpoint" =>
    ofRule fun r => checkpointAgrees r.currentEpochObservedJustifiedCheckpoint want
  | "previous_epoch_greatest_unrealized_checkpoint" =>
    ofRule fun r => checkpointAgrees r.previousEpochGreatestUnrealizedCheckpoint want
  | "previous_slot_head" => ofRule fun r => rootAgrees r.previousSlotHead want
  | "current_slot_head" => ofRule fun r => rootAgrees r.currentSlotHead want
  | "confirmed_root" => ofRule fun r => rootAgrees r.confirmedRoot want
  | "safe_execution_block_hash" =>
    ofRule fun r => r.safeExecutionBlockHash.elim false fun hash => rootAgrees hash want
  | "head" => ofStore fun r =>
    nat? want "slot" == some r.head.slot.toNat &&
      (get? want "root").bind hexOf == some (Base.packBytes r.head.root) &&
      ((get? want "payload_status").isNone ||
        nat? want "payload_status" == some r.head.payloadStatus.toNat)
  | "time" => ofStore fun r => want.getNat?.toOption == some (r.timeMs.toNat / 1000)
  | "genesis_time" => ofStore fun r => want.getNat?.toOption == some (r.genesisTimeMs.toNat / 1000)
  | "justified_checkpoint" => ofStore fun r => checkpointAgrees r.justifiedCheckpoint want
  | "finalized_checkpoint" => ofStore fun r => checkpointAgrees r.finalizedCheckpoint want
  | "proposer_boost_root" => ofStore fun r => rootAgrees r.proposerBoostRoot want
  | "get_proposer_head" =>
    ofStore fun r => r.proposerHead.elim false fun head => rootAgrees head want
  | "viable_for_head_roots_and_weights" => ofStore fun r =>
    r.viableForHeadRootsAndWeights.elim false fun leaves =>
      let wanted := (want.getArr?.toOption.getD #[]).toList.map fun leaf =>
        ((str? leaf "root").getD "", (nat? leaf "weight").getD 0,
          (nat? leaf "payload_status").getD 3)
      let found := leaves.map fun leaf =>
        (Base.hexString (Base.packBytes leaf.root).toList, leaf.weight.toNat,
          leaf.payloadStatus.toNat)
      leafLines found == leafLines wanted
  | "payload_timeliness_vote" => ofStore fun r => votes r.payloadTimelinessVote
  | "payload_data_availability_vote" => ofStore fun r => votes r.payloadDataAvailabilityVote
  | _ => false

/-- The steps of a fork choice or fast confirmation case on one store.

A step marked `valid: false` must be rejected, and each other step accepted.

An accepted block's attestations and slashings must be accepted too. -/
def forkChoice (s : Suite) (case : System.FilePath) : Verdict := do
  let .ok steps := (← yamlOf case "steps").getArr? | return .error "steps.yaml is not a list"
  let config ← configOf s.presetName case s.config
  let checks := checksOf (← yamlOf case "meta")
  let anchorState ← objectOf (Consensus.BeaconState s.preset s.fork) case "anchor_state"
  let anchorBlock ← objectOf (Consensus.BeaconBlock s.preset s.fork) case "anchor_block"
  let inputs ← steps.toList.mapM (forkChoiceInputs case)
  let outcomes ← match Consensus.Exports.replayForkChoiceConfirming config checks anchorState
      anchorBlock inputs.flatten with
    | .ok (_, _, outcomes) => pure outcomes
    | .error (_, reason) => return .error reason
  let mut outcomes := outcomes
  let mut index := 0
  for (step, own) in steps.toList.zip inputs do
    let groups := outcomes.take own.length
    outcomes := outcomes.drop own.length
    unless groups.length = own.length do return .error s!"step {index} has no outcome"
    let failure := groups.findSome? fun group => group.findSome? fun
      | .error (code, reason) => some (code, reason)
      | .ok _ => none
    let reads := groups.filterMap fun group => match group.head? with
      | some (.ok (some read)) => some read
      | _ => none
    if let some wanted := get? step "checks" then
      if let some (_, reason) := failure then
        return .error s!"step {index}: the read fails: {reason}"
      let store := reads.findSome? fun
        | .store r => some r
        | _ => none
      let confirmation := reads.findSome? fun
        | .fastConfirmation r => some r
        | _ => none
      let .ok entries := wanted.getObj? | return .error s!"step {index}: checks is not a mapping"
      for (key, want) in entries.toArray do
        unless readAgrees store confirmation key want do
          return .error s!"step {index}: {key} differs"
    else if get? step "valid" == some (.bool false) then
      -- The step itself must be rejected, not only an operation that a block carries.
      match groups.head?.bind (·.head?) with
      | some (.error (code, reason)) =>
        if let .error why := rejected code reason then return .error s!"step {index}: {why}"
      | _ => return .error s!"step {index}: accepted, and the specification rejects"
    else if let some (_, reason) := failure then
      return .error s!"step {index}: rejected: {reason}"
    index := index + 1
  return check outcomes.isEmpty "outcomes are left after the last step"

/-! ## Gossip and custody -/

/-- The topic of a message file, where it is not the topic of its case. -/
def messageTopic (file : String) : String :=
  match (file.splitOn "_0x").head? with
  | some "proposer_preferences" => "proposer_preferences"
  | some "execution_payload_envelope" => "execution_payload"
  | _ => ""

/-- The block of an entry of `meta.yaml`, with what the node knows of it. -/
def gossipBlock (case : System.FilePath) (entry : Json) : IO GossipBlockInput := do
  let some name := str? entry "block" | throw (IO.userError "a block has no file")
  let status := (str? entry "payload_status").bind fun
    | "VALID" => some (0 : UInt8)
    | "INVALIDATED" => some 1
    | "NOT_VALIDATED" => some 2
    | _ => none
  let envelope ← match str? entry "payload" with
    | some payload => bytesOf case payload
    | none => pure ByteArray.empty
  return { kind := if flag entry "failed" then 1 else if flag entry "pending" then 2 else 0
           status, data := ← bytesOf case name, envelope, late := flag entry "late" }

/-- The store with the finalized checkpoint that a case puts in place of its own.

`tests/formats/networking/gossip_validation.md` puts it in the store and in every state.

At Izar this departs from the format: only a state of a later epoch takes it. -/
def overrideFinalized (s : Suite) (store : Consensus.Store s.preset s.fork)
    (checkpoint : Consensus.Checkpoint) : Consensus.Store s.preset s.fork :=
  let blockStates := store.blockStates.map fun _ state =>
    -- A state at or before the checkpoint's epoch cannot hold it.
    --
    -- The finality delay of its next epoch transition would fall below zero.
    --
    -- The specification's own test helper gives it to no such state.
    if s.fork ≠ .pq || checkpoint.epoch < Consensus.computeEpochAtSlot s.preset state.slot then
      { state with finalizedCheckpoint := checkpoint }
    else state
  { store with finalizedCheckpoint := checkpoint, blockStates }

/-- The messages of a gossip case in turn, against the store of its anchor and later blocks. -/
def gossip (s : Suite) (case : System.FilePath) : Verdict := do
  let info ← yamlOf case "meta"
  let config ← configOf s.presetName case s.config
  let checks := checksOf info
  let some topic := str? info "topic" | return .error "the case has no topic"
  let entries := (arr info "blocks").toList
  let some first := entries.head? | return .error "the case has no anchor block"
  let mut blocks ← entries.tail.mapM (gossipBlock case)
  -- The anchor comes again, as a block already held, when it has the envelope of its payload.
  if (str? first "payload").isSome then
    blocks := { ← gossipBlock case first with kind := 3, status := none } :: blocks
  let some anchorName := str? first "block" | return .error "the anchor has no file"
  let finalized ← match get? info "finalized_checkpoint" with
    | none => pure none
    | some checkpoint =>
      let some epoch := nat? checkpoint "epoch" | return .error "a checkpoint has no epoch"
      let root ← match (get? checkpoint "root").bind hexOf |>.bind (Base.exactBytes? 32) with
        | some root => pure root
        | none =>
          let some name := str? checkpoint "block" | return .error "a checkpoint has no block"
          let signed ← objectOf (Consensus.SignedBeaconBlock s.preset s.fork) case name
          let .ok root := SszType.hashTreeRoot signed.message
            | return .error "a block has no root"
          pure root
      pure (some (epoch.toUInt64, root))
  let (built, statuses) ← match Consensus.Exports.gossipCaseStore (preset := s.preset)
      (fork := s.fork) config checks (← bytesOf case "state") (← bytesOf case anchorName) blocks
      none with
    | .ok built => pure built
    | .error (_, reason) => return .error s!"the store is not built: {reason}"
  let store := match finalized with
    | none => built
    | some (epoch, root) => overrideFinalized s built { epoch, root }
  let messages := arr info "messages"
  let wanted := messages.toList.map fun m => (str? m "expected", str? m "reason")
  let got ← if topic == "partial_data_column_sidecar" then
      let inputs ← messages.toList.mapM fun m => do
        let some group := str? m "group_id" | throw (IO.userError "a message has no group")
        let some name := str? m "message" | throw (IO.userError "a message has no file")
        let data := ⟨#[0]⟩ ++ (← bytesOf case group) ++ (← bytesOf case name)
        return ({ currentTimeMs := ((nat? m "current_time_ms").getD 0).toUInt64,
                  subnetId := ((nat? m "column_index").getD 0).toUInt64,
                  topic := "", data } : GossipInput)
      if (get? info "seen_partial_data_column_headers").isSome then
        return .error "recorded headers are not read here"
      match Consensus.Exports.validatePartialInputs config checks store inputs with
      | .ok got => pure got
      | .error (_, reason) => return .error reason
    else
      let mut seen : Consensus.Seen := {}
      let mut got := #[]
      for m in messages do
        let some name := str? m "message" | return .error "a message has no file"
        let own := messageTopic name
        let input : GossipInput :=
          { currentTimeMs := ((nat? m "current_time_ms").getD 0).toUInt64
            subnetId := ((nat? m "subnet_id").getD 0).toUInt64
            topic := own, data := ← bytesOf case name }
        let topic := if own.isEmpty then topic else own
        unless Consensus.Exports.gossipValidationSpecified s.fork topic do
          return .error s!"EthLib does not validate the topic {topic}"
        match Consensus.Exports.validateGossipInput config checks Engine.envelopeBlockHash store
            statuses topic seen input with
        | .ok (outcome, next) =>
          seen := next
          got := got.push (Consensus.Exports.outcomeRecord outcome)
        | .error (_, reason) => return .error reason
      pure got.toList
  let got := got.map fun (outcome, reason) => (some outcome, reason)
  return check (got == wanted) s!"the outcomes are {got}, not {wanted}"

/-- The custody groups of a node, or the columns of a custody group. -/
def custody (s : Suite) (handler : String) (case : System.FilePath) : Verdict := do
  let info ← yamlOf case "meta"
  let want := (arr info "result").toList.filterMap (·.getNat?.toOption)
  let result : Option (List Nat) := match handler with
    | "get_custody_groups" => do
      let node ← nat? info "node_id"
      let count ← nat? info "custody_group_count"
      let id ← Base.U256.ofNat? node
      (Consensus.DataAvailability.getCustodyGroups s.config id count.toUInt64
        Consensus.Exports.custodyFuel).toOption.map (·.map (·.toNat))
    | "compute_columns_for_custody_group" => do
      let group ← nat? info "custody_group"
      let columns := Consensus.DataAvailability.computeColumnsForCustodyGroup s.config s.preset
        group.toUInt64
      columns.toOption.map (·.map (·.toNat))
    | _ => none
  return check (result == some want) s!"the result is {result}, not {want}"

/-! ## SSZ -/

/-- The type of a container, list or bit list that a case names, at a preset and a fork.

The export names most containers, and the lists of a block or a payload have their names here. -/
def sszTypeOf (preset : Consensus.Preset) (fork : Base.Fork) (name : String) :
    Option Consensus.Exports.Container :=
  -- From Izar these three have a layout that the export's lookup does not give.
  --
  -- The state's registries switch to it by the fork, and an attestation has a type of its own.
  if .izar ≤ fork && name == "Validator" then
    some { type := Consensus.Validator, codec := Consensus.Validator.sszAt fork }
  else if .izar ≤ fork && name == "Builder" then
    some { type := Consensus.Builder, codec := Consensus.Builder.sszAt fork }
  else if .pq ≤ fork && name == "SingleAttestation" then
    some ⟨Consensus.SingleAttestationPq⟩
  else match Consensus.Exports.containerOf preset fork name with
  | some container => some ⟨container.type⟩
  | none => match name with
    | "AggregationBits" =>
      some ⟨Serialization.Ssz.LimitedForkBitlist .glamsterdam fork
        (Consensus.maxAttesters preset fork)⟩
    | "Attestations" => some ⟨Consensus.Attestations preset fork⟩
    | "AttesterSlashings" => some ⟨Consensus.AttesterSlashings preset fork⟩
    | "AttestingIndices" =>
      some ⟨Serialization.Ssz.LimitedForkList .glamsterdam fork Consensus.ValidatorIndex
        (Consensus.maxAttesters preset fork)⟩
    | "AttestingSet" => some ⟨Consensus.AttestingSet preset⟩
    | "AttestingSetIndices" => some ⟨Consensus.AttestingSetIndices preset⟩
    | "BlobKZGCommitments" => some ⟨Consensus.BlobKZGCommitments preset fork⟩
    | "BuilderDepositRequests" => some ⟨Consensus.BuilderDepositRequests preset⟩
    | "BuilderExitRequests" => some ⟨Consensus.BuilderExitRequests preset⟩
    | "BuilderPQRegistrationRequests" => some ⟨Consensus.BuilderPQRegistrationRequests preset⟩
    | "CellsBitList" => some ⟨Consensus.CellsBitList preset fork⟩
    | "DataColumn" =>
      some ⟨Serialization.Ssz.LimitedForkList .glamsterdam fork Cryptography.Kzg.Cell
        preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat⟩
    | "KZGProofs" =>
      some ⟨Serialization.Ssz.LimitedForkList .glamsterdam fork Cryptography.Kzg.KZGProof
        preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat⟩
    | "ConsolidationRequests" => some ⟨Consensus.ConsolidationRequests preset fork⟩
    | "ProposerSlashings" => some ⟨Consensus.ProposerSlashings preset fork⟩
    | "Transactions" => some ⟨Consensus.Transactions preset fork⟩
    | "ValidatorPQRegistrationRequests" =>
      some ⟨Consensus.ValidatorPQRegistrationRequests preset⟩
    | "WithdrawalRequests" => some ⟨Consensus.WithdrawalRequests preset fork⟩
    | "Withdrawals" => some ⟨Consensus.Withdrawals preset fork⟩
    | _ => none

/-- The bytes must decode to a value with the case's root, and encode again to the same bytes.

A case with no root holds bytes above a limit, which must not decode.

The case at that limit must be beside it, so that a decoder that rejects every value fails. -/
def sszStatic (s : Suite) (name : String) (case : System.FilePath) : Verdict := do
  let some container := sszTypeOf s.preset s.fork name
    | return .error "EthLib has no container of this name"
  let bytes ← bytesOf case "serialized"
  if !(← (case / "roots.yaml").pathExists) then
    let name := case.fileName.getD ""
    let atLimit := (case.parent.getD ".") / name.replace "over_limit" "at_limit" / "roots.yaml"
    unless name.endsWith "over_limit" && (← atLimit.pathExists) do
      return .error "no case at the limit is beside this one"
    return check (SszType.deserialize container.type bytes).toOption.isNone
      "decodes, and is above a limit"
  let some want := (get? (← yamlOf case "roots") "root").bind hexOf
    | return .error "the case has no root"
  match SszType.deserialize container.type bytes with
  | .error e => return .error s!"does not decode: {reprStr e}"
  | .ok value =>
    match SszType.hashTreeRoot value, SszType.serialize value with
    | .ok root, .ok again =>
      if Base.packBytes root != want then return .error "another root"
      return check (again == bytes) "another encoding"
    | _, _ => return .error "the value has no root or no encoding"

/-! ## The tree of cases -/

/-- The cases on which EthLib disagrees with the specification today, with what EthLib gives.

A listed case must disagree in that way, so the list cannot go stale.

- EthLib has no EIP-8560 before Izar.

  At `ATTESTER_SLASHINGS_DISABLED_EPOCH` it still accepts an attester slashing on gossip.

  That holds for the slashing alone (`validate_attester_slashing_gossip`) and in a block.

  The block topic is `validate_beacon_block_gossip`, and Gloas and Heze keep both rules.

  Fork choice accepts such a block too, where `on_block` rejects it (`fulu/fork-choice.md`). -/
def knownDisagreements : List (String × String) :=
  let gossipCases :=
    ["gossip_attester_slashing/pyspec_tests/gossip_attester_slashing__ignore_at_activation_epoch",
      "gossip_beacon_block/pyspec_tests/\
        gossip_beacon_block__reject_attester_slashing_at_activation_epoch"]
  let atFork (fork : String) : List (String × String) :=
    (s!"minimal/{fork}/fork_choice/on_block/pyspec_tests/\
        on_block_attester_slashing_activation_epoch",
      "step 18: accepted, and the specification rejects") ::
    gossipCases.map fun case =>
      (s!"minimal/{fork}/networking/{case}", "the outcomes are [((some valid), none)]")
  ["fulu", "gloas", "heze"].flatMap atFork

/-- The check of one case, by its runner and handler. -/
def runCase (s : Suite) (runner handler : String) (case : System.FilePath) : Verdict :=
  match runner with
  | "operations" => operations s handler case
  | "epoch_processing" => epochProcessing s handler case
  | "rewards" => rewards s case
  -- A finality case has the files of a case of blocks.
  | "random" | "finality" => blocks s case
  | "ssz_static" => sszStatic s handler case
  | "sanity" =>
    if handler == "blocks" then blocks s case
    else if handler == "slots" then slots s case
    else return .error "no runner for this handler"
  | "fork" => upgrade s case
  | "transition" => transition s case
  | "fork_choice" | "fast_confirmation" => forkChoice s case
  | "networking" =>
    if handler.startsWith "gossip_" then gossip s case else custody s handler case
  | _ => return .error s!"no runner for {runner}"

/-- The fork of a directory of cases. -/
def forkOfDirectory : String → Option Base.Fork
  | "fulu" => some .fusaka
  | "gloas" => some .glamsterdam
  | "heze" => some .hegota
  | "izar" => some .pq
  | _ => none

/-- The count of one handler's cases. -/
def handlerCases (s : Suite) (forkName runner : String) (handler : System.FilePath) :
    IO Tally := do
  let mut tally : Tally := {}
  let handlerName := handler.fileName.getD ""
  for suite in ← caseDirs handler do
    for case in ← caseDirs suite do
      let verdict ← try runCase s runner handlerName case
        catch e => pure (.error (toString e))
      let path := "/".intercalate
        [s.presetName, forkName, runner, handlerName, suite.fileName.getD "", case.fileName.getD ""]
      match knownDisagreements.lookup path, verdict with
      | none, .ok () => tally := tally.add case.toString true
      | none, .error reason => tally := tally.add s!"{case}: {reason}" false
      | some expected, .ok () =>
        tally := tally.add s!"{case}: agrees, and is listed as disagreeing with: {expected}" false
      | some expected, .error reason =>
        if reason.startsWith expected then tally := tally.addKnown
        else tally := tally.add s!"{case}: disagrees otherwise than listed: {reason}" false
  return tally

/-- Every family of a tree of cases: one for each preset, fork, runner and handler. -/
def families (pyspec : System.FilePath) : IO (Array (String × IO Tally)) := do
  -- Each listed case must be in the tree, or its entry would pass unread.
  for (path, _) in knownDisagreements do
    unless ← (pyspec / path).isDir do
      throw (IO.userError s!"a listed disagreement has no case: {path}")
  let mut all := #[]
  for presetDir in ← caseDirs pyspec do
    let presetName := presetDir.fileName.getD ""
    let (preset, config) ← match presetName with
      | "minimal" => pure (Consensus.Preset.minimal, Consensus.Config.minimal)
      | "mainnet" => pure (Consensus.Preset.mainnet, Consensus.Config.mainnet)
      | _ => throw (IO.userError s!"no preset {presetName}")
    for forkDir in ← caseDirs presetDir do
      let forkName := forkDir.fileName.getD ""
      let some fork := forkOfDirectory forkName
        | throw (IO.userError s!"no fork {forkName}")
      for runnerDir in ← caseDirs forkDir do
        let runner := runnerDir.fileName.getD ""
        for handler in ← caseDirs runnerDir do
          let name := s!"pyspec {presetName}/{forkName}/{runner}/{handler.fileName.getD ""}"
          all := all.push
            (name, handlerCases ⟨presetName, preset, config, fork⟩ forkName runner handler)
  return all

end KnownAnswers.Reftests
