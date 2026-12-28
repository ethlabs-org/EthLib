module

import EthLib.Base.Hex
import EthLib.Consensus.Shuffle
import EthLib.Cryptography.Hash.Sha256
import EthLib.Cryptography.Kzg.Polynomials
import EthLib.Cryptography.Kzg.TrustedSetup
import EthLib.Consensus.ForkChoice.Handlers
import EthLib.Consensus.Gossip.Block
import EthLib.Consensus.Gossip.Crossing
import EthLib.Consensus.Gossip.Decode
import EthLib.Consensus.Gossip.Message
import EthLib.Consensus.Gossip.Operations
import EthLib.Consensus.Gossip.ProposerPreferences
import EthLib.Consensus.HonestBuilder
import EthLib.Consensus.HonestProposer
import EthLib.Consensus.HonestValidator
import EthLib.Consensus.HonestVrf
import EthLib.Consensus.ReqResp.Chunk
import EthLib.Consensus.Transition.Basic
import EthLib.Consensus.Transition.Payload
import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Transition.Withdrawals
import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Exports.Transition
import EthLib.Networking.Snappy.Block
import KnownAnswers.Common
import KnownAnswers.FuluNetworking
import KnownAnswers.Reftests
import KnownAnswers.Scenarios
import KnownAnswers.UnitTests

/-!
# Known answers through the compiled specification

Run pinned test vectors through the specification, with no export and no binding in between.

The Python suite reaches the specification through the C exports and the Python extension.

This program calls the definitions that the theorems are about, compiled.

So a disagreement lies in the specification, in the compiler or in how this program reads files.

The shuffling and SHA-256 families read their vectors from `tests/`.

`tests/sources.toml` records their pinned origins.

The trusted-setup family checks the embedded setup itself, so it reads no file.

The PQ, Heze and Izar families read `tests/consensus/pq`.

The Heze and Izar specifications wrote its cases.

`KnownAnswers.Reftests` runs the files of the specification's own reference tests.

`KnownAnswers.FuluNetworking` runs its data column tests that write no file.

`KnownAnswers.UnitTests` runs its other unit tests that write no file.
-/

open EthLib

namespace KnownAnswers

/-- The text split at each occurrence of `sep`, as lists of characters. -/
def splitChars (sep : Char) (text : List Char) : List (List Char) :=
  text.foldr (fun c acc => if c = sep then [] :: acc else
    match acc with
    | first :: rest => (c :: first) :: rest
    | [] => [[c]]) [[]]

/-- The bytes of a hex string, with or without `0x`, or none for a malformed string. -/
def hexBytes (text : String) : Option ByteArray :=
  let chars := text.toList
  Base.hexBytes? (if chars.take 2 == ['0', 'x'] then chars.drop 2 else chars)

/-- The value of the first line that starts with `key` and a colon, after leading spaces.

Single quotes and spaces are dropped, and a key that no line starts with gives none. -/
def field (yaml : String) (key : String) : Option String :=
  let label := key.toList ++ [':']
  (splitChars '\n' yaml.toList).findSome? fun line =>
    let line := line.dropWhile (· = ' ')
    if line.take label.length == label then
      some (String.ofList ((line.drop label.length).filter fun c => c ≠ '\'' ∧ c ≠ ' '))
    else none

/-- The text without its leading and trailing whitespace. -/
def trimChars (text : List Char) : List Char :=
  ((text.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Whether a key or a value of a flow mapping is one nonempty word.

A word holds no whitespace, no brace and no comma. -/
def flowWord (text : List Char) : Bool :=
  !text.isEmpty && text.all fun c => !c.isWhitespace && c != '{' && c != '}' && c != ','

/-- One entry of a flow mapping, `key: value`, or none for a malformed entry.

Only the whitespace around the key and around the value is dropped. -/
def flowEntry (item : List Char) : Option (String × String) :=
  match splitChars ':' item with
  | [key, value] =>
    let key := trimChars key
    let value := trimChars value
    if flowWord key && flowWord value then some (String.ofList key, String.ofList value)
    else none
  | _ => none

/-- The entries of a text that is one YAML flow mapping, such as `{post_fork: izar, fork_epoch: 2}`.

Only the whitespace around the mapping, its keys and its values is dropped.

Text that is not one mapping, a malformed entry, or a key that appears twice gives none. -/
def flowMapping (yaml : String) : Option (List (String × String)) := do
  let text := trimChars yaml.toList
  guard (text.head? == some '{' && text.getLast? == some '}')
  let entries ← (splitChars ',' ((text.drop 1).dropLast)).mapM flowEntry
  -- Each key appears once.
  guard ((entries.map (·.1)).eraseDups.length == entries.length)
  return entries

/-- The numbers of the first YAML flow list in the text, such as `[6, 9, 2]`.

A malformed list gives none, and text with no list gives the empty list.

A long list wraps onto several lines, so the line breaks and spaces between items are dropped. -/
def numbers (text : String) : Option (List Nat) :=
  let inner := (text.toList.dropWhile (· ≠ '[')).drop 1 |>.takeWhile (· ≠ ']')
  if inner.isEmpty then some [] else
  (splitChars ',' inner).mapM fun item =>
    (String.ofList (item.filter fun c => c ≠ ' ' ∧ c ≠ '\n')).toNat?

/-! ## Families -/

/-- The shuffling vectors of consensus-specs: each case gives a seed, a count and a list.

The list holds the shuffled index of every index below the count.

It runs the vectors of the minimal and the mainnet presets.

The [format of consensus-specs][format] describes the files.

[format]: https://github.com/ethereum/consensus-specs/blob/aa16bb4c156184e9548a997d53efaf2a228a6304/tests/formats/shuffling/README.md
-/
def shuffling (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (presetName, preset) in [("minimal", Consensus.Preset.minimal),
      ("mainnet", Consensus.Preset.mainnet)] do
    let dir := root / "tests/consensus/shuffling" / presetName / "phase0/shuffling/core/shuffle"
    for case in ← caseDirs dir do
      let yaml ← IO.FS.readFile (case / "mapping.yaml")
      let ok := Id.run do
        let some seedHex := field yaml "seed" | return false
        let some count := (field yaml "count").bind (·.toNat?) | return false
        let some seed := hexBytes seedHex | return false
        -- A seed of another length cannot reach the shuffle, so the case fails.
        if h : seed.size = 32 then
          -- The list is the only one in the file, and it can span several lines.
          let some expected := numbers yaml | return false
          let seed : Base.Bytes32 := ⟨seed.data, h⟩
          -- A count that the shuffle refuses is a disagreement, since every vector has an answer.
          match Consensus.computeShuffledPermutation preset count.toUInt64 seed with
          | .ok permutation => return permutation.toList == expected.map UInt64.ofNat
          | .error _ => return false
        else return false
      tally := tally.add case.toString ok
  return tally

/-- The SHA-256 vectors: NIST CAVP short and long messages, and the FIPS 180-2 examples. -/
def sha256 (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/cryptography/sha256/hash") do
    -- Each case is a directory with a `data.yaml`; `format.md` beside them is not a case.
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := match (field yaml "message").bind hexBytes, (field yaml "output").bind hexBytes with
      | some message, some expected => Cryptography.Hash.Sha256.hash message == expected
      | _, _ => false
    tally := tally.add case.toString ok
  return tally

/-- The PQ `xmss_verify` vectors: each case gives a key, a message, a signature and the verdict.

The verifier checks the signature at any leaf.

`tests/consensus/pq/README.md` describes the files and how they were written.
-/
def pqXmssVerify (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/general/izar/xmss/verify") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := Id.run do
      let some pubkey := (field yaml "pubkey").bind hexBytes | return false
      let some message := (field yaml "message").bind hexBytes | return false
      let some signature := (field yaml "signature").bind hexBytes | return false
      -- The expected result is exactly `true` or `false`, read as the raw scalar of its line.
      let scalar := (yaml.splitOn "\n").findSome? fun line =>
        (line.trimAscii.toString.dropPrefix? "output:").map (·.toString.trimAscii.toString)
      let some expected := (match scalar with
        | some "true" => some true
        | some "false" => some false
        | _ => none) | return false
      -- A pubkey or message of another length is not a case of this format, so it fails.
      let some ⟨pubkey, hk⟩ := (if hk : pubkey.size = 40 then some ⟨pubkey, hk⟩ else none :
        Option { b : ByteArray // b.size = 40 }) | return false
      let some ⟨message, hm⟩ := (if hm : message.size = 40 then some ⟨message, hm⟩ else none :
        Option { b : ByteArray // b.size = 40 }) | return false
      if hs : signature.size = Consensus.XMSS_SIGNATURE_SIZE.toNat then
        let verdict := Consensus.leanXmssVerify ⟨pubkey.data, hk⟩ ⟨message.data, hm⟩
          ⟨signature.data, hs⟩
        return verdict == expected
      -- A signature of another length must fail to decode, and so not verify.
      else return (Cryptography.Xmss.SingleTree.decodeSignature signature).isNone && !expected
    tally := tally.add case.toString ok
  return tally

/-- The cases of one PQ signature check: a state, a signed object and the verdict.

Each case directory holds `pre.ssz`, the signed object in `signed_<kind>.ssz` and a `data.yaml`.

The `data.yaml` holds the `output`.
-/
def izarSignatureCases (root : System.FilePath) (kind : String)
    (verdict : ByteArray → ByteArray → Option Bool) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/minimal/izar/signatures" / kind) do
    let pre ← IO.FS.readBinFile (case / "pre.ssz")
    let signed ← IO.FS.readBinFile (case / s!"signed_{kind}.ssz")
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := match field yaml "output", verdict pre signed with
      | some output, some got => got == (output == "true")
      | _, _ => false
    tally := tally.add case.toString ok
  return tally

/-- The Izar state of the minimal preset that a case holds, or none when it does not decode. -/
def izarState (bytes : ByteArray) : Option (Consensus.BeaconState Consensus.Preset.minimal .pq) :=
  (Serialization.Ssz.SszType.deserialize _ bytes).toOption

/-- `verify_execution_payload_envelope_signature`, with the real signature checks. -/
def izarEnvelopeSignature (root : System.FilePath) : IO Tally :=
  izarSignatureCases root "execution_payload_envelope" fun pre signed => do
    let state ← izarState pre
    let signed ← (Serialization.Ssz.SszType.deserialize
      (Consensus.SignedExecutionPayloadEnvelope Consensus.Preset.minimal .pq) signed).toOption
    (Consensus.verifyExecutionPayloadEnvelopeSignature Consensus.Config.minimal
      Consensus.SignatureChecks.bls state (by decide) signed).toOption

/-- The leanXMSS check of a PTC message that `on_payload_attestation_message` runs. -/
def izarPtcMessageSignature (root : System.FilePath) : IO Tally :=
  izarSignatureCases root "payload_attestation_message" fun pre signed => do
    let state ← izarState pre
    let message ← (Serialization.Ssz.SszType.deserialize
      (Consensus.PayloadAttestationMessage .pq) signed).toOption
    (Consensus.isValidPtcMessageXmssSignature Consensus.Config.minimal
      Consensus.SignatureChecks.bls state (by decide) message).toOption

/-- The configuration of the Heze cases: every fork at epoch 0. -/
def pqTestConfig : Consensus.Config :=
  { Consensus.Config.minimal with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0, GLOAS_FORK_EPOCH := 0,
    HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := 0 }

/-- The configuration of the Izar cases: the fork is at epoch 2, and every earlier fork at 0. -/
def izarTestConfig : Consensus.Config :=
  { pqTestConfig with IZAR_FORK_EPOCH := 2 }

/-- A configuration with the values that a reference test's `config.yaml` overrides. -/
def reftestConfig (base : Consensus.Config) (yaml : String) : Consensus.Config :=
  let get (key : String) (old : UInt64) : UInt64 :=
    ((field yaml key).bind String.toNat?).map (·.toUInt64) |>.getD old
  { base with
    CORE_SIZE := get "CORE_SIZE" base.CORE_SIZE
    ORBIT_SIZE := get "ORBIT_SIZE" base.ORBIT_SIZE
    CONSOLIDATION_CHURN_LIMIT_QUOTIENT :=
      get "CONSOLIDATION_CHURN_LIMIT_QUOTIENT" base.CONSOLIDATION_CHURN_LIMIT_QUOTIENT
    -- From pq-orbit 5f07d0fe8 the core entry churn is the exit churn, which these two set.
    CHURN_LIMIT_QUOTIENT_GLOAS := get "CHURN_LIMIT_QUOTIENT_GLOAS" base.CHURN_LIMIT_QUOTIENT_GLOAS
    MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA :=
      get "MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA" base.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    MIN_VALIDATOR_WITHDRAWABILITY_DELAY :=
      get "MIN_VALIDATOR_WITHDRAWABILITY_DELAY" base.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    SHARD_COMMITTEE_PERIOD := get "SHARD_COMMITTEE_PERIOD" base.SHARD_COMMITTEE_PERIOD }

/-- The bytes of the state after a step, none when the step rejects, or why the case does not run.

An input that does not decode, or a handler with no step, has code 0 in an export. -/
def stepOutcome {fork : Base.Fork}
    (result : EthLib.Exports.Result (Consensus.BeaconState Consensus.Preset.minimal fork)) :
    Except String (Option ByteArray) :=
  match result with
  | .ok state => match Serialization.Ssz.SszType.serialize state with
    | .ok bytes => .ok (some bytes)
    | .error _ => .error "the state after the step has no encoding"
  | .error (0, reason) => .error reason
  | .error _ => .ok none

/-- The state after the signed blocks of a case, each taken by the full state transition. -/
def izarBlocks (config : Consensus.Config) (case : System.FilePath)
    (pre : Consensus.BeaconState Consensus.Preset.minimal .pq) :
    IO (Except String (Option ByteArray)) := do
  let mut state := pre
  let mut number := 0
  while ← (case / s!"blocks_{number}.ssz_snappy").pathExists do
    let some block := (← snappyFile (case / s!"blocks_{number}.ssz_snappy")).bind fun bytes =>
        (Serialization.Ssz.SszType.deserialize
          (Consensus.SignedBeaconBlock Consensus.Preset.minimal .pq) bytes).toOption
      | return .error "a block does not decode"
    number := number + 1
    match Consensus.stateTransition config .bls (.constant true) state block with
    | .ok after => state := after
    | .error _ =>
      -- Only the last block of a case can fail.
      if ← (case / s!"blocks_{number}.ssz_snappy").pathExists then
        return .error "a block before the last one is rejected"
      -- The block fails without the checks of its signature and state root where the case says so.
      let processed := Consensus.stateTransition config .bls (.constant true) state block
        (validateResult := false)
      let fails := field (← IO.FS.readFile (case / "data.yaml")) "processing_fails"
      if fails != some (toString !processed.isOk) then
        return .error "the processing of the rejected block has another outcome"
      return .ok none
  if number == 0 then return .error "the case has no block"
  return stepOutcome (.ok state)

/-- The state after the blocks of a transition case from Heze to Izar, or why the case does not run.

`meta.yaml` names Izar as the fork after, at Izar's epoch.

It also gives the count of blocks and the index of the last Heze block.

The blocks up to that index are Heze blocks, and each later one is an Izar block.

Each block runs on the state before it, with the upgrade on the way and every signature checked.

A rejected block, a missing or corrupt input, or a state after that is not Izar fails the case. -/
def izarTransition (config : Consensus.Config) (case : System.FilePath) (pre : ByteArray) :
    IO (Except String (Option ByteArray)) := do
  let some state := (Serialization.Ssz.SszType.deserialize
      (Consensus.BeaconState Consensus.Preset.minimal .hegota) pre).toOption
    | return .error "the Heze state does not decode"
  unless (← (case / "meta.yaml").pathExists) do return .error "the case has no meta.yaml"
  let some metadata := flowMapping (← IO.FS.readFile (case / "meta.yaml"))
    | return .error "meta.yaml is not one flow mapping with each key once"
  unless metadata.lookup "post_fork" == some "izar" do return .error "the fork after is not Izar"
  unless metadata.lookup "fork_epoch" == some (toString config.IZAR_FORK_EPOCH.toNat) do
    return .error "the fork epoch is not that of Izar"
  let some count := (metadata.lookup "blocks_count").bind (·.toNat?)
    | return .error "the case has no count of blocks"
  let some last := (metadata.lookup "fork_block").bind (·.toNat?)
    | return .error "the case has no index of its last Heze block"
  -- The case has a Heze block and an Izar block.
  unless last + 1 < count do return .error "the case has no Heze block or no Izar block"
  -- Its block files are exactly `blocks_0` to `blocks_{count - 1}`, with no gap and no extra one.
  let names := (← case.readDir).map (·.fileName)
  let blockFiles := names.filter fun name => name.startsWith "blocks_"
  let expected := (List.range count).map fun number => s!"blocks_{number}.ssz_snappy"
  unless blockFiles.size == count && expected.all (fun name => blockFiles.contains name) do
    return .error "the block files are not exactly those of the count"
  let mut forked : Consensus.ForkedBeaconState Consensus.Preset.minimal := ⟨.hegota, state⟩
  for number in List.range count do
    let some bytes ← snappyFile (case / s!"blocks_{number}.ssz_snappy")
      | return .error s!"block {number} is missing or does not decompress"
    if number ≤ last then
      let some block := (Serialization.Ssz.SszType.deserialize
          (Consensus.SignedBeaconBlock Consensus.Preset.minimal .hegota) bytes).toOption
        | return .error s!"block {number} does not decode as a Heze block"
      match Consensus.stateTransitionAcross config .bls (.constant true) forked block with
      | .ok after => forked := ⟨.hegota, after⟩
      | .error _ => return .error s!"Heze block {number} is rejected"
    else
      let some block := (Serialization.Ssz.SszType.deserialize
          (Consensus.SignedBeaconBlock Consensus.Preset.minimal .pq) bytes).toOption
        | return .error s!"block {number} does not decode as an Izar block"
      match Consensus.stateTransitionAcross config .bls (.constant true) forked block with
      | .ok after => forked := ⟨.pq, after⟩
      | .error _ => return .error s!"Izar block {number} is rejected"
  if h : forked.fork = .pq then return stepOutcome (.ok (h ▸ forked.state))
  else return .error "the state after the blocks is not an Izar state"

/-- The outcome of one Izar case.

The runner names the kind of step: a block operation, an epoch step, the upgrade, slots or blocks.
-/
def izarStep (runner handler : String) (case : System.FilePath) (yaml : String) :
    IO (Except String (Option ByteArray)) := do
  let config := reftestConfig izarTestConfig yaml
  let some pre ← snappyFile (case / "pre.ssz_snappy") | return .error "the case has no state"
  -- A transition case starts from a Heze state, so it runs before the decode of an Izar state.
  if runner == "transition" && handler == "core" then return ← izarTransition config case pre
  if runner == "fork" then
    -- Heze upgrades directly to the complete Izar state, tagged `.pq`.
    let some state := (Serialization.Ssz.SszType.deserialize
      (Consensus.BeaconState Consensus.Preset.minimal .hegota) pre).toOption
      | return .error "the state does not decode"
    match Consensus.upgradeNext config .bls ⟨.hegota, state⟩ with
    | .ok post =>
      if h : post.val.fork = .pq then return stepOutcome (.ok (h ▸ post.val.state))
      else return .error "the upgrade gives another fork"
    | .error _ => return .ok none
  let some state := izarState pre | return .error "the state does not decode"
  match runner, handler with
  | "operations", _ =>
    let operation := (← snappyFile (case / s!"{handler}.ssz_snappy")).getD ByteArray.empty
    return stepOutcome (Consensus.Exports.runOperation config .bls true handler state operation)
  | "epoch_processing", _ =>
    return stepOutcome (Consensus.Exports.runEpochStep config handler state)
  | "sanity", "slots" =>
    -- The file holds the count on its first line, then the end-of-document marker.
    let text ← IO.FS.readFile (case / "slots.yaml")
    let some slots := ((text.splitOn "\n").headD "").trimAscii.toString.toNat?
      | return .error "the case has no count of slots"
    return stepOutcome (EthLib.Exports.toResult none
      (Consensus.processSlots config .bls state (state.slot + slots.toUInt64)))
  | "sanity", "blocks" => izarBlocks config case state
  | _, _ => return .error "no such step"

/-- The outcome of one operation on a Heze state. -/
def hezeStep (handler : String) (case : System.FilePath) (yaml : String) :
    IO (Except String (Option ByteArray)) := do
  let some state := (← snappyFile (case / "pre.ssz_snappy")).bind fun pre =>
      (Serialization.Ssz.SszType.deserialize
        (Consensus.BeaconState Consensus.Preset.minimal .hegota) pre).toOption
    | return .error "the state does not decode"
  let operation := (← snappyFile (case / s!"{handler}.ssz_snappy")).getD ByteArray.empty
  return stepOutcome (Consensus.Exports.runOperation (reftestConfig pqTestConfig yaml) .bls true
    handler state operation)

/-- Run the cases of one runner that have the layout of the reference tests.

Each case holds the state before a step, its input and, when the step succeeds, the state after.

A case agrees when the step gives exactly that state, or rejects where no state after is given. -/
def reftests (runner : System.FilePath)
    (step : String → System.FilePath → String → IO (Except String (Option ByteArray))) :
    IO Tally := do
  let mut tally : Tally := {}
  for handler in ← caseDirs runner do
    -- The cases of the other Izar families have no `pyspec_tests` directory.
    unless ← (handler / "pyspec_tests").pathExists do continue
    for case in ← caseDirs (handler / "pyspec_tests") do
      let yaml ← if ← (case / "config.yaml").pathExists then IO.FS.readFile (case / "config.yaml")
        else pure ""
      let expected ← snappyFile (case / "post.ssz_snappy")
      match ← step (handler.fileName.getD "") case yaml with
      | .ok after => tally := tally.add case.toString (after == expected)
      | .error reason => tally := tally.add s!"{case}: {reason}" false
  return tally

/-- The cases of the transition from Heze to Izar.

They must include both cases of consensus-specs PR 6080.

A case that is missing counts as one that disagrees, so the family cannot pass without it. -/
def izarTransitions (root : System.FilePath) : IO Tally := do
  let runner := root / "tests/consensus/pq/minimal/izar/transition"
  let mut tally ← reftests runner (izarStep "transition")
  for name in ["transition_partial_withdrawal_of_pre_fork_voter",
      "transition_slashing_of_pre_fork_voter"] do
    let case := runner / "core" / "pyspec_tests" / name
    unless (← case.isDir) do tally := tally.add s!"{case}: the case is missing" false
  return tally

/-- The steps of the Izar state transition: one runner of the reference tests. -/
def izarReftests (root : System.FilePath) (runner : String) : IO Tally :=
  reftests (root / "tests/consensus/pq/minimal/izar" / runner) (izarStep runner)

/-- The two registration requests of Heze, which the upgrade to Izar reads. -/
def hezeOperations (root : System.FilePath) : IO Tally :=
  reftests (root / "tests/consensus/pq/minimal/heze/operations") hezeStep

/-- The root and the bytes of one Izar container of the minimal preset, from its bytes. -/
def izarRootAndBytes (α : Type) [Serialization.Ssz.SszType α] (bytes : ByteArray) :
    Option (ByteArray × ByteArray) := do
  let value ← (Serialization.Ssz.SszType.deserialize α bytes).toOption
  let root ← (Serialization.Ssz.SszType.hashTreeRoot value).toOption
  let again ← (Serialization.Ssz.SszType.serialize value).toOption
  return (ByteArray.mk root.toArray, again)

/-- The Izar attestations, whose signature is a list of XMSS signatures.

Each case holds the value in `serialized.ssz` and its root in `roots.yaml`.

A case agrees when the bytes decode to a value with that root, and encode again to the same bytes.
-/
def izarSszStatic (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let base := root / "tests/consensus/pq/minimal/izar/ssz_static"
  let p := Consensus.Preset.minimal
  for container in ← caseDirs base do
    let read : ByteArray → Option (ByteArray × ByteArray) :=
      match container.fileName with
      | some "Attestation" => izarRootAndBytes (Consensus.Attestation p .pq)
      | some "IndexedAttestation" => izarRootAndBytes (Consensus.IndexedAttestation p .pq)
      | some "AttesterSlashing" => izarRootAndBytes (Consensus.AttesterSlashing p .pq)
      | _ => fun _ => none
    for suite in ← caseDirs container do
      for case in ← caseDirs suite do
        let bytes ← IO.FS.readBinFile (case / "serialized.ssz")
        let yaml ← IO.FS.readFile (case / "roots.yaml")
        let ok := match (field yaml "root").bind hexBytes, read bytes with
          | some expected, some (got, again) => got == expected && again == bytes
          | _, _ => false
        tally := tally.add case.toString ok
  return tally

/-- One call of the honest block attestation collector, at a preset and with signature checks.

The singles are a list of fixed-size containers, so their encodings follow each other.

The call agrees when it gives the bytes of the expected attestations.

With no expected attestations, it agrees when the collector fails with an underflow. -/
def blockAttestationsAgree (preset : Consensus.Preset) (config : Consensus.Config)
    (checks : Consensus.SignatureChecks) (pre singles slashings : ByteArray)
    (expected : Option ByteArray) : Bool := Id.run do
  let .ok (state : Consensus.BeaconState preset .pq) :=
    Serialization.Ssz.SszType.deserialize _ pre | return false
  let .ok (singles : Serialization.Ssz.ProgressiveList Consensus.SingleAttestationPq) :=
    Serialization.Ssz.SszType.deserialize _ singles | return false
  let .ok (slashings :
      Serialization.Ssz.ProgressiveList (Consensus.AttesterSlashing preset .pq)) :=
    Serialization.Ssz.SszType.deserialize _ slashings | return false
  match Consensus.computeBlockAttestations config checks state singles.data.toList
      slashings.data.toList with
  -- The specification raises only where its subtraction of the slashings' signatures underflows.
  | .error (.arith (.underflow ..)) => return expected.isNone
  | .error _ => return false
  | .ok attestations =>
    let out : Serialization.Ssz.ProgressiveList (Consensus.Attestation preset .pq) :=
      ⟨attestations⟩
    match Serialization.Ssz.SszType.serialize out with
    | .ok bytes => return expected == some bytes
    | .error _ => return false

/-- Whether a signed block applies to the state of its slot, and gives the state root it names.

The block holds the attestations that the collector must return, so its root checks that they apply.

The specification computed that root and the signature. -/
def recordedBlockApplies (preset : Consensus.Preset) (config : Consensus.Config)
    (checks : Consensus.SignatureChecks) (pre block : ByteArray) (attestations : ByteArray) :
    Bool :=
  let applies : Except String Bool := do
    let state ← (Serialization.Ssz.SszType.deserialize (Consensus.BeaconState preset .pq)
      pre).mapError reprStr
    let signed ← (Serialization.Ssz.SszType.deserialize (Consensus.SignedBeaconBlock preset .pq)
      block).mapError reprStr
    let carried ← (Serialization.Ssz.SszType.serialize
      signed.message.body.attestations).mapError reprStr
    let signature ← (Consensus.verifyBlockSignature config checks state signed).mapError reprStr
    let post ← (Consensus.processBlock config checks (.constant true) state
      signed.message).mapError reprStr
    let root ← (Serialization.Ssz.SszType.hashTreeRoot post).mapError reprStr
    return carried == attestations && signature && root == signed.message.stateRoot
  applies.toOption == some true

/-- The honest block attestation collector, `compute_block_attestations`.

Each case holds the state, the single attestations and the attester slashings of the block.

It also holds the attestations that `compute_block_attestations` returns for them.

A case where the specification raises holds no attestations, and says so in `data.yaml`.

`data.yaml` gives the three limits of the call, and whether the case lowered them.

A case with lowered limits runs at the preset with those values.

A case with placeholder signatures runs with checks that accept every signature.

A case can hold the block that the test then applied, which must apply here too. -/
def izarBlockAttestations (preset : Consensus.Preset) (config : Consensus.Config)
    (dir : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs dir do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let pre ← snappyFile (case / "pre.ssz_snappy")
    let singles ← snappyFile (case / "single_attestations.ssz_snappy")
    let slashings ← snappyFile (case / "attester_slashings.ssz_snappy")
    let expected ← snappyFile (case / "attestations.ssz_snappy")
    let block ← snappyFile (case / "block.ssz_snappy")
    let ok := Id.run do
      let some pre := pre | return false
      let some singles := singles | return false
      let some slashings := slashings | return false
      -- A case holds its attestations exactly when the specification returns some.
      let raises := field yaml "raises" == some "true"
      if raises == expected.isSome then return false
      let some signatures :=
        (field yaml "max_attestation_signatures_per_block").bind (·.toNat?) | return false
      let some attestations := (field yaml "max_attestations").bind (·.toNat?) | return false
      let some lowered := field yaml "limits_lowered" | return false
      let some xmss := field yaml "xmss_active" | return false
      let some orbit :=
        (field yaml "max_orbit_attestation_signatures_per_block").bind (·.toNat?) | return false
      -- The limits of the preset, unless the case lowered them for this call.
      let preset : Consensus.Preset := if lowered == "true" then
        { preset with
          MAX_ATTESTATION_SIGNATURES_PER_BLOCK := signatures.toUInt64
          MAX_ATTESTATIONS_PQ := attestations.toUInt64
          MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK := orbit.toUInt64 }
        else preset
      let checks := if xmss == "true" then Consensus.SignatureChecks.bls
        else Consensus.SignatureChecks.acceptAll
      -- A case holds a block exactly when the test applied one.
      if (field yaml "block_applied" == some "true") != block.isSome then return false
      if let some block := block then
        let some attestations := expected | return false
        unless recordedBlockApplies preset config checks pre block attestations do return false
      return blockAttestationsAgree preset config checks pre singles slashings expected
    tally := tally.add case.toString ok
  return tally

/-- The leanXMSS check of the `proposer_preferences` gossip topic.

The signing root reads the fork version of the proposal epoch from the schedule.

So the cases run with the schedule of the script that wrote them. -/
def izarProposerPreferencesSignature (root : System.FilePath) : IO Tally :=
  izarSignatureCases root "proposer_preferences" fun pre signed => do
    let state ← izarState pre
    let signed ← (Serialization.Ssz.SszType.deserialize
      (Consensus.SignedProposerPreferences .pq) signed).toOption
    (Consensus.isValidProposerPreferencesSignature izarTestConfig Consensus.SignatureChecks.bls
      state signed).toOption

/-! ## Izar at 1880af939 -/

/-- The calls of `xmss_verify` that the specification made on an Izar case, each with its verdict.

A call is the SHA-256 of its public key, its 40-byte message and its signature, in this order. -/
def izarVerifications (case : System.FilePath) : IO (List (ByteArray × Bool)) := do
  let yaml ← IO.FS.readFile (case / "xmss_verify.yaml")
  (splitChars '\n' yaml.toList).filterMapM fun line => do
    if line.isEmpty then return none
    match (String.ofList line).splitOn ": " with
    | [input, verdict] =>
      let some input := hexBytes (String.ofList (input.toList.filter (· ≠ '\'')))
        | throw (IO.userError s!"{case}: a verification has no hash")
      unless verdict == "true" || verdict == "false" do
        throw (IO.userError s!"{case}: a verification has no verdict")
      return some (input, verdict == "true")
    | _ => throw (IO.userError s!"{case}: a verification does not read")

/-- Signature checks that accept only the calls that the specification made and rejected.

With them a case shows that EthLib rejected the same call, and not another one. -/
def izarRejectedCalls (calls : List (ByteArray × Bool)) : Consensus.SignatureChecks :=
  { verify := fun _ _ _ => false, fastAggregateVerify := fun _ _ _ => false
    xmssVerify := fun key message signature =>
      let input :=
        Base.bytesOfVector key ++ Base.bytesOfVector message ++ Base.bytesOfVector signature
      calls.lookup (Cryptography.Hash.Sha256.hash input) == some false }

/-- An SSZ object of an Izar case, or an error when its file is missing or does not decode. -/
def izarObject (α : Type) [Serialization.Ssz.SszType α] (case : System.FilePath) (name : String) :
    IO α := do
  let some bytes ← snappyFile (case / s!"{name}.ssz_snappy")
    | throw (IO.userError s!"{case}/{name} does not decompress")
  let some object := (Serialization.Ssz.SszType.deserialize α bytes).toOption
    | throw (IO.userError s!"{case}/{name} does not decode")
  return object

/-- The store at the anchor of an Izar case. -/
def izarStore (case : System.FilePath) : IO (Consensus.Store .minimal .pq) := do
  let state ← izarObject (Consensus.BeaconState .minimal .pq) case "anchor_state"
  let anchor ← izarObject (Consensus.BeaconBlock .minimal .pq) case "anchor_block"
  let .ok store := Consensus.getForkchoiceStore izarTestConfig state anchor
    | throw (IO.userError s!"{case}: the anchor gives no store")
  return store

/-- A store takes an Izar block, through `on_tick` and `on_block`.

The case gives the block root, the head, the state root and the count of empty committee votes.

The store rejects a block whose proposer has another key, or signed another message. -/
def izarOnBlock (root : System.FilePath) : IO Tally := do
  let .ok setup := Cryptography.Kzg.TrustedSetup.ofHex
    | throw (IO.userError "the trusted setup does not load")
  -- The payload is that of a self-build with no blob, so the node asks for nothing else.
  let sources : Consensus.BlockSources .minimal .pq :=
    { engine := .constant true, powBlock := fun _ => none, blobsAndProofs := fun _ => none
      columns := fun _ => none, sampled := fun _ => [], setup }
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/minimal/izar/fork_choice/on_block") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let calls ← izarVerifications case
    let store ← izarStore case
    let block ← izarObject (Consensus.SignedBeaconBlock .minimal .pq) case "block"
    let some time := (field yaml "time_ms").bind String.toNat?
      | throw (IO.userError s!"{case} has no time")
    let run (checks : Consensus.SignatureChecks) := do
      let store ← store.onTick izarTestConfig time.toUInt64 checks
      let store ← store.onBlock izarTestConfig checks sources block
      return (store, (← store.getHead izarTestConfig).root)
    if field yaml "raises" == some "AssertionError" then
      tally := tally.add case.toString <| match run .bls with
        | .error (.transition (.invalidBlockSignature ..)) => true
        | _ => false
      -- The rejected call is the one that the specification made.
      tally := tally.add s!"{case}: the call" (run (izarRejectedCalls calls)).isOk
      continue
    let some blockRoot := (field yaml "block_root").bind hexBytes |>.bind (Base.exactBytes? 32)
      | throw (IO.userError s!"{case} has no block root")
    let .ok (store, head) := run .bls
      | tally := tally.add s!"{case}: the store rejects the block" false
        continue
    let stateRoot := store.blockStates[blockRoot]?.bind fun state =>
      (Serialization.Ssz.SszType.hashTreeRoot state).toOption
    let emptyVotes (key : String) : Option (Array (Option Bool)) :=
      ((field yaml key).bind String.toNat?).map (Array.replicate · none)
    let timeliness := (store.payloadTimelinessVote (by decide))[blockRoot]?
    let availability := (store.payloadDataAvailabilityVote (by decide))[blockRoot]?
    tally := tally
      |>.add s!"{case}: block" (store.blocks.contains blockRoot)
      |>.add s!"{case}: head"
        (some (Base.bytesOfVector head) == (field yaml "head_root").bind hexBytes)
      |>.add s!"{case}: state"
        (stateRoot.map Base.bytesOfVector == (field yaml "state_root").bind hexBytes)
      |>.add s!"{case}: timeliness votes"
        (timeliness.isSome && timeliness == emptyVotes "empty_timeliness_votes")
      |>.add s!"{case}: availability votes"
        (availability.isSome && availability == emptyVotes "empty_availability_votes")
  return tally

/-- The envelope of a self-built Izar block, signed by its proposer.

The specification rejects the envelope when the proposer signed it under another domain. -/
def izarEnvelope (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let dir := root / "tests/consensus/pq/minimal/izar/operations/execution_payload_envelope"
  for case in ← caseDirs dir do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let calls ← izarVerifications case
    let state ← izarObject (Consensus.BeaconState .minimal .pq) case "pre"
    let signed ← izarObject (Consensus.SignedExecutionPayloadEnvelope .minimal .pq) case
      "signed_envelope"
    let run (checks : Consensus.SignatureChecks) := Consensus.verifyExecutionPayloadEnvelope
      izarTestConfig checks (.constant true) state (by decide) signed
    if field yaml "raises" == some "AssertionError" then
      tally := tally.add case.toString <| match run .bls with
        | .error (.invalidEnvelopeSignature ..) => true
        | _ => false
      -- The rejected call is the one that the specification made.
      tally := tally.add s!"{case}: the call" (run (izarRejectedCalls calls)).isOk
    else tally := tally.add case.toString (run .bls).isOk
  return tally

/-- An Izar attester slashing that names a validator index one past the registry is rejected.

The specification fails on the key lookup, an `IndexError`, unless an earlier signature fails.

It accepts the same slashing with the last index of the registry.

It rejects a slashing whose signer has another key, or signed under another domain. -/
def izarAttesterSlashing (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/minimal/izar/operations/attester_slashing") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let state ← izarObject (Consensus.BeaconState .minimal .pq) case "pre"
    let slashing ← izarObject (Consensus.AttesterSlashing .minimal .pq) case "attester_slashing"
    let calls ← izarVerifications case
    let run (checks : Consensus.SignatureChecks) :=
      Consensus.processAttesterSlashing izarTestConfig checks state slashing
    let result := run .bls
    tally := tally.add case.toString <| match field yaml "raises", result with
      | some "IndexError", .error (.accessor (.indexOutOfRange index)) =>
        index.toNat == state.validators.data.size
      | some "AssertionError", .error (.invalidIndexedAttestation 1) => true
      | none, .ok after =>
        (Serialization.Ssz.SszType.hashTreeRoot after).toOption.map Base.bytesOfVector ==
          (field yaml "post_root").bind hexBytes
      | _, _ => false
    -- The rejected call is the one that the specification made: once taken, a later check fails.
    if field yaml "raises" == some "AssertionError" then
      tally := tally.add s!"{case}: the call" <| match run (izarRejectedCalls calls) with
        | .error (.invalidIndexedAttestation 2) | .error (.accessor (.indexOutOfRange _)) => true
        | _ => false
  return tally

/-- The answers of an Izar gossip topic, each with the reason that the specification gives. -/
def izarGossip (root : System.FilePath) (topic : String) (Message : Type)
    [Serialization.Ssz.SszType Message]
    (validate : Consensus.Store .minimal .pq → Message → UInt64 →
      Except Consensus.ForkChoiceError Networking.Gossip.ValidationResult) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/minimal/izar/gossip" / topic) do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let store ← izarStore case
    let message ← izarObject Message case topic
    let some time := (field yaml "time_ms").bind String.toNat?
      | throw (IO.userError s!"{case} has no time")
    let result := validate store message time.toUInt64
    let got : Option (String × String) := match result with
      | .ok .accept => some ("accept", "none")
      | .ok (.ignore reason) => some ("ignore", reason)
      | .ok (.reject reason) => some ("reject", reason)
      | .error _ => none
    let reason := (yaml.splitOn "reason: ")[1]?.map fun rest => rest.trimAscii.toString
    tally := tally.add case.toString
      (got.isSome && got.map (·.1) == field yaml "outcome" && got.map (·.2) == reason)
  return tally

/-- The Izar `attester_slashing` topic on both sides of the fork clock boundary.

On minimal the pause starts in the far future, so both times reach the signature count. -/
def izarSlashingGossip (root : System.FilePath) : IO Tally :=
  izarGossip root "attester_slashing" (Consensus.AttesterSlashing .minimal .pq)
    (Consensus.validateAttesterSlashing izarTestConfig .bls {})

/-- The `beacon_block` topic of Izar, on blocks at and above the limit of slashing signatures. -/
def izarBlockGossip (root : System.FilePath) : IO Tally :=
  izarGossip root "beacon_block" (Consensus.SignedBeaconBlock .minimal .pq)
    fun store => Consensus.validateGloasBeaconBlock izarTestConfig .bls {} store (by decide)

/-- The Heze store of a transition case after some of its Heze blocks, with the clock at a slot.

The anchor is the genesis block, whose bid is the one that the genesis state holds.

`on_tick` and `on_block` take the first blocks up to a count, with every signature checked.

The case has seven Heze blocks, at slots 9 to 15. -/
def hezeStoreBeforeIzar (case : System.FilePath) (count : Nat) (slot : Consensus.Slot) :
    IO (Consensus.Store .minimal .hegota) := do
  let run {ε α : Type} (what : String) (result : Except ε α) : IO α :=
    match result with
    | .ok value => pure value
    | .error _ => throw (IO.userError s!"{case}: {what}")
  let read (α : Type) [Serialization.Ssz.SszType α] (name : String) : IO α := do
    let some bytes ← snappyFile (case / s!"{name}.ssz_snappy")
      | throw (IO.userError s!"{case} has no {name}")
    run s!"{name} does not decode" (Serialization.Ssz.SszType.deserialize α bytes)
  let pre ← read (Consensus.BeaconState .minimal .hegota) "pre"
  let stateRoot ← run "the state has no root" (Serialization.Ssz.SszType.hashTreeRoot pre)
  let empty ← run "no genesis block" (Consensus.BeaconBlock.genesis .minimal .hegota stateRoot)
  let bid := empty.body.signedExecutionPayloadBid (by decide)
  let anchor : Consensus.BeaconBlock .minimal .hegota :=
    { empty with body := { empty.body with signedExecutionPayloadBid := fun _ =>
        { bid with message := pre.latestExecutionPayloadBid (by decide) } } }
  -- The payload of each block stays empty, so the node asks for nothing.
  let setup ← run "the trusted setup does not load" Cryptography.Kzg.TrustedSetup.ofHex
  let sources : Consensus.BlockSources .minimal .hegota :=
    { engine := .constant true, powBlock := fun _ => none, blobsAndProofs := fun _ => none
      columns := fun _ => none, sampled := fun _ => [], setup }
  let mut store ← run "the anchor gives no store"
    (Consensus.getForkchoiceStore izarTestConfig pre anchor)
  let startMs (slot : Consensus.Slot) :=
    store.genesisTimeMs + slot * izarTestConfig.SLOT_DURATION_MS
  for number in List.range count do
    let block ← read (Consensus.SignedBeaconBlock .minimal .hegota) s!"blocks_{number}"
    store ← run "on_tick fails" (store.onTick izarTestConfig (startMs block.message.slot))
    store ← run s!"the store rejects block {number}"
      (store.onBlock izarTestConfig .bls sources block)
  run "on_tick fails" (store.onTick izarTestConfig (startMs slot))

/-- A crossing view of a Heze store with a head, which knows no Izar block.

The Izar part shares the clock and the checkpoints of the Heze part. -/
def hezeOnlyView (heze : Consensus.Store .minimal .hegota) (head : Consensus.Root) :
    Consensus.CrossingView .minimal where
  heze := heze
  izar :=
    { timeMs := heze.timeMs, genesisTimeMs := heze.genesisTimeMs
      justifiedCheckpoint := heze.justifiedCheckpoint
      finalizedCheckpoint := heze.finalizedCheckpoint
      unrealizedJustifiedCheckpoint := heze.unrealizedJustifiedCheckpoint
      unrealizedFinalizedCheckpoint := heze.unrealizedFinalizedCheckpoint
      proposerBoostRoot := heze.proposerBoostRoot, equivocatingIndices := []
      blocks := ∅, blockStates := ∅, blockTimeliness := ∅, ptcTimeliness := fun _ => ∅
      checkpointStates := ∅, latestMessages := ∅, unrealizedJustifications := ∅
      payloads := fun _ => ∅, payloadTimelinessVote := fun _ => ∅
      payloadDataAvailabilityVote := fun _ => ∅ }
  head := head

/-- One validator votes on both sides of the switch, for the first Izar epoch.

The clock is at slot 16, the first slot of epoch 2, where Izar starts.

The head is the Heze block of slot 15, and no Izar block is known.

Validator 42 is in committee 0 of slot 16, in the Heze state and in the upgraded state.

- Its BLS vote for epoch 2 under the Heze fork version is accepted on the Heze topic.
- Its Izar vote for epoch 2 is then ignored on the Izar topic.
- Without the BLS vote, the same Izar vote is accepted.
- The BLS vote under the Izar fork version is rejected on the Heze topic.

The networking text of the Heze topic reads the head state as it is, one slot before the switch.

EthLib reads the state of the voted block, at the target epoch.

The voted block is the head here, and the committee and the signing root agree in both states.

So the text accepts the vote as well.

The test validators sign with the BLS secret key of their index plus one.

The XMSS check is replaced by one that accepts, so the Izar vote carries no real signature. -/
def izarSwitchVotes (root : System.FilePath) : IO Tally := do
  let case := root / "tests/consensus/pq/minimal/izar/transition/core/pyspec_tests" /
    "transition_slashing_of_pre_fork_voter"
  let slot : Consensus.Slot := 16
  let attester : Consensus.ValidatorIndex := 42
  let checks := { Consensus.SignatureChecks.bls with xmssVerify := fun _ _ _ => true }
  let heze ← hezeStoreBeforeIzar case 7 slot
  let answers : Except String (List (String × Bool)) := do
    let run {ε α : Type} (what : String) (result : Except ε α) : Except String α :=
      result.mapError fun _ => what
    let head ← run "no head" (heze.getHead izarTestConfig)
    let view := hezeOnlyView heze head.root
    let forked ← run "no head state" (view.blockState head.root)
    let upgraded ← run "no upgraded state" (forked.izarStateAt izarTestConfig checks slot)
    let epoch := izarTestConfig.IZAR_FORK_EPOCH
    let state ← run "no Heze state"
      (heze.blockStateAtEpoch izarTestConfig checks head.root epoch)
    -- The head is before the epoch, so it is also the target.
    let data : Consensus.AttestationData :=
      ⟨slot, 0, head.root, state.currentJustifiedCheckpoint, ⟨epoch, head.root⟩⟩
    let key ← run "no key" (Cryptography.Bls.Signatures.SecretKey.fromBytes
      (Base.bytesOfVector
        (Vector.ofFn fun i : Fin 32 => if i = 31 then attester.toUInt8 + 1 else 0)))
    let vote (signingRoot : Except Consensus.ForkChoiceError Consensus.Root) :
        Except String Consensus.SingleAttestation := do
      let message := Base.bytesOfVector (← run "no signing root" signingRoot)
      let signature ← run "no signature" (Cryptography.Bls.Signatures.sign key message)
      return ⟨0, attester, data, signature⟩
    let hezeVote ← vote (Consensus.signingRootAtEpoch izarTestConfig state
      Consensus.DOMAIN_BEACON_ATTESTER epoch data)
    let unadvanced := view.heze.blockStates[head.root]?
    let otherVersion ← vote (Consensus.signingRootAtEpoch izarTestConfig upgraded
      Consensus.DOMAIN_BEACON_ATTESTER epoch data)
    let hezeTopic (vote : Consensus.SingleAttestation) :=
      Consensus.validateSingleAttestation izarTestConfig checks {} heze ∅ (by decide) vote
        heze.timeMs 0
    let izarTopic (seen : Consensus.Seen) := view.validateSingleAttestation izarTestConfig checks
      seen ∅ ⟨0, attester, data, Vector.replicate _ 0⟩ heze.timeMs 0
    let committee (forkState : Except Consensus.AccessorError (Array Consensus.ValidatorIndex)) :=
      forkState.toOption.any (·.contains attester)
    return [
      ("the view is consistent", view.isConsistent izarTestConfig),
      ("the head is the block of slot 15", (view.header? head.root).any (·.1 == 15)),
      ("the Heze committee", committee (Consensus.getBeaconCommittee state slot 0)),
      ("the head's own committee", unadvanced.any fun own =>
        committee (Consensus.getBeaconCommittee own slot 0) &&
        (Consensus.getCommitteeCountPerSlotChecked own epoch).toOption == some 2),
      ("the head's own signing root", unadvanced.any fun own =>
        let rootIn (state : Consensus.BeaconState .minimal .hegota) :=
          (Consensus.signingRootAtEpoch izarTestConfig state Consensus.DOMAIN_BEACON_ATTESTER epoch
            data).toOption
        (rootIn own).isSome && rootIn own == rootIn state),
      ("the upgraded committee", committee (Consensus.getBeaconCommittee upgraded slot 0)),
      ("Heze vote", match hezeTopic hezeVote with | .ok .accept => true | _ => false),
      ("Izar vote after it",
        match izarTopic (Consensus.Seen.recordAttestation {} epoch attester) with
        | .ok (.ignore reason) => reason == "already seen attestation for this epoch and validator"
        | _ => false),
      ("Izar vote alone", match izarTopic {} with | .ok .accept => true | _ => false),
      ("Heze vote under the Izar version", match hezeTopic otherVersion with
        | .ok (.reject reason) => reason == "invalid attestation signature"
        | _ => false)]
  match answers with
  | .ok answers => return answers.foldl (fun tally (name, ok) => tally.add name ok) {}
  | .error what => return Tally.add {} what false

/-- An Izar block for the last Heze slot passes the Izar topic, by the networking text.

The head is the Heze block of slot 14, and the clock is at slot 16, where Izar starts.

The block is for slot 15, from the proposer that the Heze lookahead names.

No check of the topic asks for a slot from the first Izar slot on.

The state transition then refuses the block, since the state at slot 15 is a Heze state.

A block from another proposer is rejected.

The signature check is replaced by one that accepts, as in `izarSwitchVotes`. -/
def izarSwitchBlock (root : System.FilePath) : IO Tally := do
  let case := root / "tests/consensus/pq/minimal/izar/transition/core/pyspec_tests" /
    "transition_slashing_of_pre_fork_voter"
  let checks := { Consensus.SignatureChecks.bls with xmssVerify := fun _ _ _ => true }
  let heze ← hezeStoreBeforeIzar case 6 16
  let answers : Except String (List (String × Bool)) := do
    let run {ε α : Type} (what : String) (result : Except ε α) : Except String α :=
      result.mapError fun _ => what
    let head ← run "no head" (heze.getHead izarTestConfig)
    let view := hezeOnlyView heze head.root
    let forked ← run "no head state" (view.blockState head.root)
    let advanced ← run "no state at slot 15"
      (Consensus.processSlotsAcross izarTestConfig checks forked 15)
    let proposer ← run "no proposer" (Consensus.getBeaconProposerIndex advanced.state)
    let empty ← run "no block" (Consensus.BeaconBlock.genesis .minimal .pq (Vector.replicate 32 0))
    let bid := empty.body.signedExecutionPayloadBid (by decide)
    let some parentHash := advanced.latestBlockHash? | throw "no block hash"
    let block (proposer : Consensus.ValidatorIndex) : Consensus.SignedBeaconBlock .minimal .pq :=
      ⟨{ empty with
          slot := 15, proposerIndex := proposer, parentRoot := head.root
          body := { empty.body with signedExecutionPayloadBid := fun _ => { bid with
            message := { bid.message with
              parentBlockRoot := head.root, parentBlockHash := parentHash } } } },
        fun _ => Vector.replicate _ 0, fun _ => Vector.replicate _ 0⟩
    let topic (proposer : Consensus.ValidatorIndex) :=
      view.validateBeaconBlock izarTestConfig checks {} (block proposer) heze.timeMs
    return [
      ("the view is consistent", view.isConsistent izarTestConfig),
      ("the head is the block of slot 14", (view.header? head.root).any (·.1 == 14)),
      ("the block passes gossip", match topic proposer with | .ok .accept => true | _ => false),
      ("the state transition refuses it", match Consensus.stateTransitionAcross izarTestConfig
          checks (.constant true) forked (block proposer) with
        | .error (.blockForkMismatch ..) => true
        | _ => false),
      ("another proposer is rejected", match topic (proposer + 1) with
        | .ok (.reject reason) => reason == "block proposer_index does not match expected proposer"
        | _ => false)]
  match answers with
  | .ok answers => return answers.foldl (fun tally (name, ok) => tally.add name ok) {}
  | .error what => return Tally.add {} what false

/-- A block and its payload envelope under the Izar fork digest decode, as gossip and as chunks.

Each payload must then read as Izar's type of the message.

The digest and the block are those of the `on_block` case. -/
def izarDigest (root : System.FilePath) : IO Tally := do
  let dir := root / "tests/consensus/pq/minimal/izar"
  let case := dir / "fork_choice/on_block/izar_block"
  let yaml ← IO.FS.readFile (case / "data.yaml")
  let state ← izarObject (Consensus.BeaconState .minimal .pq) case "anchor_state"
  let some digest := (field yaml "fork_digest").bind hexBytes |>.bind (Base.exactBytes? 4)
    | throw (IO.userError s!"{case} has no fork digest")
  let some block ← snappyFile (case / "block.ssz_snappy")
    | throw (IO.userError s!"{case} has no block")
  let some envelope ← snappyFile
      (dir / "operations/execution_payload_envelope/self_build/signed_envelope.ssz_snappy")
    | throw (IO.userError "the self-build case has no envelope")
  let readsAsBlock (payload : ByteArray) : Bool := payload == block &&
    (Serialization.Ssz.SszType.deserialize (Consensus.SignedBeaconBlock .minimal .pq)
      payload).isOk
  let readsAsEnvelope (payload : ByteArray) : Bool := payload == envelope &&
    (Serialization.Ssz.SszType.deserialize (Consensus.SignedExecutionPayloadEnvelope .minimal .pq)
      payload).isOk
  let gossip (name : String) (payload : ByteArray) := Consensus.decodeGossipAtTopic .minimal
    izarTestConfig state.genesisValidatorsRoot (Networking.Gossip.topicString digest name)
    (Networking.Snappy.compress payload)
  let mut tally := ({} : Tally)
    |>.add "beacon_block" (match gossip "beacon_block" block with
      | .ok (.pq, .beaconBlock, payload) => readsAsBlock payload
      | _ => false)
    |>.add "execution_payload" (match gossip "execution_payload" envelope with
      | .ok (.pq, .executionPayload, payload) => readsAsEnvelope payload
      | _ => false)
    -- Izar removes this topic, so its name is refused at the fork of the digest.
    |>.add "beacon_aggregate_and_proof" (match gossip "beacon_aggregate_and_proof" block with
      | .error (.bounds (.topicNotAtFork _ .pq)) => true
      | _ => false)
  let protocols : List (Consensus.ReqRespProtocol × Nat × ByteArray × (ByteArray → Bool)) :=
    [(.beaconBlocksByRange, 2, block, readsAsBlock),
      (.beaconBlocksByRoot, 2, block, readsAsBlock),
      (.beaconBlocksByHead, 1, block, readsAsBlock),
      (.executionPayloadEnvelopesByRange, 1, envelope, readsAsEnvelope),
      (.executionPayloadEnvelopesByRoot, 1, envelope, readsAsEnvelope)]
  for (protocol, version, payload, reads) in protocols do
    let chunk := Networking.ReqResp.encodeResponseChunk
      ⟨.success, Base.bytesOfVector digest, payload⟩
    let decoded := Consensus.decodeChunkAtFork .minimal izarTestConfig state.genesisValidatorsRoot
      .pq ⟨protocol, version⟩ chunk
    tally := tally.add s!"{protocol.name}/{version}" <| match decoded with
      | .ok (.pq, chunk) => reads chunk.payload
      | _ => false
  return tally

/-- The leaves of the key that a signing case names, from `key_first_leaf` to `key_last_leaf`. -/
def keyLeaves (yaml : String) : Option Cryptography.Xmss.SingleTree.KeyLeaves := do
  let first ← (← field yaml "key_first_leaf").toNat?
  let last ← (← field yaml "key_last_leaf").toNat?
  -- Leaves past the 32-bit range, or a range that ends before it starts, name no key.
  if first < 2 ^ 32 ∧ last < 2 ^ 32 then
    if ordered : first.toUInt32 ≤ last.toUInt32 then some ⟨first.toUInt32, last.toUInt32, ordered⟩
    else none
  else none

/-- The seed, the leaf index and the key leaves of a signing case, and the signature it expects.

The signature is none when the case has `raises: true`. -/
def signingInputs (yaml : String) :
    Option (Base.Bytes32 × UInt64 × Cryptography.Xmss.SingleTree.KeyLeaves × Option ByteArray) := do
  let privkey ← Base.exactBytes? 32 (← (field yaml "privkey").bind hexBytes)
  let leaf ← (← field yaml "leaf_index").toNat?
  let leaves ← keyLeaves yaml
  let expected ← if field yaml "raises" == some "true" then some none
    else ((field yaml "signature").bind hexBytes).map some
  return (privkey, leaf.toUInt64, leaves, expected)

/-- Whether a signer's answer is the expected one.

It is when the signature has the expected bytes, or when the signer fails where the case raises. -/
def signedAsExpected {ε : Type} (got : Except ε Consensus.XMSSSignature)
    (expected : Option ByteArray) : Bool :=
  match got, expected with
  | .ok signature, some bytes => Base.bytesOfVector signature == bytes
  | .error _, none => true
  | _, _ => false

/-- `xmss_sign`: each case gives a seed, a leaf index, the leaves of the test key and a message.

The signature must be the case's, byte for byte, or the signer must fail where the case raises. -/
def pqXmssSign (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/general/izar/xmss/sign") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := Id.run do
      let some (privkey, leaf, leaves, expected) := signingInputs yaml | return false
      let some message := (field yaml "message").bind hexBytes |>.bind (Base.exactBytes? 40)
        | return false
      return signedAsExpected (Consensus.xmssSign leaves privkey leaf message) expected
    tally := tally.add case.toString ok
  return tally

/-- The label of a tree node above the cut of a VRF case.

It is the height and the index in 8 little-endian bytes each, then 24 zero bytes. -/
def vrfLabel (height index : Nat) : ByteArray :=
  Base.bytesOfVector (Base.ByteOrder.toLE 8 height) ++
    Base.bytesOfVector (Base.ByteOrder.toLE 8 index) ++ ⟨Array.replicate 24 0⟩

/-- The VRF proof of a seed for a slot, with labels in place of the nodes from the cut up.

A full tree has `2 ^ 32` leaves, so nobody can run `computeVrfProof` as a test.

Its entries are the secret, then the sibling at each height `h`, at index `floor(slot / 2^h) XOR 1`.

This function places them itself; `computeVrfNode_branch` proves that `computeVrfProof` does too. -/
def cutVrfProof (seed : Base.Bytes32) (slot : UInt64) (cut : Nat) : Option ByteArray := do
  let mut proof := Base.bytesOfVector (Consensus.computeVrfSecret seed slot)
  for height in List.range Consensus.VRF_TREE_DEPTH.toNat do
    let index := (slot.toNat / 2 ^ height) ^^^ 1
    if height < cut then
      let node ← (Consensus.computeVrfNode seed height.toUInt64 index.toUInt64).toOption
      proof := proof ++ Base.bytesOfVector node
    else
      proof := proof ++ vrfLabel height index
  return proof

/-- `compute_vrf_proof` and `compute_vrf_root`, with labels for the nodes from `cut_height` up.

The proof must be the case's, byte for byte, and so must the node over the slot at the cut.

The root is the label of the top node at index 0, as `computeVrfNode_root` proves. -/
def izarVrfProof (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/general/izar/vrf/proof") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let bytes (key : String) : Option ByteArray := (field yaml key).bind hexBytes
    let ok := Id.run do
      let some seed := (bytes "vrf_seed").bind (Base.exactBytes? 32) | return false
      let some slot := (field yaml "slot").bind String.toNat? | return false
      let some cut := (field yaml "cut_height").bind String.toNat? | return false
      let subtree := (Consensus.computeVrfNode seed cut.toUInt64 (slot / 2 ^ cut).toUInt64).toOption
      return (cutVrfProof seed slot.toUInt64 cut).isSome &&
        cutVrfProof seed slot.toUInt64 cut == bytes "proof" &&
        subtree.map Base.bytesOfVector == bytes "subtree" &&
        some (vrfLabel Consensus.VRF_TREE_DEPTH.toNat 0) == bytes "root"
    tally := tally.add case.toString ok
  return tally

/-- `is_valid_vrf_proof`: each case gives a root, a slot, a proof and the verdict. -/
def izarVrfVerify (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/general/izar/vrf/verify") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let bytes (key : String) : Option ByteArray := (field yaml key).bind hexBytes
    let ok := Id.run do
      let some vrfRoot := (bytes "vrf_root").bind (Base.exactBytes? 40) | return false
      let some slot := (field yaml "slot").bind String.toNat? | return false
      let some valid := field yaml "valid" | return false
      let some data := bytes "proof" | return false
      let size := Consensus.VRF_TREE_DEPTH.toNat + 1
      if data.size != 40 * size then return false
      let some entries := (List.range size).mapM fun entry =>
        Base.exactBytes? 40 (data.extract (40 * entry) (40 * entry + 40)) | return false
      if sized : entries.toArray.size = size then
        let verdict := Consensus.isValidVrfProof vrfRoot slot.toUInt64 ⟨entries.toArray, sized⟩
        return toString verdict == valid
      else return false
    tally := tally.add case.toString ok
  return tally

/-- The signature of an Izar signing duty, from the state and the object of a case.

It is none when they do not decode. -/
def izarDutySignature (duty : String) (pre object : ByteArray)
    (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Base.Bytes32) (leaf : UInt64) :
    Option (Except String Consensus.XMSSSignature) := do
  let state ← izarState pre
  let decode := fun (α : Type) [Serialization.Ssz.SszType α] =>
    (Serialization.Ssz.SszType.deserialize α object).toOption
  let shown {ε : Type} [ToString ε] (result : Except ε Consensus.XMSSSignature) :=
    result.mapError toString
  match duty with
  | "block" =>
    let block ← decode (Consensus.BeaconBlock .minimal .pq)
    return shown (Consensus.getBlockXmssSignature izarTestConfig state (by decide) block leaves
      privkey leaf)
  | "attestation" =>
    let data ← decode Consensus.AttestationData
    return shown (Consensus.getAttestationXmssSignature izarTestConfig state (by decide) data leaves
      privkey leaf)
  | "payload_attestation_message" =>
    let message ← decode (Consensus.PayloadAttestationMessage .pq)
    return shown (Consensus.getPayloadAttestationMessageXmssSignature izarTestConfig state
      (by decide) message leaves privkey leaf)
  | "proposer_preferences" =>
    let preferences ← decode Consensus.ProposerPreferences
    return shown (Consensus.getProposerPreferencesXmssSignature izarTestConfig state preferences
      leaves privkey leaf)
  | "execution_payload_bid" =>
    let bid ← decode (Consensus.ExecutionPayloadBid .minimal .pq)
    return (Consensus.getExecutionPayloadBidXmssSignature izarTestConfig state bid (by decide)
      leaves privkey leaf).mapError fun _ => "builder signing error"
  | "execution_payload_envelope" =>
    let envelope ← decode (Consensus.ExecutionPayloadEnvelope .minimal .pq)
    return (Consensus.getExecutionPayloadEnvelopeXmssSignature izarTestConfig state (by decide)
      envelope leaves privkey leaf).mapError fun _ => "builder signing error"
  | _ => none

/-- The Izar duties that sign with `xmss_sign`, of the validator guide and of the builder guide.

Each case holds the state in `pre.ssz` and the signed object in `object.ssz`.

Its `data.yaml` holds the seed, the leaf index, the leaves of the test key and the signature.

A case where the specification raises holds `raises: true` in place of the signature.

The domains of the preferences and of the bid read the fork version of an epoch from the schedule.

So the cases run with the schedule of the script that wrote them. -/
def izarSigning (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for dutyDir in ← caseDirs (root / "tests/consensus/pq/minimal/izar/signing") do
    let some duty := dutyDir.fileName | continue
    for case in ← caseDirs dutyDir do
      let pre ← IO.FS.readBinFile (case / "pre.ssz")
      let object ← IO.FS.readBinFile (case / "object.ssz")
      let yaml ← IO.FS.readFile (case / "data.yaml")
      let ok := match signingInputs yaml with
        | some (privkey, leaf, leaves, expected) =>
          match izarDutySignature duty pre object leaves privkey leaf with
          | some got => signedAsExpected got expected
          | none => false
        | none => false
      tally := tally.add case.toString ok
  return tally

/-- The embedded KZG setup decodes, lies in the subgroup, and its two bases of `G1` agree.

Every monomial `G1` point, Lagrange `G1` point and `G2` point is checked in the subgroup.

The Lagrange points are checked equal to the inverse 4096-point DFT of the monomial points.

Both sides are in bit-reversed order. -/
def kzgTrustedSetup : IO Tally := do
  let mut tally : Tally := {}
  match Cryptography.Kzg.TrustedSetup.ofHex with
  | .error _ => return tally.add "TrustedSetup.ofHex" false
  | .ok setup =>
    tally := tally.add "TrustedSetup.ofHex" true
    let n := Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_BLOB
    for i in [:n] do
      let p := setup.g1Monomial.toArray[i]!
      tally := tally.add s!"g1Monomial[{i}].inSubgroup" (Cryptography.Bls.G1.inSubgroup p)
    for i in [:n] do
      let p := setup.g1LagrangeBrp.toArray[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].inSubgroup" (Cryptography.Bls.G1.inSubgroup p)
    for i in [:Cryptography.Kzg.Constants.KZG_SETUP_G2_LENGTH] do
      let p := setup.g2Monomial.toArray[i]!
      tally := tally.add s!"g2Monomial[{i}].inSubgroup" (Cryptography.Bls.G2.inSubgroup p)
    let roots := Cryptography.Kzg.computeRootsOfUnity n
    let invRoots := Array.ofFn (n := n) fun i => roots[(n - i.val) % n]!
    let invN := (Cryptography.Bls.Fr.ofNat n).inverse
    let raw := Cryptography.Kzg.fftG1 setup.g1Monomial.toArray invRoots
    let scaled := raw.map fun p => Cryptography.Bls.G1.mul p invN
    let expectedBrp := Cryptography.Kzg.BitReversal.bitReversalPermutation scaled
      (by
        simp only [scaled, raw, Array.size_map, Cryptography.Kzg.size_fftG1, Vector.size_toArray]
        decide)
    for i in [:n] do
      let actual := Cryptography.Bls.G1.compress setup.g1LagrangeBrp.toArray[i]!
      let expected := Cryptography.Bls.G1.compress expectedBrp[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].idft" (actual == expected)
    return tally

/-- The Izar weak subjectivity period on mainnet states.

Each case holds a state with a full core and orbit, and the period the specification returns.

The period and the four churn limits it reads must match. -/
def izarWsPeriod (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let dir := root / "tests/consensus/pq/mainnet/izar/weak_subjectivity/period"
  for case in ← caseDirs dir do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let want (key : String) : Option Nat := (field yaml key).bind String.toNat?
    let some bytes ← snappyFile (case / "state.ssz_snappy")
      | tally := tally.add case.toString false; continue
    let state? : Option (Consensus.BeaconState Consensus.Preset.mainnet .pq) :=
      (Serialization.Ssz.SszType.deserialize _ bytes).toOption
    let config := Consensus.Config.mainnet
    let ok := match state? with
      | none => false
      | some state =>
        let got (r : Except Consensus.AccessorError UInt64) : Option Nat := r.toOption.map (·.toNat)
        let period := (Consensus.computeWeakSubjectivityPeriod config state).toOption.map (·.toNat)
        period == want "period" &&
          got (Consensus.getExitChurnLimit config state) == want "exit_churn_limit" &&
          got (Consensus.getActivationChurnLimit config state) == want "activation_churn_limit" &&
          got (Consensus.getConsolidationChurnLimit config state) ==
            want "consolidation_churn_limit" &&
          got (Consensus.getCoreEntryChurnLimit config state) == want "core_entry_churn_limit" &&
          got (Consensus.getTotalCoreBalance state (by decide)) == want "total_core_balance" &&
          got (Consensus.getTotalActiveBalance state) == want "total_active_balance"
    tally := tally.add case.toString ok
  return tally

/-- Run one family, print its counts and its time, and say whether it ran a case and all agreed. -/
def report (name : String) (family : IO Tally) : IO Bool := do
  let start ← IO.monoNanosNow
  let tally ← family
  let stop ← IO.monoNanosNow
  let millis := (stop - start).toFloat / 1000000
  -- One line per family, then the paths of up to five cases that disagree.
  IO.println s!"{name}: {tally.run} cases, {tally.failed} disagree, {millis} ms"
  for n in tally.names do IO.println s!"  disagrees: {n}"
  -- A family fails when any case disagrees, or when it finds no case.
  return tally.failed == 0 && tally.run > 0

end KnownAnswers

public def main (args : List String) : IO UInt32 := do
  -- Run it as `lake exe known-answers`, optionally followed by the repository root.
  --
  -- A second argument names another tree of reference tests, such as the full set of an archive.
  let root : System.FilePath := args.headD "."
  -- The Python suite also covers each family, through the bindings.
  --
  -- Here they check the specification without the bindings.
  let a ← KnownAnswers.report "shuffling" (KnownAnswers.shuffling root)
  let b ← KnownAnswers.report "sha256" (KnownAnswers.sha256 root)
  let c ← KnownAnswers.report "kzg-trusted-setup" KnownAnswers.kzgTrustedSetup
  let d ← KnownAnswers.report "pq-xmss-verify" (KnownAnswers.pqXmssVerify root)
  let e ← KnownAnswers.report "pq-xmss-sign" (KnownAnswers.pqXmssSign root)
  let f ← KnownAnswers.report "heze-operations" (KnownAnswers.hezeOperations root)
  let mut ok := a && b && c && d && e && f
  for (name, family) in [
      ("izar-fork", KnownAnswers.izarReftests root "fork"),
      ("izar-operations", KnownAnswers.izarReftests root "operations"),
      ("izar-epoch-processing", KnownAnswers.izarReftests root "epoch_processing"),
      ("izar-slots-and-blocks", KnownAnswers.izarReftests root "sanity"),
      ("izar-transition", KnownAnswers.izarTransitions root),
      ("izar-on-block", KnownAnswers.izarOnBlock root),
      ("izar-attester-slashing", KnownAnswers.izarAttesterSlashing root),
      ("izar-envelope", KnownAnswers.izarEnvelope root),
      ("izar-slashing-gossip", KnownAnswers.izarSlashingGossip root),
      ("izar-block-gossip", KnownAnswers.izarBlockGossip root),
      ("izar-switch-votes", KnownAnswers.izarSwitchVotes root),
      ("izar-switch-block", KnownAnswers.izarSwitchBlock root),
      ("izar-digest", KnownAnswers.izarDigest root),
      ("izar-envelope-signature", KnownAnswers.izarEnvelopeSignature root),
      ("izar-ptc-message-signature", KnownAnswers.izarPtcMessageSignature root),
      ("izar-proposer-preferences-signature", KnownAnswers.izarProposerPreferencesSignature root),
      ("izar-signing", KnownAnswers.izarSigning root),
      ("izar-vrf-proof", KnownAnswers.izarVrfProof root),
      ("izar-vrf-verify", KnownAnswers.izarVrfVerify root),
      ("izar-block-attestations", KnownAnswers.izarBlockAttestations
        .minimal KnownAnswers.izarTestConfig
        (root / "tests/consensus/pq/minimal/izar/validator/block_attestations")),
      -- The calls that the specification's own unit tests make.
      ("izar-unittest-block-attestations", KnownAnswers.izarBlockAttestations
        .minimal (KnownAnswers.UnitTests.izarFromGenesis .minimal)
        (root / "tests/consensus/pq/unittests/minimal/izar/validator/block_attestations")),
      ("izar-unittest-block-attestations-mainnet", KnownAnswers.izarBlockAttestations
        .mainnet (KnownAnswers.UnitTests.izarFromGenesis .mainnet)
        (root / "tests/consensus/pq/unittests/mainnet/izar/validator/block_attestations")),
      ("izar-ssz-static", KnownAnswers.izarSszStatic root),
      ("izar-ws-period", KnownAnswers.izarWsPeriod root),
      ("izar-fulu-networking", KnownAnswers.FuluNetworking.family root),
      ("izar-unit-tests", KnownAnswers.UnitTests.family root),
      ("izar-scenarios", KnownAnswers.Scenarios.family root)] do
    -- Every family runs, also after one that disagrees.
    let agrees ← KnownAnswers.report name family
    ok := ok && agrees
  -- The specification's own reference tests, one family for each runner and handler.
  let pyspec : System.FilePath := match args with
    | _ :: dir :: _ => dir
    | _ => root / "tests/consensus/pq/pyspec"
  let reftests ← KnownAnswers.Reftests.families pyspec
  for (name, family) in reftests do
    let agrees ← KnownAnswers.report name family
    ok := ok && agrees
  return if ok && !reftests.isEmpty then 0 else 1
