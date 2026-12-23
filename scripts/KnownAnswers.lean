module

import EthLib.Base.Hex
import EthLib.Consensus.Shuffle
import EthLib.Cryptography.Hash.Sha256
import EthLib.Cryptography.Kzg.Polynomials
import EthLib.Cryptography.Kzg.TrustedSetup
import EthLib.Consensus.ForkChoice.Handlers
import EthLib.Consensus.Gossip.Block
import EthLib.Consensus.Gossip.Decode
import EthLib.Consensus.Gossip.Operations
import EthLib.Consensus.Gossip.ProposerPreferences
import EthLib.Consensus.HonestBuilder
import EthLib.Consensus.HonestProposer
import EthLib.Consensus.HonestValidator
import EthLib.Consensus.ReqResp.Chunk
import EthLib.Consensus.Transition.Basic
import EthLib.Consensus.Transition.Payload
import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Transition.Withdrawals
import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Exports.Transition
import EthLib.Networking.Snappy.Block

/-!
# Known answers through the compiled specification

Run pinned test vectors through the specification, with no export and no binding in between.

The Python suite reaches the specification through the C exports and the Python extension.

This program calls the definitions that the theorems are about, compiled.

So a disagreement lies in the specification, in the compiler or in how this program reads files.

The shuffling and SHA-256 families read their vectors from `tests/`.

`tests/sources.toml` records their pinned origins.

The trusted-setup family checks the embedded setup itself, so it reads no file.

The PQ families read the vectors of `tests/consensus/pq`, which the PQ specification wrote.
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

/-- The numbers of the first YAML flow list in the text, such as `[6, 9, 2]`.

A malformed list gives none, and text with no list gives the empty list.

A long list wraps onto several lines, so the line breaks and spaces between items are dropped. -/
def numbers (text : String) : Option (List Nat) :=
  let inner := (text.toList.dropWhile (· ≠ '[')).drop 1 |>.takeWhile (· ≠ ']')
  if inner.isEmpty then some [] else
  (splitChars ',' inner).mapM fun item =>
    (String.ofList (item.filter fun c => c ≠ ' ' ∧ c ≠ '\n')).toNat?

/-- The subdirectories of a directory, in name order. -/
def caseDirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let dirs ← entries.filterM fun e => e.path.isDir
  return (dirs.map (·.path)).qsort (·.toString < ·.toString)

/-- The counts of one family: cases run, cases that disagree, and the paths of the first five. -/
structure Tally where
  run : Nat := 0
  failed : Nat := 0
  names : Array String := #[]

/-- Count one case, and keep its name when it fails. -/
def Tally.add (t : Tally) (name : String) (ok : Bool) : Tally :=
  { run := t.run + 1, failed := t.failed + (if ok then 0 else 1),
    names := if ok || t.names.size ≥ 5 then t.names else t.names.push name }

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
  for case in ← caseDirs (root / "tests/consensus/pq/general/pq/xmss/verify") do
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
def pqSignatureCases (root : System.FilePath) (kind : String)
    (verdict : ByteArray → ByteArray → Option Bool) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/minimal/pq/signatures" / kind) do
    let pre ← IO.FS.readBinFile (case / "pre.ssz")
    let signed ← IO.FS.readBinFile (case / s!"signed_{kind}.ssz")
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := match field yaml "output", verdict pre signed with
      | some output, some got => got == (output == "true")
      | _, _ => false
    tally := tally.add case.toString ok
  return tally

/-- The PQ state of the minimal preset that a case holds, or none when it does not decode. -/
def pqState (bytes : ByteArray) : Option (Consensus.BeaconState Consensus.Preset.minimal .pq) :=
  (Serialization.Ssz.SszType.deserialize _ bytes).toOption

/-- The PQ withdrawal vectors of the minimal preset (pq-fast/gloas-min-ring 41b45ffff).

Each case holds the state before and after one `process_withdrawals`.

The step must give the bytes of the state after it, from the bytes of the state before it. -/
def pqWithdrawals (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let dir := root / "tests/consensus/pq/minimal/pq/operations/withdrawals"
  for case in ← caseDirs dir do
    -- The reference tests of the same handler sit apart, in `pyspec_tests`.
    if case.fileName == some "pyspec_tests" then continue
    let pre ← IO.FS.readBinFile (case / "pre.ssz")
    let post ← IO.FS.readBinFile (case / "post.ssz")
    let ok := match pqState pre with
      | some state =>
        -- From Gloas the step takes no payload.
        match Consensus.processWithdrawals state (by decide) fun before =>
            absurd before (by decide) with
        | .error _ => false
        | .ok after => match Serialization.Ssz.SszType.serialize after with
          | .ok bytes => bytes == post
          | .error _ => false
      | none => false
    tally := tally.add case.toString ok
  return tally

/-- PQ `verify_execution_payload_envelope_signature`, with the real signature checks. -/
def pqEnvelopeSignature (root : System.FilePath) : IO Tally :=
  pqSignatureCases root "execution_payload_envelope" fun pre signed => do
    let state ← pqState pre
    let signed ← (Serialization.Ssz.SszType.deserialize
      (Consensus.SignedExecutionPayloadEnvelope Consensus.Preset.minimal .pq) signed).toOption
    (Consensus.verifyExecutionPayloadEnvelopeSignature Consensus.Config.minimal
      Consensus.SignatureChecks.bls state (by decide) signed).toOption

/-- The leanXMSS check of a PTC message that PQ `on_payload_attestation_message` runs. -/
def pqPtcMessageSignature (root : System.FilePath) : IO Tally :=
  pqSignatureCases root "payload_attestation_message" fun pre signed => do
    let state ← pqState pre
    let message ← (Serialization.Ssz.SszType.deserialize
      (Consensus.PayloadAttestationMessage .pq) signed).toOption
    (Consensus.isValidPtcMessageXmssSignature Consensus.Config.minimal
      Consensus.SignatureChecks.bls state (by decide) message).toOption

/-- The configuration of the PQ tests of the specification: every fork at epoch 0. -/
def pqTestConfig : Consensus.Config :=
  { Consensus.Config.minimal with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0,
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0, GLOAS_FORK_EPOCH := 0,
    HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := 0, PQ_FORK_EPOCH := 0 }

/-- The bytes of an `ssz_snappy` file of a reference test, or none when it does not decompress. -/
def snappyFile (path : System.FilePath) : IO (Option ByteArray) := do
  if !(← path.pathExists) then return none
  return (Networking.Snappy.decompress (← IO.FS.readBinFile path)).toOption

/-- A configuration with the values that a reference test's `config.yaml` overrides. -/
def pqReftestConfig (base : Consensus.Config) (yaml : String) : Consensus.Config :=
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

/-- The state after one reference-test step, or none when the step fails.

The runner names the kind of step: a block operation, an epoch step or the upgrade. -/
def pqReftestStep (runner handler : String) (case : System.FilePath) (yaml : String) :
    IO (Option ByteArray) := do
  let some pre ← snappyFile (case / "pre.ssz_snappy") | return none
  let encode {fork : Base.Fork} (state : Consensus.BeaconState Consensus.Preset.minimal fork) :
      Option ByteArray := (Serialization.Ssz.SszType.serialize state).toOption
  match runner with
  | "fork" =>
    -- Heze upgrades directly to the complete Izar state, tagged `.pq`.
    let config := pqReftestConfig Consensus.Config.minimal yaml
    let some state := (Serialization.Ssz.SszType.deserialize
      (Consensus.BeaconState Consensus.Preset.minimal .hegota) pre).toOption | return none
    match Consensus.upgradeNext config .bls ⟨.hegota, state⟩ with
    | .ok post => return if h : post.val.fork = .pq then encode (h ▸ post.val.state) else none
    | .error _ => return none
  | _ =>
  let config := pqReftestConfig pqTestConfig yaml
  let some state := pqState pre | return none
  match runner with
  | "operations" =>
    let operation := (← snappyFile (case / s!"{handler}.ssz_snappy")).getD ByteArray.empty
    return (Consensus.Exports.runOperation config .bls true handler state operation).toOption.bind
      encode
  | "epoch_processing" =>
    return (Consensus.Exports.runEpochStep config handler state).toOption.bind encode
  | "sanity" =>
    -- A slots case runs the slots it names, as the export of `processSlots` does.
    --
    -- The file holds the count on its first line, then the end-of-document marker.
    let text ← IO.FS.readFile (case / "slots.yaml")
    let some slots := ((text.splitOn "\n").headD "").trimAscii.toString.toNat? | return none
    let some count := (Base.Uint64.ofNatChecked slots).toOption | return none
    let some target := (Base.Uint64.addChecked state.slot count).toOption | return none
    return (Consensus.processSlots config .bls state target).toOption.bind encode
  | _ => return none

/-- The Heze state after one operation of a reference test, or none when the operation fails. -/
def hezeOperationStep (handler : String) (case : System.FilePath) (yaml : String) :
    IO (Option ByteArray) := do
  let some pre ← snappyFile (case / "pre.ssz_snappy") | return none
  let some state := (Serialization.Ssz.SszType.deserialize
    (Consensus.BeaconState Consensus.Preset.minimal .hegota) pre).toOption | return none
  let operation := (← snappyFile (case / s!"{handler}.ssz_snappy")).getD ByteArray.empty
  let config := pqReftestConfig pqTestConfig yaml
  return (Consensus.Exports.runOperation config .bls true handler state operation).toOption.bind
    fun post => (Serialization.Ssz.SszType.serialize post).toOption

/-- The reference tests of pq-fast/gloas-min-ring, at the pins in `tests/consensus/pq/README.md`.

Each case holds the state before a step, its input and, when the step succeeds, the state after.

A case agrees when the step gives exactly that state, or fails where no state after is given. -/
def pqReftests (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let base := root / "tests/consensus/pq/minimal/pq"
  for runner in ["operations", "epoch_processing", "fork", "sanity"] do
    for handler in ← caseDirs (base / runner) do
      -- EthLib's own cases of the same runner have no `pyspec_tests` directory.
      unless ← (handler / "pyspec_tests").pathExists do continue
      -- The family `pq-slashing-blocks` reads the block cases of `sanity`.
      if runner == "sanity" && handler.fileName != some "slots" then continue
      for case in ← caseDirs (handler / "pyspec_tests") do
        let yaml ← if ← (case / "config.yaml").pathExists then IO.FS.readFile (case / "config.yaml")
          else pure ""
        let after ← pqReftestStep runner (handler.fileName.getD "") case yaml
        let expected ← snappyFile (case / "post.ssz_snappy")
        tally := tally.add case.toString (after == expected)
  -- The Heze operations that the ring's pin changes, such as the slot of a builder registration.
  for handler in ← caseDirs (root / "tests/consensus/pq/minimal/heze/operations") do
    for case in ← caseDirs (handler / "pyspec_tests") do
      let yaml ← if ← (case / "config.yaml").pathExists then IO.FS.readFile (case / "config.yaml")
        else pure ""
      let after ← hezeOperationStep (handler.fileName.getD "") case yaml
      let expected ← snappyFile (case / "post.ssz_snappy")
      tally := tally.add case.toString (after == expected)
  return tally

/-- The root and the bytes of one PQ container of the minimal preset, from its bytes. -/
def pqRootAndBytes (α : Type) [Serialization.Ssz.SszType α] (bytes : ByteArray) :
    Option (ByteArray × ByteArray) := do
  let value ← (Serialization.Ssz.SszType.deserialize α bytes).toOption
  let root ← (Serialization.Ssz.SszType.hashTreeRoot value).toOption
  let again ← (Serialization.Ssz.SszType.serialize value).toOption
  return (ByteArray.mk root.toArray, again)

/-- The PQ attestations whose signature is a list of XMSS signatures (pq-orbit f66bfa8c9).

Each case holds the value in `serialized.ssz` and its root in `roots.yaml`.

A case agrees when the bytes decode to a value with that root, and encode again to the same bytes.
-/
def pqSszStatic (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let base := root / "tests/consensus/pq/minimal/pq/ssz_static"
  let p := Consensus.Preset.minimal
  for container in ← caseDirs base do
    let read : ByteArray → Option (ByteArray × ByteArray) :=
      match container.fileName with
      | some "Attestation" => pqRootAndBytes (Consensus.Attestation p .pq)
      | some "IndexedAttestation" => pqRootAndBytes (Consensus.IndexedAttestation p .pq)
      | some "AttesterSlashing" => pqRootAndBytes (Consensus.AttesterSlashing p .pq)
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
def blockAttestationsAgree (preset : Consensus.Preset) (checks : Consensus.SignatureChecks)
    (pre singles slashings : ByteArray) (expected : Option ByteArray) : Bool := Id.run do
  let .ok (state : Consensus.BeaconState preset .pq) :=
    Serialization.Ssz.SszType.deserialize _ pre | return false
  let .ok (singles : Serialization.Ssz.ProgressiveList Consensus.SingleAttestationPq) :=
    Serialization.Ssz.SszType.deserialize _ singles | return false
  let .ok (slashings :
      Serialization.Ssz.ProgressiveList (Consensus.AttesterSlashing preset .pq)) :=
    Serialization.Ssz.SszType.deserialize _ slashings | return false
  match Consensus.computeBlockAttestations pqTestConfig checks state singles.data.toList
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

/-- The honest block attestation collector, on calls to it in the tests of pq-orbit 55b1cd6c3.

Each case holds the state, the single attestations and the attester slashings of the block.

It also holds the attestations that `compute_block_attestations` returns for them.

A case where the specification raises holds no attestations, and says so in `data.yaml`.

`data.yaml` gives the two limits of the call, and whether the test lowered them.

A case with lowered limits runs at the minimal preset with those two values.

A case of a test without signature checks runs with checks that accept every signature. -/
def pqBlockAttestations (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let dir := root / "tests/consensus/pq/minimal/pq/validator/block_attestations"
  for case in ← caseDirs dir do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let pre ← snappyFile (case / "pre.ssz_snappy")
    let singles ← snappyFile (case / "single_attestations.ssz_snappy")
    let slashings ← snappyFile (case / "attester_slashings.ssz_snappy")
    let expected ← snappyFile (case / "attestations.ssz_snappy")
    let ok := Id.run do
      let some pre := pre | return false
      let some singles := singles | return false
      let some slashings := slashings | return false
      -- A case holds its attestations exactly when the specification returns some.
      let raises := field yaml "raises" == some "true"
      if raises == expected.isSome then return false
      let some signatures :=
        (field yaml "max_attestation_signatures_per_block").bind (·.toNat?) | return false
      let some attestations := (field yaml "max_attestations_pq").bind (·.toNat?) | return false
      let some lowered := field yaml "limits_lowered" | return false
      let some xmss := field yaml "xmss_active" | return false
      -- A case written before pq-orbit f48ccf95a gives no orbit limit: the call read the preset's.
      let orbit := ((field yaml "max_orbit_attestation_signatures_per_block").bind (·.toNat?)).map
        (·.toUInt64) |>.getD Consensus.Preset.minimal.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK
      -- The limits of the minimal preset, unless the test lowered them for this call.
      let preset : Consensus.Preset := if lowered == "true" then
        { Consensus.Preset.minimal with
          MAX_ATTESTATION_SIGNATURES_PER_BLOCK := signatures.toUInt64
          MAX_ATTESTATIONS_PQ := attestations.toUInt64
          MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK := orbit }
        else Consensus.Preset.minimal
      let checks := if xmss == "true" then Consensus.SignatureChecks.bls
        else Consensus.SignatureChecks.acceptAll
      return blockAttestationsAgree preset checks pre singles slashings expected
    tally := tally.add case.toString ok
  return tally

/-- The operations of a PQ block with the given attestations, at a preset, one slot after a state.

The other lists of the block body are empty; the body comes from the template block.

The slots advance first, as the state transition does, and the parent is the latest header.

It gives the result, or none when an input does not decode. -/
def orbitCapOperations (preset : Consensus.Preset) (pre template attestations : ByteArray) :
    Option (Except Consensus.TransitionError Nat) := do
  let state ←
    (Serialization.Ssz.SszType.deserialize (Consensus.BeaconState preset .pq) pre).toOption
  let block ← (Serialization.Ssz.SszType.deserialize
    (Consensus.SignedBeaconBlock preset .pq) template).toOption
  let attestations ← (Serialization.Ssz.SszType.deserialize
    (Consensus.Attestations preset .pq) attestations).toOption
  let empty ← (Serialization.Ssz.SszType.deserialize
    (Consensus.AttesterSlashings preset .pq) (ByteArray.mk #[])).toOption
  let body := { block.message.body with attesterSlashings := empty, attestations }
  return do
    let state ← Consensus.processSlots pqTestConfig .acceptAll state (state.slot + 1)
    let after ← Consensus.processOperations pqTestConfig .acceptAll state body
      state.latestBlockHeader.slot
    -- The orbit count that the cap read, on the state after the attestations.
    Consensus.liftAccessor (Consensus.getOrbitAttestationSignatureCount after (by decide) body)

/-- The orbit signature cap of a PQ block (pq-orbit f48ccf95a), on the collector cases of its tests.

`stop_at_orbit_limit_0` is the call of `test_block_attestations_stop_at_orbit_limit`.

It runs at an orbit limit of 2, and its attestations hold two orbit signatures.

Its block passes at that limit.

`invalid_block_over_orbit_limit_0` is the call of `test_invalid_block_over_orbit_limit`.

Its attestations hold three orbit signatures, and pass at the preset's limit of 32.

At a limit of 2 the block fails with `tooManyOperations 3 2`, as the test's block fails.

A block body without attester slashings comes from the slashing-limit block case. -/
def pqOrbitCap (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let dir := root / "tests/consensus/pq/minimal/pq/validator/block_attestations"
  let some template ← snappyFile (root /
      "tests/consensus/pq/minimal/pq/sanity/blocks/pyspec_tests" /
      "attester_slashings_of_one_validator_at_count_limit" / "blocks_0.ssz_snappy")
    | throw (IO.userError "orbit cap template block is missing")
  let lowered : Consensus.Preset :=
    { Consensus.Preset.minimal with MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK := 2 }
  let read (name : String) : IO (ByteArray × ByteArray) := do
    let some pre ← snappyFile (dir / name / "pre.ssz_snappy")
      | throw (IO.userError s!"{name} has no pre-state")
    let some attestations ← snappyFile (dir / name / "attestations.ssz_snappy")
      | throw (IO.userError s!"{name} has no attestations")
    return (pre, attestations)
  let (pre, attestations) ← read "stop_at_orbit_limit_0"
  tally := tally.add "stop_at_orbit_limit_0 passes at limit 2" <|
    match orbitCapOperations lowered pre template attestations with
    | some (.ok 2) => true
    | _ => false
  let (pre, attestations) ← read "invalid_block_over_orbit_limit_0"
  tally := tally.add "invalid_block_over_orbit_limit_0 passes at limit 32" <|
    match orbitCapOperations Consensus.Preset.minimal pre template attestations with
    | some (.ok 3) => true
    | _ => false
  tally := tally.add "invalid_block_over_orbit_limit_0 fails at limit 2" <|
    match orbitCapOperations lowered pre template attestations with
    | some (.error (.tooManyOperations 3 2)) => true
    | _ => false
  return tally

/-- The PQ slashing-limit block cases, including the specific over-budget rejection. -/
def pqSlashingBlocks (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let base := root / "tests/consensus/pq/minimal/pq/sanity/blocks/pyspec_tests"
  for case in ← caseDirs base do
    let some pre ← snappyFile (case / "pre.ssz_snappy")
      | throw (IO.userError "slashing block case has no pre-state")
    let some state := pqState pre
      | throw (IO.userError "slashing block pre-state does not decode")
    let some bytes ← snappyFile (case / "blocks_0.ssz_snappy")
      | throw (IO.userError "slashing block case has no block")
    let some block := (Serialization.Ssz.SszType.deserialize
        (Consensus.SignedBeaconBlock Consensus.Preset.minimal .pq) bytes).toOption
      | throw (IO.userError "slashing block does not decode")
    let expected ← snappyFile (case / "post.ssz_snappy")
    -- These cases set bls_setting to 2: the reference transition accepts every signature.
    let result := Consensus.stateTransition pqTestConfig .acceptAll (.constant true) state block
    let agrees := match result, expected with
      | .ok after, some post =>
        (Serialization.Ssz.SszType.serialize after).toOption == some post
      | .error (.tooManyOperations count limit), none =>
        -- The case's block names the count, and the preset the limit, of the check it fails.
        --
        -- As in the spec, the slashing signatures count toward the attestation signatures too.
        let body := block.message.body
        let slashings := body.attesterSlashings.data.foldl (fun n slashing =>
          n + slashing.attestation1.attestingIndices.data.size +
            slashing.attestation2.attestingIndices.data.size) 0
        let attestations := body.attestations.data.foldl (fun n attestation =>
          n + attestation.aggregationBits.bits.count true) 0 + slashings
        let preset := Consensus.Preset.minimal
        let attestationLimit := preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
        let slashingLimit := preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat
        if attestationLimit < attestations then
          count == attestations && limit == attestationLimit
        else
          slashingLimit < slashings && count == slashings && limit == slashingLimit
      | _, _ => false
    tally := tally.add case.toString agrees
    let .ok stateRoot := Serialization.Ssz.SszType.hashTreeRoot state
      | throw (IO.userError "slashing block pre-state has no root")
    let .ok anchor := Consensus.BeaconBlock.genesis Consensus.Preset.minimal .pq stateRoot
      | throw (IO.userError "slashing block anchor cannot be built")
    let .ok store := Consensus.getForkchoiceStore pqTestConfig state anchor
      | throw (IO.userError "slashing block store cannot be built")
    let .ok time := Consensus.computeTimeAtSlotMs pqTestConfig store.genesisTimeMs
        block.message.slot
      | throw (IO.userError "slashing block time overflows")
    -- Only the budget reason is compared: later checks may reject the at-limit block.
    let gossip := Consensus.validateGloasBeaconBlock pqTestConfig .acceptAll {} store
      (by decide) block time
    let rejected := match gossip with
      | .ok (.reject reason) => reason == "too many signatures"
      | _ => false
    tally := tally.add s!"{case}/gossip" (rejected == expected.isNone)
    if expected.isSome then
      let some template := block.message.body.attesterSlashings.data[0]?
        | throw (IO.userError "slashing block has no slashings")
      -- These inputs isolate that reason, without claiming acceptance of the remaining checks.
      for (left, right, over) in [(32, 32, false), (33, 32, true), (1, 64, true)] do
        let indices1 := (List.range left).toArray.map UInt64.ofNat
        let indices2 := (List.range right).toArray.map UInt64.ofNat
        if h1 : indices1.size ≤ Consensus.maxAttesters .minimal .pq then
          if h2 : indices2.size ≤ Consensus.maxAttesters .minimal .pq then
            let slashing := { template with
              attestation1 := { template.attestation1 with attestingIndices := ⟨indices1, h1⟩ }
              attestation2 := { template.attestation2 with attestingIndices := ⟨indices2, h2⟩ } }
            let result := Consensus.validateAttesterSlashing pqTestConfig .acceptAll {}
              store slashing time
            let rejected := match result with
              | .ok (.reject reason) => reason == "too many attester slashing signatures"
              | _ => false
            tally := tally.add s!"slashing-topic/{left}+{right}" (rejected == over)
          else throw (IO.userError "second index list exceeds the SSZ limit")
        else throw (IO.userError "first index list exceeds the SSZ limit")
  return tally

/-- The leanXMSS check of the `proposer_preferences` gossip topic.

The signing root reads the fork version of the proposal epoch from the schedule.

So the cases run with the schedule of the tests that wrote them. -/
def pqProposerPreferencesSignature (root : System.FilePath) : IO Tally :=
  pqSignatureCases root "proposer_preferences" fun pre signed => do
    let state ← pqState pre
    let signed ← (Serialization.Ssz.SszType.deserialize
      (Consensus.SignedProposerPreferences .pq) signed).toOption
    (Consensus.isValidProposerPreferencesSignature pqTestConfig Consensus.SignatureChecks.bls
      state signed).toOption

/-! ## Izar at 1880af939 -/

/-- The configuration of the Izar cases: the fork is at epoch 2, and every earlier fork at 0. -/
def izarTestConfig : Consensus.Config :=
  { pqTestConfig with IZAR_FORK_EPOCH := 2 }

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

/-- Signature checks that accept only calls that the specification made and that `accepts` takes.

They read the verdicts of the specification, since EthLib's verifier rejects its signatures.

py-lean-pq 0.26.0 wrote them, and EthLib's verifier follows 0.24.0b1. -/
def izarChecks (calls : List (ByteArray × Bool)) (accepts : Bool → Bool := id) :
    Consensus.SignatureChecks :=
  { verify := fun _ _ _ => false, fastAggregateVerify := fun _ _ _ => false
    xmssVerify := fun key message signature =>
      let input := Base.packBytes key ++ Base.packBytes message ++ Base.packBytes signature
      ((calls.lookup (Cryptography.Hash.Sha256.hash input)).map accepts).getD false }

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
      columns := fun _ => none, setup }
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
      tally := tally.add case.toString <| match run (izarChecks calls) with
        | .error (.transition (.invalidBlockSignature ..)) => true
        | _ => false
      -- The rejected call is the one that the specification made.
      tally := tally.add s!"{case}: the call" (run (izarChecks calls (! ·))).isOk
      continue
    let some blockRoot := (field yaml "block_root").bind hexBytes |>.bind (Base.exactBytes? 32)
      | throw (IO.userError s!"{case} has no block root")
    let .ok (store, head) := run (izarChecks calls)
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
      |>.add s!"{case}: head" (some (Base.packBytes head) == (field yaml "head_root").bind hexBytes)
      |>.add s!"{case}: state"
        (stateRoot.map Base.packBytes == (field yaml "state_root").bind hexBytes)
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
      tally := tally.add case.toString <| match run (izarChecks calls) with
        | .error (.invalidEnvelopeSignature ..) => true
        | _ => false
      -- The rejected call is the one that the specification made.
      tally := tally.add s!"{case}: the call" (run (izarChecks calls (! ·))).isOk
    else tally := tally.add case.toString (run (izarChecks calls)).isOk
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
    let result := run (izarChecks calls)
    tally := tally.add case.toString <| match field yaml "raises", result with
      | some "IndexError", .error (.accessor (.indexOutOfRange index)) =>
        index.toNat == state.validators.data.size
      | some "AssertionError", .error (.invalidIndexedAttestation 1) => true
      | none, .ok after =>
        (Serialization.Ssz.SszType.hashTreeRoot after).toOption.map Base.packBytes ==
          (field yaml "post_root").bind hexBytes
      | _, _ => false
    -- The rejected call is the one that the specification made: once taken, a later check fails.
    if field yaml "raises" == some "AssertionError" then
      tally := tally.add s!"{case}: the call" <| match run (izarChecks calls (! ·)) with
        | .error (.invalidIndexedAttestation 2) | .error (.accessor (.indexOutOfRange _)) => true
        | _ => false
  return tally

/-- The `attester_slashing` topic of Izar, one millisecond before it opens and when it opens.

It opens at `IZAR_FORK_EPOCH`, less the maximum clock disparity of gossip.

The epoch is checked before the count of signatures. -/
def izarSlashingGossip (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/minimal/izar/gossip/attester_slashing") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let store ← izarStore case
    let slashing ← izarObject (Consensus.AttesterSlashing .minimal .pq) case "attester_slashing"
    let some time := (field yaml "time_ms").bind String.toNat?
      | throw (IO.userError s!"{case} has no time")
    let calls ← izarVerifications case
    let result := Consensus.validateAttesterSlashing izarTestConfig (izarChecks calls) {} store
      slashing time.toUInt64
    let got : Option (String × String) := match result with
      | .ok .accept => some ("accept", "none")
      | .ok (.ignore reason) => some ("ignore", reason)
      | .ok (.reject reason) => some ("reject", reason)
      | .error _ => none
    let reason := (yaml.splitOn "reason: ")[1]?.map fun rest => rest.trimAscii.toString
    tally := tally.add case.toString
      (got.isSome && got.map (·.1) == field yaml "outcome" && got.map (·.2) == reason)
  return tally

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
      ⟨.success, Base.packBytes digest, payload⟩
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
  | .ok signature, some bytes => Base.packBytes signature == bytes
  | .error _, none => true
  | _, _ => false

/-- PQ `xmss_sign`: each case gives a seed, a leaf index, the leaves of the test key and a message.

The signature must be the case's, byte for byte, or the signer must fail where the case raises. -/
def pqXmssSign (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/consensus/pq/general/pq/xmss/sign") do
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := Id.run do
      let some (privkey, leaf, leaves, expected) := signingInputs yaml | return false
      let some message := (field yaml "message").bind hexBytes |>.bind (Base.exactBytes? 40)
        | return false
      return signedAsExpected (Consensus.xmssSign leaves privkey leaf message) expected
    tally := tally.add case.toString ok
  return tally

/-- The signature of a PQ signing duty, from the state and the object of a case.

It is none when they do not decode. -/
def pqDutySignature (duty : String) (pre object : ByteArray)
    (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Base.Bytes32) (leaf : UInt64) :
    Option (Except String Consensus.XMSSSignature) := do
  let state ← pqState pre
  let decode := fun (α : Type) [Serialization.Ssz.SszType α] =>
    (Serialization.Ssz.SszType.deserialize α object).toOption
  let shown {ε : Type} [ToString ε] (result : Except ε Consensus.XMSSSignature) :=
    result.mapError toString
  match duty with
  | "block" =>
    let block ← decode (Consensus.BeaconBlock .minimal .pq)
    return shown (Consensus.getBlockXmssSignature pqTestConfig state (by decide) block leaves
      privkey leaf)
  | "attestation" =>
    let data ← decode Consensus.AttestationData
    return shown (Consensus.getAttestationXmssSignature pqTestConfig state (by decide) data leaves
      privkey leaf)
  | "payload_attestation_message" =>
    let message ← decode (Consensus.PayloadAttestationMessage .pq)
    return shown (Consensus.getPayloadAttestationMessageXmssSignature pqTestConfig state
      (by decide) message leaves privkey leaf)
  | "proposer_preferences" =>
    let preferences ← decode Consensus.ProposerPreferences
    return shown (Consensus.getProposerPreferencesXmssSignature pqTestConfig state preferences
      leaves privkey leaf)
  | "execution_payload_bid" =>
    let bid ← decode (Consensus.ExecutionPayloadBid .minimal .pq)
    return (Consensus.getExecutionPayloadBidXmssSignature pqTestConfig state bid (by decide)
      leaves privkey leaf).mapError fun _ => "builder signing error"
  | "execution_payload_envelope" =>
    let envelope ← decode (Consensus.ExecutionPayloadEnvelope .minimal .pq)
    return (Consensus.getExecutionPayloadEnvelopeXmssSignature pqTestConfig state (by decide)
      envelope leaves privkey leaf).mapError fun _ => "builder signing error"
  | _ => none

/-- The PQ duties that sign with `xmss_sign`, of the validator guide and of the builder guide.

Each case holds the state in `pre.ssz` and the signed object in `object.ssz`.

Its `data.yaml` holds the seed, the leaf index, the leaves of the test key and the signature.

A case where the specification raises holds `raises: true` in place of the signature.

The domains of the preferences and of the bid read the fork version of an epoch from the schedule.

So the cases run with the schedule of the tests that wrote them. -/
def pqSigning (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for dutyDir in ← caseDirs (root / "tests/consensus/pq/minimal/pq/signing") do
    let some duty := dutyDir.fileName | continue
    for case in ← caseDirs dutyDir do
      let pre ← IO.FS.readBinFile (case / "pre.ssz")
      let object ← IO.FS.readBinFile (case / "object.ssz")
      let yaml ← IO.FS.readFile (case / "data.yaml")
      let ok := match signingInputs yaml with
        | some (privkey, leaf, leaves, expected) =>
          match pqDutySignature duty pre object leaves privkey leaf with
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
    for i in [:n] do
      let actual := Cryptography.Bls.G1.compress setup.g1LagrangeBrp.toArray[i]!
      let expected := Cryptography.Bls.G1.compress expectedBrp[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].idft" (actual == expected)
    return tally

/-- The PQ weak subjectivity period on mainnet states, at pq-orbit eda0e51e7.

Each case holds a state with a full core and orbit, and the period the specification returns.

The period and the four churn limits it reads must match. -/
def pqWsPeriod (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  let dir := root / "tests/consensus/pq/mainnet/pq/weak_subjectivity/period"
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
  let root : System.FilePath := args.headD "."
  -- The Python suite also covers each family, through the bindings.
  --
  -- Here they check the specification without the bindings.
  let a ← KnownAnswers.report "shuffling" (KnownAnswers.shuffling root)
  let b ← KnownAnswers.report "sha256" (KnownAnswers.sha256 root)
  let c ← KnownAnswers.report "kzg-trusted-setup" KnownAnswers.kzgTrustedSetup
  -- The Izar families run first, since an old PQ state that does not decode stops the run.
  let s ← KnownAnswers.report "izar-on-block" (KnownAnswers.izarOnBlock root)
  let t ← KnownAnswers.report "izar-attester-slashing" (KnownAnswers.izarAttesterSlashing root)
  let u ← KnownAnswers.report "izar-slashing-gossip" (KnownAnswers.izarSlashingGossip root)
  let v ← KnownAnswers.report "izar-digest" (KnownAnswers.izarDigest root)
  let w ← KnownAnswers.report "izar-envelope" (KnownAnswers.izarEnvelope root)
  let d ← KnownAnswers.report "pq-xmss-verify" (KnownAnswers.pqXmssVerify root)
  let f ← KnownAnswers.report "pq-envelope-signature" (KnownAnswers.pqEnvelopeSignature root)
  let g ← KnownAnswers.report "pq-ptc-message-signature" (KnownAnswers.pqPtcMessageSignature root)
  let h ← KnownAnswers.report "pq-proposer-preferences-signature"
    (KnownAnswers.pqProposerPreferencesSignature root)
  let i ← KnownAnswers.report "pq-withdrawals" (KnownAnswers.pqWithdrawals root)
  let j ← KnownAnswers.report "pq-reftests" (KnownAnswers.pqReftests root)
  let l ← KnownAnswers.report "pq-block-attestations" (KnownAnswers.pqBlockAttestations root)
  let m ← KnownAnswers.report "pq-slashing-blocks" (KnownAnswers.pqSlashingBlocks root)
  let n ← KnownAnswers.report "pq-ssz-static" (KnownAnswers.pqSszStatic root)
  let o ← KnownAnswers.report "pq-xmss-sign" (KnownAnswers.pqXmssSign root)
  let p ← KnownAnswers.report "pq-signing" (KnownAnswers.pqSigning root)
  let q ← KnownAnswers.report "pq-orbit-cap" (KnownAnswers.pqOrbitCap root)
  let r ← KnownAnswers.report "pq-ws-period" (KnownAnswers.pqWsPeriod root)
  return if a && b && c && d && f && g && h && i && j && l && m && n && o && p && q && r && s &&
    t && u && v && w then 0 else 1
