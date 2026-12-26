module

public import EthLib.Consensus.Exports.Column
public import EthLib.Consensus.Exports.Custody
public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.WeakSubjectivity
public import EthLib.Engine.PreparePayload
public import KnownAnswers.Reftests

/-!
# The other unit tests that write no vectors

Some of the specification's unit tests assert their results and write no file.

This module copies those of fork choice, validators, sampling, churn and the fork digest.

It keeps their names, and runs them at Izar on each preset.

The expected values are the assertions of the tests, at the pin of `tests/sources.toml`.

Two answers come from the specification's own run, and are independent of EthLib.

They are the verdict of each `on_attestation` step and the state root of `compute_new_state_root`.

Other tests relate two computations of EthLib, as the tests do for the specification.

They are those of committees, proposers, the matrix, sidecars, churn and payload committees.

Such a test finds two answers that disagree, but not an error that both share.

The states and blocks come from `tests/consensus/pq/unittests`, which the tests themselves built.
-/

open EthLib

public section

namespace KnownAnswers.UnitTests

open KnownAnswers.Reftests (checksOf forkChoiceInputs hexOf notARejection objectOf yamlOf)
open Consensus.Exports (ForkChoiceStep StepOutcome)
open Serialization.Ssz (SszType)

/-- A test by name, with nothing when EthLib gives what it asserts, or else why it does not. -/
abbrev Outcome := String × Except String Unit

/-- The value of a step that must succeed. -/
def must {ε α : Type} [ToString ε] (what : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => return value
  | .error error => throw (IO.userError s!"{what} fails: {error}")

/-- The value of an optional part of a test, which must be there. -/
def some! {α : Type} (what : String) (value : Option α) : IO α :=
  match value with
  | some value => return value
  | none => throw (IO.userError s!"{what} is missing")

/-- Fail with a reason unless a test's assertion holds. -/
def claim (holds : Bool) (assertion : String) : IO Unit :=
  unless holds do throw (IO.userError s!"not so: {assertion}")

/-- The outcome of a test, whose assertions raise when they do not hold. -/
def test (name : String) (body : IO Unit) : IO Outcome :=
  try body; return (name, .ok ())
  catch error => return (name, .error (toString error))

/-- The configuration with Izar and every fork before it at epoch 0.

The specification runs a test of one fork with this schedule.

The sizes of the core and the orbit are those of the pin, with which the states were recorded. -/
def izarFromGenesis (config : Consensus.Config) : Consensus.Config :=
  { config with
    ALTAIR_FORK_EPOCH := 0, BELLATRIX_FORK_EPOCH := 0, CAPELLA_FORK_EPOCH := 0
    DENEB_FORK_EPOCH := 0, ELECTRA_FORK_EPOCH := 0, FULU_FORK_EPOCH := 0
    GLOAS_FORK_EPOCH := 0, HEZE_FORK_EPOCH := 0, IZAR_FORK_EPOCH := 0
    CORE_SIZE := 7168, ORBIT_SIZE := 1024 }

/-- One preset, with the inputs of its tests and the genesis state that most of them start from. -/
structure Suite where
  name : String
  preset : Consensus.Preset
  config : Consensus.Config
  /-- The directory of the recorded inputs. -/
  inputs : System.FilePath
  /-- The state that `spec_state_test` gives to a test. -/
  genesis : Consensus.BeaconState preset .pq

/-! ## Values that the tests take from the preset or the configuration

They are written here so that no expected value comes from EthLib's parameters. -/

/-- The increment of an effective balance, in Gwei. -/
def EFFECTIVE_BALANCE_INCREMENT : Nat := 1000000000

/-- The number of attestation subnets at Izar. -/
def ATTESTATION_SUBNET_COUNT_IZAR : Nat := 1

/-- The number of attestation subnets of a node at Izar. -/
def SUBNETS_PER_NODE_IZAR : Nat := 1

/-- The number of committees in a slot, at most. -/
def maxCommitteesPerSlot : String → Nat
  | "minimal" => 4
  | _ => 64

/-- The number of slots in an epoch. -/
def slotsPerEpoch : String → Nat
  | "minimal" => 8
  | _ => 32

/-- The quotient of the consolidation churn. -/
def consolidationChurnLimitQuotient : String → Nat
  | "minimal" => 32
  | _ => 65536

/-- The number of members of a payload committee at Izar. -/
def ptcSizeIzar : String → Nat
  | "minimal" => 8
  | _ => 32

/-- The fewest custody groups of a node. -/
def CUSTODY_REQUIREMENT : Nat := 4

/-- The number of custody groups, and of the columns of a block. -/
def NUMBER_OF_COLUMNS : Nat := 128

/-! ## Reading the inputs -/

/-- The directory of one test's inputs. -/
def Suite.dir (s : Suite) (file test : String) : System.FilePath :=
  s.inputs / file / test

/-- The state that a test's store starts from: its own, or else the genesis state. -/
def Suite.anchorState (s : Suite) (case : System.FilePath) :
    IO (Consensus.BeaconState s.preset .pq) := do
  if ← (case / "anchor_state.ssz_snappy").pathExists then objectOf _ case "anchor_state"
  else return s.genesis

/-- The signature checks that a test ran with. -/
def checksOfCase (case : System.FilePath) : IO Consensus.SignatureChecks :=
  checksOf <$> yamlOf case "meta"

/-- The steps of a test on a store, each with whether it must succeed. -/
def stepsOf (case : System.FilePath) : IO (List (ForkChoiceStep × Bool)) := do
  let steps ← must "steps.yaml" (← yamlOf case "steps").getArr?
  let inputs ← steps.toList.mapM fun step => do
    let valid := Reftests.get? step "valid" != some (.bool false)
    return (← forkChoiceInputs case step).map (·, valid)
  return inputs.flatten

/-- The store after the steps of a test, and the verdict of each step. -/
def Suite.replay (s : Suite) (case : System.FilePath) (steps : List ForkChoiceStep) :
    IO (Consensus.Store s.preset .pq × List (List StepOutcome)) := do
  let checks ← checksOfCase case
  let block ← objectOf (Consensus.BeaconBlock s.preset .pq) case "anchor_block"
  match Consensus.Exports.replayForkChoice s.config checks (← s.anchorState case) block steps with
  | .ok result => return result
  | .error (_, reason) => throw (IO.userError s!"the replay fails: {reason}")

/-- The store after the steps of a test, which must all succeed. -/
def Suite.storeOf (s : Suite) (case : System.FilePath) :
    IO (Consensus.Store s.preset .pq) := do
  let steps ← stepsOf case
  let (store, outcomes) ← s.replay case (steps.map (·.1))
  for outcome in outcomes.flatten do
    if let .error (_, reason) := outcome then throw (IO.userError s!"a step fails: {reason}")
  return store

/-! ## `phase0/unittests/fork_choice` -/

/-- A test of `on_attestation`: its last step, on the store that the other steps build.

A valid attestation becomes the latest message of its first attester. -/
def Suite.onAttestation (s : Suite) (name : String) : IO Outcome := test name do
  let case := s.dir "on_attestation" name
  let steps ← stepsOf case
  let (store, outcomes) ← s.replay case (steps.map (·.1))
  claim (outcomes.length == steps.length) "each step has an outcome"
  for ((_, valid), outcome) in steps.zip outcomes do
    match outcome.head?, valid with
    | some (.ok _), true => pure ()
    | some (.error (_, reason)), true => throw (IO.userError s!"a valid step fails: {reason}")
    | some (.error (code, reason)), false =>
      claim (code != 0 && !notARejection reason) s!"the failure is a rejection: {reason}"
    | _, _ => throw (IO.userError "an invalid step is accepted")
  let (_, valid) ← some! "a step" steps.getLast?
  if valid then
    let attestation ← objectOf (Consensus.Attestation s.preset .pq) case "attestation_0"
    let data := attestation.data
    let state ← some! "the state of the block" store.blockStates[data.beaconBlockRoot]?
    let indexed ← must "the indexed attestation"
      ((Consensus.getIndexedAttestation state attestation).mapError fun _ => "accessor")
    let sample ← some! "an attester" indexed.attestingIndices.data[0]?
    let message ← some! "the latest message" store.latestMessages[sample]?
    claim (data.index < 2) "the data index is below 2"
    claim (message.slot (by decide) == data.slot && message.root == data.beaconBlockRoot &&
      message.payloadPresent (by decide) == (data.index == 1)) "the latest message is the vote"

/-- The 13 tests of `test_on_attestation.py`. -/
def onAttestationTests : List String :=
  ["current_epoch", "previous_epoch", "past_epoch", "mismatched_target_and_slot",
    "inconsistent_target_and_head", "target_block_not_in_store", "target_checkpoint_not_in_store",
    "target_checkpoint_not_in_store_diff_slot", "beacon_block_not_in_store", "future_epoch",
    "future_block", "same_slot", "invalid_attestation"].map ("on_attestation_" ++ ·)

/-- A tick to a time, which keeps the justified checkpoint of the store. -/
def tickKeepsJustified {preset : Consensus.Preset} (config : Consensus.Config)
    (store : Consensus.Store preset .pq) (timeMs : UInt64) : IO Unit := do
  let after ← must "on_tick" ((store.onTick config timeMs).mapError fun _ => "fork choice")
  claim (after.timeMs == timeMs) "the store has the time of the tick"
  claim (after.justifiedCheckpoint == store.justifiedCheckpoint) "the justified checkpoint stays"

/-- The two tests of `test_on_tick.py`. -/
def Suite.onTick (s : Suite) : IO (List Outcome) := do
  let basic ← test "on_tick/basic" do
    let (store, _) ← s.replay (s.dir "on_tick" "basic") []
    tickKeepsJustified s.config store (store.timeMs + 1)
  let name := "update_justified_single_not_on_store_finalized_chain"
  let other ← test s!"on_tick/{name}" do
    let case := s.dir "on_tick" name
    let checks ← checksOfCase case
    let (store, _) ← s.replay case []
    let block (index : Nat) : IO (Consensus.SignedBeaconBlock s.preset .pq × Consensus.Root) := do
      let signed ← objectOf (Consensus.SignedBeaconBlock s.preset .pq) case s!"block_{index}"
      return (signed, ← must "a block root" ((SszType.hashTreeRoot signed.message).mapError
        fun _ => "ssz"))
    let after (state : Consensus.BeaconState s.preset .pq)
        (signed : Consensus.SignedBeaconBlock s.preset .pq) :
        IO (Consensus.BeaconState s.preset .pq) :=
      must "the transition" ((Consensus.stateTransition s.config checks (.constant true) state
        signed).mapError fun _ => "transition")
    let epochOf (slot : UInt64) : UInt64 := slot / (slotsPerEpoch s.name).toUInt64
    -- Two chains leave genesis in epoch 1, and the finalized block is on the first.
    let (finalized, finalizedRoot) ← block 0
    let finalizedState ← after s.genesis finalized
    let (parent, parentRoot) ← block 1
    let parentState ← after s.genesis parent
    -- The second goes on in epoch 2, from a state whose justified checkpoint the test sets.
    let (child, childRoot) ← block 2
    let before ← must "the slots before the child"
      ((Consensus.processSlots s.config checks parentState (child.message.slot - 1)).mapError
        fun _ => "transition")
    let childState ← after { before with
      currentJustifiedCheckpoint := { epoch := epochOf parent.message.slot, root := parentRoot } }
      child
    claim (childState.currentJustifiedCheckpoint != store.justifiedCheckpoint)
      "the state of the child has another justified checkpoint than the store"
    let store := { store with
      blocks := ((store.blocks.insert finalizedRoot finalized.message).insert parentRoot
        parent.message).insert childRoot child.message
      blockStates := ((store.blockStates.insert finalizedRoot finalizedState).insert parentRoot
        parentState).insert childRoot childState
      finalizedCheckpoint := { epoch := epochOf finalized.message.slot, root := finalizedRoot } }
    let time ← must "the time of the child" ((Consensus.computeTimeAtSlotMs s.config
      store.genesisTimeMs childState.slot).mapError fun _ => "arith")
    tickKeepsJustified s.config store time
  return [basic, other]

/-! ## `phase0/unittests/validator` and `phase0/unittests/test_p2p_time_helpers.py` -/

/-- The test key `privkeys[0]`, as a leanXMSS seed; the state holds its key for validator 0. -/
def seed : Base.Bytes32 := Vector.ofFn fun i => if i.val = 31 then 1 else 0

/-- The leaves of a test key. -/
def leaves : Cryptography.Xmss.SingleTree.KeyLeaves := ⟨0, 1023, by decide⟩

/-- Whether a signature by the test key verifies on an object, under a domain of the state. -/
def Suite.verifies (s : Suite) {α : Type} [SszType α] (domainType : Consensus.DomainType)
    (epoch : UInt64) (object : α) (signature : Consensus.XMSSSignature) : IO Bool := do
  let domain ← must "the domain" ((Consensus.getDomain s.config s.genesis domainType
    (some epoch)).mapError fun _ => "accessor")
  let root ← must "the signing root" ((Consensus.computeSigningRoot object domain).mapError
    fun _ => "ssz")
  let signer ← some! "validator 0" s.genesis.validators.data[0]?
  return Consensus.SignatureChecks.bls.xmssVerify signer.xmssPubkey
    (Consensus.pqSigningMessage root) signature

/-- A committee assignment of the last validator, in an epoch where the test asserts one. -/
def Suite.committeeAssignment (s : Suite) (epoch : UInt64) : IO Unit := do
  let index := (s.genesis.validators.data.size - 1).toUInt64
  let assignment ← must "the assignment" ((Consensus.getCommitteeAssignment s.genesis epoch
    index).mapError fun _ => "validator duty")
  let assignment ← some! "the assignment" assignment
  let committee ← must "the committee" ((Consensus.getBeaconCommittee s.genesis assignment.slot
    assignment.committeeIndex).mapError fun _ => "accessor")
  claim (assignment.slot / (slotsPerEpoch s.name).toUInt64 == epoch) "the slot is in the epoch"
  claim (assignment.committee == committee) "the committee is that of the slot and the index"
  claim (assignment.committeeIndex < Consensus.getCommitteeCountPerSlot s.genesis epoch)
    "the index is below the count of committees"
  claim (committee.contains index) "the committee holds the validator"

/-- The random node ID and epoch of the tests of `compute_subscribed_subnets`.

They are the draws of Python's `random.Random` from the seeds 1111, 2222 and 3333. -/
def subscriptions : List (Nat × Nat × Nat) :=
  [(1, 51781405571328938149219259614021022118347017557305093857689627172914154745642,
      1965462683526725586),
    (2, 84065159290331321853352677657753050104170032838956724170714636178275273565505,
      4207372490368227698),
    (3, 62524992026686681062927724650084164361416283301810167550777687366062873585350,
      11521147413252061507)]

/-- The 12 tests of `test_validator_unittest.py`, and the two of the clock before genesis. -/
def Suite.validator (s : Suite) : IO (List Outcome) := do
  let state := s.genesis
  let count := state.validators.data.size
  let epoch := Consensus.getCurrentEpoch state
  let active (state : Consensus.BeaconState s.preset .pq) (index : Nat) : IO Bool := do
    return Consensus.isActiveValidator (← some! "a validator" state.validators.data[index]?)
      (Consensus.getCurrentEpoch state)
  let first := [
    ← test "check_if_validator_active" do
      claim (← active state (count - 1)) "the last validator is active"
      let after ← must "the new validator" ((Consensus.addValidatorToRegistry state
        { bytes := Vector.replicate 48 0 } (Vector.replicate 32 0) 32000000000).mapError
          fun _ => "transition")
      claim (!(← active after count)) "the new validator is not active",
    ← test "get_committee_assignment_current_epoch" (s.committeeAssignment epoch),
    ← test "get_committee_assignment_next_epoch" (s.committeeAssignment (epoch + 1)),
    ← test "get_committee_assignment_out_bound_epoch" do
      let assignment := Consensus.getCommitteeAssignment state (epoch + 2) (count - 1).toUInt64
      claim (assignment.toOption.isNone) "two epochs ahead there is no assignment",
    ← test "is_proposer" do
      let proposer ← must "the proposer" ((Consensus.getBeaconProposerIndex state).mapError
        fun _ => "accessor")
      claim ((Consensus.isProposer state proposer).toOption == some true)
        "the proposer is the proposer"
      claim ((Consensus.isProposer state (proposer + 1)).toOption == some false)
        "the next validator is not",
    ← test "compute_new_state_root" do
      let case := s.dir "validator_unittest" "compute_new_state_root"
      let checks ← checksOfCase case
      let block ← objectOf (Consensus.BeaconBlock s.preset .pq) case "block"
      let root ← must "the state root" ((Consensus.computeNewStateRoot s.config checks
        (.constant true) state block).mapError fun _ => "proposer")
      let post ← must "the block" ((do
        let state ← Consensus.processSlots s.config checks state block.slot
        Consensus.processBlock s.config checks (.constant true) state block).mapError
          fun _ => "transition")
      claim ((SszType.hashTreeRoot post).toOption == some root)
        "the root is that of the state after the block"
      claim ((SszType.hashTreeRoot state).toOption != some root) "the block changes the root"
      let expected := (Reftests.get? (← yamlOf case "meta") "state_root").bind hexOf
      claim (expected == some (Base.bytesOfVector root)) "the root is the specification's",
    ← test "get_block_signature" do
      let block ← objectOf (Consensus.BeaconBlock s.preset .pq)
        (s.dir "validator_unittest" "get_block_signature") "block"
      let signature ← must "the signature" ((Consensus.getBlockXmssSignature s.config state
        (by decide) block leaves seed 0).mapError fun _ => "validator duty")
      claim (← s.verifies Consensus.DOMAIN_BEACON_PROPOSER
        (block.slot / (slotsPerEpoch s.name).toUInt64) block signature) "the signature verifies",
    ← test "get_attestation_signature_phase0" do
      let data ← objectOf Consensus.AttestationData
        (s.dir "validator_unittest" "get_attestation_signature_phase0") "attestation_data"
      let signature ← must "the signature" ((Consensus.getAttestationXmssSignature s.config state
        (by decide) data leaves seed 0).mapError fun _ => "validator duty")
      claim (← s.verifies Consensus.DOMAIN_BEACON_ATTESTER data.target.epoch data signature)
        "the signature verifies",
    ← test "compute_subnet_for_attestation" do
      let slots := slotsPerEpoch s.name
      for committee in List.range (maxCommitteesPerSlot s.name) do
        for offset in List.range slots do
          let slot := state.slot.toNat + offset
          let perSlot := Consensus.getCommitteeCountPerSlot state (slot / slots).toUInt64
          let subnet := (Consensus.computeSubnetForAttestation s.preset s.config .pq perSlot
            slot.toUInt64 committee.toUInt64).toOption
          let expected := (perSlot.toNat * (slot % slots) + committee) %
            ATTESTATION_SUBNET_COUNT_IZAR
          claim (subnet.map (·.toNat) == some expected)
            s!"slot {slot} and committee {committee} have subnet {expected}"]
  let subscribed ← subscriptions.mapM fun (number, node, epoch) =>
    test s!"compute_subscribed_subnets_random_{number}" do
      let subnets := (Consensus.computeSubscribedSubnets s.preset s.config
        (BitVec.ofNat 256 node) epoch.toUInt64).toOption
      claim (subnets.map (·.length) == some SUBNETS_PER_NODE_IZAR) "a node has its subnets"
  -- The genesis time is 1,000 seconds, and the clock may run ahead by 500 milliseconds.
  let anchor ← s.replay (s.dir "on_tick" "basic") []
  let store := { anchor.1 with genesisTimeMs := 1000000, timeMs := 1000000 }
  let last : UInt64 := 1000000 - 500 - 1
  let slot (time : UInt64) := (store.isFutureSlot s.config 0 time).toOption
  let epochAt (time : UInt64) := (store.isFutureEpoch s.config 0 time).toOption
  return first ++ subscribed ++ [
    ← test "is_future_slot_before_genesis" do
      claim (slot last == some true) "slot 0 is in the future before genesis"
      claim (slot (last + 1) == some false) "slot 0 is not in the future at genesis",
    ← test "is_future_epoch_before_genesis" do
      claim (epochAt last == some true) "epoch 0 is in the future before genesis"
      claim (epochAt (last + 1) == some false) "epoch 0 is not in the future at genesis"]

/-! ## `fulu/unittests/das`, `fulu/unittests/test_custody.py` and the fork digest -/

/-- A blob of field elements, each below the modulus since its first byte is 0.

The tests draw blobs at random, and assert nothing that depends on the draw. -/
def blob (number : Nat) : Cryptography.Kzg.Blob :=
  Vector.ofFn fun i =>
    if i.val % 32 = 0 then 0
    else ((i.val * 167 + i.val / 32 * 59 + i.val / 8192 * 31 + number * 101 + 7) % 251).toUInt8

/-- The value of a computation with the KZG setup. -/
def withSetup {α : Type}
    (act : Cryptography.Kzg.TrustedSetup → Except Cryptography.Kzg.KzgError α) : IO α :=
  match Cryptography.Kzg.Exports.runKzgWithSetup act with
  | .ok value => return value
  | .error (_, reason) => throw (IO.userError reason)

/-- Whether two sidecars have the same encoding. -/
def sameSidecar {preset : Consensus.Preset} (a b : Consensus.DataColumnSidecar preset .pq) :
    Bool :=
  match SszType.serialize a, SszType.serialize b with
  | .ok a, .ok b => a == b
  | _, _ => false

/-- The six tests of `test_das.py`. -/
def Suite.das (s : Suite) : IO (List Outcome) := do
  let blobs := [blob 0, blob 1]
  let matrix ← withSetup fun setup =>
    Consensus.computeMatrix setup blobs
  let case := s.dir "on_attestation" "on_attestation_current_epoch"
  let signed ← objectOf (Consensus.SignedBeaconBlock s.preset .pq) case "block_0"
  -- The rows are the consecutive parts of the flat matrix, whatever indices its entries name.
  let rows := (List.range 2).map fun row =>
    (matrix.drop (row * NUMBER_OF_COLUMNS)).take NUMBER_OF_COLUMNS
  let cells := rows.map fun row =>
    ((row.map (·.cell)).toArray, (row.map (·.kzgProof)).toArray)
  let commitments ← withSetup fun setup =>
    blobs.mapM (Cryptography.Kzg.blobToKzgCommitment setup)
  -- The block of a test, with a bid that commits to the two blobs.
  let withBlobs ← do
    let encoded := commitments.foldl (init := ByteArray.empty) fun bytes commitment =>
      bytes ++ Base.bytesOfVector commitment.bytes
    let list ← must "the commitments" ((SszType.deserialize
      (Consensus.BlobKZGCommitments s.preset .pq) encoded).mapError fun _ => "ssz")
    let bid := signed.message.body.signedExecutionPayloadBid (by decide)
    let bid := { bid with message := { bid.message with blobKzgCommitments := list } }
    pure { signed with message := { signed.message with
      body := { signed.message.body with signedExecutionPayloadBid := fun _ => bid } } }
  let sidecars ← must "the sidecars" ((Consensus.getDataColumnSidecarsFromBlock (by decide)
    withBlobs cells).mapError fun _ => "ssz")
  return [
    ← test "das/compute_matrix" do
      claim (matrix.length == 2 * NUMBER_OF_COLUMNS) "each blob has 128 cells"
      for (entry, offset) in matrix.zipIdx do
        claim (entry.rowIndex.toNat == offset / NUMBER_OF_COLUMNS &&
          entry.columnIndex.toNat == offset % NUMBER_OF_COLUMNS)
          s!"entry {offset} names its row and its column"
      for (row, input) in rows.zip blobs do
        claim (row.length == NUMBER_OF_COLUMNS) "a row has 128 cells"
        let bytes := row.foldl (init := ByteArray.empty) fun bytes entry =>
          bytes ++ Base.bytesOfVector entry.cell
        claim (bytes.extract 0 (bytes.size / 2) == Base.bytesOfVector input)
          "the first half of a row is the blob",
    ← test "das/recover_matrix" do
      -- Half of the cells of each row, at columns that the two rows do not share.
      let part := rows.zipIdx.flatMap fun (cells, row) =>
        let cells := cells.zipIdx
        let picked (column : Nat) := (column * 5 + column / 7 + row) % 2 == 0
        let kept := cells.filter fun (_, column) => picked column
        let rest := cells.filter fun (_, column) => !picked column
        let half := (kept ++ rest).take (NUMBER_OF_COLUMNS / 2)
        (half.mergeSort fun a b => a.2 ≤ b.2).map (·.1)
      claim (part.length == NUMBER_OF_COLUMNS) "half of the matrix is given"
      let recovered ← withSetup fun setup =>
        Consensus.recoverMatrix setup part 2
      claim (recovered == matrix) "the recovered matrix is the matrix",
    ← test "das/is_data_available_peerdas" do
      let root ← must "the root" ((SszType.hashTreeRoot withBlobs.message).mapError
        fun _ => "ssz")
      let available ← match Cryptography.Kzg.Exports.runKzgWithSetup fun setup =>
          let sources : Consensus.BlockSources s.preset .pq := {
            engine := .constant true, powBlock := fun _ => none, blobsAndProofs := fun _ => none
            columns := fun asked => if asked = root then some sidecars.toArray else none
            sampled := fun _ => (List.range NUMBER_OF_COLUMNS).map (·.toUInt64), setup }
          .ok (Consensus.isSampledPayloadDataAvailable s.config sources root
            (withBlobs.message.body.signedExecutionPayloadBid (by decide)).message
            (sources.sampled root)) with
        | .ok verdict => pure verdict
        | .error (_, reason) => throw (IO.userError reason)
      claim (available.toOption == some true) "the data of the block is available",
    ← test "das/get_data_column_sidecars" do
      claim (sidecars.length == NUMBER_OF_COLUMNS) "each column has a sidecar"
      let root := (SszType.hashTreeRoot withBlobs.message).toOption
      for (sidecar, column) in sidecars.zipIdx do
        claim (sidecar.index.toNat == column &&
          some (sidecar.beaconBlockRoot (by decide)) == root &&
          sidecar.slot (by decide) == withBlobs.message.slot)
          "a sidecar names its column and its block"
        let expected := rows.filterMap (·[column]?)
        claim ((SszType.serialize sidecar.column).toOption ==
          some (expected.foldl (init := ByteArray.empty) fun bytes entry =>
            bytes ++ Base.bytesOfVector entry.cell)) "a sidecar holds the cells of its column"
        claim ((SszType.serialize sidecar.kzgProofs).toOption ==
          some (expected.foldl (init := ByteArray.empty) fun bytes entry =>
            bytes ++ Base.bytesOfVector entry.kzgProof.bytes))
          "a sidecar holds the proofs of its cells",
    ← test "das/get_data_column_sidecars_no_blobs" do
      let none ← must "the sidecars" ((Consensus.getDataColumnSidecarsFromBlock (by decide)
        signed []).mapError fun _ => "ssz")
      claim none.isEmpty "a block without blobs has no sidecar",
    ← test "das/get_data_column_sidecars_from_column_sidecar" do
      let first ← some! "a sidecar" sidecars.head?
      let again ← must "the sidecars" ((Consensus.getDataColumnSidecarsFromColumnSidecar first
        cells).mapError fun _ => "ssz")
      claim (again.length == sidecars.length && (again.zip sidecars).all fun (a, b) =>
        sameSidecar a b) "the first sidecar gives them all"]

/-- The columns of the custody groups of the first nodes, distinct and as many as they should be. -/
def Suite.custodyOf (s : Suite) (peers groups : Nat) : IO Unit := do
  for node in List.range peers do
    let assigned ← must "the groups" ((Consensus.DataAvailability.getCustodyGroups s.config
      (BitVec.ofNat 256 node) groups.toUInt64 Consensus.Exports.custodyFuel).mapError
        fun _ => "custody")
    let mut columns := []
    for group in assigned do
      let ofGroup ← must "the columns" ((Consensus.DataAvailability.computeColumnsForCustodyGroup
        s.config s.preset group).mapError fun _ => "custody")
      -- There are as many groups as columns.
      claim (ofGroup.length == 1) "a group has one column"
      columns := columns ++ ofGroup
    claim (columns.length == groups) s!"node {node} has {groups} columns"
    claim (columns.eraseDups.length == columns.length) s!"the columns of node {node} are distinct"

/-- The five tests of `test_custody.py`. -/
def Suite.custody (s : Suite) : IO (List Outcome) := do
  let tooMany := (NUMBER_OF_COLUMNS + 1).toUInt64
  return [
    ← test "custody/get_custody_columns_peers_within_number_of_columns"
      (s.custodyOf 10 CUSTODY_REQUIREMENT),
    ← test "custody/get_custody_columns_peers_more_than_number_of_columns"
      (s.custodyOf 200 CUSTODY_REQUIREMENT),
    ← test "custody/get_custody_columns_maximum_groups" (s.custodyOf 10 NUMBER_OF_COLUMNS),
    ← test "custody/get_custody_columns_custody_group_count_more_than_number_of_groups" do
      claim (Consensus.DataAvailability.getCustodyGroups s.config 1 tooMany
        Consensus.Exports.custodyFuel).toOption.isNone "129 groups are too many",
    ← test "custody/compute_columns_for_custody_group_out_of_bound_custody_group" do
      claim (Consensus.DataAvailability.computeColumnsForCustodyGroup s.config s.preset
        NUMBER_OF_COLUMNS.toUInt64).toOption.isNone "there is no group 128"]

/-- The cases of `test_compute_fork_digest`.

Each has an epoch, a fork version, the byte that fills the genesis validators root, and a digest. -/
def digests : List (UInt64 × Vector UInt8 4 × UInt8 × Vector UInt8 4) :=
  [(9, #v[6, 0, 0, 0], 0, #v[0xab, 0x3a, 0xe6, 0xc8]),
    (10, #v[6, 0, 0, 0], 0, #v[0xab, 0x3a, 0xe6, 0xc8]),
    (11, #v[6, 0, 0, 0], 0, #v[0xab, 0x3a, 0xe6, 0xc8]),
    (99, #v[6, 0, 0, 0], 0, #v[0xab, 0x3a, 0xe6, 0xc8]),
    (100, #v[6, 0, 0, 0], 0, #v[0xdf, 0x67, 0x55, 0x7b]),
    (101, #v[6, 0, 0, 0], 0, #v[0xdf, 0x67, 0x55, 0x7b]),
    (150, #v[6, 0, 0, 0], 0, #v[0x8a, 0xb3, 0x8b, 0x59]),
    (199, #v[6, 0, 0, 0], 0, #v[0x8a, 0xb3, 0x8b, 0x59]),
    (200, #v[6, 0, 0, 0], 0, #v[0xd9, 0xb8, 0x14, 0x38]),
    (201, #v[6, 0, 0, 0], 0, #v[0xd9, 0xb8, 0x14, 0x38]),
    (250, #v[6, 0, 0, 0], 0, #v[0x4e, 0xf3, 0x2a, 0x62]),
    (299, #v[6, 0, 0, 0], 0, #v[0x4e, 0xf3, 0x2a, 0x62]),
    (300, #v[6, 0, 0, 0], 0, #v[0xca, 0x10, 0x0d, 0x64]),
    (301, #v[6, 0, 0, 0], 0, #v[0xca, 0x10, 0x0d, 0x64]),
    (9, #v[6, 0, 0, 0], 1, #v[0x89, 0x67, 0x11, 0x11]),
    (9, #v[6, 0, 0, 0], 2, #v[0xf4, 0x9b, 0x0e, 0x24]),
    (9, #v[6, 0, 0, 0], 3, #v[0x86, 0x54, 0x4e, 0x4f]),
    (100, #v[6, 0, 0, 0], 1, #v[0xfd, 0x3a, 0xa2, 0xa2]),
    (100, #v[6, 0, 0, 0], 2, #v[0x80, 0xc6, 0xbd, 0x97]),
    (100, #v[6, 0, 0, 0], 3, #v[0xf2, 0x09, 0xfd, 0xfc]),
    (9, #v[6, 0, 0, 1], 0, #v[0x30, 0xf8, 0xc2, 0x5b]),
    (9, #v[7, 0, 0, 0], 0, #v[0x04, 0x32, 0xf5, 0xa9]),
    (9, #v[7, 0, 0, 1], 0, #v[0x6e, 0x69, 0xa6, 0x71]),
    (100, #v[6, 0, 0, 1], 0, #v[0x44, 0xa5, 0x71, 0xe8]),
    (100, #v[7, 0, 0, 0], 0, #v[0x70, 0x6f, 0x46, 0x1a]),
    (100, #v[7, 0, 0, 1], 0, #v[0x1a, 0x34, 0x15, 0xc2])]

/-- The test of `test_compute_fork_digest.py`: the digest of each case.

The test gives each case a fork version, which is Izar's here, with Izar at epoch 0. -/
def Suite.forkDigest (s : Suite) : IO Outcome := test "compute_fork_digest" do
  let schedule := [(9, 9), (100, 100), (150, 175), (200, 200), (250, 275), (300, 300)]
  for (epoch, version, byte, digest) in digests do
    let config := { s.config with
      IZAR_FORK_VERSION := version
      BLOB_SCHEDULE := schedule.map fun (epoch, limit) =>
        { EPOCH := epoch, MAX_BLOBS_PER_BLOCK := limit } }
    let got := (Consensus.computeForkDigest config (Vector.replicate 32 byte) epoch).toOption
    claim (got == some digest) s!"the digest at epoch {epoch}, version {version.toList}, {byte}"

/-! ## `gloas/unittests` -/

/-- The three churn limits of a state, in Gwei: exits, activations and consolidations. -/
def churns {preset : Consensus.Preset} (config : Consensus.Config)
    (state : Consensus.BeaconState preset .pq) : IO (Nat × Nat × Nat) := do
  let read (what : String) (limit : Except Consensus.AccessorError UInt64) : IO Nat :=
    (·.toNat) <$> must what (limit.mapError fun _ => "accessor")
  return (← read "the exit churn" (Consensus.getExitChurnLimit config state),
    ← read "the activation churn" (Consensus.getActivationChurnLimit config state),
    ← read "the consolidation churn" (Consensus.getConsolidationChurnLimit config state))

/-- Whether the weak subjectivity period is the one of a stake and a churn.

It is `256 + 10 * t / (200 * d)`, for the stake `t` and the weighted churn `d`. -/
def periodIs {preset : Consensus.Preset} (config : Consensus.Config)
    (state : Consensus.BeaconState preset .pq) (stake delta : Nat) : IO Unit := do
  let period ← must "the period" ((Consensus.computeWeakSubjectivityPeriod config state).mapError
    fun _ => "weak subjectivity")
  claim (period.toNat == 256 + 10 * stake / (2 * delta * 100)) "the period is that of the churn"

/-- The seven tests of `test_churn_limits.py`, of which mainnet runs three. -/
def Suite.churn (s : Suite) : IO (List Outcome) := do
  let state := s.genesis
  let stakeOf (state : Consensus.BeaconState s.preset .pq) : IO Nat :=
    (·.toNat) <$> must "the active stake"
      ((Consensus.getTotalActiveBalance state).mapError fun _ => "accessor")
  let both := [
    ← test "churn/get_consolidation_churn_limit_independent" do
      let (_, _, consolidation) ← churns s.config state
      let expected := (← stakeOf state) / consolidationChurnLimitQuotient s.name
      claim (consolidation == expected - expected % EFFECTIVE_BALANCE_INCREMENT)
        "the churn is the stake over its own quotient",
    ← test "churn/get_consolidation_churn_limit_rounded" do
      let (_, _, consolidation) ← churns s.config state
      claim (consolidation % EFFECTIVE_BALANCE_INCREMENT == 0) "the churn is whole increments",
    ← test "churn/compute_weak_subjectivity_period_weighted_delta" do
      let (exit, activation, consolidation) ← churns s.config state
      let entry ← must "the core entry churn"
        ((Consensus.getCoreEntryChurnLimit s.config state).mapError fun _ => "accessor")
      let core ← must "the core stake"
        ((Consensus.getTotalCoreBalance state (by decide)).mapError fun _ => "accessor")
      periodIs s.config state core.toNat
        (2 * exit / 3 + activation / 3 + consolidation + entry.toNat / 3)]
  if s.name != "minimal" then return both
  let scaled ← objectOf (Consensus.BeaconState s.preset .pq)
    (s.dir "churn_limits" "get_consolidation_churn_limit_slower_than_exit") "state"
  let (exit, activation, consolidation) ← churns s.config scaled
  return both ++ [
    ← test "churn/get_consolidation_churn_limit_slower_than_exit" do
      claim (consolidation ≤ exit) "the consolidation churn is at most the exit churn",
    ← test "churn/exit_churn_approximately_double_consolidation" do
      let distance := (exit - 2 * consolidation) + (2 * consolidation - exit)
      claim (distance ≤ 2 * EFFECTIVE_BALANCE_INCREMENT) "the exit churn is about the double",
    ← test "churn/compute_weak_subjectivity_period_scaled" do
      claim (exit > activation) "the exit churn is above the activation churn"
      periodIs s.config scaled (← stakeOf scaled)
        (2 * exit / 3 + activation / 3 + consolidation),
    ← test "churn/compute_consolidation_epoch_uses_new_quotient" do
      let queue (state : Consensus.BeaconState s.preset .pq) (balance : Nat) :
          IO (Consensus.BeaconState s.preset .pq × UInt64) :=
        must "the queue" ((Consensus.computeConsolidationEpochAndUpdateChurn s.config state
          (by decide) balance.toUInt64).mapError fun _ => "accessor")
      -- The first epoch is `e + 1 + 4`, for the current epoch `e`.
      let first := Consensus.getCurrentEpoch scaled + 5
      let (after, epoch) ← queue scaled consolidation
      claim (epoch == first && after.consolidationBalanceToConsume (by decide) == 0)
        "the churn of one epoch takes one epoch"
      let reset := { after with
        earliestConsolidationEpoch := fun _ => 0, consolidationBalanceToConsume := fun _ => 0 }
      let (after, epoch) ← queue reset (consolidation + 1)
      claim (epoch == first + 1 &&
        (after.consolidationBalanceToConsume (by decide)).toNat == consolidation - 1)
        "one Gwei more takes the next epoch"]

/-- The assignments of an epoch: each member of a payload committee with its first slot. -/
def Suite.ptcAssignments (s : Suite) (state : Consensus.BeaconState s.preset .pq)
    (epoch : UInt64) : IO (Std.TreeMap UInt64 UInt64) := do
  let slots := slotsPerEpoch s.name
  let mut assignments : Std.TreeMap UInt64 UInt64 := {}
  for offset in List.range slots do
    let slot := (epoch.toNat * slots + offset).toUInt64
    let committee ← must "a payload committee" ((Consensus.computePtc state slot).mapError
      fun _ => "accessor")
    for index in committee do assignments := assignments.insertIfNew index slot
  return assignments

/-- The five tests of `test_validator.py`, on `get_ptc_assignment`. -/
def Suite.ptcAssignment (s : Suite) : IO (List Outcome) := do
  let slots := (slotsPerEpoch s.name).toUInt64
  let gloas : Base.Fork.glamsterdam ≤ .pq := by decide
  let next (state : Consensus.BeaconState s.preset .pq) :
      IO (Consensus.BeaconState s.preset .pq) :=
    must "the next epoch" ((Consensus.processSlots s.config .acceptAll state
      ((state.slot / slots + 1) * slots)).mapError fun _ => "transition")
  let agree (state : Consensus.BeaconState s.preset .pq) (epoch : UInt64)
      (assignments : Std.TreeMap UInt64 UInt64) : IO Unit := do
    claim (!assignments.isEmpty) "some validator has an assignment"
    let assigned (index : UInt64) :=
      (Consensus.getPtcAssignment s.config state gloas epoch index).toOption
    for (index, slot) in assignments do
      claim (assigned index == some (some slot)) s!"validator {index} has slot {slot}"
    let all := (List.range state.validators.data.size).map (·.toUInt64)
    if let some index := all.find? (!assignments.contains ·) then
      claim (assigned index == some none) s!"validator {index} has no slot"
  let none (state : Consensus.BeaconState s.preset .pq) (epoch : UInt64) : IO Unit :=
    claim (Consensus.getPtcAssignment s.config state gloas epoch 0).toOption.isNone
      s!"epoch {epoch} has no assignments"
  let state := s.genesis
  let epoch := Consensus.getCurrentEpoch state
  let name (test : String) := s!"get_ptc_assignment__current_epoch{test}"
  return [
    ← test (name "_minus_2") do none (← next (← next state)) epoch,
    ← test (name "_minus_1") do agree (← next state) epoch (← s.ptcAssignments state epoch),
    ← test (name "") do agree state epoch (← s.ptcAssignments state epoch),
    ← test (name "_plus_1") do agree state (epoch + 1) (← s.ptcAssignments state (epoch + 1)),
    ← test (name "_plus_2") do none state (epoch + 2)]

/-- A store and the state of the next slot, on which a test prepares its payload. -/
structure Proposal (preset : Consensus.Preset) where
  store : Consensus.Store preset .pq
  head : Consensus.ForkChoiceNode
  state : Consensus.BeaconState preset .pq
  checks : Consensus.SignatureChecks

/-- The proposal of a test, whose steps end at the time of the proposal. -/
def Suite.proposal (s : Suite) (case : System.FilePath) : IO (Proposal s.preset) := do
  let store ← s.storeOf case
  let checks ← checksOfCase case
  let head ← must "the head" ((store.getHead s.config).mapError fun _ => "fork choice")
  let parent ← some! "the state of the head" store.blockStates[head.root]?
  let state ← must "the proposal slot" ((Consensus.processSlots s.config checks parent
    (parent.slot + 1)).mapError fun _ => "transition")
  return { store, head, state, checks }

/-- The payload that the proposer asks for, with the arguments of the tests. -/
def Proposal.prepare {preset : Consensus.Preset} (config : Consensus.Config)
    (p : Proposal preset) : IO (Engine.ForkchoiceState × Engine.PayloadAttributes .pq) :=
  must "the preparation" ((Engine.prepareExecutionPayloadGloas config p.checks p.store p.head
    p.state (by decide) (Vector.replicate 32 0) (Vector.replicate 32 0) (Vector.replicate 20 0)
    60000000).mapError fun _ => "proposer")

/-- The five tests of `test_prepare_execution_payload.py`. -/
def Suite.preparePayload (s : Suite) : IO (List Outcome) := do
  let title (name : String) := s!"prepare_execution_payload__{name}"
  let case (name : String) := s.dir "prepare_execution_payload" (title name)
  let bidOf (state : Consensus.BeaconState s.preset .pq) :=
    state.latestExecutionPayloadBid (by decide)
  let asked (withdrawals : Array Consensus.Withdrawal) :=
    withdrawals.toList.map Engine.executionWithdrawal
  return [
    ← test (title "no_payload_verified") do
      let p ← s.proposal (case "no_payload_verified")
      claim (!p.store.isPayloadVerified (by decide) p.head.root) "the payload is not verified"
      let carried := (p.state.payloadExpectedWithdrawals (by decide)).data
      let fresh ← must "the withdrawals" ((Consensus.getExpectedWithdrawals p.state
        (by decide)).mapError fun _ => "transition")
      claim (!carried.isEmpty && asked carried != asked fresh.withdrawals)
        "the state carries other withdrawals than it now expects"
      let (update, attributes) ← p.prepare s.config
      claim (update.headBlockHash == (bidOf p.state).parentBlockHash)
        "the payload builds on the empty parent"
      claim (attributes.withdrawals (by decide) == asked carried)
        "the payload has the withdrawals that the state carries",
    ← test (title "ptc_votes_data_unavailable") do
      let p ← s.proposal (case "ptc_votes_data_unavailable")
      -- Every member saw the payload, and one more than half found its data missing.
      let size := ptcSizeIzar s.name
      let votes := (p.store.payloadTimelinessVote (by decide))[p.head.root]?
      claim (votes.map (·.size) == some size) "the store has a vote for each member"
      let missing := size / 2 + 1
      let store := { p.store with
        payloadTimelinessVote := fun gloas => (p.store.payloadTimelinessVote gloas).insert
          p.head.root (Array.replicate size (some true))
        payloadDataAvailabilityVote := fun gloas =>
          (p.store.payloadDataAvailabilityVote gloas).insert p.head.root
            (Array.replicate missing (some false) ++ Array.replicate (size - missing) none) }
      let head ← must "the head" ((store.getHead s.config).mapError fun _ => "fork choice")
      claim (head.root == p.head.root && head.payloadStatus == .full) "the head is the full block"
      claim ((store.payloadDataAvailability (by decide) head.root false).toOption == some true)
        "the committee finds the data missing"
      claim ((store.shouldBuildOnFull (by decide) head p.state.slot).toOption == some false)
        "the proposer does not build on the full block"
      let bid := bidOf p.state
      claim (bid.blockHash != bid.parentBlockHash) "the two parents differ"
      let (update, _) ← { p with store, head }.prepare s.config
      claim (update.headBlockHash == bid.parentBlockHash) "the payload builds on the empty parent",
    ← test (title "extend_payload_does_not_mutate_state") do
      -- The test asserts that the state stays as it was, which holds for every pure function.
      --
      -- The copy asserts something else in its place: the payload builds on the block.
      let p ← s.proposal (case "extend_payload_does_not_mutate_state")
      let (update, _) ← p.prepare s.config
      claim (update.headBlockHash == (bidOf p.state).blockHash) "the payload builds on the block",
    ← test (title "payload_attributes") do
      let p ← s.proposal (case "payload_attributes")
      let (_, attributes) ← p.prepare s.config
      let seconds := if s.name == "minimal" then 6 else 12
      claim (attributes.timestamp == p.state.genesisTime + p.state.slot * seconds)
        "the timestamp is that of the slot"
      claim ((Consensus.getRandaoMix p.state (Consensus.getCurrentEpoch p.state)).toOption ==
        some attributes.prevRandao) "the mix is that of the epoch"
      claim ((SszType.hashTreeRoot p.state.latestBlockHeader).toOption ==
        some (attributes.parentBeaconBlockRoot (by decide))) "the parent is the latest block"
      claim (attributes.slotNumber (by decide) == p.state.slot) "the slot is that of the state"
      claim (attributes.suggestedFeeRecipient == Vector.replicate 20 0) "the fee recipient is zero"
      claim (attributes.targetGasLimit (by decide) == 60000000) "the gas limit is the target",
    ← test (title "block_passes_state_transition") do
      let case := case "block_passes_state_transition"
      let ticks := (← stepsOf case).filterMap fun (step, _) => match step with
        | .tick seconds => some (.tick seconds)
        | _ => none
      let (store, _) ← s.replay case ticks
      let checks ← checksOfCase case
      let head ← must "the head" ((store.getHead s.config).mapError fun _ => "fork choice")
      let state ← must "the proposal slot" ((Consensus.processSlots s.config checks s.genesis
        1).mapError fun _ => "transition")
      let p : Proposal s.preset := { store, head, state, checks }
      let (_, attributes) ← p.prepare s.config
      let signed ← objectOf (Consensus.SignedBeaconBlock s.preset .pq) case "block_0"
      claim (signed.message.slot == state.slot) "the block is for the slot of the proposal"
      let post ← must "the block" ((Consensus.stateTransition s.config checks (.constant true)
        s.genesis signed).mapError fun _ => "transition")
      claim (attributes.withdrawals (by decide) ==
        asked (post.payloadExpectedWithdrawals (by decide)).data)
        "the block expects the withdrawals of the payload"]

/-! ## The family -/

/-- The tests of one preset: 58 on minimal and 54 on mainnet. -/
def Suite.tests (s : Suite) : IO (List Outcome) := do
  -- A part whose inputs do not read is one test that disagrees.
  let part (name : String) (tests : IO (List Outcome)) : IO (List Outcome) :=
    try tests catch error => return [(name, .error (toString error))]
  return (← onAttestationTests.mapM s.onAttestation) ++ (← part "on_tick" s.onTick) ++
    (← part "validator" s.validator) ++ (← part "das" s.das) ++ (← part "custody" s.custody) ++
    [← s.forkDigest] ++ (← part "churn" s.churn) ++
    (← part "get_ptc_assignment" s.ptcAssignment) ++
    (← part "prepare_execution_payload" s.preparePayload)

/-- The tests on both presets. -/
def family (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (name, preset, config) in [
      ("minimal", Consensus.Preset.minimal, izarFromGenesis .minimal),
      ("mainnet", Consensus.Preset.mainnet, izarFromGenesis .mainnet)] do
    let pq := root / "tests/consensus/pq"
    let genesis := pq / "data_columns" / name / "gossip_data_column_sidecar__valid"
    let outcomes ← try
        let genesis ← objectOf (Consensus.BeaconState preset .pq) genesis "state"
        Suite.tests { name, preset, config, inputs := pq / "unittests" / name / "izar", genesis }
      catch error => pure [("the genesis state", .error (toString error))]
    for (test, outcome) in outcomes do
      match outcome with
      | .ok () => tally := tally.add s!"{name}/{test}" true
      | .error reason => tally := tally.add s!"{name}/{test}: {reason}" false
  return tally

end KnownAnswers.UnitTests
