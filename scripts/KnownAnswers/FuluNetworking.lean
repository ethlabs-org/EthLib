module

public import EthLib.Consensus.Exports.Column
public import EthLib.Consensus.Gossip.Topics
public import EthLib.Consensus.HonestProposer
public import KnownAnswers.Reftests

/-!
# The data column tests that write no vectors

The specification's `test/fulu/unittests/test_networking.py` asserts its results and writes no file.

This module copies the 21 tests of that file that run at Izar, under their names, on each preset.

The expected values are the assertions of those tests, at the pin of `tests/sources.toml`.

The inputs are a sidecar, its block and a state that the specification's gossip test wrote.
-/

open EthLib

public section

namespace KnownAnswers.FuluNetworking

open KnownAnswers.Reftests (arr bytesOf objectOf str? yamlOf)
open Serialization.Ssz (SszType)

/-! ## The constants of the tests

They are those of `configs/minimal.yaml` and `configs/mainnet.yaml`, the same in both.

They are written here so that no expected value comes from EthLib's configurations. -/

/-- The fewest custody groups of a node with validators. -/
def VALIDATOR_CUSTODY_REQUIREMENT : UInt64 := 8

/-- The balance, in Gwei, for each custody group of a node with validators. -/
def BALANCE_PER_ADDITIONAL_CUSTODY_GROUP : UInt64 := 32000000000

/-- The number of custody groups. -/
def NUMBER_OF_CUSTODY_GROUPS : UInt64 := 128

/-- The number of subnets of data column sidecars. -/
def DATA_COLUMN_SIDECAR_SUBNET_COUNT : Nat := 128

/-! ## Changes to a list, through its encoding

The items of each list here have a fixed size, so their encodings follow each other. -/

/-- The value that an edited encoding of a value decodes to. -/
def edit {α : Type} [SszType α] (value : α) (change : ByteArray → ByteArray) : IO α := do
  let .ok bytes := SszType.serialize value | throw (IO.userError "a value has no encoding")
  let .ok edited := SszType.deserialize α (change bytes)
    | throw (IO.userError "an edited value does not decode")
  return edited

/-- The items without the first one. -/
def dropFirst (width : Nat) (items : ByteArray) : ByteArray :=
  items.extract width items.size

/-- The items with a copy of the second one in place of the first. -/
def firstIsSecond (width : Nat) (items : ByteArray) : ByteArray :=
  items.extract width (2 * width) ++ dropFirst width items

/-- Whether replacing the first item with the second one changes the list. -/
def firstTwoDiffer {α : Type} [SszType α] (width : Nat) (value : α) : Bool :=
  match SszType.serialize value with
  | .ok items => 2 * width ≤ items.size && firstIsSecond width items != items
  | .error _ => false

/-! ## The tests -/

/-- The bytes of a cell. -/
def cellBytes : Nat := 2048

/-- The bytes of a KZG commitment, and of a KZG proof. -/
def pointBytes : Nat := 48

/-- The commitments in the bid of the block that a sidecar names, among the blocks of a case. -/
def commitmentsOf {preset : Consensus.Preset} (case : System.FilePath)
    (sidecar : Consensus.DataColumnSidecar preset .pq) :
    IO (Consensus.BlobKZGCommitments preset .pq) := do
  for entry in arr (← yamlOf case "meta") "blocks" do
    let some name := str? entry "block" | continue
    let signed ← objectOf (Consensus.SignedBeaconBlock preset .pq) case name
    let .ok root := SszType.hashTreeRoot signed.message
      | throw (IO.userError "a block has no root")
    if root == sidecar.beaconBlockRoot (by decide) then
      return signed.message.bidCommitments (by decide)
  throw (IO.userError "the block of the sidecar is not in the case")

/-- The six tests of `verify_data_column_sidecar`, and the four of its KZG proofs.

Each comes with whether EthLib gives what the test asserts. -/
def sidecarTests (preset : Consensus.Preset) (config : Consensus.Config)
    (case : System.FilePath) : IO (List (String × Bool)) := do
  let some message := (arr (← yamlOf case "meta") "messages")[0]?.bind (str? · "message")
    | throw (IO.userError "the case has no message")
  let sidecar ← objectOf (Consensus.DataColumnSidecar preset .pq) case message
  let commitments ← commitmentsOf case sidecar
  -- The tests of a wrong cell, commitment or proof say nothing unless the first two items differ.
  unless firstTwoDiffer cellBytes sidecar.column && firstTwoDiffer pointBytes sidecar.kzgProofs &&
      firstTwoDiffer pointBytes commitments do
    throw (IO.userError "the first two cells, proofs or commitments are equal")
  let shape (sidecar : Consensus.DataColumnSidecar preset .pq)
      (commitments : Consensus.BlobKZGCommitments preset .pq) : Bool :=
    Consensus.verifyDataColumnSidecar preset config sidecar fun _ => commitments
  -- A setup that does not load is an error, so a false verdict comes from the check of the proofs.
  let proofs (sidecar : Consensus.DataColumnSidecar preset .pq)
      (commitments : Consensus.BlobKZGCommitments preset .pq) : IO Bool :=
    match Cryptography.Kzg.Exports.runKzgWithSetup fun setup =>
        .ok (Consensus.verifyDataColumnSidecarKzgProofs setup sidecar fun _ => commitments) with
    | .ok verdict => return verdict
    | .error (_, reason) => throw (IO.userError reason)
  let noColumn := { sidecar with
    column := ← edit sidecar.column fun _ => .empty
    kzgProofs := ← edit sidecar.kzgProofs fun _ => .empty }
  let shortColumn := { sidecar with column := ← edit sidecar.column (dropFirst cellBytes) }
  let shortProofs := { sidecar with kzgProofs := ← edit sidecar.kzgProofs (dropFirst pointBytes) }
  let wrongColumn := { sidecar with column := ← edit sidecar.column (firstIsSecond cellBytes) }
  let wrongProof := { sidecar with
    kzgProofs := ← edit sidecar.kzgProofs (firstIsSecond pointBytes) }
  return [
    ("verify_data_column_sidecar__valid", shape sidecar commitments),
    ("verify_data_column_sidecar__invalid_zero_blobs",
      !shape noColumn (← edit commitments fun _ => .empty)),
    ("verify_data_column_sidecar__invalid_index",
      !shape { sidecar with index := 128 } commitments),
    ("verify_data_column_sidecar__invalid_mismatch_len_column", !shape shortColumn commitments),
    ("verify_data_column_sidecar__invalid_mismatch_len_kzg_commitments",
      !shape sidecar (← edit commitments (dropFirst pointBytes))),
    ("verify_data_column_sidecar__invalid_mismatch_len_kzg_proofs",
      !shape shortProofs commitments),
    ("verify_data_column_sidecar_kzg_proofs__valid", ← proofs sidecar commitments),
    ("verify_data_column_sidecar_kzg_proofs__invalid_wrong_column",
      !(← proofs wrongColumn commitments)),
    ("verify_data_column_sidecar_kzg_proofs__invalid_wrong_commitment",
      !(← proofs sidecar (← edit commitments (firstIsSecond pointBytes)))),
    ("verify_data_column_sidecar_kzg_proofs__invalid_wrong_proof",
      !(← proofs wrongProof commitments))]

/-- The subnets of the first 128 columns are distinct, and column 128 has the subnet of column 0. -/
def subnetTest (config : Consensus.Config) : String × Bool :=
  let subnet (column : Nat) : Option UInt64 :=
    (Consensus.computeSubnetForDataColumnSidecar config column.toUInt64).toOption
  let subnets := (List.range DATA_COLUMN_SIDECAR_SUBNET_COUNT).map subnet
  ("compute_subnet_for_data_column_sidecar",
    subnets.all (·.isSome) && subnets.eraseDups.length == subnets.length &&
      subnet DATA_COLUMN_SIDECAR_SUBNET_COUNT == subnet 0)

/-- The ten tests of `get_validators_custody_requirement`.

Each sets the balances that it reads, so any state with more than ten validators serves. -/
def custodyTests (preset : Consensus.Preset) (config : Consensus.Config)
    (case : System.FilePath) : IO (List (String × Bool)) := do
  let state ← objectOf (Consensus.BeaconState preset .pq) case "state"
  let count := state.validators.data.size
  -- With more than 1,024 validators, the low balance of all of them would fall below zero.
  unless 10 < count && count ≤ 1024 do
    throw (IO.userError s!"the state has {count} validators")
  let withBalance (indices : List Nat) (balance : UInt64) : Consensus.BeaconState preset .pq :=
    indices.foldl (init := state) fun state index =>
      if h : index < state.validators.data.size then
        let validator := { state.validators.data[index] with effectiveBalance := balance }
        { state with validators := state.validators.set index validator h }
      else state
  let requirement (state : Consensus.BeaconState preset .pq) (indices : List Nat) :
      Option UInt64 :=
    (Consensus.getValidatorsCustodyRequirement config state
      (indices.map (·.toUInt64))).toOption
  let ten := List.range 10
  let all := List.range count
  let tenFull := withBalance ten BALANCE_PER_ADDITIONAL_CUSTODY_GROUP
  -- Balances whose sum is worth more than 128 groups.
  let high (indices : List Nat) : Option UInt64 :=
    let balance := BALANCE_PER_ADDITIONAL_CUSTODY_GROUP * NUMBER_OF_CUSTODY_GROUPS /
      indices.length.toUInt64 + BALANCE_PER_ADDITIONAL_CUSTODY_GROUP + 1
    requirement (withBalance indices balance) indices
  -- Balances whose sum is worth less than 8 groups.
  let low (indices : List Nat) : Option UInt64 :=
    let balance := VALIDATOR_CUSTODY_REQUIREMENT * NUMBER_OF_CUSTODY_GROUPS /
      indices.length.toUInt64 - 1
    requirement (withBalance indices balance) indices
  let least := some VALIDATOR_CUSTODY_REQUIREMENT
  let most := some NUMBER_OF_CUSTODY_GROUPS
  let name (test : String) : String := s!"get_validators_custody_requirement__{test}"
  return [
    (name "zero_validators", requirement state [] == least),
    (name "single_validator",
      requirement (withBalance [0] BALANCE_PER_ADDITIONAL_CUSTODY_GROUP) [0] == least),
    -- Ten balances are worth one group each: `min(max(10, 8), 128) = 10`.
    (name "multiple_validators", requirement tenFull ten == some 10),
    -- The first index past the registry adds no balance.
    (name "unknown_validator_index",
      requirement tenFull (ten ++ [count]) == some 10 && requirement tenFull ten == some 10),
    (name "maximum_one_validator", high [0] == most),
    (name "maximum_ten_validators", high ten == most),
    (name "maximum_all_validators", high all == most),
    (name "minimum_one_validator", low [0] == least),
    (name "minimum_ten_validators", low ten == least),
    (name "minimum_all_validators", low all == least)]

/-- The 21 tests on each preset.

Inputs that do not read count as one case that disagrees. -/
def family (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (presetName, preset, config) in [
      ("minimal", Consensus.Preset.minimal, Consensus.Config.minimal),
      ("mainnet", Consensus.Preset.mainnet, Consensus.Config.mainnet)] do
    let case := root / "tests/consensus/pq/data_columns" / presetName /
      "gossip_data_column_sidecar__valid"
    let tests ← try
        let sidecar ← sidecarTests preset config case
        let custody ← custodyTests preset config case
        pure (sidecar ++ [subnetTest config] ++ custody)
      catch error => pure [(toString error, false)]
    for (name, agrees) in tests do
      tally := tally.add s!"{presetName}/{name}" agrees
  return tally

end KnownAnswers.FuluNetworking
