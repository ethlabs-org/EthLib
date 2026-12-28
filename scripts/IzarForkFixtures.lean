module

public import EthLib.Consensus.Containers.State
public import EthLib.Networking.Snappy.Block

/-!
# Izar fork fixtures for the direct upgrade (consensus-specs PR 6050)

A fork case holds a Heze state, `pre.ssz_snappy`, and the Izar state that `upgrade_to_izar` makes of it, `post.ssz_snappy`.

This reader compares the fields by name and checks the native state layout against the pin.

The shape of each field is the one of EthLib's PQ state, the type the upgrade produces.

The layout around them is the one of the specification:

```text
    width 50, gaps 8, 9, 10, 22, 23, 28, 46, 47: 42 fields
    ... | ptc_window: 45 | gap: 46 | gap: 47 | attesting_sets: 48 | core_entry_balance: 49
```

-/

@[expose] public section

open EthLib

namespace IzarForkFixtures

/-- The fields of the Izar `BeaconState`, in order (izar/beacon-chain.md `BeaconState`, 1880af939). -/
def fieldNames : List String :=
  ["genesis_time", "genesis_validators_root", "slot", "fork", "latest_block_header",
    "block_roots", "state_roots", "historical_roots", "validators", "balances", "randao_mixes",
    "slashings", "previous_epoch_participation", "current_epoch_participation",
    "justification_bits", "previous_justified_checkpoint", "current_justified_checkpoint",
    "finalized_checkpoint", "inactivity_scores", "latest_block_hash", "next_withdrawal_index",
    "next_withdrawal_validator_index", "historical_summaries", "deposit_balance_to_consume",
    "exit_balance_to_consume", "earliest_exit_epoch", "consolidation_balance_to_consume",
    "earliest_consolidation_epoch", "pending_deposits", "pending_partial_withdrawals",
    "pending_consolidations", "proposer_lookahead", "builders", "next_withdrawal_builder_index",
    "execution_payload_availability", "builder_pending_payments", "builder_pending_withdrawals",
    "latest_execution_payload_bid", "payload_expected_withdrawals", "ptc_window",
    "attesting_sets", "core_entry_balance"]

/-- `active_fields(width=50, gaps=(8, 9, 10, 22, 23, 28, 46, 47))`. -/
def activeFields : List Bool :=
  (List.range 50).map fun i => !([8, 9, 10, 22, 23, 28, 46, 47].contains i)

/-- Reject any difference in field names, order or active positions before comparing the roots. -/
def stateDesc : Except String Serialization.Ssz.Desc :=
  match Serialization.Ssz.SszType.desc (α := Consensus.BeaconState Consensus.Preset.minimal .pq) with
  | .progressiveContainer active names fields => do
    unless names == fieldNames && active == activeFields do
      throw s!"unexpected Izar layout: {names}, {active}"
    return .progressiveContainer active names fields
  | _ => throw "the PQ state is not a progressive container"

/-- One fork case, read and checked for what holds without the upgrade. -/
structure IzarForkCase where
  /-- The directory of the case. -/
  path : System.FilePath
  /-- The Heze state before the upgrade. -/
  pre : Consensus.BeaconState Consensus.Preset.minimal .hegota
  /-- Whether that state encodes back to the bytes it was read from. -/
  preRoundTrip : Bool
  /-- The 42 fields of the Izar state after the upgrade, by name, each as its own SSZ bytes. -/
  post : Array (String × ByteArray)
  /-- The root of the state after the upgrade, as the 1880af939 layout gives it. -/
  postRoot : ByteArray
  /-- The validators of the state after the upgrade, read with the 150-byte layout. -/
  validators : Array Consensus.Validator
  /-- Whether those validators encode back to the bytes of the `validators` field. -/
  validatorsRoundTrip : Bool
  /-- The text of `data.yaml`, when the case has one. -/
  data : Option String

/-- The bytes of an `ssz_snappy` file. -/
def snappyFile (path : System.FilePath) : IO (Except String ByteArray) := do
  unless ← path.pathExists do return .error s!"{path} is missing"
  return match Networking.Snappy.decompress (← IO.FS.readBinFile path) with
    | .ok bytes => .ok bytes
    | .error _ => .error s!"{path} does not decompress"

/-- An SSZ result, with a refusal named after what was read. -/
def ssz {α : Type} (what : String) (result : Except Serialization.Ssz.Err α) : Except String α :=
  match result with
  | .ok a => .ok a
  | .error e => .error s!"{what}: {repr e}"

/-- Read one case and check the two round trips. -/
def readIzarForkCase (path : System.FilePath) : IO (Except String IzarForkCase) := do
  let preBytes ← snappyFile (path / "pre.ssz_snappy")
  let postBytes ← snappyFile (path / "post.ssz_snappy")
  let data ← if ← (path / "data.yaml").pathExists then some <$> IO.FS.readFile (path / "data.yaml")
    else pure none
  return do
    let preBytes ← preBytes
    let postBytes ← postBytes
    -- The Heze state, with the single-record registration store.
    let pre ← ssz "pre" (Serialization.Ssz.SszType.deserialize
      (Consensus.BeaconState Consensus.Preset.minimal .hegota) preBytes)
    let preAgain ← ssz "pre, encoded again" (Serialization.Ssz.SszType.serialize pre)
    -- The Izar state, split into its fields.
    let desc ← stateDesc
    let .progressiveContainer _ _ fieldDescs := desc | throw "unreachable"
    let value ← ssz "post" (Serialization.Ssz.deserialize desc postBytes)
    let .seq values := value | throw "post: not a sequence of fields"
    let postRoot ← ssz "post root" (Serialization.Ssz.hashTreeRoot desc value)
    let post ← ((fieldNames.zip fieldDescs).zip values).toArray.mapM fun ((name, d), v) =>
      return (name, ← ssz s!"post field {name}" (Serialization.Ssz.serialize d v))
    -- The validators, with the 150-byte layout of `Validator.sszPq`.
    let some (_, validatorBytes) := post.find? (·.1 == "validators") | throw "post: no validators"
    let some (.seq validatorValues) := (fieldNames.zip values).lookup "validators"
      | throw "post: validators are not a list"
    let validators ← validatorValues.toArray.mapM fun v =>
      ssz "post validator" (@Serialization.Ssz.SszType.ofValue _ Consensus.Validator.sszPq v)
    let encoded ← validators.mapM fun v =>
      ssz "post validator, encoded again" (@Serialization.Ssz.SszType.encode _ Consensus.Validator.sszPq v)
    let validatorsRoundTrip := encoded.foldl (· ++ ·) ByteArray.empty == validatorBytes
    return { path, pre, preRoundTrip := preAgain == preBytes, post, postRoot, validators,
             validatorsRoundTrip, data }

/-- The names of the fields where the state an upgrade made differs from the case.

`actual` gives the SSZ bytes of a field by its name, or none when the upgrade has no such field. -/
def compareIzarFork (case : IzarForkCase) (actual : String → Option ByteArray) : List String :=
  case.post.toList.filterMap fun (name, expected) =>
    if actual name == some expected then none else some name

/-- The failures of a fork case: each round trip that does not hold, then each field that differs.

A case passes only when the list is empty, so a matching comparison alone never passes it:
the Heze state and the validators must both read back to their own bytes. -/
def checkIzarForkCase (case : IzarForkCase) (actual : String → Option ByteArray) : List String :=
  (if case.preRoundTrip then [] else ["pre round trip"]) ++
  (if case.validatorsRoundTrip then [] else ["validators round trip"]) ++
  compareIzarFork case actual

end IzarForkFixtures
