module

public import EthLib.Base.Json.Document
public import EthLib.Execution.Blocks.GenesisFile
public import EthLib.Execution.Exports.Transactions

/-!
# `Exports.StateTest`

The C-ABI export of a state test runner: each entry of a state test file, run and checked.

A state test gives a state, a block and a transaction, and the root that the state must reach.

The readers of a genesis file read its numbers, bytes and state, and the run export runs it.
-/

@[expose] public section

namespace EthLib.Execution.Transactions.Exports

open Lean (Json)
open EthLib.Exports (Result PyValue pyExport toResult rejectArgument)
open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Blocks.GenesisFile (readNat readBounded readBytes readFixed readPadded
  readAlloc optional required)

/-- The fork of a network as the test fixtures name it, or none for a network that EthLib lacks. -/
def forkOfNetwork : String → Option Fork
  | "Frontier" => some .frontier
  | "Homestead" => some .homestead
  | "EIP150" | "TangerineWhistle" => some .tangerineWhistle
  | "EIP158" | "SpuriousDragon" => some .spuriousDragon
  | "Byzantium" => some .byzantium
  | "Constantinople" => some .constantinople
  | "ConstantinopleFix" | "Petersburg" => some .petersburg
  | "Istanbul" => some .istanbul
  | "Berlin" => some .berlin
  | "London" => some .london
  | "Merge" | "Paris" => some .paris
  | "Shanghai" => some .shapella
  | "Cancun" => some .dencun
  | "Prague" => some .pectra
  | "Osaka" => some .fusaka
  | "BPO1" => some .bpo1
  | "BPO2" => some .bpo2
  | "BPO3" => some .bpo3
  | "BPO4" => some .bpo4
  | "BPO5" => some .bpo5
  | "Amsterdam" => some .glamsterdam
  | _ => none

/-- The hashes of the 256 blocks before block `number`, oldest first, as a state test reads them.

A state test has no chain, so block `n` has the hash of the decimal text of `n`. -/
def stateTestBlockHashes (number : Nat) : List Hash32 :=
  -- The test framework of the execution layer fixes this convention for BLOCKHASH.
  (List.range (min number 256)).map fun i =>
    Cryptography.Hash.Keccak.keccak256 (toString (number - min number 256 + i)).toUTF8

/-- The block of a state test as the ten items that the run export reads.

A field of a later fork that the test leaves out is 0. -/
def stateTestEnvironmentItem (env : Json) : Except Blocks.GenesisFile.Error Item := do
  -- A number that the block must give, or that may be missing and is then 0.
  let number (field : String) : Except Blocks.GenesisFile.Error Nat := do
    readNat s!"env.{field}" (← required env field)
  let numberOr0 (field : String) : Except Blocks.GenesisFile.Error Nat :=
    (optional env field).elim (pure 0) (readNat s!"env.{field}")
  let coinbase ← readFixed "env.currentCoinbase" 20 (← required env "currentCoinbase")
  let random ← (optional env "currentRandom").elim (pure (Vector.replicate 32 0))
    (readPadded "env.currentRandom" 32)
  let blockNumber ← number "currentNumber"
  -- The fields in the order of the run export.
  return .list [Codec.toItem coinbase, Codec.toItem (← number "currentGasLimit"),
    Codec.toItem blockNumber, Codec.toItem (← number "currentTimestamp"),
    Codec.toItem (← number "currentDifficulty"), Codec.toItem (← numberOr0 "currentBaseFee"),
    Codec.toItem random, Codec.toItem (← numberOr0 "currentExcessBlobGas"),
    Codec.toItem (stateTestBlockHashes blockNumber), Codec.toItem (← numberOr0 "slotNumber")]

/-- The message of an error of a reader of a state test. -/
def readMessage {α : Type} (result : Except Blocks.GenesisFile.Error α) : Except String α :=
  result.mapError Blocks.GenesisFile.Error.message

/-- The message of an error of a step of an export. -/
def exportMessage {α : Type} (result : Result α) : Except String α :=
  result.mapError (·.2)

/-- The result of one post entry: its root, whether it passed, its trace lines and its error.

The root is that of the state after the transaction, or of the state before when it fails. -/
structure StateTestEntry where
  /-- The state root that the run reached. -/
  root : Hash32
  /-- Whether the run reached the root and the logs of the entry, or failed as it expects. -/
  pass : Bool
  /-- The lines of EIP-3155 of the run, when the runner traces and the transaction ran. -/
  lines : List String
  /-- Why the entry did not pass, if it did not. -/
  error : Option String

/-- Run one post entry of a state test at `fork`, on the state `pre` and the block `envItem`.

An entry that expects an exception passes exactly when the transaction cannot run. -/
def runStateTestEntry (fork : Fork) (chainId : UInt64) (pre : State.State) (envItem : Item)
    (trace : Bool) (entry : Json) : Except String StateTestEntry := do
  let expected ← readMessage (readFixed "post.hash" 32 (← readMessage (required entry "hash")))
  let tx ← readMessage (readBytes "post.txbytes" (← readMessage (required entry "txbytes")))
  let env ← (ofEnvironmentItem fork chainId envItem).mapError
    fun e => s!"block environment rejected: {rlpMessage e}"
  let preRoot ← exportMessage (State.Exports.rootOf pre)
  let some preRoot := Base.exactBytes? 32 preRoot | throw "a state root is not 32 bytes"
  -- The transaction decodes at the fork, may enter the block, and runs with the logger.
  let run : Except String (TransactionOutput × Rpc.Tracer × Hash32) := do
    let tx ← (decodeTransaction fork tx).mapError message
    exportMessage (traceOn env pre tx)
  match optional entry "expectException", run with
  -- The transaction must not run; the state stays as it was.
  | some _, .error _ => return { root := preRoot, pass := true, lines := [], error := none }
  | some exception, .ok (_, _, root) =>
    return { root, pass := false, lines := []
             error := some s!"expected an exception: {exception.compress}" }
  | none, .error reason =>
    return { root := preRoot, pass := false, lines := [], error := some reason }
  | none, .ok (out, tracer, root) =>
    let logs ← readMessage (readFixed "post.logs" 32 (← readMessage (required entry "logs")))
    let got ← exportMessage (logsHashOf out)
    let lines := if trace then (Rpc.eip3155Lines fork (.ofRun out tracer) root).map objectLine
      else []
    -- The entry passes when the root and the hash of the logs are those that it gives.
    let mismatch (what : String) (got want : Hash32) :=
      s!"post {what} mismatch: got {hexString got.toList}, want {hexString want.toList}"
    if root ≠ expected then
      return { root, pass := false, lines
               error := some (mismatch "state root" root expected) }
    if got ≠ logs then
      return { root, pass := false, lines, error := some (mismatch "logs hash" got logs) }
    return { root, pass := true, lines, error := none }

/-- An entry that could not run, with the reason, and the zero root. -/
def failed (reason : String) : StateTestEntry :=
  { root := Vector.replicate 32 0, pass := false, lines := [], error := some reason }

/-- The line of the result of one post entry, in the fields that state test runners write. -/
def stateTestResultLine (name network : String) (entry : StateTestEntry) : String :=
  objectLine ([("name", .str name), ("pass", .bool entry.pass),
    ("stateRoot", .str (hexString entry.root.toList)), ("fork", .str network)] ++
    (entry.error.map fun e => [("error", Json.str e)]).getD [])

/-- The results of every post entry of one test of a state test file, with its trace lines. -/
def runStateTestCase (trace : Bool) (name : String) (test : Json) :
    Except String (List ((List String × String) × Bool)) := do
  let pre ← readMessage (readAlloc (← readMessage (required test "pre")))
  let envItem ← readMessage (stateTestEnvironmentItem (← readMessage (required test "env")))
  -- The chain is 1 when the test names none.
  let chainId ← match (optional test "config").bind (optional · "chainid") with
    | none => pure 1
    | some j => (·.toUInt64) <$> readMessage (readBounded "config.chainid" 64 j)
  let some (.obj posts) := optional test "post" | throw "post: not a JSON object"
  posts.toList.flatMapM fun (network, entries) => do
    let .arr entries := entries | throw s!"post.{network}: not a JSON array"
    entries.toList.mapM fun entry => do
      -- A network that EthLib lacks is a failed entry, not an error of the file.
      let result ← match forkOfNetwork network with
        | none => pure (failed s!"unsupported fork {network}")
        | some fork =>
          match runStateTestEntry fork chainId pre envItem trace entry with
          | .ok result => pure result
          | .error reason => pure (failed reason)
      return ((result.lines, stateTestResultLine name network result), result.pass)

/-- Run each post entry of each test of a state test file, given as its text.

It returns the lines of EIP-3155 of every run, when `trace` holds, then the results as JSON.
Last, it returns whether every entry passed. -/
def stateTestOf (args : String × Bool) : Result (List String × String × Bool) := do
  let (text, trace) := args
  -- A file that is not JSON, or not an object of tests, is an error of the argument.
  let file ← match Base.Json.ofText text with
    | .ok (.obj tests) => pure tests
    | .ok _ => rejectArgument none "a state test file is not a JSON object"
    | .error e => rejectArgument none s!"a state test file is not JSON: {e}"
  let results ← match file.toList.flatMapM fun (name, test) => runStateTestCase trace name test with
    | .ok results => pure results
    | .error reason => rejectArgument none reason
  return (results.flatMap (·.1.1), "[" ++ ",\n".intercalate (results.map (·.1.2)) ++ "]",
    results.all (·.2))

/-- Run each post entry of each test of a state test file, given as its text.

With `trace`, it gives the lines of EIP-3155 of every run, each ending with its summary.

It gives the result of each entry as a JSON array: its name, pass, state root, fork and error.
Last, it gives whether every entry passed. -/
@[export eth_state_test]
def stateTestExport (args : PyValue) : Result PyValue :=
  pyExport stateTestOf args

end EthLib.Execution.Transactions.Exports
