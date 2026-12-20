module

public import EthLib.Base.ChainConfig.Networks
public import EthLib.Execution.Exports.Errors
public import EthLib.Execution.Exports.StateTest
public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Blocks.Validity

/-!
# `Exports.T8n`

The C-ABI export of a transition tool: the body of a block, run on a state, from three JSON files.

Source: the interface of evmone's `t8n` at [v0.15.0][t8n] and its [readers][loader].

[t8n]: https://github.com/ethereum/evmone/blob/v0.15.0/test/t8n/t8n.cpp
[loader]: https://github.com/ethereum/evmone/blob/v0.15.0/test/statetest/statetest_loader.cpp
-/

@[expose] public section

namespace EthLib.Execution.Transactions.Exports

open Lean (Json)
open EthLib.Exports (Result PyValue pyExport rejectArgument)
open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Serialization.JsonRpc (dataJson quantityJson)
open EthLib.Execution.Blocks
open EthLib.Execution.Blocks.Exports (blockErrorMessage)
open EthLib.Execution.Blocks.GenesisFile (Error readNat readBounded readWord readBytes readFixed
  readPadded readAlloc optional required)

/-- A withdrawal of the environment: its index, validator index, address and amount in Gwei. -/
def readWithdrawal (j : Json) : Except Error Withdrawal := do
  let u64 (field : String) : Except Error UInt64 := do
    return (← readBounded s!"withdrawals.{field}" 64 (← required j field)).toUInt64
  return { index := ← u64 "index", validatorIndex := ← u64 "validatorIndex"
           address := ← readFixed "withdrawals.address" 20 (← required j "address")
           amount := ← u64 "amount" }

/-- The block of a t8n run from its environment, and the hashes of the 256 blocks before it.

The header holds the fields that the body reads, and 0 in those that the body gives.

As in evmone, the base fee, the excess blob gas and the difficulty may come from the parent. -/
def readT8nBlock (fork : Fork) (env : Json) :
    Except Error (Block fork Transaction × List Hash32) := do
  let number (field : String) : Except Error Nat := do readNat field (← required env field)
  let numberOr0 (field : String) : Except Error Nat :=
    (optional env field).elim (pure 0) (readNat field)
  let blockNumber ← number "currentNumber"
  -- `blockHashes` maps the number of a block, as a decimal string, to its hash.
  let known ← match optional env "blockHashes" with
    | none => pure []
    | some (.obj hashes) => hashes.toList.mapM fun (key, hash) => do
      return (← readNat "blockHashes" (.str key), ← readFixed s!"blockHashes.{key}" 32 hash)
    | some _ => throw (.notObject "blockHashes")
  let hashOf (n : Nat) : Hash32 := (known.lookup n).getD 0
  let first := blockNumber - min blockNumber 256
  let timestamp ← number "currentTimestamp"
  -- evmone derives a difficulty of 0 from the parent; from Paris that gives 0 again.
  let difficulty ← match ← numberOr0 "currentDifficulty" with
    | 0 => do
      let ommers ← (optional env "parentUncleHash").elim (pure false) fun j => do
        pure ((← readFixed "parentUncleHash" 32 j) != EMPTY_OMMER_HASH)
      pure (blockDifficulty fork blockNumber timestamp (← numberOr0 "parentTimestamp")
        (← numberOr0 "parentDifficulty") ommers)
    | given => pure given
  -- Without `currentRandom`, evmone takes the difficulty as the RANDAO value.
  let random ← (optional env "currentRandom").elim (pure (ByteOrder.toBE 32 difficulty))
    (readPadded "currentRandom" 32)
  -- Without `currentBaseFee`, the base fee follows from the parent's, as EIP-1559 sets it.
  let baseFee ← match optional env "currentBaseFee", optional env "parentBaseFee" with
    | some j, _ => readNat "currentBaseFee" j
    | none, some j => do
      pure (Fees.BaseFee.calculateBaseFeePerGas (← number "parentGasLimit")
        (← number "parentGasUsed") (← readNat "parentBaseFee" j))
    | none, none => pure 0
  -- The parent's blob fields take precedence over `currentExcessBlobGas`, as in evmone.
  let excessBlobGas ← match optional env "parentExcessBlobGas" with
    | some j =>
      if h : .dencun ≤ fork then do
        pure (Fees.BlobBaseFee.calcExcessBlobGas fork (Fees.BlobBaseFee.blobSchedule fork h)
          (← readNat "parentExcessBlobGas" j) (← number "parentBlobGasUsed")
          (← numberOr0 "parentBaseFee"))
      else pure 0
    | none => numberOr0 "currentExcessBlobGas"
  let beaconRoot ← (optional env "parentBeaconBlockRoot").elim (pure 0)
    (readFixed "parentBeaconBlockRoot" 32)
  let slotNumber ← numberOr0 "slotNumber"
  let withdrawals ← (optional env "withdrawals").elim (pure [])
    (readList "withdrawals" readWithdrawal)
  let header : Header fork :=
    { parentHash := hashOf (blockNumber - 1), ommersHash := 0
      coinbase := ← readFixed "currentCoinbase" 20 (← required env "currentCoinbase")
      stateRoot := 0, transactionsRoot := 0, receiptRoot := 0, bloom := 0, difficulty
      number := blockNumber, gasLimit := ← number "currentGasLimit", gasUsed := 0
      timestamp := BitVec.ofNat 256 timestamp, extraData := .empty
      prevRandao := random, nonce := 0, baseFeePerGas := fun _ => baseFee
      withdrawalsRoot := fun _ => 0, blobGasUsed := fun _ => 0
      excessBlobGas := fun _ => excessBlobGas.toUInt64, parentBeaconBlockRoot := fun _ => beaconRoot
      requestsHash := fun _ => 0, blockAccessListHash := fun _ => 0
      slotNumber := fun _ => slotNumber.toUInt64 }
  return ({ header, transactions := [], ommers := [], withdrawals := fun _ => withdrawals },
    (List.range (blockNumber - first)).map fun i => hashOf (first + i))

/-- The hash of a transaction as hex, for a receipt or a rejection. -/
def transactionHashText (tx : Transaction) : Except String String :=
  (hexString ·.toList) <$> (transactionHash tx).mapError rlpMessage

/-- A transaction that may not enter the block: its index in the input, its hash and its error. -/
abbrev Rejected := Nat × String × String

/-- Run the transactions of `block` that may enter it, from the block state `start`.

A transaction that may not enter is rejected, and the block goes on, as evmone's t8n does.

It gives each transaction that entered with its index in the input, and those rejected. -/
def admitTransactions {fork : Fork} (env : Evm.BlockEnvironment fork)
    (block : Block fork Transaction) (start : State.BlockState) (txs : List Transaction) :
    Except String (List (Nat × Transaction) × List Rejected) := do
  -- The system calls at the start of the block run before the transactions, as in the body.
  let body ← (startSystemCalls env block.header.parentHash (.init start)).mapError abortMessage
  let empty : BodyOutput fork :=
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }
  let (_, ran, rejected) ← txs.zipIdx.foldlM (init := (empty, [], []))
    fun (before, ran, rejected) (tx, index) => do
      -- The transaction runs at the next position of the block, after those that entered.
      match applyTransaction env ran.length before tx with
      | .ok after => pure (after, ran ++ [(index, tx)], rejected)
      | .error (.invalidTransaction _ e) =>
        pure (before, ran, rejected ++ [(index, ← transactionHashText tx, inclusionMessage e)])
      | .error e => throw (blockErrorMessage e)
  return (ran, rejected)

/-- The result of a t8n run in the fields of evmone's `result.json`.

Each field of a fork is there from that fork on. -/
def t8nResultJson {fork : Fork} (block : Block fork Transaction) (output : BlockOutput fork)
    (ran : List (Nat × Transaction)) (rejected : List Rejected) : Except String Json := do
  let roots ← (outputRoots block.transactions block.withdrawals output
    output.block.applyChanges).mapError blockErrorMessage
  let logs ← (encode (Codec.toItem output.logs)).mapError rlpMessage
  let hash (h : Hash32) := dataJson h.toList
  -- Each receipt gives the gas of its transaction as the step of the cumulative gas.
  let (_, receipts) ← (ran.zip output.receipts).foldlM (init := (0, []))
    fun (used, receipts) ((index, tx), (_, receipt)) => do
      let outcome := match receipt.outcome with
        | .status _ succeeded => ("status", quantityJson (if succeeded then 1 else 0))
        | .postState _ root => ("root", hash root)
      let receiptJson := Json.mkObj [("transactionHash", .str (← transactionHashText tx)),
        ("gasUsed", quantityJson (receipt.cumulativeGasUsed - used)),
        ("cumulativeGasUsed", quantityJson receipt.cumulativeGasUsed),
        ("logsBloom", dataJson receipt.bloom.toList), outcome,
        ("transactionIndex", quantityJson index)]
      pure (receipt.cumulativeGasUsed, receipts ++ [receiptJson])
  let since (first : Fork) (fields : first ≤ fork → List (String × Json)) :=
    if h : first ≤ fork then fields h else []
  return Json.mkObj ([("stateRoot", hash roots.stateRoot), ("txRoot", hash roots.transactionsRoot),
    ("receiptsRoot", hash roots.receiptRoot),
    ("logsHash", hash (Cryptography.Hash.Keccak.keccak256 logs)),
    ("logsBloom", dataJson (logsBloom output.logs).toList), ("receipts", .arr receipts.toArray),
    ("rejected", .arr (rejected.toArray.map fun (index, txHash, error) =>
      Json.mkObj [("index", (index : Json)), ("hash", .str txHash), ("error", .str error)])),
    ("currentDifficulty", quantityJson block.header.difficulty),
    ("gasUsed", quantityJson output.gas.gasUsed)] ++
    since .london (fun h => [("currentBaseFee", quantityJson (block.header.baseFeePerGas h))]) ++
    since .shapella (fun _ => [("withdrawalsRoot", hash (roots.withdrawalsRoot.getD 0))]) ++
    since .dencun (fun h => [("blobGasUsed", quantityJson output.gas.blob),
      ("currentExcessBlobGas", quantityJson (block.header.excessBlobGas h).toNat)]) ++
    -- Only a request list with data after its type byte is written.
    since .pectra fun _ => [("requests", .arr ((output.requests.filter (1 < ·.size)).toArray.map
        fun r => dataJson r.toList)),
      ("requestsHash", hash (requestsHash output.requests))])

/-- A state in the form of a t8n `alloc.json`: each account by address, with its fields.

The code and the storage are there only when they are not empty. -/
def allocJson (state : State.State) : Except String Json := do
  let accounts ← state.accounts.toList.mapM fun (address, account) => do
    let (_, nonce, balance, code, storage) ←
      (stateEntry state address account).mapError fun e => s!"state: {repr e}"
    -- A slot that holds 0 is no entry of the storage.
    let storage := storage.filter (·.2 != 0)
    return (hexString address.toList, Json.mkObj ([("nonce", quantityJson nonce),
      ("balance", quantityJson balance.toNat)] ++
      (if code.isEmpty then [] else [("code", dataJson code.toList)]) ++
      (if storage.isEmpty then [] else [("storage", Json.mkObj (storage.map fun (key, word) =>
        (hexString key.toList, dataJson (ByteOrder.toBE 32 word.toNat).toList)))])))
  return Json.mkObj accounts

/-- Run a t8n: the alloc, environment and transactions files, given as texts, at a network.

It gives the texts of `result.json` and `alloc.json`, then the RLP of the transactions that ran.

With `preStateOnly`, as for a reward of -1, nothing runs, and the result is the state given. -/
def t8nOf (args : String × UInt64 × String × String × String × Bool) :
    Result (String × String × String) := do
  let (network, chainId, allocText, envText, txsText, preStateOnly) := args
  let some fork := forkOfNetwork network | rejectArgument none s!"unsupported fork {network}"
  let json (what text : String) : Except String Json :=
    (Base.Json.ofText text).mapError fun e => s!"{what} is not JSON: {e}"
  let run : Except String (String × String × String) := do
    let pre ← readMessage (readAlloc (← json "alloc" allocText))
    let (block, hashes) ← readMessage (readT8nBlock fork (← json "env" envText))
    let txs ← readMessage (readList "txs" readT8nTransaction (← json "txs" txsText))
    -- The chain holds the one fork from its start, with the deposit contract of Mainnet.
    let config : ChainConfig :=
      { chainId, activations := [(fork, .block 0)]
        depositContractAddress := ChainConfig.mainnet.depositContractAddress }
    let env := blockEnvironment config hashes block.header
    let start : State.BlockState :=
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
        storageClears := ∅ }
    -- evmone's reward of -1 asks for the root of the state given, so no step runs.
    let (ran, rejected) ← if preStateOnly then pure ([], [])
      else admitTransactions env block start txs
    let block := { block with transactions := ran.map (·.2) }
    let output ← if preStateOnly then
        pure { body := .init start, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
               transactionResults := [], requests := [], accessListHash := none }
      else (applyBody config env block start).mapError blockErrorMessage
    let body ← (encode (.list (← (block.transactions.mapM bodyItem).mapError rlpMessage))).mapError
      rlpMessage
    return (Base.Json.toText (← t8nResultJson block output ran rejected),
      Base.Json.toText (← allocJson output.block.applyChanges), hexString body.toList)
  match run with
  | .ok texts => pure texts
  | .error reason => rejectArgument none reason

/-- Run a t8n: the alloc, environment and transactions files, given as texts, at a network.

It gives the texts of `result.json` and `alloc.json`, then the RLP of the transactions that ran.

A transaction that may not enter the block is listed in `rejected`, and the block goes on.

The last argument asks for the result of the state given alone, with no step run. -/
@[export eth_t8n]
def t8nExport (args : PyValue) : Result PyValue :=
  pyExport t8nOf args

end EthLib.Execution.Transactions.Exports
