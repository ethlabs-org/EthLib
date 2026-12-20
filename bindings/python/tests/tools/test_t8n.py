"""The `ethlib-t8n` command on blockchain tests of the release archive of execution-specs."""

import json
from pathlib import Path
from typing import Any

import pytest

from ethlib.execution import trie
from ethlib.execution.tools.t8n import main
from ethlib.serialization import rlp

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"
BLOCKCHAIN = "fixtures/blockchain_tests"
FIXTURE = f"{BLOCKCHAIN}/for_prague/cancun/eip1153_tstore/basic_tload/basic_tload_works.json"
LOGS = f"{BLOCKCHAIN}/for_prague/ported_static/stLogTests/log1_caller/log1_caller.json"
BERLIN = (
    f"{BLOCKCHAIN}/for_berlin/berlin/eip2930_access_list/acl/account_storage_warm_cold_state.json"
)

pytestmark = pytest.mark.archive(ARCHIVE, FIXTURE, LOGS, BERLIN)


def run(
    tmp_path: Path, alloc: Any, env: Any, txs: Any, *extra: str, fork: str = "Prague"
) -> tuple[int, dict[str, Any], dict[str, Any]]:
    """Run t8n on the three inputs; give its exit code, its result and its alloc."""
    inputs = {"alloc": alloc, "env": env, "txs": txs}
    for name, value in inputs.items():
        (tmp_path / f"{name}.json").write_text(json.dumps(value))
    out = tmp_path / "out"
    args = ["--state.fork", fork, "--output.basedir", str(out), *extra]
    args += [arg for name in inputs for arg in (f"--input.{name}", str(tmp_path / f"{name}.json"))]
    code = main(args)
    if code != 0:
        return code, {}, {}
    return (
        code,
        json.loads((out / "result.json").read_text()),
        json.loads((out / "alloc.json").read_text()),
    )


def block_env(header: dict[str, Any], withdrawals: list[Any]) -> dict[str, Any]:
    """The fields of the environment of a block that `fill` sends besides those of its parent."""
    env = {
        "currentCoinbase": header["coinbase"],
        "currentGasLimit": header["gasLimit"],
        "currentNumber": header["number"],
        "currentTimestamp": header["timestamp"],
        "currentRandom": header["mixHash"],
        "withdrawals": withdrawals,
        "blockHashes": {"0": header["parentHash"]},
    }
    if "parentBeaconBlockRoot" in header:
        env["parentBeaconBlockRoot"] = header["parentBeaconBlockRoot"]
    return env


def parent_env(test: dict[str, Any]) -> dict[str, Any]:
    """The environment of block 1 from the fields of its parent alone, as `fill` sends it."""
    (block,) = test["blocks"]
    parent = test["genesisBlockHeader"]
    env = block_env(block["blockHeader"], block.get("withdrawals", []))
    env |= {
        "parentDifficulty": parent["difficulty"],
        "parentTimestamp": parent["timestamp"],
        "parentUncleHash": parent["uncleHash"],
        "parentGasUsed": parent["gasUsed"],
        "parentGasLimit": parent["gasLimit"],
    }
    for name, field in [
        ("baseFeePerGas", "parentBaseFee"),
        ("blobGasUsed", "parentBlobGasUsed"),
        ("excessBlobGas", "parentExcessBlobGas"),
    ]:
        if name in parent:
            env[field] = parent[name]
    if int(parent["difficulty"], 16) != 0:
        # Before Paris, the mix hash is the proof of work, not a RANDAO value.
        del env["currentRandom"]
    return env


def load(archive: Path, path: str) -> dict[str, Any]:
    (test, *_) = json.loads((archive / path).read_text()).values()
    return test


@pytest.fixture
def test_case(archive) -> dict[str, Any]:
    return load(archive, FIXTURE)


def current_env(test: dict[str, Any]) -> dict[str, Any]:
    """The environment of block 1 with its current fields."""
    (block,) = test["blocks"]
    header = block["blockHeader"]
    return block_env(header, block["withdrawals"]) | {
        "currentDifficulty": header["difficulty"],
        "currentBaseFee": header["baseFeePerGas"],
        "currentExcessBlobGas": header["excessBlobGas"],
    }


def test_reaches_the_header_from_its_parent(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    header = block["blockHeader"]
    # The parent fields alone, as `fill` sends them: t8n derives the base fee and the blob excess.
    code, result, _ = run(tmp_path, test_case["pre"], parent_env(test_case), block["transactions"])
    assert code == 0
    assert result["stateRoot"] == header["stateRoot"]
    assert result["txRoot"] == header["transactionsTrie"]
    assert result["receiptsRoot"] == header["receiptTrie"]
    assert int(result["currentBaseFee"], 16) == int(header["baseFeePerGas"], 16)
    assert result["rejected"] == []


def test_rejects_and_goes_on(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    # The copy of the transaction needs more gas than the block has left, so the block rejects it.
    code, result, _ = run(
        tmp_path, test_case["pre"], current_env(test_case), block["transactions"] * 2
    )
    assert code == 0
    assert [r["index"] for r in result["rejected"]] == [1]
    assert result["stateRoot"] == block["blockHeader"]["stateRoot"]
    assert len(result["receipts"]) == 1


def test_reward_minus_one_gives_the_genesis_root(test_case, tmp_path) -> None:
    genesis = test_case["genesisBlockHeader"]
    env = {
        "currentCoinbase": genesis["coinbase"],
        "currentGasLimit": genesis["gasLimit"],
        "currentNumber": genesis["number"],
        "currentTimestamp": genesis["timestamp"],
    }
    code, result, _ = run(tmp_path, test_case["pre"], env, [], "--state.reward", "-1")
    assert code == 0
    assert result["stateRoot"] == genesis["stateRoot"]


def test_reward_minus_one_declines_transactions(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    txs = block["transactions"]
    code, _, _ = run(
        tmp_path, test_case["pre"], current_env(test_case), txs, "--state.reward", "-1"
    )
    assert code == 1


def test_receipt_logs_rebuild_the_receipt(archive, tmp_path) -> None:
    test = load(archive, LOGS)
    (block,) = test["blocks"]
    code, result, _ = run(tmp_path, test["pre"], parent_env(test), block["transactions"])
    assert code == 0
    (receipt,) = result["receipts"]
    assert receipt["logs"], "the transaction writes a log"
    # The receipt as the filler rebuilds it from the JSON: status, gas, Bloom filter and logs.
    logs = [
        [
            bytes.fromhex(log["address"][2:]),
            [bytes.fromhex(t[2:]) for t in log["topics"]],
            bytes.fromhex(log["data"][2:]),
        ]
        for log in receipt["logs"]
    ]
    status = b"\x01" if receipt["status"] == "0x1" else b""
    gas = int(receipt["cumulativeGasUsed"], 16)
    encoded = rlp.encode(
        [
            status,
            gas.to_bytes((gas.bit_length() + 7) // 8, "big"),
            bytes.fromhex(receipt["logsBloom"][2:]),
            logs,
        ]
    )
    (expected,) = block["receipts"]
    assert "0x" + encoded.hex() == expected["rlp"]
    assert "0x" + trie.root([(rlp.encode(b""), encoded)]).hex() == result["receiptsRoot"]
    assert result["receiptsRoot"] == block["blockHeader"]["receiptTrie"]


def test_reward_of_the_fork_and_no_other(archive, tmp_path) -> None:
    test = load(archive, BERLIN)
    (block,) = test["blocks"]
    env, txs = parent_env(test), block["transactions"]
    # Berlin pays 2 ether to the beneficiary, in decimal or hex.
    for reward in ["2000000000000000000", "0x1bc16d674ec80000"]:
        code, result, _ = run(
            tmp_path, test["pre"], env, txs, "--state.reward", reward, fork="Berlin"
        )
        assert code == 0
        assert result["stateRoot"] == block["blockHeader"]["stateRoot"]
    for reward in ["0", "1", "two"]:
        code, _, _ = run(tmp_path, test["pre"], env, txs, "--state.reward", reward, fork="Berlin")
        assert code == 1


@pytest.mark.parametrize(
    ("change", "accepted", "fork"),
    [
        ({"ommers": [{"delta": 1, "address": "0x" + "11" * 20}]}, False, "Prague"),
        # Shanghai has no blob base fee, so the widest excess runs without its long computation.
        ({"currentExcessBlobGas": hex(2**64 - 1)}, True, "Shanghai"),
        ({"currentExcessBlobGas": hex(2**64)}, False, "Shanghai"),
        # At Prague an excess near 2^64 makes the blob base fee take about 10^12 steps.
        ({"currentExcessBlobGas": hex(2**32)}, True, "Prague"),
        ({"currentExcessBlobGas": hex(2**64)}, False, "Prague"),
        # The derived excess, the parent's excess less the target, is at least 2^64.
        ({"parentExcessBlobGas": hex(2**64 + 2**20), "parentBlobGasUsed": "0x0"}, False, "Prague"),
        ({"currentTimestamp": hex(2**256 - 1)}, True, "Prague"),
        ({"currentTimestamp": hex(2**256)}, False, "Prague"),
        ({"slotNumber": hex(2**64 - 1)}, True, "Prague"),
        ({"slotNumber": hex(2**64)}, False, "Prague"),
    ],
)
def test_environment_bounds(test_case, tmp_path, change, accepted, fork) -> None:
    (block,) = test_case["blocks"]
    env = current_env(test_case) | change
    code, _, _ = run(tmp_path, test_case["pre"], env, block["transactions"], fork=fork)
    assert code == (0 if accepted else 1)


@pytest.mark.parametrize(("chain_id", "accepted"), [("1", True), ("0x1", True), ("one", False)])
def test_chain_id_is_a_quantity(test_case, tmp_path, chain_id, accepted) -> None:
    (block,) = test_case["blocks"]
    env = current_env(test_case)
    code, _, _ = run(
        tmp_path, test_case["pre"], env, block["transactions"], "--state.chainid", chain_id
    )
    assert code == (0 if accepted else 1)


def test_mixed_fees_are_declined(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    (tx,) = block["transactions"]
    mixed = tx | {"maxFeePerGas": "0x0a"}
    code, _, _ = run(tmp_path, test_case["pre"], current_env(test_case), [mixed])
    assert code == 1


def test_amsterdam_is_declined(test_case, tmp_path) -> None:
    code, _, _ = run(tmp_path, test_case["pre"], current_env(test_case), [], fork="Amsterdam")
    assert code == 1


def test_randao_falls_back_to_the_parent_difficulty(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    (tx,) = block["transactions"]
    # The callee stores PREVRANDAO at slot 0: PREVRANDAO, PUSH0, SSTORE, STOP.
    alloc = dict(test_case["pre"])
    alloc[tx["to"]] = alloc[tx["to"]] | {"code": "0x445f5500"}
    env = current_env(test_case)
    del env["currentRandom"], env["currentDifficulty"]
    env["parentDifficulty"] = "0x1234"
    code, _, post = run(tmp_path, alloc, env, [tx])
    assert code == 0
    assert int(post[tx["to"]]["storage"]["0x" + "00" * 32], 16) == 0x1234
