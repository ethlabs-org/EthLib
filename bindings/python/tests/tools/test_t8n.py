"""The `ethlib-t8n` command on a blockchain test of the release archive of execution-specs."""

import json
from pathlib import Path
from typing import Any

import pytest

from ethlib.execution.tools.t8n import main

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"
FIXTURE = (
    "fixtures/blockchain_tests/for_prague/cancun/eip1153_tstore/basic_tload/basic_tload_works.json"
)

pytestmark = pytest.mark.archive(ARCHIVE, FIXTURE)


def run(tmp_path: Path, alloc: Any, env: Any, txs: Any, *extra: str) -> dict[str, Any]:
    """Run t8n at Prague on the three inputs, and give its result."""
    inputs = {"alloc": alloc, "env": env, "txs": txs}
    for name, value in inputs.items():
        (tmp_path / f"{name}.json").write_text(json.dumps(value))
    args = ["--state.fork", "Prague", "--output.basedir", str(tmp_path / "out"), *extra]
    args += [arg for name in inputs for arg in (f"--input.{name}", str(tmp_path / f"{name}.json"))]
    assert main(args) == 0
    return json.loads((tmp_path / "out" / "result.json").read_text())


def block_env(header: dict[str, Any], withdrawals: list[Any]) -> dict[str, Any]:
    """The fields of the environment of a block that `fill` sends besides those of its parent."""
    return {
        "currentCoinbase": header["coinbase"],
        "currentGasLimit": header["gasLimit"],
        "currentNumber": header["number"],
        "currentTimestamp": header["timestamp"],
        "currentRandom": header["mixHash"],
        "parentBeaconBlockRoot": header["parentBeaconBlockRoot"],
        "withdrawals": withdrawals,
        "blockHashes": {"0": header["parentHash"]},
    }


@pytest.fixture
def test_case(archive) -> dict[str, Any]:
    (test,) = json.loads((archive / FIXTURE).read_text()).values()
    return test


def test_reaches_the_header_from_its_parent(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    header, parent = block["blockHeader"], test_case["genesisBlockHeader"]
    # The parent fields alone, as `fill` sends them: t8n derives the base fee and the blob excess.
    env = block_env(header, block["withdrawals"]) | {
        "parentDifficulty": parent["difficulty"],
        "parentTimestamp": parent["timestamp"],
        "parentUncleHash": parent["uncleHash"],
        "parentGasUsed": parent["gasUsed"],
        "parentGasLimit": parent["gasLimit"],
        "parentBaseFee": parent["baseFeePerGas"],
        "parentBlobGasUsed": parent["blobGasUsed"],
        "parentExcessBlobGas": parent["excessBlobGas"],
    }
    result = run(tmp_path, test_case["pre"], env, block["transactions"])
    assert result["stateRoot"] == header["stateRoot"]
    assert result["txRoot"] == header["transactionsTrie"]
    assert result["receiptsRoot"] == header["receiptTrie"]
    assert int(result["currentBaseFee"], 16) == int(header["baseFeePerGas"], 16)
    assert result["rejected"] == []


def test_rejects_and_goes_on(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    header = block["blockHeader"]
    env = block_env(header, block["withdrawals"]) | {
        "currentDifficulty": header["difficulty"],
        "currentBaseFee": header["baseFeePerGas"],
        "currentExcessBlobGas": header["excessBlobGas"],
    }
    # The copy of the transaction needs more gas than the block has left, so the block rejects it.
    result = run(tmp_path, test_case["pre"], env, block["transactions"] * 2)
    assert [r["index"] for r in result["rejected"]] == [1]
    assert result["stateRoot"] == header["stateRoot"]
    assert len(result["receipts"]) == 1


def test_reward_minus_one_gives_the_genesis_root(test_case, tmp_path) -> None:
    genesis = test_case["genesisBlockHeader"]
    env = {
        "currentCoinbase": genesis["coinbase"],
        "currentGasLimit": genesis["gasLimit"],
        "currentNumber": genesis["number"],
        "currentTimestamp": genesis["timestamp"],
    }
    result = run(tmp_path, test_case["pre"], env, [], "--state.reward", "-1")
    assert result["stateRoot"] == genesis["stateRoot"]
