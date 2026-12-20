"""The `t8n` command on block 1 of a blockchain test of the release archive of execution-specs."""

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


def run(archive: Path, tmp_path: Path, repeat: int) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run t8n on block 1 with its transactions `repeat` times; give the result and the header."""
    (test,) = json.loads((archive / FIXTURE).read_text()).values()
    (block,) = test["blocks"]
    header = block["blockHeader"]
    # The environment of block 1, with the hash of block 0 as the hash before it.
    env = {
        "currentCoinbase": header["coinbase"],
        "currentGasLimit": header["gasLimit"],
        "currentNumber": header["number"],
        "currentTimestamp": header["timestamp"],
        "currentDifficulty": header["difficulty"],
        "currentRandom": header["mixHash"],
        "currentBaseFee": header["baseFeePerGas"],
        "currentExcessBlobGas": header["excessBlobGas"],
        "parentBeaconBlockRoot": header["parentBeaconBlockRoot"],
        "withdrawals": block["withdrawals"],
        "blockHashes": {"0": header["parentHash"]},
    }
    inputs = {"alloc": test["pre"], "env": env, "txs": block["transactions"] * repeat}
    for name, value in inputs.items():
        (tmp_path / f"{name}.json").write_text(json.dumps(value))
    args = ["--state.fork", "Prague", "--output.basedir", str(tmp_path / "out")]
    args += [arg for name in inputs for arg in (f"--input.{name}", str(tmp_path / f"{name}.json"))]
    assert main(args) == 0
    return json.loads((tmp_path / "out" / "result.json").read_text()), header


def test_reaches_the_header(archive, tmp_path) -> None:
    result, header = run(archive, tmp_path, 1)
    assert result["stateRoot"] == header["stateRoot"]
    assert result["txRoot"] == header["transactionsTrie"]
    assert result["receiptsRoot"] == header["receiptTrie"]
    assert result["rejected"] == []


def test_rejects_and_goes_on(archive, tmp_path) -> None:
    # The copy of the transaction needs more gas than the block has left, so the block rejects it.
    result, header = run(archive, tmp_path, 2)
    assert [r["index"] for r in result["rejected"]] == [1]
    assert result["stateRoot"] == header["stateRoot"]
    assert len(result["receipts"]) == 1
