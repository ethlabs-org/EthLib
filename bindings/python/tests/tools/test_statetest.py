"""The `ethlib-statetest` command on state tests of the release archive of execution-specs."""

import json
from pathlib import Path
from typing import Any

import pytest

from ethlib.execution.tools.statetest import main

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"
STATE = "fixtures/state_tests"
FIXTURE = f"{STATE}/for_amsterdam/cancun/eip1153_tstore/basic_tload/basic_tload_works.json"
REFUSED = (
    f"{STATE}/for_prague/cancun/eip4844_blobs/blob_txs/invalid_tx_max_fee_per_blob_gas_state.json"
)
# The post state root that the fixture gives for its one entry.
ROOT = "0xb5785c9c56ef8005a6d4826d4e2ade7370b3ddd51276adc6eb814ba864e4dccf"

pytestmark = pytest.mark.archive(ARCHIVE, FIXTURE, REFUSED)


def load(archive: Path, path: str) -> tuple[str, dict[str, Any]]:
    """The name and the test of the first test of a fixture file."""
    name, test = next(iter(json.loads((archive / path).read_text()).items()))
    return name, test


def run(tmp_path: Path, name: str, test: dict[str, Any], capsys, *extra: str):
    """Run the command on one test; give its exit code, its results and its trace lines."""
    path = tmp_path / "test.json"
    path.write_text(json.dumps({name: test}))
    code = main([*extra, str(path)])
    out, err = capsys.readouterr()
    return code, json.loads(out), err.splitlines()


def entry(test: dict[str, Any]) -> dict[str, Any]:
    """The one post entry of a test."""
    ((entries),) = test["post"].values()
    (only,) = entries
    return only


def test_reaches_the_root(archive, tmp_path, capsys) -> None:
    code, results, lines = run(tmp_path, *load(archive, FIXTURE), capsys, "--trace")
    assert code == 0
    assert results == [results[0] | {"pass": True, "stateRoot": ROOT, "fork": "Amsterdam"}]
    # The trace ends with the EIP-3155 summary, which gives the same root.
    assert json.loads(lines[-1])["stateRoot"] == ROOT


def test_indexed_transaction_reaches_the_root(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    # Without its bytes, the transaction comes from `transaction` and `indexes`, signed by its key.
    del entry(test)["txbytes"]
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 0
    assert results[0]["stateRoot"] == ROOT


def test_refused_as_expected(archive, tmp_path, capsys) -> None:
    code, results, _ = run(tmp_path, *load(archive, REFUSED), capsys)
    assert code == 0
    assert results[0]["pass"] is True


def test_refused_for_another_exception(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    entry(test)["expectException"] = "TransactionException.NONCE_MISMATCH_TOO_LOW"
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "insufficientMaxFeePerBlobGas" in results[0]["error"]


def test_refused_with_another_root(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    # A refused transaction leaves the state as it was, so any other root fails.
    entry(test)["hash"] = ROOT
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "state root mismatch" in results[0]["error"]


def test_runs_where_an_exception_is_expected(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    entry(test)["expectException"] = "TransactionException.NONCE_MISMATCH_TOO_LOW"
    code, results, lines = run(tmp_path, name, test, capsys, "--trace")
    assert code == 1
    assert "the transaction ran" in results[0]["error"]
    # The trace of the run is kept.
    assert json.loads(lines[-1])["stateRoot"] == ROOT


def test_receipt_gas_is_checked(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    entry(test)["receipt"] = {"cumulativeGasUsed": "0x1"}
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "gas used" in results[0]["error"]


def test_another_blob_schedule_is_declined(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    test["config"]["blobSchedule"]["Prague"]["target"] = "0x07"
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "blob schedule" in results[0]["error"]
