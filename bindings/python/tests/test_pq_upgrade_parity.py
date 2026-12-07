"""The proposer lookahead of EthLib's Heze to PQ upgrade against the pinned specification."""

# The upgrade to PQ draws the proposers of its epoch and of the next on the upgraded registry.
# It uses the seeds of the Heze state, so each proposer is a validator that signs.
# Each case builds a Heze state in the pyspec at `PIN`, and EthLib upgrades the same bytes.
# The whole PQ state then compares byte for byte, so no expected output is checked in.
# The checkout, the pin and the case format are those of the shared PQ fork parity harness.

import json
import subprocess
from functools import cache
from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus
from ethlib.errors import TransitionError
from raising import raises
from test_pq_fork_parity import (
    DELAY,
    DRIVER,
    FAR,
    FORK_EPOCH,
    NO_CANDIDATES,
    SIGNER,
    SIGNER_AFTER,
    SLOTS,
    checkout,
    ethlib_config,
)

# The validators of the cases below, in the format of the harness.
# A validator with 0x00 credentials that did not register is exited by the upgrade.
EXITING = {"registered": False, "balance": 32, "credentials": "00"}
EXITING_AFTER = (-FORK_EPOCH, -FORK_EPOCH, 0, DELAY)

# Each case gives its signers and its reserve after the upgrade, as the pyspec computes them.
# Its Heze state holds the lookahead that Heze draws for the upgrade epoch and the next.
# So a copy of it is what a Heze chain would carry over, not the stale genesis lookahead.
CASES: dict[str, dict[str, Any]] = {
    # Case 1. Eight signers of different balances, and eight validators that the upgrade exits.
    # The lookahead is two epochs, each drawn on its own seed over the signers only.
    "drawn_two_epochs": {
        "max_active": 16,
        "validators": [
            *[EXITING] * SLOTS,
            *[{**SIGNER, "balance": 32 + 4 * index} for index in range(SLOTS)],
        ],
        "expected": [*[EXITING_AFTER] * SLOTS, *[SIGNER_AFTER] * SLOTS],
        "signers": list(range(SLOTS, 2 * SLOTS)),
        "reserve": [],
    },
    # Case 2. The control: one 2048 ETH validator did not register, so it moves to the reserve.
    # It outweighs the eight 32 ETH signers, so the Heze draw names it in most slots.
    # A copied Heze lookahead then names a validator that does not sign, and must differ.
    "heze_lookahead_differs": {
        "max_active": 16,
        "validators": [
            {"registered": False, "balance": 2048, "credentials": "02"},
            *[SIGNER] * SLOTS,
        ],
        "expected": [(-FORK_EPOCH, FAR, FAR, FAR), *[SIGNER_AFTER] * SLOTS],
        "signers": list(range(1, 1 + SLOTS)),
        "reserve": [0],
        "outweighed": 0,
    },
    # Case 4. A registry of signers and both kinds of reserve validators, under a cap of 4.
    # Indices 0 to 5 registered and are active: 1, 4 and 2 rank by balance, then 0 by index.
    # Indices 3 and 5 tie with 0 at 32 ETH, so they join the reserve, marked to refill.
    # Index 6 registered but is pending, so it joins the reserve, marked to refill.
    # Indices 7 and 8 did not register but are active with execution credentials.
    # They join the reserve, never activated; index 8 at 2048 ETH dominates the Heze draw.
    # Index 9 did not register and has 0x00 credentials, so it is exited.
    # Registration order is reversed, so a ranking by registration order would differ.
    "mixed_registry": {
        "max_active": 4,
        "registration_order": [6, 5, 4, 3, 2, 1, 0],
        "validators": [
            {**SIGNER, "balance": 32},
            {**SIGNER, "balance": 64},
            {**SIGNER, "balance": 33},
            {**SIGNER, "balance": 32},
            {**SIGNER, "balance": 40},
            {**SIGNER, "balance": 32},
            {**SIGNER, "eligibility": FAR, "activation": FAR},
            {"registered": False, "balance": 32, "credentials": "01"},
            {"registered": False, "balance": 2048, "credentials": "02"},
            EXITING,
        ],
        "expected": [
            SIGNER_AFTER,
            SIGNER_AFTER,
            SIGNER_AFTER,
            (0, FAR, FAR, FAR),
            SIGNER_AFTER,
            (0, FAR, FAR, FAR),
            (0, FAR, FAR, FAR),
            (-FORK_EPOCH, FAR, FAR, FAR),
            (-FORK_EPOCH, FAR, FAR, FAR),
            EXITING_AFTER,
        ],
        "signers": [0, 1, 2, 4],
        "reserve": [3, 5, 6, 7, 8],
        "outweighed": 8,
    },
}

# Case 3. Upgrades that cannot draw a proposer, since no registered validator is active.
# The harness covers a registered validator that is pending; these cover two other ways.
FAILING: dict[str, dict[str, Any]] = {
    # No validator registered; all are active with 0x01 credentials, so all join the reserve.
    "none_registered": {
        "max_active": 16,
        "validators": [{"registered": False, "balance": 32, "credentials": "01"}] * SLOTS,
    },
    # Every registered validator exited before the upgrade, so none of them is active.
    "registered_exited": {
        "max_active": 16,
        "validators": [
            {**SIGNER, "exit": -1, "withdrawable": 3},
            *[{"registered": False, "balance": 32, "credentials": "01"}] * SLOTS,
        ],
    },
}

# The function definitions of the harness driver, which build a Heze state from a case.
PRELUDE, found, _ = DRIVER.partition("\nout = ")
assert found, "the harness driver no longer starts its output with `out = `"

# The script that runs in the environment of the pinned specification, after the prelude.
# It reads the cases as JSON on standard input, and writes the states and lookaheads as JSON.
BODY = r"""
def heze_state(pre_spec, case):
    state = build(pre_spec, case, fork_epoch * pre_spec.SLOTS_PER_EPOCH)
    # The lookahead that Heze draws at the upgrade epoch, for that epoch and the next.
    epochs = [pre_spec.Epoch(fork_epoch + i) for i in range(pre_spec.MIN_SEED_LOOKAHEAD + 1)]
    state.proposer_lookahead = pre_spec.ProposerLookahead(
        data=[i for epoch in epochs for i in pre_spec.get_beacon_proposer_indices(state, epoch)]
    )
    return state


out = {"cases": {}, "failing": {}}
for name, case in request["cases"].items():
    pre_spec, post_spec = specs(case)
    pre = heze_state(pre_spec, case)
    post = post_spec.upgrade_to_pq(pre.copy())
    known = facts(post_spec, post)
    # The draw of each epoch on its own: the seed of the Heze state, over the signers.
    draws = []
    for epoch in (post_spec.Epoch(fork_epoch), post_spec.Epoch(fork_epoch + 1)):
        seed = pre_spec.get_seed(pre, epoch, pre_spec.DOMAIN_BEACON_PROPOSER)
        drawn = post_spec.compute_proposer_indices(post, epoch, seed, known["signers"])
        draws.append([int(i) for i in drawn])
    out["cases"][name] = {
        "pre": pre.encode_bytes().hex(),
        "post": post.encode_bytes().hex(),
        "pre_lookahead": [int(i) for i in pre.proposer_lookahead],
        "lookahead": [int(i) for i in post.proposer_lookahead],
        "draws": draws,
        **known,
    }

for name, case in request["failing"].items():
    pre_spec, post_spec = specs(case)
    pre = heze_state(pre_spec, case)
    try:
        post_spec.upgrade_to_pq(pre.copy())
        error = None
    except AssertionError:
        error = "AssertionError"
    out["failing"][name] = {"pre": pre.encode_bytes().hex(), "error": error}

json.dump(out, sys.stdout)
"""


@cache
def run_pyspec(path: Path) -> dict[str, Any]:
    """The states and lookaheads of every case, from one run of the pinned specification."""
    request = {
        "fork_epoch": FORK_EPOCH,
        "delay": DELAY,
        "cases": {
            name: {key: case[key] for key in case if key not in ("expected", "signers", "reserve")}
            for name, case in CASES.items()
        },
        "failing": FAILING,
    }
    done = subprocess.run(
        [str(path / ".venv" / "bin" / "python"), "-c", PRELUDE + BODY],
        input=json.dumps(request),
        capture_output=True,
        text=True,
        cwd=path,
        check=False,
    )
    assert done.returncode == 0, done.stderr
    return json.loads(done.stdout)


@pytest.fixture(scope="module")
def pyspec() -> dict[str, Any]:
    """The output of the pinned specification for this module's cases."""
    return run_pyspec(checkout())


# The tests named `test_pyspec_*` check only the pinned specification, with no EthLib call.
# Each shows that a case reaches the outcome that it is built for.


@pytest.mark.parametrize("name", list(CASES))
def test_pyspec_registry(name: str, pyspec: dict[str, Any]) -> None:
    case = CASES[name]
    result = pyspec["cases"][name]
    assert result["epochs"] == [list(expected) for expected in case["expected"]]
    assert result["signers"] == case["signers"]
    assert result["reserve"] == case["reserve"]


@pytest.mark.parametrize("name", list(CASES))
def test_pyspec_lookahead_drawn(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec["cases"][name]
    # The upgrade epoch, then the next, each drawn on its own seed over the signers.
    assert result["lookahead"] == result["draws"][0] + result["draws"][1]
    assert set(result["lookahead"]) <= set(result["signers"])
    # The two epochs differ, so a lookahead of one epoch repeated would not pass.
    assert result["draws"][0] != result["draws"][1]


@pytest.mark.parametrize("name", [name for name in CASES if "outweighed" in CASES[name]])
def test_pyspec_heze_lookahead_differs(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec["cases"][name]
    outweighed = CASES[name]["outweighed"]
    # Heze names the heavy validator that does not sign, and PQ never does.
    assert outweighed in result["pre_lookahead"]
    assert outweighed not in result["lookahead"]
    assert result["lookahead"] != result["pre_lookahead"]


@pytest.mark.parametrize("name", list(FAILING))
def test_pyspec_upgrade_fails(name: str, pyspec: dict[str, Any]) -> None:
    # The draw of the proposers asserts that it has a candidate.
    assert pyspec["failing"][name]["error"] == "AssertionError"


# The tests below compare EthLib with the pinned specification on the same inputs.


@pytest.mark.parametrize("name", list(CASES))
def test_upgrade(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec["cases"][name]
    pre = bytes.fromhex(result["pre"])
    post = consensus.upgrade_state(
        "minimal", "pq", pre, verify=False, config=ethlib_config(CASES[name])
    )
    # The whole PQ state, so the lookahead and every other field compare at once.
    assert post.hex() == result["post"]


@pytest.mark.parametrize("name", list(FAILING))
def test_upgrade_fails(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec["failing"][name]
    assert result["error"] == "AssertionError"
    with raises(TransitionError, NO_CANDIDATES):
        consensus.upgrade_state(
            "minimal",
            "pq",
            bytes.fromhex(result["pre"]),
            verify=False,
            config=ethlib_config(FAILING[name]),
        )
