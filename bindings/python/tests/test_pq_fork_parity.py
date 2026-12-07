"""The PQ fork of EthLib against the pinned executable consensus specification, at test time."""

# Each case builds a Heze state in the pyspec, then upgrades it to PQ and runs it on.
# EthLib reads the same input bytes, so no expected output is checked in.
# `ETHLIB_PQ_PYSPEC` names a checkout of ethlabs-org/consensus-specs at `PIN`, with its specs built.
# Build them with `uv sync --all-extras` and `uv run python -m pysetup.generate_specs --all-forks`.
# Without it, every test of this module is skipped.
# EthLib has no PQ dispatch yet, so its side of each state comparison is pending.
# The configuration and the preset compare now.
# Until EthLib has the preregistrations of EIP-8205, the preset comparison fails.

import json
import os
import subprocess
from functools import cache
from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus
from ethlib.errors import TransitionError

# The consensus-specs commit whose PQ fork EthLib follows, the head of `pq-fast/gloas-min`.
# It adds the validator preregistrations of EIP-8205 to the PQ state.
PIN = "84c365a9db861b90befca86ed0d10c52a9f290c0"
# The environment variable that names the checkout of the pinned specification.
PYSPEC = "ETHLIB_PQ_PYSPEC"
# The rejection of every EthLib export at PQ, while `forkOf` stops at Heze.
NO_PQ = "no fork named pq"
# Why the EthLib side of each state comparison is pending.
PENDING_UPGRADE = (
    "pending dispatch: upgrade_state rejects fork 'pq' ('no fork named pq'); "
    "Base.Fork has no pq, upgradeNext no Heze case, forkOf and forkBefore stop at Heze"
)
PENDING_TRANSITION = (
    "pending dispatch: no export runs slots across the PQ fork epoch; "
    "process_slots keeps the fork of its input, and state_transition_across rejects 'pq'"
)
PENDING_EXIT = (
    "pending dispatch: no export runs a PQ voluntary exit request (0x09); "
    "process_operation rejects fork 'pq' and has no voluntary_exit_request handler"
)
PENDING_RESERVE = (
    "pending dispatch: getReserveValidatorIndices and getTotalReserveBalance "
    "(Consensus/Reserve.lean, 3eaa60640) have no Python export"
)

# The PQ entries of the configuration and of the preset, which both sides name alike.
CONFIG_KEYS = (
    "PQ_FORK_VERSION",
    "PQ_FORK_EPOCH",
    "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY",
    "MAX_ACTIVE_VALIDATORS",
    "RESERVE_REWARD_QUOTIENT",
)
PRESET_KEYS = (
    "PTC_SIZE_PQ",
    "MAX_ATTESTATION_SIGNATURES_PER_BLOCK",
    "MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD",
    "MAX_VALIDATOR_PREREGISTRATION_REQUESTS_PER_PAYLOAD",
    "VALIDATOR_PREREGISTRATIONS_LIMIT",
    "PREREGISTRATION_EXPIRY_EPOCHS",
    "MAX_SIGNED_EXECUTION_PAYLOAD_BID_SIZE_PQ",
)

# The upgrade epoch of every case, so that epochs before and after it exist.
FORK_EPOCH = 2
# The withdrawal delay of an unregistered validator in the cases, below every far epoch they set.
DELAY = 64

# Each validator of a case gives whether it registered, its balance in ETH and its credentials.
# It also gives its epochs relative to the upgrade epoch, with None for far future.
# The activation and eligibility epochs default to genesis, and the others to far future.
# The expected epochs after the upgrade read alike: eligibility, activation, exit, withdrawable.
FAR = None

# The pyspec fills each slot's payload committee from the active validators.
# So a state needs one active validator per slot of an epoch, 8 in the minimal preset.
# It needs them at genesis, and from PQ among the signers.
# The padding supplies them where a case has fewer.
# A registered signer at 32 ETH, and a validator that exited before the upgrade.
SIGNER = {"registered": True, "balance": 32, "credentials": "02"}
SIGNER_AFTER = (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR)
EXITED = {"registered": False, "balance": 32, "credentials": "01", "exit": -1, "withdrawable": 3}
EXITED_AFTER = (-FORK_EPOCH, -FORK_EPOCH, -1, 3)
SLOTS = 8

CASES: dict[str, dict[str, Any]] = {
    # Six registered validators compete for 4 places.
    # Index 4 has the larger balance, so it ranks above the lower indices at 32 ETH.
    # Indices 2, 3 and 5 tie at 32 ETH at the cutoff, so the lowest index, 2, takes the last place.
    # Registration order is reversed, so a ranking by registration order would differ.
    "cutoff_tie": {
        "max_active": 4,
        "registration_order": [5, 4, 3, 2, 1, 0],
        "validators": [
            {"registered": True, "balance": 64, "credentials": "02"},
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": True, "balance": 33, "credentials": "02"},
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": False, "balance": 32, "credentials": "01"},
            {"registered": False, "balance": 64, "credentials": "02"},
        ],
        "expected": [
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (0, FAR, FAR, FAR),
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (0, FAR, FAR, FAR),
            (-FORK_EPOCH, FAR, FAR, FAR),
            (-FORK_EPOCH, FAR, FAR, FAR),
        ],
        "signers": [0, 1, 2, 4],
        "reserve": [3, 5, 6, 7],
    },
    # Every registered validator ties, and the cap cuts between equal balances.
    "all_tied": {
        "max_active": 2,
        "registration_order": [2, 0, 1],
        "validators": [
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": True, "balance": 32, "credentials": "02"},
            *[EXITED] * (SLOTS - 3),
        ],
        "expected": [
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (0, FAR, FAR, FAR),
            *[EXITED_AFTER] * (SLOTS - 3),
        ],
        "signers": [0, 1],
        "reserve": [2],
    },
    # Validators that are inactive at the upgrade, registered or not.
    # Index 1 is registered and pending, index 2 registered and scheduled one epoch on.
    # Both join the reserve, marked to refill.
    # Index 3 did not register and is pending, so it is exited.
    # Index 4 did not register and is scheduled, so it is exited but keeps its activation epoch.
    # That is the scheduled-but-exited case, which holds no seat.
    # Index 7 had exited before the upgrade, and keeps its earlier withdrawable epoch.
    "inactive": {
        "max_active": 16,
        "validators": [
            {"registered": True, "balance": 32, "credentials": "02"},
            {
                "registered": True,
                "balance": 32,
                "credentials": "02",
                "eligibility": FAR,
                "activation": FAR,
            },
            {"registered": True, "balance": 32, "credentials": "02", "activation": 1},
            {"registered": False, "balance": 32, "credentials": "01", "activation": FAR},
            {"registered": False, "balance": 32, "credentials": "01", "activation": 1},
            {"registered": False, "balance": 32, "credentials": "01"},
            {"registered": False, "balance": 32, "credentials": "00"},
            {
                "registered": False,
                "balance": 32,
                "credentials": "01",
                "exit": -1,
                "withdrawable": 3,
            },
            *[SIGNER] * SLOTS,
        ],
        "expected": [
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (0, FAR, FAR, FAR),
            (0, FAR, FAR, FAR),
            (-FORK_EPOCH, FAR, 0, DELAY),
            (-FORK_EPOCH, 1, 0, DELAY),
            (-FORK_EPOCH, FAR, FAR, FAR),
            (-FORK_EPOCH, -FORK_EPOCH, 0, DELAY),
            (-FORK_EPOCH, -FORK_EPOCH, -1, 3),
            *[SIGNER_AFTER] * SLOTS,
        ],
        "signers": [0, *range(8, 8 + SLOTS)],
        "reserve": [1, 2, 5],
    },
    # The upgrade forces out the validators that did not register and do not join the reserve.
    # Index 1 has 0x00 credentials, so it is exited with the delay.
    # Index 2 was exiting with a later withdrawable epoch, which the delay lowers.
    # Index 3 is slashed, so it keeps its withdrawable epoch.
    # Index 4 was exiting with an earlier withdrawable epoch, which it keeps.
    "forced_exits": {
        "max_active": 16,
        "validators": [
            {"registered": True, "balance": 32, "credentials": "02"},
            {"registered": False, "balance": 32, "credentials": "00"},
            {
                "registered": False,
                "balance": 32,
                "credentials": "01",
                "exit": 3,
                "withdrawable": 3 + 256,
            },
            {
                "registered": False,
                "balance": 32,
                "credentials": "01",
                "exit": 3,
                "withdrawable": 40,
                "slashed": True,
            },
            {
                "registered": False,
                "balance": 32,
                "credentials": "01",
                "exit": 3,
                "withdrawable": 10,
            },
            {"registered": False, "balance": 32, "credentials": "02"},
            *[SIGNER] * SLOTS,
        ],
        "expected": [
            (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
            (-FORK_EPOCH, -FORK_EPOCH, 0, DELAY),
            (-FORK_EPOCH, -FORK_EPOCH, 0, DELAY),
            (-FORK_EPOCH, -FORK_EPOCH, 0, 40),
            (-FORK_EPOCH, -FORK_EPOCH, 0, 10),
            (-FORK_EPOCH, FAR, FAR, FAR),
            *[SIGNER_AFTER] * SLOTS,
        ],
        "signers": [0, *range(6, 6 + SLOTS)],
        "reserve": [5],
    },
}

# The voluntary exit requests (0x09) run on the upgraded state of a case.
# Each names a validator by its registered XMSS key, and gives its epochs after the request.
# A reserve validator with no activation scheduled exits at the next epoch, with no churn.
# A scheduled one is not, and as it is not active either, nothing changes.
# An active signer within its first SHARD_COMMITTEE_PERIOD epochs cannot exit yet.
EXITS: dict[str, dict[str, Any]] = {
    "reserve_exit": {
        "case": "inactive",
        "index": 1,
        "expected": (0, FAR, 1, 1),
    },
    "scheduled_reserve_no_exit": {
        "case": "inactive",
        "index": 2,
        "schedule": 1,
        "expected": (0, 1, FAR, FAR),
    },
    "young_signer_no_exit": {
        "case": "inactive",
        "index": 0,
        "expected": (-FORK_EPOCH, -FORK_EPOCH, FAR, FAR),
    },
}

# The cases that also run on across the upgrade, by the slots they start before it and end after.
# They start one epoch before the upgrade and end two epochs after it, past two epoch steps.
# Each has a signer for every slot, so the payload committees of PQ are filled.
TRANSITIONS = ("inactive", "forced_exits")

# The script that runs in the environment of the pinned specification.
# It reads the cases as JSON on standard input, and writes the states and facts as JSON.
DRIVER = r"""
import json
import sys

from eth_consensus_specs.heze import minimal as heze
from eth_consensus_specs.pq import minimal as pq
from eth_consensus_specs.test.context import get_copy_of_spec, spec_with_config_overrides
from eth_consensus_specs.test.helpers.genesis import create_genesis_state
from eth_consensus_specs.test.helpers.pq.fork import register_xmss_pubkeys

GWEI = 10**9
request = json.load(sys.stdin)
fork_epoch = request["fork_epoch"]


def relative(epoch, far):
    return None if epoch == far else int(epoch) - fork_epoch


def epochs(validator, far):
    return [
        relative(validator.activation_eligibility_epoch, far),
        relative(validator.activation_epoch, far),
        relative(validator.exit_epoch, far),
        relative(validator.withdrawable_epoch, far),
    ]


def specs(case):
    overrides = {
        "PQ_FORK_EPOCH": fork_epoch,
        "MAX_ACTIVE_VALIDATORS": case["max_active"],
        "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY": request["delay"],
    }
    pre_spec, _ = spec_with_config_overrides(get_copy_of_spec(heze), overrides)
    post_spec, _ = spec_with_config_overrides(get_copy_of_spec(pq), overrides)
    return pre_spec, post_spec


def build(spec, case, slot):
    entries = case["validators"]
    state = create_genesis_state(spec, [32 * GWEI] * len(entries), 32 * GWEI)
    far = spec.FAR_FUTURE_EPOCH

    def at(entry, name, default):
        value = entry.get(name, default)
        return far if value is None else fork_epoch + value

    for index, entry in enumerate(entries):
        validator = state.validators[index]
        validator.effective_balance = entry["balance"] * GWEI
        state.balances[index] = entry["balance"] * GWEI
        prefix = bytes.fromhex(entry["credentials"])
        validator.withdrawal_credentials = prefix + bytes(validator.withdrawal_credentials)[1:]
        validator.slashed = entry.get("slashed", False)
        validator.activation_eligibility_epoch = at(entry, "eligibility", -fork_epoch)
        validator.activation_epoch = at(entry, "activation", -fork_epoch)
        validator.exit_epoch = at(entry, "exit", None)
        validator.withdrawable_epoch = at(entry, "withdrawable", entry.get("exit"))
    order = case.get("registration_order", range(len(entries)))
    register_xmss_pubkeys(spec, state, [index for index in order if entries[index]["registered"]])
    state.slot = slot
    return state


def facts(spec, state):
    epoch = spec.get_current_epoch(state)
    far = spec.FAR_FUTURE_EPOCH
    validators = list(state.validators)
    return {
        "epochs": [epochs(validator, far) for validator in validators],
        "signers": [i for i, v in enumerate(validators) if spec.is_active_validator(v, epoch)],
        "reserve": [int(i) for i in spec.get_reserve_validator_indices(state, epoch)],
        "seats": [i for i, v in enumerate(validators) if spec.has_seat_validator(v, epoch)],
        "reserve_balance": int(spec.get_total_reserve_balance(state)),
    }


out = {"cases": {}, "exits": {}, "transitions": {}}
upgraded = {}
for name, case in request["cases"].items():
    pre_spec, post_spec = specs(case)
    pre = build(pre_spec, case, fork_epoch * pre_spec.SLOTS_PER_EPOCH)
    post = post_spec.upgrade_to_pq(pre.copy())
    upgraded[name] = (post_spec, post)
    out["cases"][name] = {
        "pre": pre.encode_bytes().hex(),
        "post": post.encode_bytes().hex(),
        **facts(post_spec, post),
    }

for name, entry in request["exits"].items():
    spec, upgraded_state = upgraded[entry["case"]]
    state = upgraded_state.copy()
    index = entry["index"]
    if "schedule" in entry:
        state.validators[index].activation_epoch = fork_epoch + entry["schedule"]
    key = spec.get_validator_xmss_pubkey(state, index)
    pre = state.copy()
    spec.process_voluntary_exit_request(state, spec.VoluntaryExitRequest(pubkey=key))
    out["exits"][name] = {
        "pre": pre.encode_bytes().hex(),
        "post": state.encode_bytes().hex(),
        "epochs": epochs(state.validators[index], spec.FAR_FUTURE_EPOCH),
    }

for name in request["transitions"]:
    case = request["cases"][name]
    pre_spec, post_spec = specs(case)
    epoch_slots = pre_spec.SLOTS_PER_EPOCH
    start = build(pre_spec, case, (fork_epoch - 1) * epoch_slots)
    state = start.copy()
    pre_spec.process_slots(state, fork_epoch * epoch_slots)
    state = post_spec.upgrade_to_pq(state)
    post_spec.process_slots(state, (fork_epoch + 2) * epoch_slots)
    out["transitions"][name] = {
        "pre": start.encode_bytes().hex(),
        "slots": 3 * int(epoch_slots),
        "post": state.encode_bytes().hex(),
        **facts(post_spec, state),
    }

config = pq.config._asdict()
out["config"] = {
    key: (config[key].hex() if isinstance(config[key], bytes) else int(config[key]))
    for key in request["config_keys"]
}
out["preset"] = {key: int(getattr(pq, key)) for key in request["preset_keys"]}
json.dump(out, sys.stdout)
"""


def checkout() -> Path:
    """The checkout of the pinned specification, or a skip that says why there is none."""
    value = os.environ.get(PYSPEC)
    if value is None or value == "":
        pytest.skip(f"{PYSPEC} names no checkout of ethlabs-org/consensus-specs at {PIN}")
    path = Path(value)
    head = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    if head != PIN:
        pytest.fail(f"{PYSPEC} is at {head}, not at {PIN}")
    return path


@cache
def run_pyspec(path: Path) -> dict[str, Any]:
    """The states and facts of every case, from one run of the pinned specification."""
    request = {
        "fork_epoch": FORK_EPOCH,
        "delay": DELAY,
        "cases": {
            name: {key: case[key] for key in case if key not in ("expected", "signers", "reserve")}
            for name, case in CASES.items()
        },
        "exits": {
            name: {key: entry[key] for key in entry if key != "expected"}
            for name, entry in EXITS.items()
        },
        "transitions": list(TRANSITIONS),
        "config_keys": list(CONFIG_KEYS),
        "preset_keys": list(PRESET_KEYS),
    }
    done = subprocess.run(
        [str(path / ".venv" / "bin" / "python"), "-c", DRIVER],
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


def ethlib_config(case: dict[str, Any]) -> dict[str, int]:
    """The configuration of a case for EthLib: every fork up to Heze at genesis, then PQ."""
    forks = ("ALTAIR", "BELLATRIX", "CAPELLA", "DENEB", "ELECTRA", "FULU", "GLOAS", "HEZE")
    return {
        **{f"{fork}_FORK_EPOCH": 0 for fork in forks},
        "PQ_FORK_EPOCH": FORK_EPOCH,
        "MAX_ACTIVE_VALIDATORS": case["max_active"],
        "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY": DELAY,
    }


# The tests named `test_pyspec_*` check only the pinned specification, with no EthLib call.
# Each shows that a case reaches the outcome that it is built for.
# The other tests compare EthLib with the pinned specification on the same inputs.


@pytest.mark.parametrize("name", list(CASES))
def test_pyspec_upgrade(name: str, pyspec: dict[str, Any]) -> None:
    case = CASES[name]
    result = pyspec["cases"][name]
    assert result["epochs"] == [list(expected) for expected in case["expected"]]
    assert result["signers"] == case["signers"]
    assert result["reserve"] == case["reserve"]


@pytest.mark.parametrize("name", list(EXITS))
def test_pyspec_voluntary_exit_request(name: str, pyspec: dict[str, Any]) -> None:
    assert pyspec["exits"][name]["epochs"] == list(EXITS[name]["expected"])


@pytest.mark.parametrize("name", TRANSITIONS)
def test_pyspec_transition(name: str, pyspec: dict[str, Any]) -> None:
    case = CASES[name]
    result = pyspec["transitions"][name]
    # Two epochs on, the signers of the upgrade still hold the seats: nothing exits or refills.
    # The scheduled-but-exited validator of "inactive", index 4, is past its activation epoch.
    # It holds no seat, since the upgrade exited it.
    assert result["seats"] == case["signers"]
    assert result["reserve"] == case["reserve"]


@pytest.mark.parametrize("name", list(CASES))
def test_pyspec_reserve_balance(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec["cases"][name]
    balances = [entry["balance"] * 10**9 for entry in CASES[name]["validators"]]
    # The reserve balance counts each effective balance once, with no minimum increment.
    assert result["reserve_balance"] == sum(balances[index] for index in result["reserve"])


def test_config(pyspec: dict[str, Any]) -> None:
    config = consensus.config("minimal")
    ethlib_config_values = {
        key: (config[key].removeprefix("0x") if isinstance(config[key], str) else int(config[key]))
        for key in CONFIG_KEYS
    }
    assert ethlib_config_values == pyspec["config"]


def test_preset(pyspec: dict[str, Any]) -> None:
    # The three preregistration keys of EIP-8205 fail here until EthLib's preset has them.
    preset = consensus.preset("minimal")
    assert {key: preset.get(key) for key in PRESET_KEYS} == pyspec["preset"]


@pytest.mark.parametrize("name", list(CASES))
def test_upgrade(name: str, pyspec: dict[str, Any]) -> None:
    case = CASES[name]
    result = pyspec["cases"][name]
    # EthLib upgrades the same Heze state to the same PQ state, once it dispatches PQ.
    pre = bytes.fromhex(result["pre"])
    try:
        post = consensus.upgrade_state(
            "minimal", "pq", pre, verify=False, config=ethlib_config(case)
        )
    except TransitionError as error:
        if str(error) != NO_PQ:
            raise
        pytest.skip(PENDING_UPGRADE)
    assert post.hex() == result["post"]


@pytest.mark.parametrize("name", list(EXITS))
def test_voluntary_exit_request(name: str, pyspec: dict[str, Any]) -> None:
    assert name in pyspec["exits"]
    pytest.skip(PENDING_EXIT)


@pytest.mark.parametrize("name", TRANSITIONS)
def test_transition(name: str, pyspec: dict[str, Any]) -> None:
    assert name in pyspec["transitions"]
    pytest.skip(PENDING_TRANSITION)


@pytest.mark.parametrize("name", list(CASES))
def test_reserve_accessors(name: str, pyspec: dict[str, Any]) -> None:
    assert name in pyspec["cases"]
    pytest.skip(PENDING_RESERVE)
