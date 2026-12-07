"""The PQ reserve rewards and base reward of EthLib against the pinned pyspec, as whole states."""

# Each case builds a state in the pinned pyspec at the last slot of an epoch.
# The pyspec runs the epoch steps up to the rewards, then `process_rewards_and_penalties`,
# then `process_reserve_rewards`, and returns the state before, between and after.
# EthLib runs the same steps on the same bytes, and each step's whole state must match.
# The pyspec also runs the whole `process_epoch` from the state at the end of the epoch,
# and EthLib's whole PQ epoch transition must reach the same state.
# The proposer reward of a PQ attestation is not compared: no export runs one at PQ yet.
# The pin, the checkout and the EthLib configuration come from `test_pq_fork_parity`.

import json
import subprocess
from functools import cache
from math import isqrt
from pathlib import Path
from typing import Any

import pytest

from ethlib import consensus
from test_pq_fork_parity import PIN, checkout, ethlib_config

GWEI = 10**9
FAR = 2**64 - 1
# The flag weights, their denominator and the quotient of the reserve's share, at `PIN`.
WEIGHTS = (14, 26, 14)
WEIGHT_DENOMINATOR = 64
BASE_REWARD_FACTOR = 64
RESERVE_REWARD_QUOTIENT = 10


def registered(balance: int = 32) -> dict[str, Any]:
    """A registered validator with 0x02 credentials, active from genesis, at `balance` ETH."""
    return {"registered": True, "balance": balance, "credentials": "02"}


def unregistered(balance: int) -> dict[str, Any]:
    """An unregistered validator with 0x02 credentials, which the upgrade keeps in the reserve."""
    return {"registered": False, "balance": balance, "credentials": "02"}


# Twelve registered validators and 8 seats: indices 0 to 7 sign, and 8 to 11 form the reserve.
# Index 10 has 31 ETH, so its base reward differs from the other reserve validators.
REGISTRY = [*[registered()] * 10, registered(31), registered()]
# The same with 10 seats and indices 10 to 13 in the reserve, index 12 at 31 ETH.
# The whole epoch draws a payload committee for each slot two epochs on, from the active set.
# So a case that replaces two of the signers still has one active validator for each slot.
REPLACING = [*[registered()] * 12, registered(31), registered()]

# Each case gives its upgrade epoch, the epoch whose last slot it ends, the seats and the registry.
# `flags` counts, for each flag, the validators active in the previous epoch that set it.
# The first ones in index order set it.
# `checkpoints` gives the justified and finalized epochs before the epoch step.
# `changes` edits validators after the upgrade, with absolute epochs.
# A validator whose eligibility epoch is after its activation epoch is replaced.
# The eligibility epoch is then the epoch it hands over its seat.
# `denominator` says whether the reserve changes the ordinary rewards and penalties.
# `fork` is "pq", or "heze" for a state that never upgrades.
BASE: dict[str, Any] = {
    "fork": "pq",
    "fork_epoch": 2,
    "epoch": 3,
    "max_active": 8,
    "validators": REGISTRY,
    "flags": [8, 8, 5],
    "checkpoints": {"justified": 2, "finalized": 2},
    "changes": [],
    "denominator": True,
}

CASES: dict[str, dict[str, Any]] = {
    # PQ from genesis: the genesis epoch pays no reward, to the reserve or to the active set.
    "genesis": {
        **BASE,
        "fork_epoch": 0,
        "epoch": 0,
        "checkpoints": {"justified": 0, "finalized": 0},
        "denominator": False,
    },
    # An ordinary reserve: each of 8 to 11 earns its flag rewards, less a tenth.
    "ordinary": BASE,
    # Nobody set the target flag, and the last finalized epoch is genesis, so the chain leaks.
    # The reserve earns nothing, but the penalties of the active set read the larger total.
    "inactivity_leak": {
        **BASE,
        "epoch": 7,
        "flags": [8, 0, 8],
        "checkpoints": {"justified": 0, "finalized": 0},
    },
    # Indices 3 and 4 hand over their seats at epoch 2 and stay in the reserve until epoch 6.
    # Index 3 is slashed, so it earns nothing; index 4 earns as the other reserve validators.
    "slashed_replaced": {
        **BASE,
        "max_active": 10,
        "validators": REPLACING,
        "changes": [
            [3, {"eligibility": 2, "exit": 6, "withdrawable": 70, "slashed": True}],
            [4, {"eligibility": 2, "exit": 6, "withdrawable": 70}],
        ],
    },
    # Index 5 hands over its seat at the current epoch, and index 6 at the next one.
    # So the base reward counts 5 in the reserve, but 5 earns no reserve reward:
    # the reward reads the reserve of the previous epoch, when 5 was still active.
    # Index 6 is active in both epochs.
    "replaced_handover": {
        **BASE,
        "max_active": 10,
        "validators": REPLACING,
        "changes": [
            [5, {"eligibility": 3, "exit": 5, "withdrawable": 69}],
            [6, {"eligibility": 4, "exit": 6, "withdrawable": 70}],
        ],
    },
    # Each flag in turn has a participating balance whose reward does not divide evenly.
    # Only 3 validators set the source or the target flag.
    # In the target case, index 10's flags sum to one gwei more than they round to one by one.
    # Nobody sets the head flag, so its participating balance is one increment.
    "truncation_source": {**BASE, "flags": [3, 8, 8]},
    "truncation_target": {**BASE, "flags": [8, 3, 8]},
    "truncation_head": {**BASE, "flags": [8, 8, 0]},
    # Eight signers and a reserve of six that did not register, much of it above 32 ETH.
    # The reserve is 756 ETH beside 256 ETH active, so the base reward is half the active-only one.
    "mixed": {
        **BASE,
        "validators": [
            *[registered()] * 8,
            *[unregistered(balance) for balance in (64, 128, 31, 500, 32, 1)],
        ],
    },
    # A reserve of one increment still changes the integer square root of the total.
    "one_increment_reserve": {**BASE, "validators": [*[registered()] * 8, registered(1)]},
    # Every registered validator has a seat, so the reserve is empty and the total is unchanged.
    "empty_reserve": {
        **BASE,
        "max_active": 16,
        "validators": [registered()] * 8,
        "denominator": False,
    },
    # The same registry at Heze, which has no reserve, as a control of the base reward.
    "heze": {**BASE, "fork": "heze", "denominator": False},
}

PQ_CASES = [name for name, case in CASES.items() if case["fork"] == "pq"]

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


def specs(case):
    overrides = {"PQ_FORK_EPOCH": case["fork_epoch"], "MAX_ACTIVE_VALIDATORS": case["max_active"]}
    pre_spec, _ = spec_with_config_overrides(get_copy_of_spec(heze), overrides)
    post_spec, _ = spec_with_config_overrides(get_copy_of_spec(pq), overrides)
    return pre_spec, post_spec


def heze_state(spec, case):
    entries = case["validators"]
    state = create_genesis_state(spec, [32 * GWEI] * len(entries), 32 * GWEI)
    for index, entry in enumerate(entries):
        validator = state.validators[index]
        validator.effective_balance = entry["balance"] * GWEI
        state.balances[index] = entry["balance"] * GWEI
        prefix = bytes.fromhex(entry["credentials"])
        validator.withdrawal_credentials = prefix + bytes(validator.withdrawal_credentials)[1:]
    register_xmss_pubkeys(spec, state, [i for i, e in enumerate(entries) if e["registered"]])
    return state


def prepare(spec, state, case):
    # The last slot of the case's epoch, where the epoch step runs.
    state.slot = (case["epoch"] + 1) * spec.SLOTS_PER_EPOCH - 1
    for index, change in case["changes"]:
        validator = state.validators[index]
        validator.activation_eligibility_epoch = change["eligibility"]
        validator.exit_epoch = change["exit"]
        validator.withdrawable_epoch = change["withdrawable"]
        validator.slashed = change.get("slashed", False)
    state.previous_justified_checkpoint.epoch = case["checkpoints"]["justified"]
    state.current_justified_checkpoint.epoch = case["checkpoints"]["justified"]
    state.finalized_checkpoint.epoch = case["checkpoints"]["finalized"]
    previous = spec.get_previous_epoch(state)
    active = [i for i, v in enumerate(state.validators) if spec.is_active_validator(v, previous)]
    for index in range(len(state.validators)):
        flags = spec.ParticipationFlags(0)
        if index in active:
            position = active.index(index)
            for flag_index, count in enumerate(case["flags"]):
                if position < count:
                    flags = spec.add_flag(flags, flag_index)
        state.previous_epoch_participation[index] = flags
        state.current_epoch_participation[index] = spec.ParticipationFlags(0)


def active_only(spec):
    # The base reward before PQ, over the active balance alone.
    # It replaces `get_base_reward` itself, whose cache would keep the PQ values.
    def get_base_reward(state, index):
        increments = state.validators[index].effective_balance // spec.EFFECTIVE_BALANCE_INCREMENT
        return increments * spec.Gwei(
            spec.EFFECTIVE_BALANCE_INCREMENT
            * spec.BASE_REWARD_FACTOR
            // spec.integer_squareroot(spec.get_total_active_balance(state))
        )

    return get_base_reward


def facts(spec, state, pq_fork):
    previous = spec.get_previous_epoch(state)
    current = spec.get_current_epoch(state)
    validators = list(state.validators)

    def active(epoch):
        return [i for i, v in enumerate(validators) if spec.is_active_validator(v, epoch)]

    def participating(flag_index):
        indices = spec.get_unslashed_participating_indices(state, flag_index, previous)
        return int(spec.get_total_balance(state, indices))

    def reserve(epoch):
        return [int(i) for i in spec.get_reserve_validator_indices(state, epoch)] if pq_fork else []

    return {
        "epoch": int(current),
        "effective": [int(v.effective_balance) for v in validators],
        "slashed": [bool(v.slashed) for v in validators],
        "active_previous": active(previous),
        "active_current": active(current),
        "participating": [participating(f) for f in range(len(spec.PARTICIPATION_FLAG_WEIGHTS))],
        "leak": bool(spec.is_in_inactivity_leak(state)),
        "reserve_previous": reserve(previous),
        "reserve_current": reserve(current),
    }


out = {}
for name, case in json.load(sys.stdin).items():
    pre_spec, post_spec = specs(case)
    state = heze_state(pre_spec, case)
    state.slot = case["fork_epoch"] * pre_spec.SLOTS_PER_EPOCH
    if case["fork"] == "pq":
        spec, state = post_spec, post_spec.upgrade_to_pq(state)
    else:
        spec = pre_spec
    prepare(spec, state, case)
    result = {}
    if case["fork"] == "pq":
        # The whole epoch transition, from the same state.
        whole = state.copy()
        result["epoch_pre"] = whole.encode_bytes().hex()
        spec.process_epoch(whole)
        result["epoch_post"] = whole.encode_bytes().hex()
    spec.process_justification_and_finalization(state)
    spec.process_inactivity_updates(state)
    pre = state.copy()
    spec.process_rewards_and_penalties(state)
    mid = state.copy()
    result["pre"] = pre.encode_bytes().hex()
    result["mid"] = mid.encode_bytes().hex()
    result["balances"] = {"mid": [int(b) for b in mid.balances]}
    if case["fork"] == "pq":
        spec.process_reserve_rewards(state)
        result["post"] = state.encode_bytes().hex()
        result["balances"]["post"] = [int(b) for b in state.balances]
        # The ordinary rewards and penalties with the base reward of the active set alone.
        modern = spec.get_base_reward
        spec.get_base_reward = active_only(spec)
        variant = pre.copy()
        spec.process_rewards_and_penalties(variant)
        spec.get_base_reward = modern
        result["active_only_mid"] = variant.encode_bytes().hex()
    result.update(facts(spec, pre, case["fork"] == "pq"))
    out[name] = result
json.dump(out, sys.stdout)
"""


@cache
def run_pyspec(path: Path) -> dict[str, Any]:
    """The states and facts of every case, from one run of the pinned specification."""
    done = subprocess.run(
        [str(path / ".venv" / "bin" / "python"), "-c", DRIVER],
        input=json.dumps(CASES),
        capture_output=True,
        text=True,
        cwd=path,
        check=False,
    )
    assert done.returncode == 0, done.stderr
    return json.loads(done.stdout)


@pytest.fixture(scope="module")
def pyspec() -> dict[str, Any]:
    """The output of the pyspec at `PIN` for this module's cases."""
    return run_pyspec(checkout())


def reserve_rewards(
    result: dict[str, Any],
    *,
    curve_with_reserve: bool = True,
    increments_with_reserve: bool = False,
    round_once: bool = False,
    share_rounds_down: bool = False,
) -> list[int]:
    """The reserve reward of each validator, written from the text of `process_reserve_rewards`.

    The keyword arguments give plausible wrong readings, which the cases must tell apart.
    """
    count = len(result["effective"])
    if result["epoch"] == 0 or result["leak"]:
        return [0] * count
    effective = result["effective"]
    active = max(GWEI, sum(effective[i] for i in result["active_current"]))
    reserve = sum(effective[i] for i in result["reserve_current"])
    per_increment = (
        GWEI * BASE_REWARD_FACTOR // isqrt(active + reserve if curve_with_reserve else active)
    )
    increments = (active + reserve if increments_with_reserve else active) // GWEI
    denominator = increments * WEIGHT_DENOMINATOR
    rewards = [0] * count
    for index in result["reserve_previous"]:
        if result["slashed"][index]:
            continue
        base = effective[index] // GWEI * per_increment
        numerators = [
            base * weight * (participating // GWEI)
            for weight, participating in zip(WEIGHTS, result["participating"], strict=True)
        ]
        if round_once:
            reward = sum(numerators) // denominator
        else:
            reward = sum(numerator // denominator for numerator in numerators)
        if share_rounds_down:
            rewards[index] = reward * (RESERVE_REWARD_QUOTIENT - 1) // RESERVE_REWARD_QUOTIENT
        else:
            rewards[index] = reward - reward // RESERVE_REWARD_QUOTIENT
    return rewards


def deltas(result: dict[str, Any]) -> list[int]:
    """What `process_reserve_rewards` added to each balance in the pyspec."""
    balances = result["balances"]
    return [after - before for before, after in zip(balances["mid"], balances["post"], strict=True)]


def config(case: dict[str, Any]) -> dict[str, int]:
    """The EthLib configuration of a case, with its upgrade epoch, or none for Heze."""
    return {
        **ethlib_config(case),
        "PQ_FORK_EPOCH": case["fork_epoch"] if case["fork"] == "pq" else FAR,
    }


def epoch_step(name: str, handler: str, state: bytes) -> bytes:
    """The state after one EthLib epoch step of a case."""
    case = CASES[name]
    fork = "pq" if case["fork"] == "pq" else "hegota"
    return consensus.process_epoch("minimal", fork, handler, state, config(case))


# The tests named `test_pyspec_*` check only the pinned specification, with no EthLib call.
# Each shows that a case reaches the outcome that it is built for.


def test_pin() -> None:
    # The pin that the cases were built against; a bump of the harness reruns them on the new one.
    assert PIN == "01c5c89433cd1c4602b5d08104ece6adb996987a"


@pytest.mark.parametrize("name", PQ_CASES)
def test_pyspec_reserve_rewards(name: str, pyspec: dict[str, Any]) -> None:
    # The pyspec pays exactly what the text of `process_reserve_rewards` says.
    assert deltas(pyspec[name]) == reserve_rewards(pyspec[name])


def test_pyspec_reserve_outcomes(pyspec: dict[str, Any]) -> None:
    # The genesis epoch and the leak pay nothing, though both have a reserve.
    for name in ("genesis", "inactivity_leak"):
        assert pyspec[name]["reserve_previous"] == [8, 9, 10, 11]
        assert not any(deltas(pyspec[name]))
    assert pyspec["inactivity_leak"]["leak"]
    # An ordinary reserve validator is paid, and the one at 31 ETH less than the others.
    ordinary = deltas(pyspec["ordinary"])
    assert ordinary[:8] == [0] * 8
    assert ordinary[8] == ordinary[9] == ordinary[11] > ordinary[10] > 0
    # The slashed replaced validator is in the reserve but is paid nothing; the other is paid.
    slashed = pyspec["slashed_replaced"]
    assert slashed["reserve_previous"] == [3, 4, 10, 11, 12, 13]
    assert slashed["slashed"][3]
    assert deltas(slashed)[3] == 0
    assert deltas(slashed)[4] == deltas(slashed)[10] > 0


def test_pyspec_replaced_handover(pyspec: dict[str, Any]) -> None:
    result = pyspec["replaced_handover"]
    # From its handover epoch, index 5 counts in the reserve and leaves the active set.
    assert 5 in result["reserve_current"]
    assert 5 not in result["active_current"]
    # In the previous epoch it was active, so it earns its ordinary rewards and no reserve reward.
    assert 5 in result["active_previous"]
    assert 5 not in result["reserve_previous"]
    assert deltas(result)[5] == 0
    # Before its handover epoch, index 6 is active and not in the reserve.
    assert 6 in result["active_current"]
    assert 6 not in result["reserve_current"]


@pytest.mark.parametrize("flag", [0, 1, 2])
def test_pyspec_truncation(flag: int, pyspec: dict[str, Any]) -> None:
    name = ("truncation_source", "truncation_target", "truncation_head")[flag]
    result = pyspec[name]
    effective = result["effective"]
    active = sum(effective[i] for i in result["active_current"])
    reserve = sum(effective[i] for i in result["reserve_current"])
    per_increment = GWEI * BASE_REWARD_FACTOR // isqrt(active + reserve)
    denominator = active // GWEI * WEIGHT_DENOMINATOR
    # The named flag's reward rounds down for every reserve validator.
    for index in result["reserve_previous"]:
        base = effective[index] // GWEI * per_increment
        assert base * WEIGHTS[flag] * (result["participating"][flag] // GWEI) % denominator
    # The share rounds down as well, so a ceiling of nine tenths would differ.
    assert reserve_rewards(result) != reserve_rewards(result, share_rounds_down=True)
    if name == "truncation_target":
        # Rounding the sum of the flags once would pay index 10 one gwei more.
        assert reserve_rewards(result) != reserve_rewards(result, round_once=True)
    if name == "truncation_head":
        # Nobody set the head flag, and its participating balance is still one increment.
        assert result["participating"][2] == GWEI


@pytest.mark.parametrize("name", ["ordinary", "mixed", "one_increment_reserve"])
def test_pyspec_reserve_totals(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec[name]
    # The base reward reads the active set and the reserve together.
    assert reserve_rewards(result) != reserve_rewards(result, curve_with_reserve=False)
    # The flags count the increments of the active set alone.
    assert reserve_rewards(result) != reserve_rewards(result, increments_with_reserve=True)


@pytest.mark.parametrize("name", PQ_CASES)
def test_pyspec_denominator(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec[name]
    # With a nonempty reserve after genesis, the active-only base reward changes the ordinary
    # rewards and penalties; with an empty reserve or at genesis, it does not.
    assert (result["active_only_mid"] != result["mid"]) == CASES[name]["denominator"]
    assert bool(result["reserve_current"]) or not CASES[name]["denominator"]


# The other tests compare EthLib with the pinned specification on the same inputs.
# A mismatch says whether EthLib matches the active-only base reward, the control.


def check(after: bytes, expected: str, active_only: str | None) -> None:
    """The whole state after an EthLib step against the pyspec state."""
    if after.hex() != expected and after.hex() == active_only:
        pytest.fail("EthLib matches the pyspec with the active-only base reward, not the pyspec")
    assert after.hex() == expected


@pytest.mark.parametrize("name", list(CASES))
def test_rewards_and_penalties(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec[name]
    after = epoch_step(name, "rewards_and_penalties", bytes.fromhex(result["pre"]))
    check(after, result["mid"], result.get("active_only_mid"))


@pytest.mark.parametrize("name", PQ_CASES)
def test_reserve_rewards(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec[name]
    after = epoch_step(name, "reserve_rewards", bytes.fromhex(result["mid"]))
    check(after, result["post"], None)


@pytest.mark.parametrize("name", PQ_CASES)
def test_epoch(name: str, pyspec: dict[str, Any]) -> None:
    # The whole PQ epoch transition, from the state before justification and finalization.
    result = pyspec[name]
    after = epoch_step(name, "epoch", bytes.fromhex(result["epoch_pre"]))
    check(after, result["epoch_post"], None)


@pytest.mark.parametrize("name", PQ_CASES)
def test_reward_steps(name: str, pyspec: dict[str, Any]) -> None:
    result = pyspec[name]
    middle = epoch_step(name, "rewards_and_penalties", bytes.fromhex(result["pre"]))
    after = epoch_step(name, "reserve_rewards", middle)
    check(after, result["post"], None)
