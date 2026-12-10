"""Write the PQ ring known answers of tests/consensus/pq from the executable specification.

The cases pin the core entry of `update_core` at pq-fast/gloas-min-ring b46f3d41e: a freed core
seat is charged to the entry budget, which gains the effective balance that left.

Each case holds the PQ state before and after `process_attesting_set_update`, in plain SSZ, and the
configuration values the case overrides, in `config.yaml`. Each test asserts the claim of the
spec test it follows, so a run that writes a case has also checked it.
"""

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_configured_state_test, with_phases
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.helpers.epoch_processing import (
    run_epoch_processing_from,
    run_epoch_processing_to,
    run_process_slots_up_to_epoch_boundary,
)
from eth_consensus_specs.test.helpers.pq.attesting_set import (
    get_core,
    NO_ORBIT,
    remove_from_attesting_sets,
)
from eth_consensus_specs.test.helpers.state import next_epoch

OUT = Path(os.environ["PQ_VECTORS_OUT"])

ETH = 10**9
CAP = 48
NO_CHURN = {"CONSOLIDATION_CHURN_LIMIT_QUOTIENT": 2**40}
CONFIG = {**NO_ORBIT, **NO_CHURN, "CORE_SIZE": CAP}
CASES = OUT / "minimal/pq/epoch_processing/attesting_set_update"


def _write_case(name, pre, post):
    directory = CASES / name
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "pre.ssz").write_bytes(pre.encode_bytes())
    (directory / "post.ssz").write_bytes(post.encode_bytes())
    lines = [f"{key}: {value}" for key, value in sorted(CONFIG.items())]
    (directory / "config.yaml").write_text("\n".join(lines) + "\n")


def _update(spec, state, name):
    """Run the next epoch transition as `process_slots` does, and write the update within it as the
    case `name`."""
    run_process_slots_up_to_epoch_boundary(spec, state)
    spec.process_slot(state)
    run_epoch_processing_to(
        spec, state, "process_attesting_set_update", enable_slots_processing=False
    )
    pre = state.copy()
    spec.process_attesting_set_update(state)
    _write_case(name, pre, state)
    run_epoch_processing_from(spec, state, "process_attesting_set_update")
    state.slot += 1


def _outside_core(spec, state):
    outside = list(range(CAP, len(state.validators)))
    for index in outside:
        remove_from_attesting_sets(spec, state, index)
    return outside


def _target_epoch(spec, state):
    return spec.get_current_epoch(state) + spec.MIN_SEED_LOOKAHEAD + 1


def _set_effective_balance(state, index, eth):
    state.validators[index].effective_balance = eth * ETH
    state.balances[index] = eth * ETH


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_seat_freed_during_leak_refills_after_it(spec, state):
    """test_seat_freed_during_leak_refills_after_it, as two cases.

    `..._leak`: during the leak the seat stays empty and the budget keeps the leaver's balance.
    `..._after_leak`: once finality resumes, that balance refills the seat, with no churn.
    """
    for _ in range(spec.MIN_EPOCHS_TO_INACTIVITY_PENALTY + 2):
        next_epoch(spec, state)
    assert spec.is_in_inactivity_leak(state)
    outside = _outside_core(spec, state)
    leaver = 0
    state.validators[leaver].exit_epoch = spec.get_current_epoch(state)
    epoch = _target_epoch(spec, state)
    _update(spec, state, "seat_freed_during_leak_leak")
    assert spec.is_in_inactivity_leak(state)
    assert len(get_core(spec, state, epoch)) == CAP - 1
    assert state.core_entry_balance == state.validators[leaver].effective_balance

    # Finality resumes before the next epoch's update.
    state.finalized_checkpoint.epoch = spec.get_previous_epoch(state)
    _update(spec, state, "seat_freed_during_leak_after_leak")
    assert not spec.is_in_inactivity_leak(state)
    core = get_core(spec, state, epoch + 1)
    assert outside[0] in core
    assert len(core) == CAP
    assert state.core_entry_balance == 0


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_seat_freed_by_exit_refills_with_equal_balance(spec, state):
    """test_seat_freed_by_exit_refills_with_equal_balance: with no churn, the seat of a 32 ETH
    leaver is filled by a candidate of 32 ETH, funded by what left."""
    next_epoch(spec, state)
    outside = _outside_core(spec, state)
    leaver = 0
    epoch = _target_epoch(spec, state)
    state.validators[leaver].exit_epoch = epoch
    assert spec.get_core_entry_churn_limit(state) == 0
    assert state.core_entry_balance == 0
    assert state.validators[outside[0]].effective_balance == (
        state.validators[leaver].effective_balance
    )
    _update(spec, state, "seat_freed_by_exit_refills_with_equal_balance")
    core = get_core(spec, state, epoch)
    assert leaver not in core
    assert outside[0] in core
    assert outside[1] not in core
    assert len(core) == CAP
    assert state.core_entry_balance == 0


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_larger_entrant_waits_for_excess_over_freed_seat(spec, state):
    """test_larger_entrant_waits_for_excess_over_freed_seat: a candidate of
    `MAX_EFFECTIVE_BALANCE_PQ` waits for the excess over a freed 32 ETH seat, the seat stays empty,
    and the budget keeps what left."""
    next_epoch(spec, state)
    outside = _outside_core(spec, state)
    big = outside[0]
    _set_effective_balance(state, big, spec.MAX_EFFECTIVE_BALANCE_PQ // ETH)
    leaver = 0
    assert state.validators[leaver].effective_balance == 32 * ETH
    epoch = _target_epoch(spec, state)
    state.validators[leaver].exit_epoch = epoch
    _update(spec, state, "larger_entrant_waits_for_excess_over_freed_seat")
    core = get_core(spec, state, epoch)
    assert big not in core
    assert outside[1] not in core
    assert len(core) == CAP - 1
    assert state.core_entry_balance == 32 * ETH
