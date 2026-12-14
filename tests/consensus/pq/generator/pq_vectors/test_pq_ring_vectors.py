"""Write the PQ ring known answers of tests/consensus/pq from the executable specification."""

# The attesting set cases pin the core entry of `update_core` at pq-fast/gloas-min-ring 41b45ffff.
# A freed core seat is charged to the entry budget, which gains the effective balance that left.
# A leak banks at most `MAX_EFFECTIVE_BALANCE_PQ` of it.
#
# Each holds the PQ state before and after `process_attesting_set_update`, in plain SSZ.
# It also holds the configuration values the case overrides, in `config.yaml`.
#
# The withdrawal cases pin `process_withdrawals` for an exited builder with a long queue.
# Each holds the PQ state before and after one call.
#
# `test_slashed_member_credits_landed_balance` pins that a slashed core member is credited at
# the effective balance a consolidation landed on it, at pq-orbit abe21137e.
#
# Each test asserts the claim of the spec test it follows.
# So a run that writes a case has also checked it.

import os
from pathlib import Path

from eth_consensus_specs.test.context import (
    spec_configured_state_test,
    spec_state_test,
    with_phases,
)
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.helpers.epoch_processing import (
    run_epoch_processing_from,
    run_epoch_processing_to,
    run_process_slots_up_to_epoch_boundary,
)
from eth_consensus_specs.test.helpers.pq.attesting_set import (
    NO_ORBIT,
    get_core,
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
    """Run the next epoch transition as `process_slots` does, and write its update as `name`."""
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
    """
    Make the core of every held attesting set the first `CAP` validators, and leave out the others.

    It does what `outside_core` of the spec test does.
    The test genesis puts every validator in the core, more than `CAP`.
    """
    outside = list(range(CAP, len(state.validators)))
    core = [index for index in range(len(state.validators)) if index not in outside]
    for attesting_set in state.attesting_sets:
        attesting_set.core = core
    for index in outside:
        remove_from_attesting_sets(spec, state, index)
    return outside


def _target_epoch(spec, state):
    return spec.get_current_epoch(state) + spec.MIN_SEED_LOOKAHEAD + 1


def _set_effective_balance(state, index, eth):
    state.validators[index].effective_balance = eth * ETH
    state.balances[index] = eth * ETH


def _set_max_balance(spec, state, index):
    """
    Give the validator `MAX_EFFECTIVE_BALANCE_PQ`, with compounding credentials that cap it there.

    It does what `set_max_balance` of the spec test does.
    """
    max_eth = spec.MAX_EFFECTIVE_BALANCE_PQ // ETH
    validator = state.validators[index]
    validator.withdrawal_credentials = (
        spec.COMPOUNDING_WITHDRAWAL_PREFIX
        + int(max_eth).to_bytes(2, "little")
        + b"\x00" * 9
        + validator.withdrawal_credentials[12:]
    )
    _set_effective_balance(state, index, max_eth)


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
    assert len(set(outside).intersection(core)) == 1
    assert len(core) == CAP
    assert state.core_entry_balance == 0


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_seat_freed_by_exit_refills_with_equal_balance(spec, state):
    """
    test_seat_freed_by_exit_refills_with_equal_balance, with no churn.

    The seat of a 32 ETH leaver is filled by a candidate of 32 ETH, funded by what left.
    """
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
    assert len(set(outside).intersection(core)) == 1
    assert len(core) == CAP
    assert state.core_entry_balance == 0


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_larger_entrant_waits_for_excess_over_freed_seat(spec, state):
    """
    test_larger_entrant_waits_for_excess_over_freed_seat.

    A candidate of `MAX_EFFECTIVE_BALANCE_PQ` waits for the excess over a freed 32 ETH seat.
    The seat stays empty, and the budget keeps what left.
    """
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


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_leak_banks_at_most_max_effective_balance(spec, state):
    """test_leak_banks_at_most_max_effective_balance (spec 56c37e91b), as three cases.

    `..._leak`: two core validators of `MAX_EFFECTIVE_BALANCE_PQ` leave during a leak.
    The budget banks one `MAX_EFFECTIVE_BALANCE_PQ`.
    `..._after_leak`: once finality resumes, the banked balance refills one seat.
    `..._later`: a later departure funds the other.
    """
    first, second, later = 0, 1, 2
    for index in (first, second, later):
        _set_max_balance(spec, state, index)
    for _ in range(spec.MIN_EPOCHS_TO_INACTIVITY_PENALTY + 2):
        next_epoch(spec, state)
    assert spec.is_in_inactivity_leak(state)
    outside = _outside_core(spec, state)
    for index in outside[:2]:
        _set_max_balance(spec, state, index)

    # Both leave during the leak.
    for index in (first, second):
        state.validators[index].exit_epoch = spec.get_current_epoch(state)
    epoch = _target_epoch(spec, state)
    _update(spec, state, "leak_banks_at_most_max_effective_balance_leak")
    assert spec.is_in_inactivity_leak(state)
    assert len(get_core(spec, state, epoch)) == CAP - 2
    assert state.core_entry_balance == spec.MAX_EFFECTIVE_BALANCE_PQ

    # Finality resumes: the banked balance refills one seat.
    state.finalized_checkpoint.epoch = spec.get_previous_epoch(state)
    epoch = _target_epoch(spec, state)
    _update(spec, state, "leak_banks_at_most_max_effective_balance_after_leak")
    assert not spec.is_in_inactivity_leak(state)
    core = get_core(spec, state, epoch)
    (waiting,) = set(outside[:2]).difference(core)
    assert len(core) == CAP - 1
    assert state.core_entry_balance == 0

    # A later departure funds the other.
    for index in (later, waiting):
        _set_max_balance(spec, state, index)
    state.finalized_checkpoint.epoch = spec.get_previous_epoch(state)
    epoch = _target_epoch(spec, state)
    state.validators[later].exit_epoch = epoch
    _update(spec, state, "leak_banks_at_most_max_effective_balance_later")
    core = get_core(spec, state, epoch)
    assert later not in core
    assert waiting in core
    assert len(core) == CAP - 1


@with_phases([PQ])
@spec_configured_state_test(CONFIG)
def test_slashed_member_credits_landed_balance(spec, state):
    """
    A slashed member of the next core leaves with the balance a consolidation landed on it.

    The consolidation was queued before the slashing, and `process_pending_consolidations` skips
    only a slashed source. The effective balances are refreshed before the core update.
    So `departed_balance` is the target's effective balance after the landing,
    not the one it held before the boundary.
    A candidate of `MAX_EFFECTIVE_BALANCE_PQ` waits, so the budget keeps exactly what left.
    """
    next_epoch(spec, state)
    outside = _outside_core(spec, state)
    target, source, waiting = 0, outside[0], outside[1]
    # Compounding credentials let the target's effective balance rise past 32 ETH.
    _set_max_balance(spec, state, target)
    _set_effective_balance(state, target, 32)
    _set_max_balance(spec, state, waiting)
    # The source has exited and is withdrawable, so its consolidation lands at the next boundary.
    current = spec.get_current_epoch(state)
    state.validators[source].exit_epoch = current
    state.validators[source].withdrawable_epoch = current
    state.pending_consolidations.append(
        spec.PendingConsolidation(source_index=source, target_index=target)
    )
    spec.slash_validator(state, target)
    epoch = _target_epoch(spec, state)
    # Before the boundary the target is slashed and still a member of the next core.
    assert target in get_core(spec, state, epoch - 1)
    assert spec.get_core_entry_churn_limit(state) == 0
    before = state.validators[target].effective_balance
    bank = state.core_entry_balance
    assert before == 32 * ETH

    _update(spec, state, "slashed_member_credits_landed_balance")
    landed = state.validators[target].effective_balance
    core = get_core(spec, state, epoch)
    assert len(state.pending_consolidations) == 0
    assert landed > before
    assert target not in core
    assert waiting not in core
    assert len(core) == CAP - 1
    # The update credits the landed balance; a read before the boundary would give `bank + before`.
    assert state.core_entry_balance == bank + landed
    assert state.core_entry_balance != bank + before


WITHDRAWALS = OUT / "minimal/pq/operations/withdrawals"


@with_phases([PQ])
@spec_state_test
def test_builder_withdrawable_with_queue_longer_than_a_payload_is_not_overpaid(spec, state):
    """
    test_builder_withdrawable_with_queue_longer_than_a_payload_is_not_overpaid (spec 41b45ffff).

    It writes one case per `process_withdrawals` call, named `..._step_<k>`.
    A builder withdrawable at once has more pending withdrawals than one payload carries.
    It is paid exactly its balance.
    """
    builder_index = 0
    builder = state.builders[builder_index]
    balance = int(builder.balance)
    queued = int(spec.MAX_WITHDRAWALS_PER_PAYLOAD) + 2
    amount = balance // (2 * queued)
    assert amount > 0
    builder.withdrawable_epoch = spec.get_current_epoch(state)
    for _ in range(queued):
        state.builder_pending_withdrawals.append(
            spec.BuilderPendingWithdrawal(
                fee_recipient=spec.ExecutionAddress(b"\x42" * 20),
                amount=amount,
                builder_index=builder_index,
            )
        )
    validator_index = spec.convert_builder_index_to_validator_index(builder_index)

    paid = 0
    for step in range(2 * queued):
        state.latest_block_hash = state.latest_execution_payload_bid.block_hash
        pre = state.copy()
        spec.process_withdrawals(state)
        directory = WITHDRAWALS / f"builder_withdrawable_with_long_queue_step_{step}"
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "pre.ssz").write_bytes(pre.encode_bytes())
        (directory / "post.ssz").write_bytes(state.encode_bytes())
        paid += sum(
            int(withdrawal.amount)
            for withdrawal in state.payload_expected_withdrawals
            if withdrawal.validator_index == validator_index
        )
        if (
            len(state.builder_pending_withdrawals) == 0
            and state.builders[builder_index].balance == 0
        ):
            break

    assert len(state.builder_pending_withdrawals) == 0
    assert state.builders[builder_index].balance == 0
    assert paid == balance
