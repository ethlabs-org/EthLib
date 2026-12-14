"""Write the known answer of the registration pass at the PQ upgrade."""

# The case pins `process_validator_pq_registrations` at spec 60f972c2b (fork.md :162–203).
# The first loop switches a registered `0x01` validator to `0x02` unless its threshold is the minimum.
# It records the threshold of each validator that is then compounding.
# The second loop consolidates into a target that recorded a threshold, within the PQ cap.
# A target needs only its own registration; the PQ data and threshold of the entry are not read.
# The third loop gives each applied target its rounded balance as its effective balance.
# It raises each recorded threshold to its validator's effective balance, and returns them.
# The registrations and the pending queues stay.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_test, with_phases, with_state
from eth_consensus_specs.test.helpers.constants import HEZE, PQ
from eth_consensus_specs.test.helpers.pq.fork import register_xmss_pubkeys

OUT = Path(os.environ["PQ_VECTORS_OUT"])
ADDRESS = b"\x22" * 20
GWEI = 10**9


def _write(directory, name, data):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / name).write_bytes(data)


def _set_balance(state, index, gwei):
    state.validators[index].effective_balance = min(gwei - gwei % GWEI, 32 * GWEI)
    state.balances[index] = gwei


def _registration(state, index):
    return next(r for r in state.validator_pq_registrations if r.validator_index == index)


@with_phases(phases=[HEZE], other_phases=[PQ])
@spec_test
@with_state
def test_registrations_consolidate_and_raise_thresholds(spec, phases, state):
    """The registration pass of a Heze state with two consolidations into one target.

    Validators 2 and 3 register into 1, with 1's PQ data and thresholds 64 and 0.
    Validators 0 and 5 have `0x01` credentials, and 4 an out-of-range threshold.
    """
    post_spec = phases[PQ]
    for index, validator in enumerate(state.validators):
        prefix = (
            spec.ETH1_ADDRESS_WITHDRAWAL_PREFIX
            if index in (0, 5)
            else (spec.COMPOUNDING_WITHDRAWAL_PREFIX)
        )
        validator.withdrawal_credentials = prefix + b"\x00" * 11 + ADDRESS
    _set_balance(state, 0, 34 * GWEI)
    _set_balance(state, 1, 32 * GWEI)
    _set_balance(state, 2, 40 * GWEI + GWEI // 2)
    _set_balance(state, 3, 33 * GWEI)
    _set_balance(state, 4, 32 * GWEI)
    _set_balance(state, 5, 32 * GWEI)
    register_xmss_pubkeys(spec, state, [0, 1, 4, 5])
    _registration(state, 1).sweep_threshold = 64
    _registration(state, 4).sweep_threshold = 65535
    _registration(state, 5).sweep_threshold = 32
    target = _registration(state, 1)
    for source, threshold in ((2, 64), (3, 0)):
        state.validator_pq_registrations.append(
            spec.ValidatorPQRegistration(
                validator_index=source,
                target_index=1,
                pq_data=target.pq_data,
                sweep_threshold=threshold,
            )
        )
    state.pending_consolidations.append(spec.PendingConsolidation(source_index=10, target_index=2))
    state.pending_partial_withdrawals.append(
        spec.PendingPartialWithdrawal(validator_index=2, amount=GWEI, withdrawable_epoch=5)
    )
    total = sum(state.balances)
    epoch = spec.get_current_epoch(state)
    pre = state.copy()

    thresholds = post_spec.process_validator_pq_registrations(state)

    assert sum(state.balances) == total
    # 2 and 3 consolidate into 1, which holds a self-registration and a threshold.
    for source in (2, 3):
        assert state.balances[source] == 0
        assert state.validators[source].effective_balance == 0
        assert state.validators[source].exit_epoch == epoch
        assert state.validators[source].withdrawable_epoch == epoch
    # The target takes its rounded balance as its effective balance, and its threshold rises to it.
    assert state.balances[1] == 105 * GWEI + GWEI // 2
    assert state.validators[1].effective_balance == 105 * GWEI
    # Below the minimum, 0's threshold falls back to its Heze maximum, 32 ETH, so 0 stays `0x01`.
    # 5 asks for the minimum, so it stays `0x01` too; neither records a threshold.
    for index in (0, 5):
        assert state.validators[index] == pre.validators[index]
    # Out of range, 4's threshold falls back to its Heze maximum, the Electra cap.
    assert state.validators[4] == pre.validators[4]
    assert thresholds == {1: 105 * GWEI, 4: spec.MAX_EFFECTIVE_BALANCE_ELECTRA}
    # The registrations and both pending queues stay.
    assert state.validator_pq_registrations == pre.validator_pq_registrations
    assert state.pending_consolidations == pre.pending_consolidations
    assert state.pending_partial_withdrawals == pre.pending_partial_withdrawals

    case = (
        OUT
        / "minimal/pq/fork/process_validator_pq_registrations"
        / "registrations_consolidate_and_raise_thresholds"
    )
    _write(case, "pre.ssz", pre.encode_bytes())
    _write(case, "post.ssz", state.encode_bytes())


def _order_case(spec, post_spec, state, sources, name):
    """Run the registration pass with the consolidations of `sources` into 1, in that order."""
    state = state.copy()
    target = _registration(state, 1)
    for source in sources:
        state.validator_pq_registrations.append(
            spec.ValidatorPQRegistration(
                validator_index=source,
                target_index=1,
                pq_data=target.pq_data,
                sweep_threshold=target.sweep_threshold,
            )
        )
    total = sum(state.balances)
    epoch = spec.get_current_epoch(state)
    pre = state.copy()

    post_spec.process_validator_pq_registrations(state)

    applied, skipped = sources
    assert sum(state.balances) == total
    # The first source fits under the cap and moves; the second would exceed it and stays.
    assert state.balances[1] == pre.balances[1] + pre.balances[applied]
    assert state.balances[applied] == 0
    assert state.validators[applied].exit_epoch == epoch
    assert state.balances[skipped] == pre.balances[skipped]
    assert state.validators[skipped] == pre.validators[skipped]
    # The target counts its rounded balance at once, capped at `MAX_EFFECTIVE_BALANCE_PQ`.
    assert state.validators[1].effective_balance == post_spec.MAX_EFFECTIVE_BALANCE_PQ
    assert state.validators[1].withdrawal_credentials == pre.validators[1].withdrawal_credentials

    case = OUT / "minimal/pq/fork/process_validator_pq_registrations" / name
    _write(case, "pre.ssz", pre.encode_bytes())
    _write(case, "post.ssz", state.encode_bytes())
    return state


@with_phases(phases=[HEZE], other_phases=[PQ])
@spec_test
@with_state
def test_consolidations_into_one_target_depend_on_order(spec, phases, state):
    """Two consolidations into a target at 8,191 ETH, from sources at 2 and 1 ETH.

    The cap admits a target balance of 8,193 ETH, so only the first source in order applies.
    Validator 1 is the `0x02` target; every other validator has `0x01` credentials.
    The target's credentials hold 8,192 ETH in bytes 1-2, which the pass leaves as they are.
    """
    post_spec = phases[PQ]
    for index, validator in enumerate(state.validators):
        if index == 1:
            # 8,192 in increments of 1 ETH, little-endian.
            stored = (8192).to_bytes(2, "little")
            middle = stored + b"\x00" * 9
            prefix = spec.COMPOUNDING_WITHDRAWAL_PREFIX
        else:
            middle = b"\x00" * 11
            prefix = spec.ETH1_ADDRESS_WITHDRAWAL_PREFIX
        validator.withdrawal_credentials = prefix + middle + ADDRESS
    _set_balance(state, 1, 8191 * GWEI)
    _set_balance(state, 2, 2 * GWEI)
    _set_balance(state, 3, 1 * GWEI)
    register_xmss_pubkeys(spec, state, [1])
    _registration(state, 1).sweep_threshold = 2048
    limit = post_spec.MAX_EFFECTIVE_BALANCE_PQ + post_spec.EFFECTIVE_BALANCE_INCREMENT
    assert limit == 8193 * GWEI

    first = _order_case(spec, post_spec, state, (2, 3), "consolidations_order_two_then_one")
    second = _order_case(spec, post_spec, state, (3, 2), "consolidations_order_one_then_two")
    assert first.balances[1] == 8193 * GWEI
    assert second.balances[1] == 8192 * GWEI
