"""Write the known answer of the registration pass at the PQ upgrade."""

# The case pins `process_validator_pq_registrations` at spec 60f972c2b (fork.md :162–203).
# The first loop switches a registered `0x01` validator to `0x02` above the minimum threshold.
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
from eth_consensus_specs.test.pq.fork.test_pq_fork_consolidation_registrations import (
    prepare,
    register,
    set_balance,
)

import snappy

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

    filled, skipped = sources
    cap = post_spec.MAX_EFFECTIVE_BALANCE_PQ
    increment = post_spec.EFFECTIVE_BALANCE_INCREMENT
    assert sum(state.balances) == total
    # The first source fills the target to the cap (b2ac52cef).
    # It moves the smaller of its balance and the room below the cap.
    # The target is then at the cap, so the second is skipped.
    moved = min(pre.balances[filled], cap - pre.balances[1])
    remainder = pre.balances[filled] - moved
    assert state.balances[1] == pre.balances[1] + moved == cap
    assert state.balances[filled] == remainder
    source = state.validators[filled]
    assert source.effective_balance == min(
        pre.validators[filled].effective_balance, remainder - remainder % increment
    )
    if remainder == 0:
        # A drained source exits and is withdrawable at the upgrade epoch.
        assert source.exit_epoch == epoch
        assert source.withdrawable_epoch == epoch
    else:
        # A source that keeps a remainder keeps its epochs in the pass.
        assert source.exit_epoch == pre.validators[filled].exit_epoch
        assert source.withdrawable_epoch == pre.validators[filled].withdrawable_epoch
    assert state.balances[skipped] == pre.balances[skipped]
    assert state.validators[skipped] == pre.validators[skipped]
    # The target counts its rounded balance at once, capped at `MAX_EFFECTIVE_BALANCE_PQ`.
    assert state.validators[1].effective_balance == cap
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

    The first source in order fills the target to 8,192 ETH, and the second is skipped at the cap.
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
    assert post_spec.MAX_EFFECTIVE_BALANCE_PQ == 8192 * GWEI

    first = _order_case(spec, post_spec, state, (2, 3), "consolidations_order_two_then_one")
    second = _order_case(spec, post_spec, state, (3, 2), "consolidations_order_one_then_two")
    # Either order fills the target; the sources end differently.
    assert first.balances[1] == second.balances[1] == 8192 * GWEI
    # 2 moves 1 ETH and keeps 1 ETH; 3 is skipped and keeps its 1 ETH.
    assert (first.balances[2], first.balances[3]) == (1 * GWEI, 1 * GWEI)
    # 3 moves its 1 ETH and exits; 2 is skipped and keeps its 2 ETH.
    assert (second.balances[2], second.balances[3]) == (2 * GWEI, 0)


def _write_reftest(runner, handler, name, pre, post):
    """Write a case in the layout of the spec's reference tests, which `known-answers` reads."""
    case = OUT / "minimal/pq" / runner / handler / "pyspec_tests" / name
    _write(case, "pre.ssz_snappy", snappy.compress(pre.encode_bytes()))
    _write(case, "post.ssz_snappy", snappy.compress(post.encode_bytes()))
    manifest = (
        f"preset: minimal\nfork: pq\nrunner: {runner}\nhandler: {handler}\n"
        f"suite: pyspec_tests\ncase: {name}\n"
    )
    _write(case, "manifest.yaml", manifest.encode())
    if runner == "fork":
        _write(case, "meta.yaml", b"{fork: pq}\n")


@with_phases(phases=[HEZE], other_phases=[PQ])
@spec_test
@with_state
def test_partial_source_keeps_residual_apart_from_pending_credit(spec, phases, state):
    """A constructed direct-queue case, not a claim of reachability or of the later FIFO rule.

    S (1) consolidates into T (0), and X (2) has a pending consolidation into S, queued directly.
    T is at 8,161 ETH, so S moves 31 ETH and keeps a residual of 1.5 ETH (b2ac52cef).
    At the upgrade S keeps that residual, at effective balance 1 ETH, and exits as unregistered.
    The pending pair stays queued.
    When it is processed, X's effective balance, 7 ETH, moves from X to S.
    X keeps the 0.25 ETH above it, so the credit and the debit are both visible.
    No pending deposit names S or X.
    """
    post_spec = phases[PQ]
    target, source, other = 0, 1, 2
    prepare(spec, state, skip=(source, other))
    set_balance(state, target, 8161 * GWEI, 2048 * GWEI)
    set_balance(state, source, 32 * GWEI + GWEI // 2, 32 * GWEI)
    set_balance(state, other, 7 * GWEI + GWEI // 4, 7 * GWEI)
    register(spec, state, source, target=target)
    epoch = spec.get_current_epoch(state)
    state.pending_consolidations.append(
        spec.PendingConsolidation(source_index=other, target_index=source)
    )
    # X can complete one epoch later, as a queued consolidation would.
    state.validators[other].exit_epoch = epoch
    state.validators[other].withdrawable_epoch = epoch + 1
    assert len(state.pending_deposits) == 0
    total = sum(state.balances)
    pre = state.copy()

    post = post_spec.upgrade_to_pq(state.copy())

    # At the fork: T fills to the cap, and S keeps its residual with a rounded effective balance.
    fork_epoch = post.fork.epoch
    residual = 32 * GWEI + GWEI // 2 - 31 * GWEI
    assert sum(post.balances) == total
    assert post.balances[target] == post_spec.MAX_EFFECTIVE_BALANCE_PQ
    assert post.balances[source] == residual
    assert post.validators[source].effective_balance == residual - residual % GWEI == 1 * GWEI
    # S has no self-registration, so it exits at the upgrade as unregistered.
    assert post.validators[source].exit_epoch == fork_epoch
    assert post.validators[source].withdrawable_epoch == fork_epoch + (
        post_spec.config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
    )
    # X is untouched by the merge, and the pending pair is still queued.
    assert post.balances[other] == pre.balances[other]
    assert [(p.source_index, p.target_index) for p in post.pending_consolidations] == [
        (other, source)
    ]
    assert len(post.pending_deposits) == 0
    _write_reftest(
        "fork", "fork", "fork_partial_source_keeps_residual_apart_from_pending_credit", pre, post
    )

    after = post.copy()
    post_spec.process_pending_consolidations(after)

    # When processed: S gains X's effective balance, and X loses exactly that.
    credit = min(post.balances[other], post.validators[other].effective_balance)
    assert credit == 7 * GWEI
    assert after.balances[source] == residual + credit
    assert after.balances[other] == post.balances[other] - credit == GWEI // 4
    assert after.balances[target] == post.balances[target]
    assert sum(after.balances) == total
    assert len(after.pending_consolidations) == 0
    _write_reftest(
        "epoch_processing",
        "pending_consolidations",
        "partial_source_receives_pending_credit_after_upgrade",
        post,
        after,
    )
