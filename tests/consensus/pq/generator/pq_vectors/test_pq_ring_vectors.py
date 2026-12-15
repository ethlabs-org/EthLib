"""Write the PQ ring known answers of tests/consensus/pq from the executable specification."""

# The withdrawal cases pin `process_withdrawals` for an exited builder with a long queue.
# Each holds the PQ state before and after one call.
#
# Each test asserts the claim of the spec test it follows.
# So a run that writes a case has also checked it.
#
# The attesting set cases that this file wrote pinned the core entry before pq-orbit 5f07d0fe8.
# From that commit they come from the spec's own reference tests, in `pyspec_tests`.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases
from eth_consensus_specs.test.helpers.constants import PQ

OUT = Path(os.environ["PQ_VECTORS_OUT"])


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
