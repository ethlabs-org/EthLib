"""Write the known answer of the consolidation merge at the PQ upgrade."""

# The case pins `merge_consolidation_registrations` at spec 3d396fa7a (fork.md :79–212).
# The targets are found on the Heze state before any balance moves.
# A later entry of a source replaces its target in place, and a public key names its last validator.
# `retarget_pending_operations` moves the pending operations of a merged source to its target.
# Those are its pending consolidations and its partial withdrawals.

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
    state.validators[index].effective_balance = gwei - gwei % GWEI
    state.balances[index] = gwei


def _register_consolidation(spec, state, source, pubkey):
    state.validator_pq_registrations.append(
        spec.ValidatorPQRegistration(
            validator_index=source, pq_data=spec.PQ_CONSOLIDATION_PREFIX + pubkey
        )
    )


@with_phases(phases=[HEZE], other_phases=[PQ])
@spec_test
@with_state
def test_merge_retargets_pending_operations(spec, phases, state):
    """The merge of a Heze state whose entries chain, repeat a source and name a shared key.

    Validator 1 holds a key and also two consolidation entries, to 3 and then to 4.
    Validator 2 consolidates into 1, and validator 7 names the public key that 5 and 6 share.
    """
    post_spec = phases[PQ]
    for validator in state.validators:
        validator.withdrawal_credentials = (
            spec.COMPOUNDING_WITHDRAWAL_PREFIX + b"\x00" * 11 + ADDRESS
        )
    _set_balance(state, 1, 100 * GWEI)
    _set_balance(state, 2, 200 * GWEI + GWEI // 2)
    _set_balance(state, 3, 300 * GWEI)
    _set_balance(state, 4, 2000 * GWEI)
    _set_balance(state, 5, 50 * GWEI)
    _set_balance(state, 6, 60 * GWEI)
    _set_balance(state, 7, 70 * GWEI)
    # 5 and 6 share a public key, so the key names 6.
    state.validators[6].pubkey = state.validators[5].pubkey
    # Every validator but 2 and 7 holds a key.
    register_xmss_pubkeys(spec, state, [i for i in range(len(state.validators)) if i not in (2, 7)])
    _register_consolidation(spec, state, 1, state.validators[3].pubkey)
    _register_consolidation(spec, state, 2, state.validators[1].pubkey)
    _register_consolidation(spec, state, 1, state.validators[4].pubkey)
    _register_consolidation(spec, state, 7, state.validators[5].pubkey)
    for source, target in ((10, 1), (11, 2), (12, 3)):
        state.pending_consolidations.append(
            spec.PendingConsolidation(source_index=source, target_index=target)
        )
    for index in (1, 7, 3):
        state.pending_partial_withdrawals.append(
            spec.PendingPartialWithdrawal(validator_index=index, amount=GWEI, withdrawable_epoch=5)
        )
    keys = [r for r in state.validator_pq_registrations if r.pq_data[:24] != b"\x00" * 24]
    total = sum(state.balances)
    epoch = spec.get_current_epoch(state)
    pre = state.copy()

    post_spec.merge_consolidation_registrations(state)

    assert sum(state.balances) == total
    # The later entry of 1 replaces its target: 1 merges into 4, not 3.
    assert state.balances[3] == 300 * GWEI
    assert state.validators[3].effective_balance == 300 * GWEI
    assert state.balances[4] == 2100 * GWEI
    assert state.validators[4].effective_balance == 2100 * GWEI
    assert state.validators[4].withdrawal_credentials[1:3] == (8192).to_bytes(2, "little")
    # 1 moves first, so it then takes 2's balance; it is settled, and still exits.
    assert state.balances[1] == 200 * GWEI + GWEI // 2
    assert state.validators[1].effective_balance == 200 * GWEI
    assert state.balances[2] == 0
    # The shared key names 6, the last validator with it.
    assert state.balances[5] == 50 * GWEI
    assert state.balances[6] == 130 * GWEI
    assert state.validators[6].effective_balance == 130 * GWEI
    assert state.balances[7] == 0
    for source in (1, 2, 7):
        validator = state.validators[source]
        assert validator.exit_epoch == validator.withdrawable_epoch == epoch
    for source in (2, 7):
        assert state.validators[source].effective_balance == 0
    # Only the key registrations stay, in their order.
    assert list(state.validator_pq_registrations) == keys
    # Pending operations of a merged source move to its target.
    assert [c.target_index for c in state.pending_consolidations] == [4, 1, 3]
    assert [c.source_index for c in state.pending_consolidations] == [10, 11, 12]
    assert [w.validator_index for w in state.pending_partial_withdrawals] == [4, 6, 3]

    case = (
        OUT / "minimal/pq/fork/merge_consolidation_registrations/merge_retargets_pending_operations"
    )
    _write(case, "pre.ssz", pre.encode_bytes())
    _write(case, "post.ssz", state.encode_bytes())
