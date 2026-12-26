"""The preferences that a proposer signs for one of its slots."""

# The specification's tests build the preferences without `get_signed_proposer_preferences`.

from eth_consensus_specs.test.context import (
    always_bls,
    get_copy_of_spec,
    spec_state_test,
    spec_with_config_overrides,
    with_gloas_and_later,
)
from eth_consensus_specs.test.helpers.block import build_empty_block
from eth_consensus_specs.test.helpers.execution_payload import commit_bid_to_execution_payload
from eth_consensus_specs.test.helpers.fork_choice import (
    get_genesis_forkchoice_store_and_block,
    tick_and_add_block,
    tick_store_to_slot,
)
from eth_consensus_specs.test.helpers.forks import is_post_izar
from eth_consensus_specs.test.helpers.keys import privkeys
from eth_consensus_specs.test.helpers.signatures import get_xmss_privkey
from eth_consensus_specs.test.helpers.state import state_transition_and_sign_block
from eth_consensus_specs.utils import xmss
from eth_utils import encode_hex


def add_block_at(spec, store, state, slot, test_steps):
    """Add a block at ``slot`` on ``state``, which becomes the state after it."""
    block = build_empty_block(spec, state, slot=slot)
    commit_bid_to_execution_payload(spec, state, block)
    signed_block = state_transition_and_sign_block(spec, state, block)
    yield from tick_and_add_block(spec, store, signed_block, test_steps)
    return signed_block.message.hash_tree_root()


def run_two_branches(spec, state):
    """
    Sign preferences on two branches, for slots whose proposers four blocks fix.

    ::

        genesis --- slot 5 --- slot 6 -------------- slot 9
                          \\------------- slot 7
    """
    assert spec.SLOTS_PER_EPOCH == 8
    test_steps = []
    store, anchor_block = get_genesis_forkchoice_store_and_block(spec, state)
    yield "anchor_state", state.copy()
    yield "anchor_block", anchor_block
    tick_store_to_slot(spec, store, state.slot, test_steps)

    genesis = anchor_block.hash_tree_root()
    yield from add_block_at(spec, store, state, 5, test_steps)
    other_state = state.copy()
    at_6 = yield from add_block_at(spec, store, state, 6, test_steps)
    at_7 = yield from add_block_at(spec, store, other_state, 7, test_steps)
    at_9 = yield from add_block_at(spec, store, state, 9, test_steps)
    yield "steps", test_steps

    # The proposers of epoch 1 follow from genesis, and those of epoch 2 from slot 7.
    #
    # Those of epoch 3 follow from slot 15, where slot 9 holds the last block.
    calls = []
    for name, head, slot, dependent_root in [
        ("current_epoch", at_9, 10, genesis),
        ("next_epoch", at_9, 17, at_6),
        ("next_epoch_other_branch", at_7, 17, at_7),
        ("last_slot_of_next_epoch", at_9, 23, at_6),
        ("after_next_epoch", at_9, 24, at_9),
    ]:
        validator_index = len(calls) + 3
        fee_recipient = spec.ExecutionAddress(bytes([len(calls) + 1]) * 20)
        gas_limit = 60_000_000 + len(calls)
        privkey = privkeys[validator_index]
        # A leaf of the test key, which holds the leaves 0 to `TEST_KEY_LEAVES - 1`.
        key = {"privkey": encode_hex(int(privkey).to_bytes(32, "big"))}
        arguments = [privkey]
        if is_post_izar(spec):
            leaf_index = 100 + len(calls)
            seed = spec.Bytes32(int(get_xmss_privkey(privkey)).to_bytes(32, "big"))
            key = {
                "privkey": encode_hex(seed),
                "leaf_index": leaf_index,
                "last_leaf": xmss.TEST_KEY_LEAVES - 1,
            }
            arguments = [seed, spec.Uint64(leaf_index)]
        signed = spec.get_signed_proposer_preferences(
            store,
            state,
            head,
            spec.Slot(slot),
            spec.ValidatorIndex(validator_index),
            fee_recipient,
            spec.Uint64(gas_limit),
            *arguments,
        )
        assert signed.message.dependent_root == dependent_root
        yield f"signed_{name}", signed
        calls.append(
            {
                "name": name,
                "head_root": encode_hex(head),
                "proposal_slot": slot,
                "validator_index": validator_index,
                "fee_recipient": encode_hex(fee_recipient),
                "target_gas_limit": gas_limit,
                **key,
                "signed": f"signed_{name}",
            }
        )
    yield "state", state
    yield "calls", calls


@with_gloas_and_later
@spec_state_test
@always_bls
def test_two_branches(spec, state):
    """Every fork is at epoch 0, so each signature is under the version of the fork."""
    yield from run_two_branches(spec, state)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_versions_of_two_forks(spec, state):
    """
    The fork is at epoch 2, and the calls sign for slots before it and from it.

    A signature is under the fork version of the epoch of its slot, whatever fork the state has.
    """
    # The state has the layout and the version of the fork from genesis.
    # That is no real chain, but it sets the version of the state apart from that of epoch 1.
    spec, config = spec_with_config_overrides(
        get_copy_of_spec(spec), {f"{spec.fork.upper()}_FORK_EPOCH": 2}
    )
    assert spec.compute_fork_version(spec.Epoch(1)) != state.fork.current_version
    assert spec.compute_fork_version(spec.Epoch(2)) == state.fork.current_version
    yield "config", "cfg", config
    yield from run_two_branches(spec, state)
