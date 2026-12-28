"""The data columns that a node needs before it takes a payload, from Gloas on."""

# `is_data_available` asks the node for the columns to sample, and checks each one it gets.
# The specification leaves that request open, and by default its Python answers with no column.
# Here a block has two blobs, and the node holds a given set of the block's columns.
# The request raises when a column to sample is not among them, as the specification asks.
# It gives no column outside the sample.
# Each test states its verdict, and asserts that the specification gives it.
# The faults are at different places of the sample, so a check of one place misses some.

from random import Random

from eth_consensus_specs.test.context import (
    always_bls,
    expect_assertion_error,
    spec_state_test,
    with_gloas_and_later,
)
from eth_consensus_specs.test.helpers.blob import (
    build_block_with_blobs_for_next_slot,
    get_data_column_sidecars,
)
from eth_consensus_specs.test.helpers.execution_payload import (
    build_signed_execution_payload_envelope,
    commit_bid_to_execution_payload,
)
from eth_consensus_specs.test.helpers.fork_choice import (
    get_execution_payload_envelope_file_name,
    get_genesis_forkchoice_store_and_block,
    get_sidecar_file_name,
    output_head_check,
    tick_and_add_block,
    tick_store_to_slot,
)
from eth_consensus_specs.test.helpers.state import state_transition_and_sign_block

# Any node ID serves: it only selects which columns the node samples.
NODE_ID = 7


def sampled_columns(spec):
    """The columns that the node samples, by the specification's custody functions."""
    groups = spec.get_custody_groups(spec.NodeID(NODE_ID), spec.config.SAMPLES_PER_SLOT)
    return [column for group in groups for column in spec.compute_columns_for_custody_group(group)]


def block_with_two_blobs(spec, state, seed):
    """A signed block for the next slot, the state after it, and its columns."""
    post_state = state.copy()
    block, blobs, _, _ = build_block_with_blobs_for_next_slot(
        spec, post_state, rng=Random(seed), blob_count=2
    )
    commit_bid_to_execution_payload(spec, post_state, block)
    signed_block = state_transition_and_sign_block(spec, post_state, block)
    return signed_block, post_state, get_data_column_sidecars(spec, signed_block, blobs)


def add_envelope(spec, store, signed_block, signed_envelope, held, test_steps, valid):
    """Give the store the envelope while the node holds the columns ``held``."""
    sampled = sampled_columns(spec)
    asked = []

    def retrieve_column_sidecars_and_kzg_commitments(beacon_block_root):
        asked.append(beacon_block_root)
        by_index = {sidecar.index: sidecar for sidecar in held}
        assert all(column in by_index for column in sampled), "a column to sample is not held"
        bid = signed_block.message.body.signed_execution_payload_bid.message
        return [by_index[column] for column in sampled], bid.blob_kzg_commitments

    file_name = get_execution_payload_envelope_file_name(signed_envelope)
    yield file_name, signed_envelope
    for sidecar in held:
        yield get_sidecar_file_name(sidecar), sidecar

    original = spec.retrieve_column_sidecars_and_kzg_commitments
    spec.retrieve_column_sidecars_and_kzg_commitments = retrieve_column_sidecars_and_kzg_commitments
    try:
        if valid:
            spec.on_execution_payload_envelope(store, signed_envelope)
        else:
            expect_assertion_error(
                lambda: spec.on_execution_payload_envelope(store, signed_envelope)
            )
    finally:
        spec.retrieve_column_sidecars_and_kzg_commitments = original

    root = signed_block.message.hash_tree_root()
    assert asked == [root]
    assert (root in store.payloads) == valid
    status = spec.PAYLOAD_STATUS_FULL if valid else spec.PAYLOAD_STATUS_EMPTY
    assert spec.get_head(store) == spec.ForkChoiceNode(root=root, payload_status=status)
    test_steps.append(
        {
            "execution_payload": file_name,
            "sampled": [int(column) for column in sampled],
            "columns": [get_sidecar_file_name(sidecar) for sidecar in held],
            "valid": valid,
        }
    )
    output_head_check(spec, store, test_steps)


def run_payload_columns(spec, state, change, valid):
    """
    Give the store the envelope of a block, with the columns that ``change`` returns.

    ``change`` takes the sampled columns of the block, and another block's at the same indices.
    It also takes a column of the block that the node does not sample.

    A rejected envelope comes again with every column, and the store then takes it.
    So nothing but the columns rejected it.
    """
    test_steps = []
    store, anchor_block = get_genesis_forkchoice_store_and_block(spec, state)
    yield "anchor_state", state
    yield "anchor_block", anchor_block
    tick_store_to_slot(spec, store, state.slot, test_steps)

    signed_block, post_state, columns = block_with_two_blobs(spec, state, seed=1)
    _, _, other_columns = block_with_two_blobs(spec, state, seed=2)
    yield from tick_and_add_block(spec, store, signed_block, test_steps)
    envelope = build_signed_execution_payload_envelope(
        spec, post_state, signed_block.message.hash_tree_root(), signed_block
    )

    sampled = sampled_columns(spec)
    held = [columns[column] for column in sampled]
    changed = change(
        [sidecar.copy() for sidecar in held],
        [other_columns[column] for column in sampled],
        next(sidecar.copy() for sidecar in columns if sidecar.index not in sampled),
    )
    yield from add_envelope(spec, store, signed_block, envelope, changed, test_steps, valid)
    if not valid:
        yield from add_envelope(spec, store, signed_block, envelope, held, test_steps, True)
    yield "steps", test_steps


@with_gloas_and_later
@spec_state_test
@always_bls
def test_every_sampled_column(spec, state):
    """The node holds each column that it samples."""
    yield from run_payload_columns(spec, state, lambda held, other, extra: held, valid=True)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_one_column_missing(spec, state):
    """
    The node does not hold the third column that it samples.

    It holds another valid column, so it holds as many as it samples.
    """

    def change(held, other, extra):
        return [*held[:2], *held[3:], extra]

    yield from run_payload_columns(spec, state, change, valid=False)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_one_wrong_proof(spec, state):
    """The second cell of the fourth column has the proof of the first cell."""

    def change(held, other, extra):
        proofs = held[3].kzg_proofs
        assert proofs[0] != proofs[1]
        proofs[1] = proofs[0]
        return held

    yield from run_payload_columns(spec, state, change, valid=False)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_one_cell_short(spec, state):
    """The fifth column has a valid cell and proof for the first blob, and none for the second."""

    def change(held, other, extra):
        held[4].column = spec.DataColumn(data=list(held[4].column)[:1])
        held[4].kzg_proofs = spec.KZGProofs(data=list(held[4].kzg_proofs)[:1])
        return held

    yield from run_payload_columns(spec, state, change, valid=False)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_one_column_of_another_block(spec, state):
    """The first column is that of another block, valid for the commitments of that block."""

    def change(held, other, extra):
        assert other[0].index == held[0].index
        assert other[0].beacon_block_root != held[0].beacon_block_root
        return [other[0], *held[1:]]

    yield from run_payload_columns(spec, state, change, valid=False)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_one_column_names_another_block(spec, state):
    """
    The last column has the right cells and proofs, and names another block.

    `is_data_available` does not read that name, so the store takes the payload.
    """

    def change(held, other, extra):
        held[-1].beacon_block_root = other[-1].beacon_block_root
        return held

    yield from run_payload_columns(spec, state, change, valid=True)


@with_gloas_and_later
@spec_state_test
@always_bls
def test_wrong_proof_outside_the_sample(spec, state):
    """The node also holds a column with a wrong proof, which it does not sample."""

    def change(held, other, extra):
        assert extra.kzg_proofs[0] != extra.kzg_proofs[1]
        extra.kzg_proofs[1] = extra.kzg_proofs[0]
        return [extra, *held]

    yield from run_payload_columns(spec, state, change, valid=True)
