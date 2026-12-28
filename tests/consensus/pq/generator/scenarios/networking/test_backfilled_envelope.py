"""The two checks of a payload envelope that a node backfills, from Gloas on."""

# No test of the specification calls either check.

from eth_consensus_specs.test.context import (
    always_bls,
    expect_assertion_error,
    fork_epochs_at_genesis,
    get_copy_of_spec,
    spec_state_test,
    spec_test,
    spec_with_config_overrides,
    with_gloas_and_later,
    with_phases,
    with_state,
)
from eth_consensus_specs.test.helpers.block import (
    build_empty_block,
    build_empty_block_for_next_slot,
)
from eth_consensus_specs.test.helpers.constants import GLOAS, HEZE, IZAR
from eth_consensus_specs.test.helpers.execution_payload import (
    build_empty_execution_payload,
    build_execution_payload_envelope,
    commit_bid_to_execution_payload,
)
from eth_consensus_specs.test.helpers.izar.registrations import register_xmss_pubkeys
from eth_consensus_specs.test.helpers.keys import builder_privkeys, privkeys
from eth_consensus_specs.test.helpers.signatures import sign
from eth_consensus_specs.test.helpers.state import (
    next_epoch,
    state_transition_and_sign_block,
    transition_to,
)
from eth_utils import encode_hex


def verdict(function):
    """Whether a check of the specification passes."""
    try:
        function()
    except AssertionError:
        return False
    return True


@with_gloas_and_later
@spec_state_test
def test_envelope(spec, state):
    """
    Check an envelope against its block and the child of the block.

    Each rejected call fails one condition.
    """
    requests = spec.ExecutionRequests(
        withdrawals=spec.WithdrawalRequests(
            data=[
                spec.WithdrawalRequest(
                    source_address=spec.ExecutionAddress(b"\x22" * 20),
                    validator_pubkey=spec.BLSPubkey(b"\x11" * 48),
                    amount=spec.FULL_EXIT_REQUEST_AMOUNT,
                )
            ]
        )
    )
    # The parent of the block is not genesis, so that no root or hash is zero.
    parent = build_empty_block_for_next_slot(spec, state)
    commit_bid_to_execution_payload(spec, state, parent)
    state_transition_and_sign_block(spec, state, parent)
    block = build_empty_block_for_next_slot(spec, state)
    block.body.signed_execution_payload_bid.message.execution_requests_root = (
        requests.hash_tree_root()
    )
    commit_bid_to_execution_payload(spec, state, block, execution_requests=requests)
    signed_block = state_transition_and_sign_block(spec, state, block)
    envelope = build_execution_payload_envelope(
        spec, state, block.hash_tree_root(), signed_block.message, requests
    )
    parent_hash = state.latest_block_hash
    next_block = build_empty_block_for_next_slot(spec, state)

    def child_of(block_hash):
        child = next_block.copy()
        child.body.signed_execution_payload_bid.message.parent_block_hash = block_hash
        return child

    child = child_of(envelope.payload.block_hash)
    yield "block", block
    yield "child", child
    other_root = spec.Root(b"\x33" * 32)
    other_hash = spec.Hash32(b"\x44" * 32)

    calls = []

    def call(name, valid, change=None, child_name="child", child=child, valid_block_hash=True):
        changed = envelope.copy()
        if change is not None:
            change(changed)
        asked = []

        class Engine(spec.NoopExecutionEngine):
            def is_valid_block_hash(self, payload, parent_beacon_block_root, requests_list):
                asked.append((payload, parent_beacon_block_root, requests_list))
                return valid_block_hash

        got = verdict(
            lambda: spec.verify_backfilled_execution_payload_envelope(
                block, child, changed, Engine()
            )
        )
        assert got == valid, name
        assert len(asked) == (valid or not valid_block_hash)
        for _, parent_root, requests_list in asked:
            assert parent_root == block.parent_root
            assert [bytes(r) for r in requests_list] == [
                bytes(r) for r in spec.get_execution_requests_list(requests)
            ]
        calls.append(
            {
                "name": name,
                "child": child_name,
                "envelope": f"envelope_{name}",
                "valid_block_hash": valid_block_hash,
                "valid": valid,
            }
        )
        return f"envelope_{name}", changed

    def set_payload(field, value):
        return lambda changed: setattr(changed.payload, field, value)

    def set_field(field, value):
        return lambda changed: setattr(changed, field, value)

    yield call("matches", True)
    # The block hash that the next block builds on is that of the parent payload.
    empty_child = child_of(parent_hash)
    yield "child_of_empty", empty_child
    yield call("child_of_empty", False, child_name="child_of_empty", child=empty_child)
    yield call("builder_index", False, set_field("builder_index", spec.BuilderIndex(0)))
    yield call("gas_limit", False, set_payload("gas_limit", envelope.payload.gas_limit + 1))
    yield call("slot_number", False, set_payload("slot_number", block.slot + 1))
    yield call("beacon_block_root", False, set_field("beacon_block_root", other_root))
    yield call("parent_beacon_block_root", False, set_field("parent_beacon_block_root", other_root))
    yield call("prev_randao", False, set_payload("prev_randao", spec.Bytes32(other_hash)))
    # The next block builds on the other hash too, so only the bid disagrees.
    other_child = child_of(other_hash)
    yield "child_of_other_hash", other_child
    yield call(
        "block_hash",
        False,
        set_payload("block_hash", other_hash),
        child_name="child_of_other_hash",
        child=other_child,
    )
    yield call("parent_hash", False, set_payload("parent_hash", other_hash))
    yield call(
        "execution_requests", False, set_field("execution_requests", spec.ExecutionRequests())
    )
    yield call("invalid_block_hash", False, valid_block_hash=False)
    yield (
        "requests_list",
        "data",
        [encode_hex(bytes(r)) for r in spec.get_execution_requests_list(requests)],
    )
    yield "calls", calls


def signed_envelope(spec, state, block, builder_index, privkey, domain_type=None, version=None):
    """An envelope for ``block`` with the signature of ``privkey``."""
    message = spec.ExecutionPayloadEnvelope(
        payload=build_empty_execution_payload(spec, state),
        builder_index=builder_index,
        beacon_block_root=block.hash_tree_root(),
        parent_beacon_block_root=block.parent_root,
    )
    if version is None:
        version = spec.compute_fork_version(spec.compute_epoch_at_slot(block.slot))
    domain = spec.compute_domain(
        domain_type or spec.DOMAIN_BEACON_BUILDER, version, state.genesis_validators_root
    )
    signature = sign(spec, privkey, spec.compute_signing_root(message, domain))
    return spec.SignedExecutionPayloadEnvelope(message=message, signature=signature)


def signature_call(check, name, block_name, block_fork, signed, valid, calls):
    """Record the verdict of ``check``, which must be ``valid``."""
    if valid:
        check(signed)
    else:
        expect_assertion_error(lambda: check(signed))
    calls.append(
        {
            "name": name,
            "block": block_name,
            "block_fork": block_fork,
            "envelope": f"envelope_{name}",
            "valid": valid,
        }
    )
    return f"envelope_{name}", signed


@with_gloas_and_later
@spec_state_test
@always_bls
def test_signature(spec, state):
    """Check signatures of the proposer, of builders and of builders that the state lost."""
    next_epoch(spec, state)
    block = build_empty_block(spec, state, slot=state.slot + 1)
    epoch = spec.compute_epoch_at_slot(block.slot)
    transition_to(spec, state, block.slot)
    # Builder 0 is from before the epoch of the block, and builder 1 got its index in that epoch.
    assert state.builders[0].deposit_epoch < epoch
    state.builders[1].deposit_epoch = epoch
    past_registry = spec.BuilderIndex(len(state.builders))
    yield "state", state
    yield "block", block

    proposer_key = privkeys[block.proposer_index]
    other_key = privkeys[block.proposer_index + 1]
    self_build = spec.BUILDER_INDEX_SELF_BUILD
    calls = []

    def check(signed):
        spec.verify_backfilled_execution_payload_envelope_signature(state, block, signed)

    for name, builder_index, key, domain_type, valid in [
        ("self_build", self_build, proposer_key, None, True),
        ("self_build_wrong_key", self_build, other_key, None, False),
        ("self_build_wrong_domain", self_build, proposer_key, spec.DOMAIN_BEACON_PROPOSER, False),
        ("builder", 0, builder_privkeys[0], None, True),
        ("builder_wrong_key", 0, builder_privkeys[1], None, False),
        ("builder_from_epoch_of_block", 1, other_key, None, True),
        ("builder_past_registry", past_registry, other_key, None, True),
    ]:
        signed = signed_envelope(
            spec, state, block, spec.BuilderIndex(builder_index), key, domain_type
        )
        yield signature_call(check, name, "block", spec.fork, signed, valid, calls)
    yield "calls", calls


@with_phases(phases=[GLOAS, HEZE], other_phases=[HEZE, IZAR])
@spec_test
@with_state
@always_bls
def test_signature_across_fork(spec, phases, state):
    """
    Check envelopes on both sides of a fork, with a state after it.

    An envelope from before Izar has a BLS signature.
    Heze still checks one of Gloas, and Izar holds no BLS key and checks none.
    """
    post_fork = {GLOAS: HEZE, HEZE: IZAR}[spec.fork]
    overrides = {**fork_epochs_at_genesis(spec.fork), f"{post_fork.upper()}_FORK_EPOCH": 2}
    spec, _ = spec_with_config_overrides(get_copy_of_spec(spec), overrides)
    post_spec, config = spec_with_config_overrides(get_copy_of_spec(phases[post_fork]), overrides)
    yield "config", "cfg", config
    yield "fork", "meta", post_fork
    checked = post_fork != IZAR
    if not checked:
        register_xmss_pubkeys(spec, state)

    # The last slot before the fork, and the first slot from it.
    transition_to(spec, state, 2 * spec.SLOTS_PER_EPOCH - 1)
    block = build_empty_block(spec, state, slot=state.slot)
    spec.process_slots(state, state.slot + 1)
    post_state = getattr(post_spec, f"upgrade_to_{post_fork}")(state)
    post_block = build_empty_block(post_spec, post_state, slot=post_state.slot)
    yield "state", post_state
    yield "block", block
    yield "post_block", post_block

    def check(block):
        return lambda signed: post_spec.verify_backfilled_execution_payload_envelope_signature(
            post_state, block, signed
        )

    calls = []
    self_build = spec.BUILDER_INDEX_SELF_BUILD
    key, other_key = privkeys[block.proposer_index], privkeys[block.proposer_index + 1]
    post_version = post_spec.compute_fork_version(post_spec.Epoch(2))
    for name, builder_index, signer, version, valid in [
        ("before_self_build", self_build, key, None, True),
        ("before_self_build_wrong_key", self_build, other_key, None, not checked),
        ("before_self_build_version_of_state", self_build, key, post_version, not checked),
        ("before_builder", 0, builder_privkeys[0], None, True),
        ("before_builder_wrong_key", 0, builder_privkeys[1], None, not checked),
    ]:
        signed = signed_envelope(
            spec, state, block, spec.BuilderIndex(builder_index), signer, version=version
        )
        yield signature_call(check(block), name, "block", spec.fork, signed, valid, calls)

    key = privkeys[post_block.proposer_index]
    other_key = privkeys[post_block.proposer_index + 1]
    for name, signer, valid in [
        ("from_self_build", key, True),
        ("from_self_build_wrong_key", other_key, False),
    ]:
        signed = signed_envelope(post_spec, post_state, post_block, self_build, signer)
        yield signature_call(check(post_block), name, "post_block", post_fork, signed, valid, calls)
    yield "calls", calls
