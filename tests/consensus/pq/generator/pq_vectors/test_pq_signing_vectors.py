"""Write the PQ signing known answers: `xmss_sign` and each duty that calls it."""

# Each case records the seed, the leaf index and the leaves of the test key that signs.
# It records the signature that the specification returns, or that it raises.
# Each test asserts that every signature verifies under the key the state registers for its signer.
# A run that writes a case has therefore also checked it.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases
from eth_consensus_specs.test.helpers.attestations import build_attestation_data
from eth_consensus_specs.test.helpers.block import build_empty_block_for_next_slot
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.helpers.execution_payload import (
    build_empty_execution_payload,
    build_empty_post_gloas_execution_payload_bid,
)
from eth_consensus_specs.test.helpers.fork_choice import get_genesis_forkchoice_store_and_block
from eth_consensus_specs.test.helpers.keys import builder_privkeys, privkeys
from eth_consensus_specs.test.helpers.signatures import get_xmss_privkey
from eth_consensus_specs.utils import xmss

OUT = Path(os.environ["PQ_VECTORS_OUT"])

# The test keys are pruned to the leaves from `TEST_KEY_FIRST_LEAF` to `KEY_LAST_LEAF`.
KEY_FIRST_LEAF = xmss.TEST_KEY_FIRST_LEAF
KEY_LAST_LEAF = xmss.TEST_KEY_FIRST_LEAF + xmss.TEST_KEY_LEAVES - 1
SIGNING_LEAF = 2**15
LEAVES = (SIGNING_LEAF, KEY_LAST_LEAF)


def _seed(privkey):
    """The 32-byte seed that `xmss.Sign` reads from a test key."""
    return int(privkey).to_bytes(32, "big")


def _write(directory, name, data):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / name).write_bytes(data)


def _data(privkey, leaf, signature, extra=()):
    lines = [
        f"privkey: '0x{_seed(privkey).hex()}'",
        f"leaf_index: {int(leaf)}",
        f"key_first_leaf: {KEY_FIRST_LEAF}",
        f"key_last_leaf: {KEY_LAST_LEAF}",
        *extra,
    ]
    if signature is None:
        lines.append("raises: true")
    else:
        lines.append(f"signature: '0x{bytes(signature).hex()}'")
    return ("\n".join(lines) + "\n").encode()


def _write_duty_case(duty, name, state, obj, privkey, leaf, signature):
    case = OUT / "minimal/pq/signing" / duty / name
    _write(case, "pre.ssz", state.encode_bytes())
    _write(case, "object.ssz", obj.encode_bytes())
    _write(case, "data.yaml", _data(privkey, leaf, signature))


def _raises(sign):
    """The value of `sign()`, or None when it raises.

    The leanXMSS library panics on a leaf outside a pruned key, which is a `BaseException`."""
    try:
        return sign()
    except BaseException as error:  # noqa: BLE001
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        return None


@with_phases([PQ])
@spec_state_test
def test_xmss_sign(spec, state):
    """`xmss_sign` at the first, a middle and the last leaf of a test key, and with another key.

    A leaf outside the key's leaves, and a leaf index of `2**32`, raise.
    """
    message = spec.Bytes40(bytes(range(3, 3 + 40)))
    cases = [
        ("sign_leaf_32256", privkeys[0], KEY_FIRST_LEAF),
        ("sign_leaf_32768", privkeys[0], SIGNING_LEAF),
        ("sign_leaf_33279", privkeys[0], KEY_LAST_LEAF),
        ("sign_other_key_leaf_32768", privkeys[1], SIGNING_LEAF),
        ("leaf_below_key", privkeys[0], KEY_FIRST_LEAF - 1),
        ("leaf_above_key", privkeys[0], KEY_LAST_LEAF + 1),
        ("leaf_index_2_pow_32", privkeys[0], 2**32),
    ]
    for name, privkey, leaf in cases:
        signature = _raises(
            lambda privkey=privkey, leaf=leaf: spec.xmss_sign(
                _seed(privkey), spec.Uint64(leaf), message
            )
        )
        inside = KEY_FIRST_LEAF <= leaf <= KEY_LAST_LEAF
        assert (signature is not None) == inside
        if signature is not None:
            assert spec.xmss_verify(xmss.SkToPk(privkey), message, signature)
        extra = (f"message: '0x{bytes(message).hex()}'",)
        _write(
            OUT / "general/pq/xmss/sign" / name, "data.yaml", _data(privkey, leaf, signature, extra)
        )


@with_phases([PQ])
@spec_state_test
def test_block_signature(spec, state):
    """`get_block_signature` by the proposer of the next slot, and at a leaf outside its key."""
    block = build_empty_block_for_next_slot(spec, state)
    privkey = privkeys[block.proposer_index]
    domain = spec.get_domain(
        state, spec.DOMAIN_BEACON_PROPOSER, spec.compute_epoch_at_slot(block.slot)
    )
    signing_root = spec.compute_signing_root(block, domain)
    pubkey = state.validators[block.proposer_index].pubkey
    for leaf in LEAVES:
        signature = spec.get_block_signature(state, block, _seed(privkey), leaf)
        assert spec.xmss_verify(pubkey, signing_root, signature)
        _write_duty_case("block", f"leaf_{leaf}", state, block, privkey, leaf, signature)
    leaf = KEY_FIRST_LEAF - 1
    signature = _raises(lambda: spec.get_block_signature(state, block, _seed(privkey), leaf))
    assert signature is None
    _write_duty_case("block", "leaf_outside_key", state, block, privkey, leaf, None)


@with_phases([PQ])
@spec_state_test
def test_attestation_signature(spec, state):
    """`get_attestation_signature` by a member of the first committee of the slot."""
    data = build_attestation_data(spec, state, state.slot, 0)
    index = spec.get_beacon_committee(state, state.slot, 0)[0]
    privkey = privkeys[index]
    domain = spec.get_domain(state, spec.DOMAIN_BEACON_ATTESTER, data.target.epoch)
    signing_root = spec.compute_signing_root(data, domain)
    for leaf in LEAVES:
        signature = spec.get_attestation_signature(state, data, _seed(privkey), leaf)
        assert spec.xmss_verify(state.validators[index].pubkey, signing_root, signature)
        _write_duty_case("attestation", f"leaf_{leaf}", state, data, privkey, leaf, signature)


@with_phases([PQ])
@spec_state_test
def test_payload_attestation_message_signature(spec, state):
    """`get_payload_attestation_message_signature` by validator 0, over the data alone."""
    index = spec.ValidatorIndex(0)
    message = spec.PayloadAttestationMessage(
        validator_index=index,
        data=spec.PayloadAttestationData(
            beacon_block_root=spec.Root(b"\x22" * 32),
            slot=state.slot,
            payload_present=True,
            blob_data_available=False,
        ),
    )
    privkey = privkeys[index]
    domain = spec.get_domain(
        state, spec.DOMAIN_PTC_ATTESTER, spec.compute_epoch_at_slot(message.data.slot)
    )
    signing_root = spec.compute_signing_root(message.data, domain)
    for leaf in LEAVES:
        signature = spec.get_payload_attestation_message_signature(
            state, message, _seed(privkey), leaf
        )
        assert spec.xmss_verify(state.validators[index].pubkey, signing_root, signature)
        _write_duty_case(
            "payload_attestation_message", f"leaf_{leaf}", state, message, privkey, leaf, signature
        )


@with_phases([PQ])
@spec_state_test
def test_proposer_preferences_signature(spec, state):
    """The signature of `get_signed_proposer_preferences` by validator 0, for the next slot.

    The case holds the preferences that the duty returns, with their dependent root.
    """
    store, genesis_block = get_genesis_forkchoice_store_and_block(spec, state)
    head_root = genesis_block.hash_tree_root()
    index = spec.ValidatorIndex(0)
    privkey = privkeys[index]
    for leaf in LEAVES:
        signed = spec.get_signed_proposer_preferences(
            store,
            state,
            head_root,
            state.slot + 1,
            index,
            spec.ExecutionAddress(b"\x44" * 20),
            spec.Uint64(30_000_000),
            _seed(privkey),
            leaf,
        )
        domain = spec.compute_domain(
            spec.DOMAIN_PROPOSER_PREFERENCES,
            spec.compute_fork_version(spec.compute_epoch_at_slot(signed.message.proposal_slot)),
            state.genesis_validators_root,
        )
        signing_root = spec.compute_signing_root(signed.message, domain)
        assert spec.xmss_verify(state.validators[index].pubkey, signing_root, signed.signature)
        _write_duty_case(
            "proposer_preferences",
            f"leaf_{leaf}",
            state,
            signed.message,
            privkey,
            leaf,
            signed.signature,
        )


@with_phases([PQ])
@spec_state_test
def test_execution_payload_bid_signature(spec, state):
    """`get_execution_payload_bid_signature` by builder 0, with the XMSS key it registered."""
    assert len(state.builders) > 0
    bid = build_empty_post_gloas_execution_payload_bid(spec, state)
    bid.builder_index = spec.BuilderIndex(0)
    privkey = get_xmss_privkey(builder_privkeys[0])
    domain = spec.compute_domain(
        spec.DOMAIN_BEACON_BUILDER,
        spec.compute_fork_version(spec.compute_epoch_at_slot(bid.slot)),
        state.genesis_validators_root,
    )
    signing_root = spec.compute_signing_root(bid, domain)
    for leaf in LEAVES:
        signature = spec.get_execution_payload_bid_signature(state, bid, _seed(privkey), leaf)
        assert spec.xmss_verify(state.builders[0].pubkey, signing_root, signature)
        _write_duty_case(
            "execution_payload_bid", f"leaf_{leaf}", state, bid, privkey, leaf, signature
        )


@with_phases([PQ])
@spec_state_test
def test_execution_payload_envelope_signature(spec, state):
    """`get_execution_payload_envelope_signature` of a self-build, by the latest proposer."""
    proposer = state.latest_block_header.proposer_index
    envelope = spec.ExecutionPayloadEnvelope(
        payload=build_empty_execution_payload(spec, state),
        builder_index=spec.BUILDER_INDEX_SELF_BUILD,
        beacon_block_root=spec.Root(b"\x11" * 32),
        parent_beacon_block_root=state.latest_block_header.parent_root,
    )
    privkey = privkeys[proposer]
    domain = spec.get_domain(
        state, spec.DOMAIN_BEACON_BUILDER, spec.compute_epoch_at_slot(state.slot)
    )
    signing_root = spec.compute_signing_root(envelope, domain)
    for leaf in LEAVES:
        signature = spec.get_execution_payload_envelope_signature(
            state, envelope, _seed(privkey), leaf
        )
        assert spec.xmss_verify(state.validators[proposer].pubkey, signing_root, signature)
        _write_duty_case(
            "execution_payload_envelope", f"leaf_{leaf}", state, envelope, privkey, leaf, signature
        )
