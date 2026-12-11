"""Write the PQ known answers of tests/consensus/pq from the executable specification."""

# Each test writes its cases under the directory that `PQ_VECTORS_OUT` names.
# It asserts the claim the case pins, so a run that writes a case has also checked it.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.helpers.execution_payload import build_empty_execution_payload
from eth_consensus_specs.test.helpers.keys import builder_privkeys, privkeys, xmss_pubkeys
from eth_consensus_specs.test.helpers.signatures import get_xmss_privkey
from eth_consensus_specs.utils import xmss

OUT = Path(os.environ["PQ_VECTORS_OUT"])

# Leaves of the test key, which is pruned to the leaves from `TEST_KEY_FIRST_LEAF` on.
# `xmss_verify` accepts a signature at any of them.
LOW_LEAF = xmss.TEST_KEY_FIRST_LEAF  # 32,256, the first leaf of the test key
HIGH_LEAF = 32767
SIGNING_LEAF = 32768


def _write(directory, name, data):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / name).write_bytes(data)


def _write_verify_case(name, pubkey, message, signature, output):
    lines = [
        "input:",
        f"  pubkey: '0x{bytes(pubkey).hex()}'",
        f"  message: '0x{bytes(message).hex()}'",
        f"  signature: '0x{bytes(signature).hex()}'",
        f"output: {'true' if output else 'false'}",
        "",
    ]
    _write(OUT / "general/pq/xmss/verify" / name, "data.yaml", "\n".join(lines).encode())


@with_phases([PQ])
@spec_state_test
def test_xmss_verify_any_leaf(spec, state):
    """Check that `xmss_verify` accepts a valid signature at any leaf, and rejects a wrong message.

    The leaf is not read.
    The signatures at the first leaf of the test key, at leaf 32,767 and at leaf 32,768 all verify.
    """
    message = spec.Bytes36(b"\x42" * 36)
    other = spec.Bytes36(b"\x43" + b"\x42" * 35)
    pubkey = xmss_pubkeys[0]
    for leaf in (LOW_LEAF, HIGH_LEAF, SIGNING_LEAF):
        signature = spec.XMSSSignature(xmss.Sign(privkeys[0], leaf, message))
        assert xmss.Verify(pubkey, message, signature)
        output = spec.xmss_verify(pubkey, message, signature)
        assert output
        _write_verify_case(f"verify_leaf_{leaf}", pubkey, message, signature, output)
    # At leaf 32,768 the signature itself still decides.
    signature = spec.XMSSSignature(xmss.Sign(privkeys[0], SIGNING_LEAF, message))
    output = spec.xmss_verify(pubkey, other, signature)
    assert not output
    name = f"verify_leaf_{SIGNING_LEAF}_wrong_message"
    _write_verify_case(name, pubkey, other, signature, output)


def _write_signed_case(kind, name, state, signed, output):
    case = OUT / "minimal/pq/signatures" / kind / name
    _write(case, "pre.ssz", state.encode_bytes())
    _write(case, f"signed_{kind}.ssz", signed.encode_bytes())
    _write(case, "data.yaml", f"output: {'true' if output else 'false'}\n".encode())


@with_phases([PQ])
@spec_state_test
def test_execution_payload_envelope_signature(spec, state):
    """`verify_execution_payload_envelope_signature` on leanXMSS signatures.

    A self-build is signed with the XMSS key of the proposer of the latest block.
    An external build is signed with that of its builder.
    A signature at leaf 32,767 verifies, and one by another key fails.
    """
    proposer = state.latest_block_header.proposer_index

    def envelope(builder_index):
        return spec.ExecutionPayloadEnvelope(
            payload=build_empty_execution_payload(spec, state),
            builder_index=builder_index,
            beacon_block_root=spec.Root(b"\x11" * 32),
            parent_beacon_block_root=state.latest_block_header.parent_root,
        )

    def signed(message, privkey, leaf):
        signature = spec.get_execution_payload_envelope_signature(
            state, message, get_xmss_privkey(privkey), leaf
        )
        return spec.SignedExecutionPayloadEnvelope(message=message, signature=signature)

    own = envelope(spec.BUILDER_INDEX_SELF_BUILD)
    other = privkeys[(proposer + 1) % len(state.validators)]
    cases = [
        ("self_build", signed(own, privkeys[proposer], SIGNING_LEAF), True),
        ("self_build_high_leaf", signed(own, privkeys[proposer], HIGH_LEAF), True),
        ("self_build_other_key", signed(own, other, SIGNING_LEAF), False),
    ]
    if len(state.builders) > 0:
        cases.append(("builder", signed(envelope(0), builder_privkeys[0], SIGNING_LEAF), True))
    for name, case, expected in cases:
        assert spec.verify_execution_payload_envelope_signature(state, case) == expected
        _write_signed_case("execution_payload_envelope", name, state, case, expected)


@with_phases([PQ])
@spec_state_test
def test_payload_attestation_message_signature(spec, state):
    """The leanXMSS signature check of a PTC message, as `on_payload_attestation_message` runs it.

    It verifies over the data under `DOMAIN_PTC_ATTESTER` at the epoch of its slot.
    It uses the XMSS key of the validator.
    A signature at leaf 32,767 verifies, and one by another key fails.
    """
    index = spec.ValidatorIndex(0)
    data = spec.PayloadAttestationData(
        beacon_block_root=spec.Root(b"\x22" * 32),
        slot=state.slot,
        payload_present=True,
        blob_data_available=True,
    )
    domain = spec.get_domain(state, spec.DOMAIN_PTC_ATTESTER, spec.compute_epoch_at_slot(data.slot))
    signing_root = spec.compute_signing_root(data, domain)

    def message(privkey, leaf):
        signature = xmss.Sign(get_xmss_privkey(privkey), leaf, signing_root)
        return spec.PayloadAttestationMessage(
            validator_index=index, data=data, signature=spec.XMSSSignature(signature)
        )

    def verifies(ptc_message):
        # The check of `on_payload_attestation_message`, line for line: the key is on the record.
        pubkey = state.validators[ptc_message.validator_index].pubkey
        return spec.xmss_verify(pubkey, signing_root, ptc_message.signature)

    cases = [
        ("valid", message(privkeys[index], SIGNING_LEAF), True),
        ("high_leaf", message(privkeys[index], HIGH_LEAF), True),
        ("other_key", message(privkeys[index + 1], SIGNING_LEAF), False),
    ]
    for name, case, expected in cases:
        assert verifies(case) == expected
        _write_signed_case("payload_attestation_message", name, state, case, expected)


@with_phases([PQ])
@spec_state_test
def test_proposer_preferences_signature(spec, state):
    """The leanXMSS signature check of the `proposer_preferences` gossip topic.

    It verifies over the preferences under `DOMAIN_PROPOSER_PREFERENCES`.
    The domain takes the fork version of the proposal epoch, and the key is the validator's.
    A signature at leaf 32,767 verifies, and one by another key fails.
    """
    index = spec.ValidatorIndex(0)
    preferences = spec.ProposerPreferences(
        dependent_root=spec.Root(b"\x33" * 32),
        proposal_slot=state.slot + 1,
        validator_index=index,
        fee_recipient=spec.ExecutionAddress(b"\x44" * 20),
        target_gas_limit=30_000_000,
    )
    proposal_epoch = spec.compute_epoch_at_slot(preferences.proposal_slot)
    domain = spec.compute_domain(
        spec.DOMAIN_PROPOSER_PREFERENCES,
        spec.compute_fork_version(proposal_epoch),
        state.genesis_validators_root,
    )
    signing_root = spec.compute_signing_root(preferences, domain)

    def signed(privkey, leaf):
        signature = xmss.Sign(get_xmss_privkey(privkey), leaf, signing_root)
        return spec.SignedProposerPreferences(
            message=preferences, signature=spec.XMSSSignature(signature)
        )

    def verifies(signed_preferences):
        # The signature check of the `proposer_preferences` topic, line for line.
        pubkey = state.validators[signed_preferences.message.validator_index].pubkey
        return spec.xmss_verify(pubkey, signing_root, signed_preferences.signature)

    cases = [
        ("valid", signed(privkeys[index], SIGNING_LEAF), True),
        ("high_leaf", signed(privkeys[index], HIGH_LEAF), True),
        ("other_key", signed(privkeys[index + 1], SIGNING_LEAF), False),
    ]
    for name, case, expected in cases:
        assert verifies(case) == expected
        _write_signed_case("proposer_preferences", name, state, case, expected)
