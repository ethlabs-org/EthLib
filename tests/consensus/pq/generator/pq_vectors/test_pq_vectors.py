"""Write the PQ known answers of tests/consensus/pq from the executable specification.

Each test writes its cases under the directory that `PQ_VECTORS_OUT` names, and asserts the claim
the case pins, so a run that writes a case has also checked it.
"""

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.helpers.execution_payload import build_empty_execution_payload
from eth_consensus_specs.test.helpers.keys import builder_privkeys, privkeys, xmss_pubkeys
from eth_consensus_specs.test.helpers.pq.reserve import move_to_reserve, set_attester_record
from eth_consensus_specs.test.helpers.signatures import get_xmss_privkey
from eth_consensus_specs.utils import xmss

OUT = Path(os.environ["PQ_VECTORS_OUT"])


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
def test_xmss_verify_reserved_leaves(spec, state):
    """Check both sides of the reserved-leaf boundary and a wrong message.

    The signatures at reserved leaves are valid, so only the reserved-leaf rule rejects them.
    """
    message = spec.Bytes36(b"\x42" * 36)
    other = spec.Bytes36(b"\x43" + b"\x42" * 35)
    pubkey = xmss_pubkeys[0]
    first_unreserved = int(spec.XMSS_RESERVED_LEAVES)
    assert first_unreserved == 2**15
    for leaf in (xmss.TEST_KEY_FIRST_LEAF, first_unreserved - 1, first_unreserved):
        signature = spec.XMSSSignature(xmss.Sign(privkeys[0], leaf, message))
        assert xmss.Verify(pubkey, message, signature)
        output = spec.xmss_verify(pubkey, message, signature)
        assert output == (leaf >= first_unreserved)
        _write_verify_case(f"verify_leaf_{leaf}", pubkey, message, signature, output)
    # At the first unreserved leaf the signature itself still decides.
    signature = spec.XMSSSignature(xmss.Sign(privkeys[0], first_unreserved, message))
    output = spec.xmss_verify(pubkey, other, signature)
    assert not output
    name = f"verify_leaf_{first_unreserved}_wrong_message"
    _write_verify_case(name, pubkey, other, signature, output)


@with_phases([PQ])
@spec_state_test
def test_consolidation_into_handing_over_target(spec, state):
    """The pending consolidations into a target that hands its seat over and still attests.

    The state is that of `test_consolidation_into_handing_over_target_is_swept` in
    `test/pq/unittests/test_reserve.py`, before `process_pending_consolidations`.
    The target keeps its effective balance, since it is not in the reserve.
    """
    increment = spec.EFFECTIVE_BALANCE_INCREMENT
    for index in (1, 2):
        move_to_reserve(spec, state, index)
    current_epoch = spec.get_current_epoch(state)
    set_attester_record(spec, state, 2, spec.GENESIS_EPOCH, current_epoch + 1)
    assert spec.is_attesting_validator(state, 2, current_epoch)
    assert not spec.has_seat(state, 2)
    state.validators[1].exit_epoch = current_epoch
    state.validators[1].withdrawable_epoch = current_epoch
    state.pending_consolidations.append(spec.PendingConsolidation(source_index=1, target_index=2))
    case = OUT / "minimal/pq/epoch_processing/pending_consolidations/handing_over_target"
    _write(case, "pre.ssz", state.encode_bytes())
    spec.process_pending_consolidations(state)
    _write(case, "post.ssz", state.encode_bytes())
    assert state.validators[2].effective_balance == 32 * increment
    assert state.balances[2] == 64 * increment


def _write_signed_case(kind, name, state, signed, output):
    case = OUT / "minimal/pq/signatures" / kind / name
    _write(case, "pre.ssz", state.encode_bytes())
    _write(case, f"signed_{kind}.ssz", signed.encode_bytes())
    _write(case, "data.yaml", f"output: {'true' if output else 'false'}\n".encode())


@with_phases([PQ])
@spec_state_test
def test_execution_payload_envelope_signature(spec, state):
    """`verify_execution_payload_envelope_signature` on leanXMSS signatures.

    A self-build is signed with the XMSS key of the proposer of the latest block, and an
    external build with that of its builder.
    A signature at a reserved leaf, or by another key, fails.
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

    unreserved = int(spec.XMSS_RESERVED_LEAVES)
    own = envelope(spec.BUILDER_INDEX_SELF_BUILD)
    other = privkeys[(proposer + 1) % len(state.validators)]
    cases = [
        ("self_build", signed(own, privkeys[proposer], unreserved), True),
        ("self_build_reserved_leaf", signed(own, privkeys[proposer], unreserved - 1), False),
        ("self_build_other_key", signed(own, other, unreserved), False),
    ]
    if len(state.builders) > 0:
        cases.append(("builder", signed(envelope(0), builder_privkeys[0], unreserved), True))
    for name, case, expected in cases:
        assert spec.verify_execution_payload_envelope_signature(state, case) == expected
        _write_signed_case("execution_payload_envelope", name, state, case, expected)


@with_phases([PQ])
@spec_state_test
def test_payload_attestation_message_signature(spec, state):
    """The leanXMSS signature check of a PTC message, as `on_payload_attestation_message` runs it.

    It verifies over the data under `DOMAIN_PTC_ATTESTER` at the epoch of its slot, under the
    XMSS key of the validator.
    A signature at a reserved leaf, or by another key, fails.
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
        # The check of `on_payload_attestation_message`, line for line.
        pubkey = spec.get_validator_xmss_pubkey(state, ptc_message.validator_index)
        return spec.xmss_verify(pubkey, signing_root, ptc_message.signature)

    unreserved = int(spec.XMSS_RESERVED_LEAVES)
    cases = [
        ("valid", message(privkeys[index], unreserved), True),
        ("reserved_leaf", message(privkeys[index], unreserved - 1), False),
        ("other_key", message(privkeys[index + 1], unreserved), False),
    ]
    for name, case, expected in cases:
        assert verifies(case) == expected
        _write_signed_case("payload_attestation_message", name, state, case, expected)


@with_phases([PQ])
@spec_state_test
def test_proposer_preferences_signature(spec, state):
    """The leanXMSS signature check of the `proposer_preferences` gossip topic.

    It verifies over the preferences under `DOMAIN_PROPOSER_PREFERENCES` at the fork version of the
    proposal epoch, under the XMSS key of the validator.
    A signature at a reserved leaf, or by another key, fails.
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
        pubkey = spec.get_validator_xmss_pubkey(state, signed_preferences.message.validator_index)
        return spec.xmss_verify(pubkey, signing_root, signed_preferences.signature)

    unreserved = int(spec.XMSS_RESERVED_LEAVES)
    cases = [
        ("valid", signed(privkeys[index], unreserved), True),
        ("reserved_leaf", signed(privkeys[index], unreserved - 1), False),
        ("other_key", signed(privkeys[index + 1], unreserved), False),
    ]
    for name, case, expected in cases:
        assert verifies(case) == expected
        _write_signed_case("proposer_preferences", name, state, case, expected)
