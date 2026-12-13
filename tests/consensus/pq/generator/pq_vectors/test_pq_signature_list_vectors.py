"""Write the roots of PQ attestations whose signature is a list of XMSS signatures."""

# Spec f66bfa8c9 makes `XMSSSignatures` a `ProgressiveList[XMSSSignature]` instead of a `ByteList`.
# The bytes stay the concatenated signatures, but each signature is merkleized as its own vector.
# So the roots of `Attestation`, `IndexedAttestation` and `AttesterSlashing` change.
#
# Each case holds the value in plain SSZ as `serialized.ssz` and its root in `roots.yaml`.
# The signatures are real: the attestation is signed by the spec's test keys.
# Each test asserts that the bytes are those of the signatures concatenated.
# It also asserts that this root differs from the previous spec's `ByteList` root of the same bytes.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases
from eth_consensus_specs.test.helpers.attestations import get_valid_attestation
from eth_consensus_specs.test.helpers.attester_slashings import get_valid_attester_slashing
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.helpers.state import next_slots
from eth_consensus_specs.utils.ssz.ssz_impl import serialize

OUT = Path(os.environ["PQ_VECTORS_OUT"]) / "minimal/pq/ssz_static"


def _byte_list_root(spec, signatures):
    """The root of the signatures as the `ByteList` that spec 585ec6e07 declares."""
    limit = spec.MAX_VALIDATORS_PER_COMMITTEE * spec.MAX_COMMITTEES_PER_SLOT
    old = type("ByteListSignatures", (spec.ByteList,), {"LIMIT": limit * spec.XMSS_SIGNATURE_SIZE})
    return spec.hash_tree_root(old(data=b"".join(bytes(s) for s in signatures)))


def _write(spec, value, container, name):
    directory = OUT / container / "signature_list" / name
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "serialized.ssz").write_bytes(serialize(value))
    (directory / "roots.yaml").write_text(f"root: '0x{spec.hash_tree_root(value).hex()}'\n")


def _check_signatures(spec, signatures, count):
    """The signatures encode as their concatenation, and their root is not the old one."""
    assert len(signatures) == count
    assert serialize(signatures) == b"".join(bytes(s) for s in signatures)
    assert len(serialize(signatures)) == count * spec.XMSS_SIGNATURE_SIZE
    assert spec.hash_tree_root(signatures) != _byte_list_root(spec, signatures)


@with_phases([PQ])
@spec_state_test
def test_attestation_and_indexed_attestation(spec, state):
    """An attestation of one committee, signed by every member, and its indexed form."""
    next_slots(spec, state, 1)
    attestation = get_valid_attestation(spec, state, signed=True)
    indexed = spec.get_indexed_attestation(state, attestation)
    count = len(indexed.attesting_indices)
    assert count > 1
    _check_signatures(spec, attestation.signature, count)
    assert spec.is_valid_indexed_attestation(state, indexed)
    _write(spec, attestation, "Attestation", "one_committee_signed")
    _write(spec, indexed, "IndexedAttestation", "one_committee_signed")
    yield from ()


@with_phases([PQ])
@spec_state_test
def test_attester_slashing(spec, state):
    """A double vote, with both attestations signed by the spec's test keys."""
    next_slots(spec, state, 1)
    slashing = get_valid_attester_slashing(spec, state, signed_1=True, signed_2=True)
    for indexed in (slashing.attestation_1, slashing.attestation_2):
        _check_signatures(spec, indexed.signature, len(indexed.attesting_indices))
        assert spec.is_valid_indexed_attestation(state, indexed)
    _write(spec, slashing, "AttesterSlashing", "double_vote_signed")
    yield from ()
