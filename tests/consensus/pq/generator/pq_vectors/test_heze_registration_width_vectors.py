"""Write Heze registration cases at the boundaries of the 80-byte PQ data.

At upstream-ready 3cfe84014 a validator registers 80 bytes: a 40-byte key, then a 40-byte VRF root.
Self-registrations must differ in the key, and a consolidation must send all 80 bytes zeroed.
Each case separates that rule from a reading at the earlier widths of 36 and 72 bytes,
or from one that compares more or fewer bytes than the key.
"""

import os
from pathlib import Path

import snappy
from eth_consensus_specs.test.context import spec_test, with_phases, with_state
from eth_consensus_specs.test.helpers.constants import HEZE

OUT = Path(os.environ["PQ_VECTORS_OUT"])
HANDLER = "validator_pq_registration_request"
ADDRESS = b"\x11" * 20


def _set_address(spec, state, index):
    state.validators[index].withdrawal_credentials = (
        spec.COMPOUNDING_WITHDRAWAL_PREFIX + b"\x00" * 11 + ADDRESS
    )


def _request(spec, state, index, pq_data, target=None, threshold=None):
    if target is None:
        target = index
    if threshold is None:
        threshold = 32 if target == index else 0
    return spec.ValidatorPQRegistrationRequest(
        source_address=ADDRESS,
        source_pubkey=state.validators[index].pubkey,
        pq_data=pq_data,
        target_pubkey=state.validators[target].pubkey,
        sweep_threshold=threshold,
    )


def _case(spec, state, name, request):
    """Run one request, write the case and return whether it changed the state."""
    pre = state.copy()
    spec.process_validator_pq_registration_request(state, request)
    case = OUT / "minimal/heze/operations" / HANDLER / "pyspec_tests" / (
        f"process_{HANDLER}__{name}"
    )
    case.mkdir(parents=True, exist_ok=True)
    (case / "pre.ssz_snappy").write_bytes(snappy.compress(pre.encode_bytes()))
    (case / f"{HANDLER}.ssz_snappy").write_bytes(snappy.compress(request.encode_bytes()))
    (case / "post.ssz_snappy").write_bytes(snappy.compress(state.encode_bytes()))
    return state != pre


@with_phases(phases=[HEZE])
@spec_test
@with_state
def test_key_differs_only_in_bytes_36_to_39(spec, phases, state):
    """The keys share their first 36 bytes and differ in bytes 36-39, so both register.

    A uniqueness check over the first 36 bytes would ignore the second request.
    """
    _set_address(spec, state, 0)
    _set_address(spec, state, 1)
    spec.process_validator_pq_registration_request(
        state, _request(spec, state, 0, b"\x22" * 80)
    )
    data = b"\x22" * 36 + b"\x33" * 4 + b"\x22" * 40
    assert data[:36] == (b"\x22" * 80)[:36] and data[:40] != (b"\x22" * 80)[:40]

    assert _case(spec, state, "key_differs_only_in_bytes_36_to_39", _request(spec, state, 1, data))
    assert [(r.validator_index, bytes(r.pq_data)) for r in state.validator_pq_registrations] == [
        (0, b"\x22" * 80),
        (1, data),
    ]


@with_phases(phases=[HEZE])
@spec_test
@with_state
def test_same_key_other_vrf_root(spec, phases, state):
    """The keys are equal and the VRF roots differ only in their first byte, byte 40.

    The second request is ignored. A check over all 80 bytes, or over 41, would accept it.
    """
    _set_address(spec, state, 0)
    _set_address(spec, state, 1)
    spec.process_validator_pq_registration_request(
        state, _request(spec, state, 0, b"\x22" * 80)
    )
    data = b"\x22" * 40 + b"\x33" + b"\x22" * 39

    assert not _case(spec, state, "same_key_other_vrf_root", _request(spec, state, 1, data))
    assert len(state.validator_pq_registrations) == 1


@with_phases(phases=[HEZE])
@spec_test
@with_state
def test_consolidation_last_byte_nonzero(spec, phases, state):
    """A consolidation whose PQ data is zero except byte 79 is ignored.

    A zero check over the first 72 bytes would accept it.
    """
    _set_address(spec, state, 0)
    _set_address(spec, state, 1)
    spec.process_validator_pq_registration_request(
        state, _request(spec, state, 1, b"\x22" * 80)
    )
    data = b"\x00" * 79 + b"\x01"

    assert not _case(
        spec, state, "consolidation_last_byte_nonzero", _request(spec, state, 0, data, target=1)
    )
    assert [(r.validator_index, r.target_index) for r in state.validator_pq_registrations] == [
        (1, 1)
    ]
