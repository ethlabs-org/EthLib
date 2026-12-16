"""Write Heze registration cases at the boundaries of the 80-byte PQ data."""

# At ccfa50275 a zero prefix of 32 bytes selects consolidation, not self-registration.
# The key comparison for self-registrations still covers 40 bytes.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_test, with_phases, with_state
from eth_consensus_specs.test.helpers.constants import HEZE

import snappy

OUT = Path(os.environ["PQ_VECTORS_OUT"])
HANDLER = "validator_pq_registration_request"
ADDRESS = b"\x11" * 20


def _set_address(spec, state, index):
    state.validators[index].withdrawal_credentials = (
        spec.COMPOUNDING_WITHDRAWAL_PREFIX + b"\x00" * 11 + ADDRESS
    )


def _request(spec, state, index, pq_data, threshold=32):
    return spec.ValidatorPQRegistrationRequest(
        source_address=ADDRESS,
        validator_pubkey=state.validators[index].pubkey,
        pq_data=pq_data,
        sweep_threshold=threshold,
    )


def _case(spec, state, name, request):
    """Run one request, write the case and return whether it changed the state."""
    pre = state.copy()
    spec.process_validator_pq_registration_request(state, request)
    case = (
        OUT / "minimal/heze/operations" / HANDLER / "pyspec_tests" / (f"process_{HANDLER}__{name}")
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
    spec.process_validator_pq_registration_request(state, _request(spec, state, 0, b"\x22" * 80))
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
    spec.process_validator_pq_registration_request(state, _request(spec, state, 0, b"\x22" * 80))
    data = b"\x22" * 40 + b"\x33" + b"\x22" * 39

    assert not _case(spec, state, "same_key_other_vrf_root", _request(spec, state, 1, data))
    assert len(state.validator_pq_registrations) == 1


@with_phases(phases=[HEZE])
@spec_test
@with_state
def test_consolidation_last_byte(spec, phases, state):
    """Changing only byte 79 loses the target. Restoring it stores zero data."""
    _set_address(spec, state, 0)
    _set_address(spec, state, 1)
    spec.process_validator_pq_registration_request(state, _request(spec, state, 1, b"\x22" * 80))
    data = bytes(32) + bytes(state.validators[1].pubkey)
    other = data[:-1] + bytes([data[-1] ^ 1])
    assert not _case(spec, state, "unknown_last_byte", _request(spec, state, 0, other, 0))
    assert _case(spec, state, "known_last_byte", _request(spec, state, 0, data, 0))
    entry = state.validator_pq_registrations[-1]
    assert (entry.validator_index, entry.target_index, bytes(entry.pq_data)) == (0, 1, bytes(80))
