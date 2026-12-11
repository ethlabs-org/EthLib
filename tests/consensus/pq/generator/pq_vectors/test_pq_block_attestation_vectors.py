"""Write the known answers of the honest block attestation collector.

The cases are the calls that the specification's own unit tests make to `compute_block_attestations`
(`test/pq/unittests/test_block_attestations.py` at fcf6be687, validator.md :412–432).
Those tests run here unchanged, so each one asserts its own claims.
Each call is written with its inputs, the two limits in force, and its output.
"""

import os
from pathlib import Path

import pytest
import snappy

from eth_consensus_specs.test import context
from eth_consensus_specs.utils import xmss

try:
    from eth_consensus_specs.test.pq.unittests.test_block_attestations import (  # noqa: F401
        test_block_attestations_from_single_attestations,
        test_block_attestations_leave_room_for_attester_slashing,
        test_block_attestations_skip_attester_outside_committee,
        test_block_attestations_skip_signature_of_other_key,
        test_block_attestations_stop_at_limits,
    )
except ImportError:
    # An earlier specification's collector takes no attester slashings, and has no test of them.
    pytest.skip(
        "needs compute_block_attestations with attester slashings", allow_module_level=True
    )

OUT = Path(os.environ["PQ_VECTORS_OUT"])


def _write(directory, name, data):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / name).write_bytes(snappy.compress(data))


@pytest.fixture(autouse=True)
def record_calls(request, monkeypatch):
    """Record each call of the running test to `compute_block_attestations`, then write them.

    A test runs on a copy of the specification module, so the copy's function is wrapped.
    """
    calls = []
    copy_of_spec = context.get_copy_of_spec

    def recording_copy(spec):
        module = copy_of_spec(spec)
        compute = module.compute_block_attestations
        # The limits of the preset, before a test lowers them on this copy.
        preset_limits = (
            int(module.MAX_ATTESTATION_SIGNATURES_PER_BLOCK),
            int(module.MAX_ATTESTATIONS_PQ),
        )

        def recording(state, single_attestations, attester_slashings):
            pre = state.encode_bytes()
            attestations = compute(state, single_attestations, attester_slashings)
            limits = (
                int(module.MAX_ATTESTATION_SIGNATURES_PER_BLOCK),
                int(module.MAX_ATTESTATIONS_PQ),
            )
            calls.append(
                {
                    "pre": pre,
                    # A list of fixed-size containers is encoded as their encodings in order.
                    "single_attestations": b"".join(
                        single.encode_bytes() for single in single_attestations
                    ),
                    "attester_slashings": module.AttesterSlashings(
                        data=list(attester_slashings)
                    ).encode_bytes(),
                    "attestations": module.Attestations(data=list(attestations)).encode_bytes(),
                    "limits": limits,
                    "lowered": limits != preset_limits,
                    "xmss": bool(xmss.xmss_active),
                }
            )
            return attestations

        module.compute_block_attestations = recording
        return module

    monkeypatch.setattr(context, "get_copy_of_spec", recording_copy)
    yield
    assert calls, "the test made no call to compute_block_attestations"
    # The node name ends in the preset, in brackets.
    name = request.node.name.split("[")[0].removeprefix("test_block_attestations_")
    for index, call in enumerate(calls):
        case = OUT / "minimal/pq/validator/block_attestations" / f"{name}_{index}"
        _write(case, "pre.ssz_snappy", call["pre"])
        _write(case, "single_attestations.ssz_snappy", call["single_attestations"])
        _write(case, "attester_slashings.ssz_snappy", call["attester_slashings"])
        _write(case, "attestations.ssz_snappy", call["attestations"])
        (case / "data.yaml").write_text(
            f"max_attestation_signatures_per_block: {call['limits'][0]}\n"
            f"max_attestations_pq: {call['limits'][1]}\n"
            f"limits_lowered: {'true' if call['lowered'] else 'false'}\n"
            f"xmss_active: {'true' if call['xmss'] else 'false'}\n"
        )
