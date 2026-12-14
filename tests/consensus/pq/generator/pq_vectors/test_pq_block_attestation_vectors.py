"""Write the known answers of `compute_block_attestations`, the honest proposer's collector."""

# The cases are calls to `compute_block_attestations` at 55b1cd6c3, unchanged since fcf6be687.
# At f48ccf95a the collector skips orbit singles at MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.
# Nine are the calls of the specification's own unit tests, which run here unchanged.
# They are `test/pq/unittests/test_block_attestations.py`, so each one asserts its own claims.
# Four are calls of the scenarios below, which pin how the attester slashings are counted.
# Each call is written with its inputs, the two limits in force, and its output or its failure.

import os
from pathlib import Path

import pytest
from eth_consensus_specs.test import context
from eth_consensus_specs.test.context import (
    default_activation_threshold,
    never_bls,
    single_phase,
    spec_test,
    with_custom_state,
    with_matching_spec_config,
    with_phases,
    with_presets,
)
from eth_consensus_specs.test.helpers.attestations import build_attestation_data
from eth_consensus_specs.test.helpers.attester_slashings import (
    get_valid_attester_slashing_by_indices,
)
from eth_consensus_specs.test.helpers.block import build_empty_block_for_next_slot
from eth_consensus_specs.test.helpers.constants import MINIMAL, PQ
from eth_consensus_specs.test.helpers.state import next_epoch, state_transition_and_sign_block
from eth_consensus_specs.utils import xmss
from ssz.exceptions import SSZValueError

import snappy

try:
    from eth_consensus_specs.test.pq.unittests.test_block_attestations import (  # noqa: F401
        get_fake_single_attestations,
        one_signature_per_test_key_balances,
        test_block_attestations_from_single_attestations,
        test_block_attestations_leave_room_for_attester_slashing,
        test_block_attestations_skip_attester_outside_committee,
        test_block_attestations_skip_signature_of_other_key,
        test_block_attestations_stop_at_limits,
    )
except ImportError:
    # An earlier specification's collector takes no attester slashings, and has no test of them.
    pytest.skip("needs compute_block_attestations with attester slashings", allow_module_level=True)

try:
    from eth_consensus_specs.test.pq.unittests.test_block_attestations import (  # noqa: F401
        test_block_attestations_stop_at_orbit_limit,
        test_invalid_block_over_orbit_limit,
    )
except ImportError:
    # Before f48ccf95a the specification has no orbit cap, and no test of it.
    pass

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
        # Before f48ccf95a there is no orbit cap, and the limits have no third entry.
        def current_limits():
            limits = (
                int(module.MAX_ATTESTATION_SIGNATURES_PER_BLOCK),
                int(module.MAX_ATTESTATIONS_PQ),
            )
            orbit = getattr(module, "MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK", None)
            return limits if orbit is None else (*limits, int(orbit))

        preset_limits = current_limits()

        def recording(state, single_attestations, attester_slashings):
            limits = current_limits()
            call = {
                "pre": state.encode_bytes(),
                # A list of fixed-size containers is encoded as their encodings in order.
                "single_attestations": b"".join(
                    single.encode_bytes() for single in single_attestations
                ),
                "attester_slashings": module.AttesterSlashings(
                    data=list(attester_slashings)
                ).encode_bytes(),
                # A call that raises has no attestations.
                "attestations": None,
                "limits": limits,
                "lowered": limits != preset_limits,
                "xmss": bool(xmss.xmss_active),
            }
            calls.append(call)
            attestations = compute(state, single_attestations, attester_slashings)
            call["attestations"] = module.Attestations(data=list(attestations)).encode_bytes()
            return attestations

        module.compute_block_attestations = recording
        return module

    monkeypatch.setattr(context, "get_copy_of_spec", recording_copy)
    yield
    assert calls, "the test made no call to compute_block_attestations"
    # The node name ends in the preset, in brackets.
    name = (
        request.node.name.split("[")[0]
        .removeprefix("test_block_attestations_")
        .removeprefix("test_")
    )
    for index, call in enumerate(calls):
        case = OUT / "minimal/pq/validator/block_attestations" / f"{name}_{index}"
        _write(case, "pre.ssz_snappy", call["pre"])
        _write(case, "single_attestations.ssz_snappy", call["single_attestations"])
        _write(case, "attester_slashings.ssz_snappy", call["attester_slashings"])
        raised = call["attestations"] is None
        if not raised:
            _write(case, "attestations.ssz_snappy", call["attestations"])
        (case / "data.yaml").write_text(
            f"max_attestation_signatures_per_block: {call['limits'][0]}\n"
            f"max_attestations_pq: {call['limits'][1]}\n"
            + (
                f"max_orbit_attestation_signatures_per_block: {call['limits'][2]}\n"
                if len(call["limits"]) == 3
                else ""
            )
            + f"limits_lowered: {'true' if call['lowered'] else 'false'}\n"
            f"xmss_active: {'true' if call['xmss'] else 'false'}\n"
            # Only a call that raises has this line, and no attestations file.
             + ("raises: true\n" if raised else "")
        )


def _previous_epoch_singles(spec, state):
    """The single attestation of each attester of the previous epoch, by slot and committee."""
    previous_epoch = spec.get_previous_epoch(state)
    singles = []
    for slot in range(
        spec.compute_start_slot_at_epoch(previous_epoch),
        spec.compute_start_slot_at_epoch(previous_epoch + 1),
    ):
        data = build_attestation_data(spec, state, slot, 0)
        for committee_index in range(spec.get_committee_count_per_slot(state, previous_epoch)):
            singles += get_fake_single_attestations(
                spec, state, data, spec.CommitteeIndex(committee_index), tag_offset=len(singles)
            )
    return singles


def _slashing(spec, state, singles, count_1, count_2):
    """An attester slashing whose attestations hold the first attesters of `singles`, in order."""
    indices = sorted(single.attester_index for single in singles)
    return get_valid_attester_slashing_by_indices(
        spec, state, indices[:count_1], indices[:count_2], signed_1=True, signed_2=True
    )


def scenario(fn):
    """A scenario on 1,024 validators without builders, as the specification's test of slashings."""
    decorated = with_custom_state(
        balances_fn=one_signature_per_test_key_balances,
        threshold_fn=default_activation_threshold,
        builder_count=0,
    )(single_phase(with_matching_spec_config()(never_bls(fn))))
    reason = "the scenarios read the limits of the minimal preset"
    return with_phases([PQ])(with_presets([MINIMAL], reason=reason)(spec_test(decorated)))


@scenario
def test_block_attestations_slashing_of_three_indices(spec, state):
    """One slashing of three shared indices takes six signatures, one for each index it lists."""
    next_epoch(spec, state)
    singles = _previous_epoch_singles(spec, state)
    assert len(singles) == 1024
    attester_slashing = _slashing(spec, state, singles, 3, 3)

    attestations = spec.compute_block_attestations(state, singles, [attester_slashing])

    block = build_empty_block_for_next_slot(spec, state)
    block.body.attester_slashings.append(attester_slashing)
    block.body.attestations = spec.Attestations(data=attestations)
    # The attestations hold the signatures that the six of the slashing leave.
    signatures = sum(
        sum(1 for bit in attestation.aggregation_bits if bit) for attestation in attestations
    )
    assert signatures == spec.MAX_ATTESTATION_SIGNATURES_PER_BLOCK - 6
    assert spec.get_attestation_signature_count(block.body) == (
        spec.MAX_ATTESTATION_SIGNATURES_PER_BLOCK
    )
    state_transition_and_sign_block(spec, state, block)


@scenario
def test_block_attestations_slashings_at_the_limit(spec, state):
    """A slashing with exactly the limit of signatures leaves no room for an attestation."""
    next_epoch(spec, state)
    singles = _previous_epoch_singles(spec, state)
    half = spec.MAX_ATTESTATION_SIGNATURES_PER_BLOCK // 2
    attester_slashing = _slashing(spec, state, singles, half, half)

    attestations = spec.compute_block_attestations(state, singles, [attester_slashing])

    assert attestations == []
    block = build_empty_block_for_next_slot(spec, state)
    block.body.attester_slashings.append(attester_slashing)
    assert spec.get_attestation_signature_count(block.body) == (
        spec.MAX_ATTESTATION_SIGNATURES_PER_BLOCK
    )


@scenario
def test_block_attestations_slashings_over_the_limit(spec, state):
    """A slashing with one signature over the limit has no result: the subtraction raises."""
    next_epoch(spec, state)
    singles = _previous_epoch_singles(spec, state)
    half = spec.MAX_ATTESTATION_SIGNATURES_PER_BLOCK // 2
    attester_slashing = _slashing(spec, state, singles, half + 1, half)

    with pytest.raises(SSZValueError) as info:
        spec.compute_block_attestations(state, singles, [attester_slashing])
    # The underflow of the unsigned budget, not another error of the call.
    assert info.value.args == ("-1 is out of range for Uint64 [0, 18446744073709551615]",)


@scenario
def test_block_attestations_slashings_at_the_slashing_limit(spec, state):
    """Two slashings with the slashing limit of signatures leave the rest to attestations."""
    next_epoch(spec, state)
    singles = _previous_epoch_singles(spec, state)
    quarter = spec.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK // 4
    indices = sorted(single.attester_index for single in singles)
    # Two slashings of distinct validators, so that the block slashes each of them once.
    attester_slashings = [
        get_valid_attester_slashing_by_indices(
            spec, state, part, part, signed_1=True, signed_2=True
        )
        for part in (indices[:quarter], indices[quarter : 2 * quarter])
    ]

    attestations = spec.compute_block_attestations(state, singles, attester_slashings)

    block = build_empty_block_for_next_slot(spec, state)
    block.body.attester_slashings = spec.AttesterSlashings(data=attester_slashings)
    block.body.attestations = spec.Attestations(data=attestations)
    # The slashings take the slashing limit, and the attestations hold every signature left.
    assert spec.get_attester_slashing_signature_count(block.body) == (
        spec.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK
    )
    signatures = sum(
        sum(1 for bit in attestation.aggregation_bits if bit) for attestation in attestations
    )
    assert signatures == (
        spec.MAX_ATTESTATION_SIGNATURES_PER_BLOCK - spec.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK
    )
    assert spec.has_valid_signature_counts(block.body)
    state_transition_and_sign_block(spec, state, block)
