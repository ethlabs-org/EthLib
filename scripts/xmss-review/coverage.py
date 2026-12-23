"""Compare full PQ operation and epoch post-states, including their serialized bytes."""

import hashlib
import sys
from pathlib import Path

from eth_consensus_specs.pq import mainnet, minimal
from eth_consensus_specs.test.context import get_copy_of_spec, spec_with_config_overrides
from eth_consensus_specs.test.helpers.attestations import (
    compute_on_chain_aggregate,
    get_valid_attestation,
)
from eth_consensus_specs.test.helpers.genesis import create_genesis_state

from ethlib import consensus

out = Path(sys.argv[1])
overrides = {
    # EthLib has one epoch for the upgrade to the PQ state, that of Izar.
    "IZAR_FORK_EPOCH": 2,
    "MAX_ACTIVE_VALIDATORS": 8,
    "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY": 64,
}
cfg = {
    **{
        f"{f}_FORK_EPOCH": 0
        for f in ("ALTAIR", "BELLATRIX", "CAPELLA", "DENEB", "ELECTRA", "FULU", "GLOAS", "HEZE")
    },
    **overrides,
}


def compare(label, actual, expected):
    """Check that EthLib's post-state is the spec's byte for byte, then write and print it."""
    raw = expected.encode_bytes()
    assert actual == raw, label
    (out / f"{label}.post.ssz").write_bytes(actual)
    print(
        label,
        "bytes",
        len(raw),
        "sha256",
        hashlib.sha256(raw).hexdigest(),
        "HTR",
        bytes(expected.hash_tree_root()).hex(),
        flush=True,
    )


p, _ = spec_with_config_overrides(get_copy_of_spec(minimal), overrides)
pre = (out / "epoch-pre.ssz").read_bytes()
expected = p.BeaconState.decode_bytes(pre)
assert p.get_beacon_proposer_index(expected) == 5
compare(
    "validator-5",
    consensus.process_operation(
        "minimal", "pq", "attestation", pre, (out / "attest-signed.ssz").read_bytes(), True, cfg
    ),
    p.BeaconState.decode_bytes((out / "attest-signed.post.ssz").read_bytes()),
)
p.process_epoch(expected)
compare("whole-epoch", consensus.process_epoch("minimal", "pq", "epoch", pre, config=cfg), expected)


def operation(label, spec, preset, state, slot, committees):
    """Aggregate signed attestations of the committees at a slot, and compare both posts."""
    singles = [
        get_valid_attestation(spec, state, slot=slot, index=i, signed=True) for i in committees
    ]
    att = compute_on_chain_aggregate(spec, state, singles)
    assert list(spec.get_committee_indices(att.committee_bits)) == committees
    assert len(spec.get_attesting_indices(state, att)) >= len(committees)
    assert att.data.target.epoch == (
        spec.get_previous_epoch(state) if "previous" in label else spec.get_current_epoch(state)
    )
    pre = state.encode_bytes()
    after = state.copy()
    spec.process_attestation(after, att, after.latest_block_header.slot)
    compare(
        label,
        consensus.process_operation(preset, "pq", "attestation", pre, att.encode_bytes(), True),
        after,
    )


state = create_genesis_state(minimal, [32 * 10**9] * 64, 32 * 10**9)
state.slot = 9
operation("minimal-multi-previous", minimal, "minimal", state, 7, [0, 1])
# Use mainnet's own state, committee calculation, signing domain, and serialization.
state = create_genesis_state(mainnet, [32 * 10**9] * 64, 32 * 10**9)
state.slot = 35
operation("mainnet-current", mainnet, "mainnet", state, 34, [0])
operation("mainnet-previous", mainnet, "mainnet", state, 31, [0])
