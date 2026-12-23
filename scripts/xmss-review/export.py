"""Run the fixture's PQ attestations through EthLib and compare its posts with the spec's."""

import sys
from pathlib import Path

from eth_consensus_specs.heze import minimal as heze
from eth_consensus_specs.pq import minimal as pq
from eth_consensus_specs.test.helpers.attestations import get_valid_attestation
from eth_consensus_specs.test.helpers.genesis import create_genesis_state

from ethlib import consensus
from ethlib.errors import TransitionError

src = Path(sys.argv[1])
failures = []
cfg = {
    **{
        f"{f}_FORK_EPOCH": 0
        for f in ["ALTAIR", "BELLATRIX", "CAPELLA", "DENEB", "ELECTRA", "FULU", "GLOAS", "HEZE"]
    },
    # EthLib has one epoch for the upgrade to the PQ state, that of Izar.
    "IZAR_FORK_EPOCH": 2,
    "MAX_ACTIVE_VALIDATORS": 8,
    "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY": 64,
}
pre = (src / "epoch-pre.ssz").read_bytes()
for name, check, accept in [
    ("signed", True, True),
    ("tampered", True, False),
    ("unsigned", True, False),
    ("unsigned", False, True),
]:
    raw = (src / f"attest-{name}.ssz").read_bytes()
    try:
        post = consensus.process_operation("minimal", "pq", "attestation", pre, raw, check, cfg)
    except TransitionError as e:
        print(name, check, repr(e), flush=True)
        assert not accept and str(e) == "EthLib.Consensus.TransitionError.invalidAttestation 22 1"
        continue
    assert accept
    expected = (src / f"attest-{name}.post.ssz").read_bytes()
    got, want = [pq.BeaconState.decode_bytes(b) for b in [post, expected]]
    diffs = [k for k in pq.BeaconState.model_fields if getattr(got, k) != getattr(want, k)]
    print(name, check, "accepted; post differs:", diffs, flush=True)
    print(
        "balance deltas (index, Lean, spec)",
        [
            (i, int(x), int(y))
            for i, (x, y) in enumerate(zip(got.balances, want.balances, strict=True))
            if x != y
        ],
    )
    if post != expected:
        failures.append(name)
t = create_genesis_state(heze, [32 * 10**9] * 16, 32 * 10**9)
t.slot = 7
a = get_valid_attestation(heze, t, slot=6, index=0, signed=True)
pre = t.encode_bytes()
heze.process_attestation(t, a, t.latest_block_header.slot)
assert (
    consensus.process_operation(
        "minimal", "hegota", "attestation", pre, a.encode_bytes(), True, cfg
    )
    == t.encode_bytes()
)
print("Heze signed BLS exact post")
try:
    consensus.process_operation("minimal", "pq", "sync_aggregate", b"", b"")
except TransitionError as e:
    assert str(e) == "fork pq not yet specified", e
else:
    raise AssertionError("unrelated PQ dispatch open")
assert not failures, f"Full post-state SSZ differs: {failures}"
