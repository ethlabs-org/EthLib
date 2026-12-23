"""Write the signed PQ indexed attestation and its changed variants, with the spec's verdicts."""

import sys
from pathlib import Path

from eth_consensus_specs.heze import minimal as heze
from eth_consensus_specs.pq import minimal as pq
from eth_consensus_specs.test.helpers.attestations import sign_indexed_attestation
from eth_consensus_specs.test.helpers.genesis import create_genesis_state

src, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
s = pq.BeaconState.decode_bytes((src / "epoch-pre.ssz").read_bytes())
a = pq.Attestation.decode_bytes((src / "attest-signed.ssz").read_bytes())
i = pq.get_indexed_attestation(s, a)
i.attesting_indices = pq.AttestingIndices(data=[5, 9])
sign_indexed_attestation(pq, s, i)


def record(spec, label, state, indexed, expect):
    """Write the state, attestation and root of a case once the spec gives the expected verdict."""
    actual = spec.is_valid_indexed_attestation(state, indexed)
    assert actual == expect, (label, actual)
    for suffix, data in [
        ("state", state.encode_bytes()),
        ("idx", indexed.encode_bytes()),
        ("root", indexed.hash_tree_root()),
    ]:
        (out / (label + "." + suffix)).write_bytes(data)
    print(label, actual)


def mutate(label, data):
    """Record a copy of the attestation with other signature bytes, which the spec must reject."""
    j = i.copy()
    j.signature = pq.XMSSSignatures(data=data)
    record(pq, label, s, j, False)


record(pq, "signed", s, i, True)
b = bytes(i.signature)
n = pq.XMSS_SIGNATURE_SIZE
mutate("swap", b[n:] + b[:n])
mutate("tampered", b[:100] + bytes([b[100] ^ 1]) + b[101:])
mutate("short", b[:-1])
mutate("long", b + b"\x00")
mutate("placeholder", bytes(len(b)))
t = s.copy()
regs = list(t.validator_pq_registrations)
j = next(j for j, r in enumerate(regs) if r.validator_index == 5)
regs[j] = regs[j].copy()
regs[j].pq_data = next(r.pq_data for r in regs if r.validator_index == 9)
t.validator_pq_registrations = pq.ValidatorPQRegistrations(data=regs)
record(pq, "changedkey", t, i, False)
t.validator_pq_registrations = pq.ValidatorPQRegistrations(
    data=[r for r in regs if r.validator_index != 5]
)
record(pq, "missingkey", t, i, False)
t = s.copy()
key = "previous_version" if i.data.target.epoch < t.fork.epoch else "current_version"
setattr(t.fork, key, b"\xf1\xf2\xf3\xf4")
record(pq, "domain", t, i, False)
t = create_genesis_state(heze, [32 * 10**9] * 16, 32 * 10**9)
j = heze.IndexedAttestation(
    attesting_indices=heze.AttestingIndices(data=[5, 9]), data=heze.AttestationData()
)
sign_indexed_attestation(heze, t, j)
record(heze, "heze", t, j, True)
