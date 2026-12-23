"""Rebuild the dispatch PQ attestation fixture (spec 01c5c894) and its signed and changed forms."""

# Writes into the directory given as argv[1]:
# - epoch-pre.ssz, the 13,677-byte state of the dispatch smoke;
# - attest-unsigned.ssz, get_valid_attestation(slot=22, index=0, signed=False);
# - attest-unsigned.post.ssz, the pyspec post with is_valid_indexed_attestation stubbed;
# - attest-signed.ssz, the same attestation with real XMSS signatures;
# - attest-signed.post.ssz, the pyspec post with the real verifier;
# - attest-tampered.ssz, the signed attestation with one signature byte flipped.

import hashlib
import sys
from pathlib import Path

from eth_consensus_specs.heze import minimal as heze
from eth_consensus_specs.pq import minimal as pq
from eth_consensus_specs.test.context import get_copy_of_spec, spec_with_config_overrides
from eth_consensus_specs.test.helpers.attestations import get_valid_attestation
from eth_consensus_specs.test.helpers.genesis import create_genesis_state
from eth_consensus_specs.test.helpers.pq.fork import register_xmss_pubkeys

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
GWEI = 10**9
FORK_EPOCH, DELAY = 2, 64
# The pinned spec at 01c5c89433 names the upgrade epoch PQ_FORK_EPOCH, so this key stays.
overrides = {
    "PQ_FORK_EPOCH": FORK_EPOCH,
    "MAX_ACTIVE_VALIDATORS": 8,
    "UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY": DELAY,
}
pre_spec, _ = spec_with_config_overrides(get_copy_of_spec(heze), overrides)
p, _ = spec_with_config_overrides(get_copy_of_spec(pq), overrides)

state = create_genesis_state(pre_spec, [32 * GWEI] * 16, 32 * GWEI)
for index in range(16):
    v = state.validators[index]
    v.effective_balance = 32 * GWEI
    state.balances[index] = 32 * GWEI
    v.withdrawal_credentials = b"\x02" + bytes(v.withdrawal_credentials)[1:]
    v.activation_eligibility_epoch = 0
    v.activation_epoch = 0
register_xmss_pubkeys(pre_spec, state, list(range(4, 16)))
state.slot = 16
s = p.upgrade_to_pq(state)
s.slot = 23
for i in range(4, 12):
    s.previous_epoch_participation[i] = 7
pre = s.encode_bytes()
(out / "epoch-pre.ssz").write_bytes(pre)
print("state", len(pre), hashlib.sha256(pre).hexdigest())


def write(name, att, stub):
    """Write an attestation and the spec's post, or say that the spec rejects it."""
    b = att.encode_bytes()
    (out / f"{name}.ssz").write_bytes(b)
    st = p.BeaconState.decode_bytes(pre)
    parent = st.latest_block_header.slot
    original = p.is_valid_indexed_attestation
    if stub:
        p.is_valid_indexed_attestation = lambda *_: True
    try:
        p.process_attestation(st, att, parent)
        post = st.encode_bytes()
        (out / f"{name}.post.ssz").write_bytes(post)
        print(
            name, len(b), "sigbytes", len(att.signature), "post", hashlib.sha256(post).hexdigest()
        )
    except AssertionError:
        print(name, len(b), "sigbytes", len(att.signature), "pyspec rejects")
    finally:
        p.is_valid_indexed_attestation = original


st = p.BeaconState.decode_bytes(pre)
unsigned = get_valid_attestation(p, st, slot=22, index=0, signed=False)
write("attest-unsigned", unsigned, stub=True)
st = p.BeaconState.decode_bytes(pre)
signed = get_valid_attestation(p, st, slot=22, index=0, signed=True)
print("attesters", list(p.get_attesting_indices(st, signed)))
write("attest-signed", signed, stub=False)
tampered = signed.copy()
data = bytearray(bytes(tampered.signature))
data[100] ^= 0x01
tampered.signature = p.XMSSSignatures(data=bytes(data))
write("attest-tampered", tampered, stub=False)
