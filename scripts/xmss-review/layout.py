"""Write states with 0, 1 and 65 preregistrations, or check the states Lean wrote back."""

import sys
from pathlib import Path

from eth_consensus_specs.pq import minimal as p

out = Path(sys.argv[1])
s = p.BeaconState.decode_bytes((out / "epoch-pre.ssz").read_bytes())
assert len(s.ptc_window[0]) == 8
for n in [0, 1, 65]:
    entries = [
        p.ValidatorPreregistration(
            pubkey=bytes([i + 1]) * 32,
            withdrawal_credentials=bytes([i + 2]) * 32,
            vrf_root=bytes([i + 3]) * 32,
            expiry_epoch=257 + i,
        )
        for i in range(n)
    ]
    s.validator_preregistrations = p.ValidatorPreregistrations(data=entries)
    base = out / f"reg{n}"
    if sys.argv[2] == "write":
        base.with_suffix(".ssz").write_bytes(s.encode_bytes())
        base.with_suffix(".root").write_bytes(s.hash_tree_root())
    else:
        for r in s.validator_preregistrations:
            r.expiry_epoch += 7
        got = p.BeaconState.decode_bytes(base.with_suffix(".out").read_bytes())
        assert (
            got.encode_bytes() == s.encode_bytes()
            and bytes(got.hash_tree_root()) == base.with_suffix(".outroot").read_bytes()
        )
        print(n, "both cross-decodes and full roots match", bytes(got.hash_tree_root()).hex())
