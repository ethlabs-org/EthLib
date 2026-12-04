# Snapshot cycle vectors

`KernelVectors/AcSnapshot.lean` checks both values returned by the snapshot arithmetic at the same dynasty.
Its expected values come from [ethlabs-org/consensus-specs at 77982fa70703c4b7d712ba92990bb3e4c9e8f656](https://github.com/ethlabs-org/consensus-specs/tree/77982fa70703c4b7d712ba92990bb3e4c9e8f656).
To reproduce them, generate the pyspec from that checkout with `python -m pysetup.generate_specs --all-forks` and run the following in its environment.

```python
from eth_consensus_specs.eip8453 import mainnet, minimal

for spec in (minimal, mainnet):
    c = int(spec.AC_SNAPSHOT_CYCLE_LENGTH)
    for d in (0, c - 2, c - 1, c, 2 * c - 1, 2 * c, 3 * c, 2**64 - 1):
        dynasty = spec.Dynasty(d)
        print(
            d,
            spec.is_last_ac_snapshot_dynasty(dynasty),
            spec.compute_next_ac_snapshot_index(dynasty),
        )
```
