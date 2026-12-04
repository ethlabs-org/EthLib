# Snapshot cycle vectors

`lake exe known-answers` checks the last-dynasty bit and capture index in `cases.txt` against the compiled specification.
The inputs cover the last dynasty of a cycle, the next cycle, wraparound of the three-entry ring and the largest dynasty.
Its expected values come from [ethlabs-org/consensus-specs at 77982fa70703c4b7d712ba92990bb3e4c9e8f656](https://github.com/ethlabs-org/consensus-specs/tree/77982fa70703c4b7d712ba92990bb3e4c9e8f656).
To reproduce them, generate the pyspec from that checkout with `python -m pysetup.generate_specs --all-forks` and run the following in its environment.

```python
from eth_consensus_specs.eip8453 import mainnet, minimal

for spec in (minimal, mainnet):
    c = int(spec.AC_SNAPSHOT_CYCLE_LENGTH)
    for d in (0, c - 2, c - 1, c, 2 * c - 1, 2 * c, 3 * c, 2**64 - 1):
        dynasty = spec.Dynasty(d)
        print(
            c,
            d,
            str(bool(spec.is_last_ac_snapshot_dynasty(dynasty))).lower(),
            spec.compute_next_ac_snapshot_index(dynasty),
        )
```

`seats.txt` isolates the count from the draw by supplying two fixed lists of tickets.
The lists have repeated indices on both sides of the boundary, including the boundary itself.
The last dynasty and the first dynasty of the next cycle use different boundaries.

```python
from unittest.mock import patch

from eth_consensus_specs.eip8453 import minimal as spec

for rate in (1, 2):
    size = spec.HEAD_VOTE_COMMITTEE_SIZE
    c = size // rate
    for d in (c - 1, c):
        edge = int(size - rate)
        old = [0, edge, edge, edge - 1]
        new = [edge - 1, edge - 1, edge, 0, 0]
        with (
            patch.object(spec, "AC_SNAPSHOT_CYCLE_LENGTH", c),
            patch.object(spec, "compute_ac_snapshot_seat_indices", side_effect=[old, new]),
        ):
            count = spec.compute_snapshot_seat_count(
                spec.ACSnapshots(),
                spec.Dynasty(d),
                spec.Slot(0),
                spec.ValidatorIndex(0),
                spec.Bytes32(),
                spec.DomainType(),
                size,
            )
        print(c, d, size, ",".join(map(str, old)), ",".join(map(str, new)), count)
```
