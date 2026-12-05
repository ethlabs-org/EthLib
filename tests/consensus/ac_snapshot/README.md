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

`proposers.txt` checks priority, strict finality, the delay boundary and ring wrap.
Only the dynasty and three seed epochs are read from the state.

```python
from types import SimpleNamespace

from eth_consensus_specs.eip8453 import mainnet, minimal
from ssz.exceptions import SSZValueError

for spec in (minimal, mainnet):
    c = int(spec.AC_SNAPSHOT_CYCLE_LENGTH)
    m = 2**64 - 1
    for d, e, f, seeds in (
        (0, 19, 18, [17, 11, 9]),
        (c - 1, 19, 18, [17, 11, 9]),
        (c - 1, 19, 9, [1, 3, 9]),
        (c - 1, 16, 18, [17, 11, 9]),
        (2 * c - 1, 25, 18, [17, 11, 9]),
        (m, m, m, [m - 1] * 3),
        (m, m, m, [m] * 3),
    ):
        state = SimpleNamespace(
            dynasty=spec.Dynasty(d),
            ac_snapshots=[SimpleNamespace(seed_epoch=spec.Epoch(x)) for x in seeds],
        )
        try:
            result = spec.get_proposer_snapshot_number(state, spec.Epoch(e), spec.Epoch(f))
        except SSZValueError:
            result = "overflow"
        print(c, d, e, f, *seeds, result)
```

`weights.txt` records the activation epoch, exit epoch, effective balance and slashing bit of each validator.
The result preserves registry order; `-` denotes an empty registry or result.
Each row names the preset, then the increment and registry limit overrides (`-` keeps the preset value).
Both standard presets have a positive increment and a registry limit of 2^40.
The synthetic parameter cases run the same pinned function with a zero increment or a one-entry limit.

```python
from types import SimpleNamespace
from unittest.mock import patch

from eth_consensus_specs.eip8453 import mainnet, minimal
from pydantic import ValidationError
from ssz.exceptions import SSZValueError

for name, spec in (("minimal", minimal), ("mainnet", mainnet)):
    i = int(spec.EFFECTIVE_BALANCE_INCREMENT)
    cap = int(spec.VALIDATOR_REGISTRY_LIMIT)
    active = (4, 6, 3 * i, 0)
    for increment, limit, entries in (
        (i, cap, []),
        (i, cap, [(5, 6, 3 * i + 1, 0), (4, 5, 9 * i, 0), (6, 7, 9 * i, 0), (0, 8, 7 * i, 1)]),
        (i, cap, [(4, 6, 65536 * i - 1, 0)]),
        (i, cap, [(0, 6, 65536 * i, 0)]),
        (i, cap, [(6, 8, 65536 * i, 0), (0, 8, 65536 * i, 1)]),
        (0, cap, [active]),
        (0, cap, [(4, 6, i, 1), (6, 8, i, 0)]),
        (i, 1, [active]),
        (i, 1, [active, active]),
        (i, 1, [active, (4, 6, 65536 * i, 0)]),
    ):
        vs = [
            spec.Validator(activation_epoch=a, exit_epoch=x, effective_balance=b, slashed=bool(s))
            for a, x, b, s in entries
        ]
        with (
            patch.object(spec, "EFFECTIVE_BALANCE_INCREMENT", spec.Gwei(increment)),
            patch.object(spec.ACWeights, "LIMIT", limit),
        ):
            try:
                weights = spec.get_ac_weights(SimpleNamespace(validators=vs), spec.Epoch(5))
                result = ",".join(map(str, weights)) or "-"
            except SSZValueError:
                result = "overflow"
            except ZeroDivisionError:
                result = "zero-increment"
            except ValidationError as error:
                assert f"ACWeights holds at most {limit} elements, got {len(vs)}" in str(error)
                result = "registry-limit"
        registry = ";".join(",".join(map(str, v)) for v in entries) or "-"
        print(
            name,
            "-" if increment == i else increment,
            "-" if limit == cap else limit,
            5,
            registry,
            result,
        )
```

`descriptors.txt` pins the bytes and Merkle root of an available-chain snapshot on each preset.
The empty descriptor and the nonempty list cross the offset between fixed and variable fields.

```python
from eth_consensus_specs.eip8453 import mainnet, minimal

for name, spec in (("minimal", minimal), ("mainnet", mainnet)):
    for ws, seed, epoch in (([], bytes(32), 0), ([1, 256, 65535], bytes(range(32)), 257)):
        s = spec.ACSnapshot(
            weights=spec.ACWeights(data=ws), seed=spec.Bytes32(seed), seed_epoch=spec.Epoch(epoch)
        )
        print(
            name,
            ",".join(map(str, ws)) or "-",
            seed.hex(),
            epoch,
            s.encode_bytes().hex(),
            bytes(spec.hash_tree_root(s)).hex(),
        )
```

`captures.txt` compares the whole ring before and after a capture, including both untouched entries.
Each preset runs three successive captures at different ring positions.
The validator becomes active at epoch five and exits at epoch six.

```python
from types import SimpleNamespace

from eth_consensus_specs.eip8453 import mainnet, minimal

for name, spec in (("minimal", minimal), ("mainnet", mainnet)):
    c = int(spec.AC_SNAPSHOT_CYCLE_LENGTH)
    ring = spec.ACSnapshots(
        data=[
            spec.ACSnapshot(
                weights=spec.ACWeights(data=[i]),
                seed=spec.Bytes32(bytes([i]) * 32),
                seed_epoch=20 + i,
            )
            for i in (1, 2, 3)
        ]
    )
    validator = spec.Validator(
        activation_epoch=5, exit_epoch=6, effective_balance=7 * spec.EFFECTIVE_BALANCE_INCREMENT
    )
    for k, epoch in enumerate((4, 5, 6), 1):
        d = k * c - 1
        state = SimpleNamespace(
            dynasty=spec.Dynasty(d),
            slot=spec.Slot(epoch * spec.SLOTS_PER_EPOCH),
            validators=[validator],
            ac_snapshots=ring,
        )
        before = ring.encode_bytes().hex()
        spec.update_ac_snapshots(state)
        print(name, c, d, epoch, before, ring.encode_bytes().hex())
```

`seals.txt` compares the whole ring after both no-op guards and after sealing each position.
The seed epoch wraps the RANDAO history once, and only its position contains the expected mix.

```python
from types import SimpleNamespace

from eth_consensus_specs.eip8453 import mainnet, minimal

for name, spec in (("minimal", minimal), ("mainnet", mainnet)):
    c = int(spec.AC_SNAPSHOT_CYCLE_LENGTH)
    e = int(spec.EPOCHS_PER_HISTORICAL_VECTOR) + 3
    mixes = [spec.Bytes32()] * int(spec.EPOCHS_PER_HISTORICAL_VECTOR)
    mixes[3] = spec.Bytes32(bytes(range(32)))
    for k in (1, 2, 3):
        for dynasty, epoch in ((k * c - 2, e), (k * c - 1, e - 1), (k * c - 1, e)):
            ring = spec.ACSnapshots(
                data=[
                    spec.ACSnapshot(
                        weights=spec.ACWeights(data=[i]),
                        seed=spec.Bytes32(bytes([i]) * 32),
                        seed_epoch=e,
                    )
                    for i in (1, 2, 3)
                ]
            )
            state = SimpleNamespace(
                dynasty=spec.Dynasty(dynasty),
                slot=spec.Slot(epoch * spec.SLOTS_PER_EPOCH),
                ac_snapshots=ring,
                randao_mixes=mixes,
            )
            before = ring.encode_bytes().hex()
            spec.process_ac_snapshot_seed_update(state)
            print(name, c, dynasty, epoch, before, ring.encode_bytes().hex())
```

`readiness.txt` pins the finality, entry-slot and proposer-delay boundaries.
The newer and next snapshots have different seed epochs at every ring rotation.
A seed at the maximum epoch distinguishes an overflowing delay from an earlier return.

```python
from types import SimpleNamespace as NS

from eth_consensus_specs.eip8453 import mainnet, minimal
from ssz.exceptions import SSZValueError

for name, s in (("minimal", minimal), ("mainnet", mainnet)):
    c, slots = int(s.AC_SNAPSHOT_CYCLE_LENGTH), int(s.SLOTS_PER_EPOCH)
    for k in range(3):
        d = (k + 1) * c - 1
        for dynasty, height, slot, final, entry, newer in [
            (d, 1, 18 * slots - 1, 11 * slots, 11 * slots, 10),
            (d, 1, 18 * slots, 11 * slots, 11 * slots, 10),
            (d, 1, 18 * slots, 9 * slots, 0, 10),
            (d, 1, 18 * slots, 10 * slots, 0, 10),
            (d, 1, 18 * slots, 11 * slots - 1, 11 * slots, 2**64 - 1),
            (d, 0, 18 * slots, 11 * slots, 0, 2**64 - 1),
            (d - 1, 1, 18 * slots, 11 * slots, 0, 2**64 - 1),
            (d, 1, 18 * slots, 11 * slots, 0, 2**64 - 1),
        ]:
            seeds = [99] * 3
            seeds[(k + 1) % 3] = newer
            seeds[(k + 2) % 3] = 9
            state = NS(
                dynasty=s.Dynasty(dynasty),
                finalized_checkpoint=NS(height=height),
                slot=s.Slot(slot),
                finalized_slot=s.Slot(final),
                dynasty_start_slot=s.Slot(entry),
                ac_snapshots=[NS(seed_epoch=s.Epoch(x)) for x in seeds],
            )
            try:
                out = str(s.is_dynasty_ready_to_advance(state)).lower()
            except SSZValueError:
                out = "overflow"
            print(name, c, dynasty, height, slot, final, entry, *seeds, out)
```

`advances.txt` pins the new dynasty, previous start and current start, or overflow.
Distinct slot values distinguish a rotation from retaining either old field.
The step reads no preset parameters.

```python
from types import SimpleNamespace

from eth_consensus_specs.eip8453 import minimal as spec
from ssz.exceptions import SSZValueError

for d, previous, start, slot in (
    (0, 0, 0, 4),
    (7, 3, 11, 19),
    (2**64 - 2, 1, 2, 3),
    (2**64 - 1, 4, 5, 6),
):
    state = SimpleNamespace(
        dynasty=spec.Dynasty(d),
        previous_dynasty_start_slot=spec.Slot(previous),
        dynasty_start_slot=spec.Slot(start),
        slot=spec.Slot(slot),
    )
    try:
        spec.advance_dynasty(state)
        result = f"{state.dynasty},{state.previous_dynasty_start_slot},{state.dynasty_start_slot}"
    except SSZValueError:
        assert (state.dynasty, state.previous_dynasty_start_slot, state.dynasty_start_slot) == (
            d,
            previous,
            start,
        )
        result = "overflow"
    print(d, start, slot, result)
```
