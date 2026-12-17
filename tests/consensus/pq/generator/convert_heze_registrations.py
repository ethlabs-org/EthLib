"""Re-encode the Heze pre-states of the PQ fork cases at the 106-byte registration record."""

# pq-orbit-swarm task 526. The fork cases were generated at pq-orbit eda0e51e7, where a
# `ValidatorPQRegistration` is `(validator_index, pq_data, slot)`. From consensus-specs PR 5987
# (af30c331f) it is `(validator_index, pq_data, target_index, sweep_threshold, slot)`.
#
# Every registration at eda0e51e7 is a self-registration with no threshold, so each becomes
# `target_index = validator_index` and `sweep_threshold = 0`, the record that the handler at
# 9950691c4 stores for the same request with a zero threshold. No other state field value changes;
# only the SSZ offsets of the later variable-size fields move.
#
# Run it in a checkout of consensus-specs 9950691c4 after `make build`, from
# `tests/core/pyspec`, as `uv run python <this file> <case directory>...`. It reads the field
# layout of the Heze state from that specification and rewrites each `pre.ssz_snappy` in place,
# then checks that the result decodes there.

import sys
from pathlib import Path

from eth_consensus_specs.heze import minimal as spec

import snappy

OLD_RECORD = 8 + 80 + 8
FIELD = "validator_pq_registrations"


def convert_record(old: bytes) -> bytes:
    index, pq_data, slot = old[:8], old[8:88], old[88:96]
    return index + pq_data + index + (0).to_bytes(2, "little") + slot


def convert_state(data: bytes) -> bytes:
    fixed = []  # (name, size or None for an offset)
    for name, info in spec.BeaconState.model_fields.items():
        typ = info.annotation
        fixed.append((name, typ.fixed_size() if typ.is_fixed_size() else None))
    # Read the fixed part and the offsets of the variable fields.
    pos, parts, offsets = 0, [], []
    for name, size in fixed:
        if size is None:
            offsets.append((name, int.from_bytes(data[pos : pos + 4], "little")))
            parts.append((name, None))
            pos += 4
        else:
            parts.append((name, data[pos : pos + size]))
            pos += size
    ends = [o for _, o in offsets[1:]] + [len(data)]
    variable = {name: data[o:e] for (name, o), e in zip(offsets, ends, strict=True)}
    old = variable[FIELD]
    assert len(old) % OLD_RECORD == 0, "registrations are not 96-byte records"
    variable[FIELD] = b"".join(
        convert_record(old[i : i + OLD_RECORD]) for i in range(0, len(old), OLD_RECORD)
    )
    # Write the fixed part with new offsets, then the variable parts in order.
    start = pos
    head, tail = b"", b""
    for name, value in parts:
        if value is None:
            head += (start + len(tail)).to_bytes(4, "little")
            tail += variable[name]
        else:
            head += value
    return head + tail


def main() -> None:
    for case in sys.argv[1:]:
        path = Path(case) / "pre.ssz_snappy"
        new = convert_state(snappy.decompress(path.read_bytes()))
        state = spec.BeaconState.decode_bytes(new)
        assert state.encode_bytes() == new
        path.write_bytes(snappy.compress(new))
        print(path, len(state.validator_pq_registrations))


if __name__ == "__main__":
    main()
