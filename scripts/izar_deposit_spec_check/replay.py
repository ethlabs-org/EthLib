"""Replay the task 586 fixtures through EthLib's consensus exports and compare the post states.

    uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py <dir>

`<dir>` is the `--out` directory of generate.py. Each case's `pre` (and `deposit_request`) goes
through `process_operation` or `process_epoch`, and the result must equal `post` byte for byte.

The exports name the complete Izar state `pq`, the tag of `upgradeToIzar1880`'s result. At
izar-base 5934f106e they accept `pq` only for a few handlers (Exports/Transition.lean:265, :292-293),
so this script fails for `deposit_request` and `pending_deposits` until they accept it there too.
"""

import sys
from pathlib import Path

from ethlib import consensus
from ethlib.networking import snappy


def read(case: Path, name: str) -> bytes:
    return snappy.decompress((case / f"{name}.ssz_snappy").read_bytes())


def main() -> int:
    root = Path(sys.argv[1]) / "minimal" / "izar"
    failures = 0
    for case in sorted(root.glob("*/*/pyspec_tests/*")):
        runner, handler = case.parent.parent.parent.name, case.parent.parent.name
        try:
            if runner == "operations":
                got = consensus.process_operation(
                    "minimal", "pq", handler, read(case, "pre"), read(case, handler)
                )
            else:
                got = consensus.process_epoch("minimal", "pq", handler, read(case, "pre"))
            ok = got == read(case, "post")
        except Exception as error:  # noqa: BLE001 - report every case, then fail
            ok = False
            print(f"{runner}/{handler}/{case.name}: {error}")
        failures += not ok
        print(f"{'pass' if ok else 'FAIL'} {runner}/{handler}/{case.name}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
