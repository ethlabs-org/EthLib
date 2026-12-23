"""Replay the task 586 fixtures through EthLib's consensus exports, with two checks of the exports.

    uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py fixtures <dir>
    uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py record <file>
    uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py compare <file>
    uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py churn <dir>

`fixtures` runs each case that generate.py wrote under `<dir>` at the `pq` tag. The output must
equal the case's `post` byte for byte.

`record` and `compare` check that a tag before PQ is unchanged. `record` runs on a build of
5934f106e and writes the SHA-256 of each output to `<file>`. `compare` runs on a later build, and
its outputs must have the same digests. The inputs are the Gloas `deposit_request` and
`pending_deposits` vectors in this repository.

`churn` checks that `pending_deposits_churn` still rejects a `pq` state. It reads a
`pending_deposits` case of `<dir>`, which `pending_deposits` accepts at `pq`.
"""

import hashlib
import json
import sys
from pathlib import Path

from ethlib import consensus
from ethlib.networking import snappy

ROOT = Path(__file__).resolve().parents[2]
VECTORS = ROOT / "tests" / "consensus"
# One vector for each handler that accepts `pq` from 701bccb1b, at the Gloas tag.
PREVIOUS = {
    "deposit_request": VECTORS / "operations" / "minimal" / "gloas" / "operations"
    / "deposit_request" / "pyspec_tests" / "process_deposit_request_top_up_invalid_sig",
    "pending_deposits": VECTORS / "epoch_processing" / "minimal" / "gloas" / "epoch_processing"
    / "pending_deposits" / "pyspec_tests"
    / "process_pending_deposits_withdrawable_validator_not_churned",
}


def read(case: Path, name: str) -> bytes:
    return snappy.decompress((case / f"{name}.ssz_snappy").read_bytes())


def run(fork: str, handler: str, case: Path) -> bytes:
    """The state after the case's operation or epoch step at a tag."""
    if handler == "deposit_request":
        return consensus.process_operation("minimal", fork, handler, read(case, "pre"),
                                           read(case, handler))
    return consensus.process_epoch("minimal", fork, handler, read(case, "pre"))


def fixtures(out: Path) -> bool:
    ok = True
    for case in sorted((out / "minimal" / "izar").glob("*/*/pyspec_tests/*")):
        handler = case.parent.parent.name
        try:
            same = run("pq", handler, case) == read(case, "post")
        except consensus.TransitionError as error:
            same = False
            print(f"{handler}/{case.name}: {error}")
        ok &= same
        print(f"{'pass' if same else 'FAIL'} {handler}/{case.name}")
    return ok


def digests() -> dict[str, str]:
    return {handler: hashlib.sha256(run("glamsterdam", handler, case)).hexdigest()
            for handler, case in PREVIOUS.items()}


def compare(recorded: Path) -> bool:
    before = json.loads(recorded.read_text())
    now = digests()
    for handler in PREVIOUS:
        print(f"{'pass' if before[handler] == now[handler] else 'FAIL'} gloas {handler}: "
              f"{before[handler]} -> {now[handler]}")
    return before == now


def churn(out: Path) -> bool:
    case = next((out / "minimal" / "izar" / "epoch_processing" / "pending_deposits"
                 / "pyspec_tests").iterdir())
    # The control: the same state is accepted by `pending_deposits`.
    run("pq", "pending_deposits", case)
    try:
        consensus.process_epoch("minimal", "pq", "pending_deposits_churn", read(case, "pre"))
    except consensus.TransitionError as error:
        print(f"pass pending_deposits_churn rejects pq: {error}")
        return True
    print("FAIL pending_deposits_churn accepted a pq state")
    return False


def main() -> int:
    mode, path = sys.argv[1], Path(sys.argv[2])
    if mode == "record":
        path.write_text(json.dumps(digests(), indent=2) + "\n")
        print(f"recorded {path}")
        return 0
    ok = {"fixtures": fixtures, "compare": compare, "churn": churn}[mode](path)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
