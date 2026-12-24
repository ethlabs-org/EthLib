"""Generate seeded Izar cases with the specification, replay them through EthLib and compare."""

# Run it in the consensus-specs checkout of the pin, after `make build`; README.md has the commands.
# It prints one line for each case, PASS or FAIL with the first differing field, then a summary.
# It exits 0 only when every case passes.

import argparse
import importlib
import json
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ETHLIB = HERE.parents[1]

# The seeds of the measured run; the negative controls use seeds outside this range.
MEASURED = range(1000, 1100)

# The planted rule of the `wrong-rule` control: the replay sets the core one seat larger.
CORRECT_RULE = '| "CORE_SIZE" => pure { config with CORE_SIZE := value }'
WRONG_RULE = '| "CORE_SIZE" => pure { config with CORE_SIZE := value + 1 }'


def git_head(root: Path) -> str:
    """The commit of a checkout, after checking that no tracked file differs from it."""
    changed = subprocess.run(
        ["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    if changed.strip():
        raise SystemExit(f"FAIL pins: {root} has changes to tracked files")
    return subprocess.run(
        ["git", "-C", str(root), "rev-parse", "HEAD"], check=True, capture_output=True, text=True
    ).stdout.strip()


def model_matches(root: Path, pin: str) -> bool:
    """Whether the EthLib checkout is the pin with only the files of these scripts added."""
    ancestor = subprocess.run(["git", "-C", str(root), "merge-base", "--is-ancestor", pin, "HEAD"])
    if ancestor.returncode != 0:
        return False
    changed = subprocess.run(
        ["git", "-C", str(root), "diff", "--name-only", pin, "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.split()
    return all(name.startswith("scripts/izar_seeded_replay/") for name in changed)


def seed_range(text: str) -> range:
    """A range of seeds written as FIRST-LAST, both included."""
    first, _, last = text.partition("-")
    return range(int(first), int(last or first) + 1)


def first_difference(expected: Any, actual: Any, path: str = "state") -> str | None:
    """The path of the first field where two SSZ values differ, or None when they are equal."""
    if expected == actual:
        return None
    # The SSZ containers of the specification are pydantic models, in the order of their fields.
    fields = getattr(type(expected), "model_fields", None)
    if isinstance(fields, dict) and not isinstance(expected, bytes | int):
        for name in fields:
            found = first_difference(
                getattr(expected, name), getattr(actual, name), f"{path}.{name}"
            )
            if found is not None:
                return found
        return path
    if hasattr(expected, "__len__") and not isinstance(expected, bytes | int):
        if len(expected) != len(actual):
            return f"{path}.length ({len(expected)} != {len(actual)})"
        for index in range(len(expected)):
            found = first_difference(expected[index], actual[index], f"{path}[{index}]")
            if found is not None:
                return found
    return path


def ethlib_outcome(case: Path) -> tuple[str, str]:
    """What the replay wrote for a case: post, rejected or harness, and its detail."""
    path = case / "ethlib.txt"
    if not path.exists():
        return "harness", "the replay wrote no outcome"
    kind, _, detail = path.read_text().partition("\n")
    return kind, detail.strip()


def compare(spec: Any, case: Path) -> tuple[bool, str]:
    """Whether EthLib agrees with the specification on a case, and what the line should say."""
    meta = json.loads((case / "case.json").read_text())
    kind, detail = ethlib_outcome(case)
    if kind == "harness":
        return False, f"harness error: {detail}"
    if meta["rejected"]:
        if kind != "post":
            fails = meta.get("processing_fails")
            if fails is not None and detail != f"processing_fails: {str(fails).lower()}":
                return False, f"processing_fails: spec {fails}, EthLib {detail or 'none'}"
            return True, "rejected"
        return False, "state: the specification rejects, EthLib accepts"
    if kind != "post":
        return False, "state: the specification accepts, EthLib rejects"
    expected_bytes = (case / "post.ssz").read_bytes()
    actual_bytes = (case / "ethlib.ssz").read_bytes()
    if expected_bytes == actual_bytes:
        # An accepted step that leaves the state as it was, such as an ignored request.
        unchanged = expected_bytes == (case / "pre.ssz").read_bytes()
        return True, "unchanged" if unchanged else "accepted"
    expected = spec.izar.BeaconState.decode_bytes(expected_bytes)
    try:
        actual = spec.izar.BeaconState.decode_bytes(actual_bytes)
    except Exception as error:
        return False, f"state: EthLib's post-state does not decode ({error})"
    found = first_difference(expected, actual) or "state (bytes differ, values equal)"
    # A list of the specification holds its items in `data`, which the path leaves out.
    return False, found.replace(".data[", "[").replace(".data.length", ".length")


def cases_of(root: Path) -> list[Path]:
    """Every case directory under a root, in the order of the replay."""
    return sorted(path.parent for path in root.glob("*/*/*/*/case.json"))


def main() -> int:
    """Run the seeds and report each case, then the counts."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", required=True, help="FIRST-LAST, both included")
    parser.add_argument("--out", required=True, type=Path, help="a directory with no cases yet")
    parser.add_argument("--expect-ethlib", required=True, help="the EthLib commit of the pair")
    parser.add_argument("--expect-spec", required=True, help="the consensus-specs commit")
    parser.add_argument("--timeout", type=int, default=4 * 3600, help="seconds for the replay")
    parser.add_argument("--control", choices=["spec-byte", "wrong-rule"])
    args = parser.parse_args()
    seeds = seed_range(args.seeds)
    started = time.monotonic()

    # The EthLib checkout is the pinned model plus these scripts, and nothing else.
    head, spec_head = git_head(ETHLIB), git_head(Path.cwd())
    print(f"pins: EthLib {args.expect_ethlib} (checkout {head}) with consensus-specs {spec_head}")
    if spec_head != args.expect_spec or not model_matches(ETHLIB, args.expect_ethlib):
        print("FAIL pins: the checkouts are not the expected pair")
        return 1
    pins = {"ethlib": args.expect_ethlib, "spec": spec_head}
    if args.control and set(seeds) & set(MEASURED):
        print(f"FAIL control: its seeds must lie outside {MEASURED.start}-{MEASURED.stop - 1}")
        return 1

    sys.path.insert(0, str(HERE))
    generate: Any = importlib.import_module("generate")
    failures = generate.generate(args.out, seeds.start, seeds.stop - 1)
    if failures:
        for failure in failures:
            print(f"FAIL generation {failure}")
        return 1
    spec = generate.Spec(args.out)
    cases = cases_of(args.out)
    print(f"generated {len(cases)} cases in {time.monotonic() - started:.0f} s")

    replay = HERE / "Replay.lean"
    if args.control == "spec-byte":
        # Change one byte of the first state after a step: its first field, `genesis_time`.
        target = next(case for case in cases if (case / "post.ssz").exists())
        data = bytearray((target / "post.ssz").read_bytes())
        data[0] ^= 1
        (target / "post.ssz").write_bytes(bytes(data))
        print(f"control: changed byte 0 of {target / 'post.ssz'}")
    if args.control == "wrong-rule":
        text = replay.read_text()
        assert text.count(CORRECT_RULE) == 1, "the planted rule no longer matches Replay.lean"
        replay = args.out / "Replay.lean"
        replay.write_text(text.replace(CORRECT_RULE, WRONG_RULE))
        print(f"control: planted a core one seat larger in {replay}")

    command = ["lake", "env", "lean", "--run", str(replay), str(args.out.resolve())]
    log = args.out / "replay.log"
    replay_start = time.monotonic()
    try:
        with log.open("w") as handle:
            done = subprocess.run(
                command, cwd=ETHLIB, stdout=handle, stderr=subprocess.STDOUT, timeout=args.timeout
            )
    except subprocess.TimeoutExpired:
        print(f"FAIL replay: no result within {args.timeout} s; see {log}")
        return 1
    if done.returncode != 0:
        print(f"FAIL replay: exit code {done.returncode}; see {log}")
        return 1
    print(f"replayed {len(cases)} cases in {time.monotonic() - replay_start:.0f} s")

    counts: Counter[tuple[str, str, str]] = Counter()
    for case in cases:
        name = str(case.relative_to(args.out))
        agrees, detail = compare(spec, case)
        meta = json.loads((case / "case.json").read_text())
        if not agrees:
            print(f"FAIL {name} {detail}")
            print(f"  seed {meta['seed']}, features {' '.join(meta['features']) or 'none'}")
            print(f"  inputs kept in {case}")
            return 1
        print(f"PASS {name} {detail}")
        counts[(meta["group"], meta["handler"], detail)] += 1

    rejected = sum(count for key, count in counts.items() if key[2] == "rejected")
    print("counts by group and handler (accepted, accepted but unchanged, rejected):")
    for group, handler in sorted({key[:2] for key in counts}):
        held = [counts[(group, handler, kind)] for kind in ("accepted", "unchanged", "rejected")]
        print(f"  {group}/{handler}: {', '.join(map(str, held))}")
    for group in sorted({key[0] for key in counts}):
        if not any(key[0] == group and key[2] == "accepted" for key in counts):
            print(f"FAIL coverage: no accepted case in {group}")
            return 1
    share = 100 * rejected / len(cases)
    print(
        f"summary: {len(cases)} cases passed, {rejected} rejected on both sides ({share:.0f}%),"
        f" seeds {seeds.start}-{seeds.stop - 1}, EthLib {pins['ethlib']},"
        f" consensus-specs {pins['spec']}, {time.monotonic() - started:.0f} s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
