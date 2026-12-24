"""Generate seeded Izar cases with the specification, replay them through EthLib and compare."""

# One command runs the whole sequence under one time limit; README.md gives it.
# It clones and builds the specification at its pin, and builds the modules of Replay.lean.
# It writes the cases, then replays and compares them one at a time.
# It prints one line for each case, PASS or FAIL with the first differing field, then a summary.
# It exits 0 only when every case passes, or, for a negative control, when the intended case fails.

import argparse
import hashlib
import importlib
import json
import os
import re
import select
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ETHLIB = HERE.parents[1]

# The generator's lists of handlers; importing it loads neither the specification nor EthLib.
sys.path.insert(0, str(HERE))
GENERATE: Any = importlib.import_module("generate")

SPEC_URL = "https://github.com/ethlabs-org/consensus-specs"

# The seeds of the measured run; the negative controls use seeds outside this range.
MEASURED = range(1000, 1100)

# The modules that Replay.lean imports.
MODULES = (
    "EthLib.Consensus.Exports.Transition",
    "EthLib.Consensus.Transition.Basic",
    "EthLib.Consensus.Transition.Payload",
    "EthLib.Consensus.Transition.Requests",
    "EthLib.Consensus.Transition.Withdrawals",
)

# The groups and handlers that every seed must have, and those that a group may hold.
REQUIRED = {
    "fork": ("fork",),
    "operations": (),
    "epoch_processing": (),
    "sanity": ("slots", "blocks"),
}
ALLOWED = {
    "fork": ("fork",),
    "operations": GENERATE.OPERATIONS,
    "epoch_processing": GENERATE.EPOCH_STEPS,
    "sanity": ("slots", "blocks"),
}

# The kinds of case that the measured run must accept at least once.
COVERED = (
    ("fork", "fork"),
    ("operations", None),
    ("epoch_processing", None),
    ("sanity", "slots"),
    ("sanity", "blocks"),
)

# The planted rule of the `wrong-rule` control: the replay sets the core one seat larger.
CORRECT_RULE = '| "CORE_SIZE" => pure { config with CORE_SIZE := value }'
WRONG_RULE = '| "CORE_SIZE" => pure { config with CORE_SIZE := value + 1 }'

# The complete records that Replay.lean writes; anything else fails the case.
REJECTED = re.compile(r"rejected\ncode: ([1-9][0-9]*)\n(?:processing_fails: (true|false)\n)?")


class RunError(Exception):
    """A failure of the run, with the line that reports it."""


class Deadline:
    """The end of the time limit, which every step of the run must meet."""

    def __init__(self, seconds: int) -> None:
        """Start the time limit now."""
        self.start = time.monotonic()
        self.seconds = seconds

    def left(self) -> float:
        """The seconds that remain; none remaining fails the run."""
        left = self.seconds - (time.monotonic() - self.start)
        if left <= 0:
            raise RunError(f"FAIL time: the time limit of {self.seconds} s ran out")
        return left

    def elapsed(self) -> float:
        """The seconds since the start."""
        return time.monotonic() - self.start


def run(command: list[str], deadline: Deadline, what: str, **options: Any) -> str:
    """Run a step of the setup within the time limit, and fail the run when it fails."""
    try:
        done = subprocess.run(
            command, capture_output=True, text=True, timeout=deadline.left(), **options
        )
    except subprocess.TimeoutExpired as error:
        raise RunError(f"FAIL {what}: the time limit ran out") from error
    if done.returncode != 0:
        raise RunError(f"FAIL {what}: exit code {done.returncode}\n{done.stdout}{done.stderr}")
    return done.stdout


def clean_head(root: Path) -> str:
    """The commit of a checkout, after checking that no tracked file differs from it."""
    status = ["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"]
    if subprocess.run(status, check=True, capture_output=True, text=True).stdout.strip():
        raise RunError(f"FAIL pins: {root} has changes to tracked files")
    head = ["git", "-C", str(root), "rev-parse", "HEAD"]
    return subprocess.run(head, check=True, capture_output=True, text=True).stdout.strip()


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
    """A nonempty ascending range of seeds written as FIRST-LAST, both included."""
    first, _, last = text.partition("-")
    seeds = range(int(first), int(last or first) + 1)
    if len(seeds) == 0:
        raise RunError(f"FAIL seeds: {text} is not a nonempty ascending range")
    return seeds


def layout_problems(root: Path, seeds: range) -> list[str]:
    """
    How the cases under a root differ from those that the seeds must give, or nothing.

    Every seed must have the upgrade, an operation, an epoch step, a run of slots and blocks.
    No other seed, group or handler may be there.
    """
    problems = []
    found = {path.name for path in root.iterdir() if path.is_dir()}
    expected = {str(seed) for seed in seeds}
    problems += [f"seed {name} is missing" for name in sorted(expected - found)]
    problems += [f"seed {name} was not requested" for name in sorted(found - expected)]
    for name in sorted(expected & found):
        handlers = {
            (path.parent.name, path.name) for path in (root / name).glob("*/*") if path.is_dir()
        }
        groups = {group for group, _ in handlers}
        problems += [
            f"seed {name} has the unexpected group {group}" for group in groups - set(ALLOWED)
        ]
        for group, required in REQUIRED.items():
            if group not in groups:
                problems.append(f"seed {name} has no {group} case")
            for handler in required:
                if (group, handler) not in handlers:
                    problems.append(f"seed {name} has no {group}/{handler} case")
        for group, handler in sorted(handlers):
            if group in ALLOWED and handler not in ALLOWED[group]:
                problems.append(f"seed {name} has the unexpected handler {group}/{handler}")
        for case in (root / name).glob("*/*/*"):
            if case.is_dir() and not (case / "case.json").exists():
                problems.append(f"{case.relative_to(root)} has no case.json")
    return problems


def manifest_problems(root: Path, seeds: range, spec_pin: str, spec_root: Path) -> list[str]:
    """How the manifest of the generator differs from the cases and the pins, or nothing."""
    manifest = json.loads((root / "manifest.json").read_text())
    problems = []
    if manifest["seeds"] != [seeds.start, seeds.stop - 1]:
        problems.append(f"the manifest has the seeds {manifest['seeds']}")
    if manifest["spec"]["commit"] != spec_pin:
        problems.append(f"the cases come from consensus-specs {manifest['spec']['commit']}")
    for name, digest in manifest["spec"]["modules"].items():
        path = spec_root / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            problems.append(f"the specification module {name} changed after generation")
    listed = set(manifest["cases"])
    found = {str(path.parent.relative_to(root)) for path in root.glob("*/*/*/*/case.json")}
    problems += [f"{name} is not in the manifest" for name in sorted(found - listed)]
    problems += [f"{name} is in the manifest but missing" for name in sorted(listed - found)]
    return problems


def read_record(case: Path) -> tuple[str, str]:
    """The record of Replay.lean for a case: post, rejected or harness, with its detail."""
    path = case / "ethlib.txt"
    if not path.exists():
        return "missing", "the replay wrote no record"
    text = path.read_text()
    if text == "post\n":
        if not (case / "ethlib.ssz").exists():
            return "malformed", "a post record without a state"
        return "post", ""
    if REJECTED.fullmatch(text):
        return "rejected", text
    if text.startswith("harness\n") and text.endswith("\n") and text.count("\n") == 2:
        return "harness", text.split("\n")[1]
    return "malformed", f"the record {text[:40]!r} is not complete"


def compare(case: Path, meta: dict, spec_python: Path, spec_root: Path) -> tuple[bool, str]:
    """Whether EthLib agrees with the specification on a case, and what the line should say."""
    kind, detail = read_record(case)
    if kind in ("missing", "malformed"):
        return False, f"harness error: {detail}"
    if kind == "harness":
        return False, f"harness error: {detail}"
    if meta["rejected"]:
        if kind == "post":
            return False, "state: the specification rejects, EthLib accepts"
        match = REJECTED.fullmatch(detail)
        assert match is not None
        fails = match.group(2)
        if meta["handler"] == "blocks":
            expected = str(meta["processing_fails"]).lower()
            if fails != expected:
                return False, f"processing_fails: the specification {expected}, EthLib {fails}"
        elif fails is not None:
            return False, "harness error: a block flag on a case without blocks"
        return True, "rejected"
    if kind != "post":
        return False, "state: the specification accepts, EthLib rejects"
    expected_bytes = (case / "post.ssz").read_bytes()
    if expected_bytes == (case / "ethlib.ssz").read_bytes():
        # An accepted step that leaves the state as it was, such as an ignored request.
        unchanged = expected_bytes == (case / "pre.ssz").read_bytes()
        return True, "unchanged" if unchanged else "accepted"
    command = [str(spec_python), str(HERE / "generate.py"), "diff", "--spec-root", str(spec_root)]
    found = subprocess.run([*command, str(case)], capture_output=True, text=True, timeout=600)
    return False, found.stdout.strip() or f"state: no difference found ({found.stderr.strip()})"


def replay_cases(
    args: argparse.Namespace, deadline: Deadline, cases: list[Path], digests: dict, spec: dict
) -> tuple[Counter, str | None, str | None]:
    """Replay the cases one at a time, and stop at the first that fails."""
    replay = HERE / "Replay.lean"
    if args.control == "wrong-rule":
        text = replay.read_text()
        if text.count(CORRECT_RULE) != 1:
            raise RunError("FAIL control: the planted rule no longer matches Replay.lean")
        replay = args.out / "control-Replay.lean"
        replay.write_text(text.replace(CORRECT_RULE, WRONG_RULE))
        print(f"control: planted a core one seat larger in {replay.name}")
    log = (args.out / "replay.log").open("w")
    process = subprocess.Popen(
        ["lake", "env", "lean", "--run", str(replay)],
        cwd=ETHLIB,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=log,
        text=True,
    )
    assert process.stdin is not None and process.stdout is not None
    counts: Counter[tuple[str, str, str]] = Counter()
    try:
        for case in cases:
            name = str(case.relative_to(args.out))
            if any(case.glob("ethlib.*")):
                return counts, name, "harness error: an outcome was there before the replay"
            if GENERATE.digests(case) != digests[name]:
                return counts, name, "harness error: the case changed after generation"
            process.stdin.write(f"{case.resolve()}\n")
            process.stdin.flush()
            ready, _, _ = select.select([process.stdout], [], [], deadline.left())
            line = process.stdout.readline() if ready else ""
            if not line.rstrip("\n").endswith(f" {case.resolve()}"):
                code = process.poll()
                detail = "the time limit ran out" if not ready else f"exit code {code}"
                return counts, name, f"harness error: the replay stopped ({detail}); see replay.log"
            meta = json.loads((case / "case.json").read_text())
            agrees, detail = compare(case, meta, spec["python"], spec["root"])
            if not agrees:
                return counts, name, detail
            print(f"PASS {name} {detail}")
            counts[(meta["group"], meta["handler"], detail)] += 1
        return counts, None, None
    finally:
        process.stdin.close()
        try:
            process.wait(timeout=60)
        except subprocess.TimeoutExpired:
            process.kill()
        log.close()


def setup(args: argparse.Namespace, deadline: Deadline) -> dict:
    """Clone and build the specification at its pin, and build what Replay.lean imports."""
    spec_root = args.spec_dir.resolve()
    run(
        ["git", "clone", "--quiet", "--no-checkout", args.spec_url, str(spec_root)],
        deadline,
        "clone",
    )
    run(
        ["git", "-C", str(spec_root), "checkout", "--quiet", "--detach", args.expect_spec],
        deadline,
        "checkout",
    )
    if clean_head(spec_root) != args.expect_spec:
        raise RunError("FAIL pins: the specification is not at its pin")
    run(["make", "build"], deadline, "specification build", cwd=spec_root)
    print(f"built consensus-specs {args.expect_spec} in {deadline.elapsed():.0f} s")
    environment = {**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}
    run(
        ["lake", "build", "--wfail", *MODULES],
        deadline,
        "EthLib build",
        cwd=ETHLIB,
        env=environment,
    )
    print(f"built the modules of Replay.lean by {deadline.elapsed():.0f} s")
    return {"root": spec_root, "python": spec_root / ".venv" / "bin" / "python"}


def measured(args: argparse.Namespace, seeds: range, deadline: Deadline) -> int:
    """The whole run: setup, generation, replay and comparison, with the report."""
    if args.out.exists() or args.spec_dir.exists():
        raise RunError("FAIL output: give a new directory for the cases and for the specification")
    head = clean_head(ETHLIB)
    if not model_matches(ETHLIB, args.expect_ethlib):
        raise RunError("FAIL pins: the EthLib checkout is not its pin with these scripts")
    print(
        f"pins: EthLib {args.expect_ethlib} (checkout {head}), consensus-specs {args.expect_spec}"
    )
    spec = setup(args, deadline)

    generator = [str(spec["python"]), str(HERE / "generate.py"), "cases", "--spec-root"]
    generator += [str(spec["root"]), str(args.out), str(seeds.start), str(seeds.stop - 1)]
    run(generator, deadline, "generation", cwd=spec["root"])
    problems = layout_problems(args.out, seeds)
    problems += manifest_problems(args.out, seeds, args.expect_spec, spec["root"])
    if problems:
        raise RunError("\n".join(f"FAIL cases: {problem}" for problem in problems))
    manifest = json.loads((args.out / "manifest.json").read_text())
    digests = manifest["cases"]
    cases = [args.out / name for name in sorted(digests)]
    print(f"generated {len(cases)} cases by {deadline.elapsed():.0f} s")

    target = None
    if args.control == "spec-byte":
        # One byte of the first state after a step changes: its first field, `genesis_time`.
        target = next(case for case in cases if (case / "post.ssz").exists())
        data = bytearray((target / "post.ssz").read_bytes())
        data[0] ^= 1
        (target / "post.ssz").write_bytes(bytes(data))
        digests[str(target.relative_to(args.out))] = GENERATE.digests(target)
        print(f"control: changed byte 0 of {target.relative_to(args.out)}/post.ssz")

    counts, failed, detail = replay_cases(args, deadline, cases, digests, spec)
    if failed is not None:
        meta = json.loads((args.out / failed / "case.json").read_text())
        print(f"FAIL {failed} {detail}")
        print(f"  seed {meta['seed']}, config {json.dumps(meta['config'], sort_keys=True)}")
        print(f"  features {json.dumps(meta['features'], sort_keys=True)}")
        print(f"  inputs kept in {args.out / failed}")
    if args.control is not None:
        return control_verdict(args, failed, detail, target)
    if failed is not None:
        return 1
    return report(args, seeds, counts, len(cases), deadline)


def control_verdict(args, failed: str | None, detail: str | None, target: Path | None) -> int:
    """Whether a negative control failed in the intended case, with the intended difference."""
    if failed is None or detail is None:
        print(f"CONTROL {args.control} FAILED: every case passed")
        return 1
    if args.control == "spec-byte":
        intended = target is not None and failed == str(target.relative_to(args.out))
        intended = intended and detail == "state.genesis_time"
    else:
        config = json.loads((args.out / failed / "case.json").read_text())["config"]
        intended = "CORE_SIZE" in config and detail.startswith("state.")
    verdict = "saw the intended failure" if intended else "FAILED: the first failure is another one"
    print(f"CONTROL {args.control} {verdict}")
    return 0 if intended else 1


def report(args, seeds: range, counts: Counter, total: int, deadline: Deadline) -> int:
    """Print the counts and the summary, and check the coverage of the measured run."""
    print("counts by group and handler (accepted, accepted but unchanged, rejected):")
    for group, handler in sorted({key[:2] for key in counts}):
        held = [counts[(group, handler, kind)] for kind in ("accepted", "unchanged", "rejected")]
        print(f"  {group}/{handler}: {', '.join(map(str, held))}")
    accepted = {key[:2] for key, count in counts.items() if key[2] != "rejected" and count}
    seen = {key[:2] for key in counts}
    missing = [
        f"{group}/{handler or 'any'}"
        for group, handler in COVERED
        if not any(g == group and (handler is None or h == handler) for g, h in accepted)
    ]
    missing += [
        f"{group}/{handler} (not generated)"
        for group, handlers in ALLOWED.items()
        for handler in handlers
        if (group, handler) not in seen
    ]
    rejected = sum(count for key, count in counts.items() if key[2] == "rejected")
    share = 100 * rejected / total
    print(
        f"summary: {total} cases, {rejected} rejected on both sides ({share:.0f}%),"
        f" seeds {seeds.start}-{seeds.stop - 1}, EthLib {args.expect_ethlib},"
        f" consensus-specs {args.expect_spec}, {deadline.elapsed():.0f} s"
    )
    if missing:
        print(f"FAIL coverage: no accepted or generated case for {', '.join(missing)}")
        return 1
    return 0


def main() -> int:
    """Check the arguments, then run the whole sequence within the time limit."""
    if not __debug__:
        print("FAIL python: run without -O, which removes the assertions")
        return 1
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", default=f"{MEASURED.start}-{MEASURED.stop - 1}")
    parser.add_argument("--out", required=True, type=Path, help="a new directory for the cases")
    parser.add_argument("--spec-dir", required=True, type=Path, help="a new directory for the spec")
    parser.add_argument("--spec-url", default=SPEC_URL)
    parser.add_argument("--expect-ethlib", required=True, help="the EthLib commit of the pair")
    parser.add_argument("--expect-spec", required=True, help="the consensus-specs commit")
    parser.add_argument(
        "--time-limit",
        type=int,
        default=6 * 3600,
        help="seconds for the whole run, setup included; the run fails past it",
    )
    parser.add_argument("--control", choices=["spec-byte", "wrong-rule"])
    args = parser.parse_args()
    deadline = Deadline(args.time_limit)
    try:
        seeds = seed_range(args.seeds)
        if args.control is None and seeds != MEASURED:
            raise RunError(
                f"FAIL seeds: the measured run uses exactly {MEASURED.start}-{MEASURED.stop - 1}"
            )
        if args.control is not None and set(seeds) & set(MEASURED):
            raise RunError(
                f"FAIL control: its seeds must lie outside {MEASURED.start}-{MEASURED.stop - 1}"
            )
        return measured(args, seeds, deadline)
    except RunError as failure:
        print(failure)
        return 1


if __name__ == "__main__":
    sys.exit(main())
