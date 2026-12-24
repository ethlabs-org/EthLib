"""Generate seeded Izar cases with the specification, replay them through EthLib and compare."""

# One command runs the whole sequence under one time limit; README.md gives it.
# It clones and builds the specification at its pin, and builds the modules of Replay.lean.
# It writes the cases, then replays and compares them one at a time.
# It prints one line for each case, PASS or FAIL with the first differing field, then a summary.
# It exits 0 when every case passes, 2 when they all pass but too few are accepted, 1 otherwise.
# A negative control exits 0 only when its known case fails with its known difference.

import argparse
import contextlib
import hashlib
import importlib
import io
import json
import os
import re
import select
import signal
import subprocess
import sys
import tempfile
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

# The seeds of the measured run, fixed once it starts; the negative controls use seeds outside it.
# Seeds 1000 to 1004 were generated on the specification's side before the hold and do not count.
MEASURED = range(1005, 1105)

# The seeds that earlier test runs generated on the specification's side; no run may use them.
GENERATED_BEFORE = frozenset([*range(1000, 1005), 3000, 3001, 3003, 3004])

# The supervisor hands the absolute deadline to the worker through this variable.
DEADLINE = "IZAR_SEEDED_REPLAY_DEADLINE"

# The worker stops this many seconds before the supervisor stops every process of the run.
MARGIN = 30

# The modules that Replay.lean imports.
MODULES = (
    "EthLib.Consensus.Exports.Transition",
    "EthLib.Consensus.Transition.Basic",
    "EthLib.Consensus.Transition.Payload",
    "EthLib.Consensus.Transition.Requests",
    "EthLib.Consensus.Transition.Withdrawals",
)

# The handlers that a group may hold.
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

# The fields of an upgraded state that the size of the core decides, in their order.
CORE_FIELDS = (
    "state.proposer_lookahead",
    "state.ptc_window",
    "state.attesting_sets",
    "state.core_entry_balance",
)

# The complete records that Replay.lean writes, and its acknowledgement of a case.
REJECTED = re.compile(
    r"rejected\ncode: ([0-9]{1,3})\nerror: ([^\n]+)\n"
    r"(?:processing_fails: (true|false)\n(?:unchecked: ([0-9]{1,3}) ([^\n]+)\n)?)?"
)
HARNESS = re.compile(r"harness\n([^\n]+)\n")
DONE = re.compile(r"done [0-9]+ ms (.+)")

# The accessor errors of EthLib that read past the end of a list, as an index error does.
# Any other accessor error answers no rejection of the specification.
OUT_OF_RANGE = (
    "indexOutOfRange",
    "slotOutOfRange",
    "bitOutOfRange",
    "builderIndexOutOfRange",
    "paymentIndexOutOfRange",
)
ACCESSOR = re.compile(r"AccessorError\.([A-Za-z]+)")


class RunError(Exception):
    """A failure of the run, with the line that reports it."""


class Deadline:
    """The absolute end of the run, which every wait of the worker must meet."""

    def __init__(self, end: float) -> None:
        """Take the end that the supervisor set, less the worker's margin."""
        self.end = end - MARGIN
        self.start = time.time()

    def left(self) -> float:
        """The seconds that remain; none remaining fails the run."""
        left = self.end - time.time()
        if left <= 0:
            raise RunError("FAIL time: the time limit ran out")
        return left

    def elapsed(self) -> float:
        """The seconds since the worker started."""
        return time.time() - self.start


def call(command: list[str], deadline: Deadline, what: str, **options: Any) -> tuple[int, str]:
    """Run a program within the time limit, with its output in a file, not a pipe."""
    # A descendant that keeps a pipe open would hold up the wait; a file holds nothing up.
    with tempfile.TemporaryFile("w+") as output:
        process = subprocess.Popen(
            command, stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT, **options
        )
        try:
            code = process.wait(timeout=deadline.left())
        except subprocess.TimeoutExpired as error:
            process.kill()
            raise RunError(f"FAIL {what}: the time limit ran out") from error
        except RunError:
            process.kill()
            raise
        output.seek(0)
        return code, output.read()


def run(command: list[str], deadline: Deadline, what: str, **options: Any) -> str:
    """Run a program within the time limit, and fail the run when it fails."""
    code, text = call(command, deadline, what, **options)
    if code != 0:
        tail = text[-4000:].strip()
        raise RunError(f"FAIL {what}: exit code {code}" + (f"\n{tail}" if tail else ""))
    return text


def clean_head(root: Path, deadline: Deadline) -> str:
    """The commit of a checkout, after checking that no tracked file differs from it."""
    status = ["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"]
    if run(status, deadline, "git status").strip():
        raise RunError(f"FAIL pins: {root} has changes to tracked files")
    return run(["git", "-C", str(root), "rev-parse", "HEAD"], deadline, "git rev-parse").strip()


def model_matches(root: Path, pin: str, deadline: Deadline) -> bool:
    """Whether the EthLib checkout is the pin with only the files of these scripts added."""
    ancestor = ["git", "-C", str(root), "merge-base", "--is-ancestor", pin, "HEAD"]
    if call(ancestor, deadline, "git merge-base")[0] != 0:
        return False
    diff = ["git", "-C", str(root), "diff", "--name-only", pin, "HEAD"]
    changed = run(diff, deadline, "git diff").split()
    return all(name.startswith("scripts/izar_seeded_replay/") for name in changed)


def seed_range(text: str) -> range:
    """A nonempty ascending range of seeds written as FIRST-LAST, both included."""
    first, _, last = text.partition("-")
    seeds = range(int(first), int(last or first) + 1)
    if len(seeds) == 0:
        raise RunError(f"FAIL seeds: {text} is not a nonempty ascending range")
    return seeds


def order(name: str) -> tuple[int, int]:
    """The place of a case in its run: its seed, then its place among the cases of the seed."""
    seed, _, _, case = name.split("/")
    return int(seed), int(case.split("_")[0])


def inventory_problems(root: Path, seeds: range, spec_pin: str, spec_root: Path) -> list[str]:
    """
    How the cases differ from those that the seeds must give and from the manifest, or nothing.

    Every seed must have both upgrade cases, an operation, an epoch step, slots and blocks.
    Each `case.json` must name the seed, group and handler of its path.
    """
    manifest = json.loads((root / "manifest.json").read_text())
    problems = []
    if manifest["seeds"] != [seeds.start, seeds.stop - 1]:
        problems.append(f"the manifest has the seeds {manifest['seeds']}")
    if manifest["spec"]["commit"] != spec_pin:
        problems.append(f"the cases come from consensus-specs {manifest['spec']['commit']}")
    for name, digest in manifest["spec"]["modules"].items():
        if hashlib.sha256((spec_root / name).read_bytes()).hexdigest() != digest:
            problems.append(f"the specification module {name} changed after generation")
    listed = set(manifest["cases"])
    found = {str(path.parent.relative_to(root)) for path in root.glob("*/*/*/*/case.json")}
    problems += [f"{name} is not in the manifest" for name in sorted(found - listed)]
    problems += [f"{name} is in the manifest but missing" for name in sorted(listed - found)]
    entries = [path.name for path in root.iterdir() if path.is_dir()]
    problems += [
        f"{entry} is not a requested seed"
        for entry in entries
        if entry not in {str(seed) for seed in seeds}
    ]
    counts: Counter[tuple[str, str, str]] = Counter()
    names: dict[str, set[str]] = {}
    for name in sorted(listed & found):
        seed, group, handler, case = name.split("/")
        meta = json.loads((root / name / "case.json").read_text())
        if (str(meta["seed"]), meta["group"], meta["handler"]) != (seed, group, handler):
            problems.append(f"{name} says it is {meta['seed']}/{meta['group']}/{meta['handler']}")
        if group not in ALLOWED or handler not in ALLOWED[group]:
            problems.append(f"{name} is not a case that the generator writes")
        counts[(seed, group, handler)] += 1
        if group == "fork":
            names.setdefault(seed, set()).add(case.split("_", 1)[1])
    for seed in map(str, seeds):
        if names.get(seed) != {"fork_random", "fork_swarm"}:
            problems.append(f"seed {seed} does not have both upgrade cases")
        for group in ("operations", "epoch_processing"):
            if not any(key[:2] == (seed, group) for key in counts):
                problems.append(f"seed {seed} has no {group} case")
        for handler in ("slots", "blocks"):
            if counts[(seed, "sanity", handler)] != 1:
                problems.append(
                    f"seed {seed} has {counts[(seed, 'sanity', handler)]} {handler} cases"
                )
    return problems


def read_record(case: Path) -> tuple[str, Any]:
    """The complete record of Replay.lean for a case: its kind and its parts."""
    path = case / "ethlib.txt"
    if not path.exists():
        return "harness", "the replay wrote no record"
    text = path.read_text()
    if text == "post\n":
        if not (case / "ethlib.ssz").exists():
            return "harness", "a post record without a state"
        return "post", None
    match = REJECTED.fullmatch(text)
    if match is not None:
        code, message, fails, again, reason = match.groups()
        unchecked = None if again is None else (int(again), reason)
        if not valid_code(int(code)) or (again is not None and not valid_code(int(again))):
            return "harness", f"the record has the error code {code} or {again}"
        if (fails == "true") != (again is not None):
            return "harness", "the record of a rejected block is not complete"
        return "rejected", (int(code), message, fails, unchecked)
    match = HARNESS.fullmatch(text)
    if match is not None:
        return "harness", match.group(1)
    return "harness", f"the record {text[:40]!r} is not complete"


def valid_code(code: int) -> bool:
    """Whether a code is that of a rule: not 0, an unread argument, nor 2, a root with no value."""
    return code == 1 or 3 <= code <= 255


def pairing(site: dict, code: int, message: str) -> str | None:
    """Why an error of EthLib does not answer the specification's rejection, or None."""
    where = f"the specification's {site['kind']} in {site['function']} at line {site['line']}"
    accessor = ACCESSOR.search(message)
    if site["kind"] == "AssertionError":
        if code == 1:
            return f"rejection: {where}, EthLib's accessor error {message}"
        return None
    if code == 1 and accessor is not None and accessor.group(1) in OUT_OF_RANGE:
        return None
    return f"rejection: {where}, EthLib's error {code} {message}"


def compare(case: Path, meta: dict, spec: dict, deadline: Deadline) -> tuple[bool, str]:
    """Whether EthLib agrees with the specification on a case, and what the line should say."""
    kind, parts = read_record(case)
    if kind == "harness":
        return False, f"harness error: {parts}"
    if meta["rejected"]:
        if kind == "post":
            return False, "state: the specification rejects, EthLib accepts"
        code, message, fails, unchecked = parts
        problem = pairing(meta["rejected_at"], code, message)
        if problem is not None:
            return False, problem
        if meta["handler"] != "blocks":
            if fails is not None:
                return False, "harness error: a block flag on a case without blocks"
            return True, "rejected"
        expected = str(meta["processing_fails"]).lower()
        if fails != expected:
            return False, f"processing_fails: the specification {expected}, EthLib {fails}"
        if unchecked is not None:
            problem = pairing(meta["unchecked_at"], *unchecked)
            if problem is not None:
                return False, f"unchecked {problem}"
        return True, "rejected"
    if kind != "post":
        return False, "state: the specification accepts, EthLib rejects"
    expected_bytes = (case / "post.ssz").read_bytes()
    if expected_bytes == (case / "ethlib.ssz").read_bytes():
        # An accepted step that leaves the state as it was, such as an ignored request.
        unchanged = expected_bytes == (case / "pre.ssz").read_bytes()
        return True, "unchanged" if unchanged else "accepted"
    command = [str(spec["python"]), str(HERE / "generate.py"), "diff"]
    command += ["--spec-root", str(spec["root"]), str(case)]
    lines = run(command, deadline, "difference").strip().splitlines()
    if not lines or not lines[-1].startswith("state"):
        raise RunError("FAIL difference: the field that differs could not be named")
    return False, lines[-1]


class Lean:
    """Replay.lean, which takes one case per line and acknowledges each with one line."""

    def __init__(self, replay: Path, log) -> None:
        """Start the replay in the EthLib checkout."""
        self.process = subprocess.Popen(
            ["lake", "env", "lean", "--run", str(replay)],
            cwd=ETHLIB,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=log,
        )
        self.buffer = b""

    def send(self, line: str, deadline: Deadline) -> None:
        """Write a line to the replay, waiting no longer than the time limit."""
        assert self.process.stdin is not None
        data = f"{line}\n".encode()
        while data:
            _, writable, _ = select.select([], [self.process.stdin], [], deadline.left())
            if not writable:
                raise RunError("the time limit ran out while writing to the replay")
            data = data[os.write(self.process.stdin.fileno(), data) :]

    def receive(self, deadline: Deadline) -> str | None:
        """One complete line from the replay, or None when its output ends first."""
        assert self.process.stdout is not None
        while b"\n" not in self.buffer:
            ready, _, _ = select.select([self.process.stdout], [], [], deadline.left())
            if not ready:
                raise RunError("the time limit ran out while waiting for the replay")
            chunk = os.read(self.process.stdout.fileno(), 65536)
            if not chunk:
                return None
            self.buffer += chunk
        line, _, self.buffer = self.buffer.partition(b"\n")
        return line.decode(errors="replace")

    def finish(self, deadline: Deadline) -> str | None:
        """Close the input, read to the end and reap the replay; say what went wrong, or None."""
        assert self.process.stdin is not None
        self.process.stdin.close()
        extra = self.receive(deadline)
        if extra is not None or self.buffer:
            return f"the replay wrote more after the last case: {extra!r}"
        try:
            code = self.process.wait(timeout=deadline.left())
        except subprocess.TimeoutExpired:
            return "the replay did not exit within the time limit"
        return None if code == 0 else f"the replay exited with code {code}"

    def kill(self) -> None:
        """Stop the replay; the supervisor stops whatever it started."""
        with contextlib.suppress(ProcessLookupError):
            self.process.kill()


def replay_cases(
    args: argparse.Namespace, deadline: Deadline, cases: list[Path], digests: dict, spec: dict
) -> tuple[Counter, str | None, str | None]:
    """Replay and compare the cases one at a time, and stop at the first failure."""
    replay = HERE / "Replay.lean"
    if args.control == "wrong-rule":
        text = replay.read_text()
        if text.count(CORRECT_RULE) != 1:
            raise RunError("FAIL control: the planted rule no longer matches Replay.lean")
        replay = args.out / "control-Replay.lean"
        replay.write_text(text.replace(CORRECT_RULE, WRONG_RULE))
        print(f"control: planted a core one seat larger in {replay.name}")
    counts: Counter[tuple[str, str, str]] = Counter()
    with (args.out / "replay.log").open("w") as log:
        lean = Lean(replay, log)
        try:
            for case in cases:
                name = str(case.relative_to(args.out))
                try:
                    if any(case.glob("ethlib.*")):
                        return counts, name, "harness error: an outcome was there before the replay"
                    if GENERATE.digests(case) != digests[name]:
                        return counts, name, "harness error: the case changed after generation"
                    lean.send(str(case), deadline)
                    line = lean.receive(deadline)
                    done = DONE.fullmatch(line or "")
                    if done is None or done.group(1) != str(case):
                        detail = (
                            "the replay's output ended before it acknowledged the case"
                            if line is None
                            else f"the replay answered {line!r}"
                        )
                        detail += "; see replay.log"
                        return counts, name, f"harness error: {detail}"
                    meta = json.loads((case / "case.json").read_text())
                    agrees, detail = compare(case, meta, spec, deadline)
                except (RunError, OSError) as error:
                    return counts, name, f"harness error: {error}"
                if not agrees:
                    return counts, name, detail
                print(f"PASS {name} {detail}")
                counts[(meta["group"], meta["handler"], detail)] += 1
            problem = lean.finish(deadline)
            if problem is not None:
                return counts, "(after the last case)", f"harness error: {problem}"
            return counts, None, None
        finally:
            lean.kill()


def setup(args: argparse.Namespace, deadline: Deadline) -> dict:
    """Clone and build the specification at its pin, and build what Replay.lean imports."""
    root = args.spec_dir
    clone = ["git", "clone", "--quiet", "--no-checkout", args.spec_url, str(root)]
    run(clone, deadline, "clone")
    checkout = ["git", "-C", str(root), "checkout", "--quiet", "--detach", args.expect_spec]
    run(checkout, deadline, "checkout")
    if clean_head(root, deadline) != args.expect_spec:
        raise RunError("FAIL pins: the specification is not at its pin")
    run(["make", "build"], deadline, "specification build", cwd=root)
    print(f"built consensus-specs {args.expect_spec} by {deadline.elapsed():.0f} s")
    environment = {**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}
    build = ["lake", "build", "--wfail", *MODULES]
    run(build, deadline, "EthLib build", cwd=ETHLIB, env=environment)
    print(f"built the modules of Replay.lean by {deadline.elapsed():.0f} s")
    return {"root": root, "python": root / ".venv" / "bin" / "python"}


def known_case(args: argparse.Namespace, cases: list[Path]) -> Path | None:
    """The case where a negative control must fail first, or None when no case fits."""
    if args.control == "spec-byte":
        return next((case for case in cases if (case / "post.ssz").exists()), None)
    # The upgrade of `fork_random` always sets `CORE_SIZE`, so the planted rule changes it.
    for case in cases:
        if case.parent.parent.name == "fork" and case.name.endswith("_fork_random"):
            if (case / "post.ssz").exists():
                return case
    return None


def control_verdict(args, failed: str | None, detail: str | None, target: Path | None) -> int:
    """Whether a negative control failed first in its known case with its known difference."""
    if target is None:
        print(f"CONTROL {args.control} FAILED: its seeds give no case that it can check")
        return 1
    known = failed == str(target.relative_to(args.out)) and detail is not None
    if args.control == "spec-byte":
        known = known and detail == "state.genesis_time"
    else:
        field = (detail or "").split(" ")[0]
        known = known and any(
            field == prefix or field.startswith((f"{prefix}.", f"{prefix}["))
            for prefix in CORE_FIELDS
        )
    if known:
        print(f"CONTROL {args.control} saw the known failure in {target.relative_to(args.out)}")
        return 0
    print(f"CONTROL {args.control} FAILED: the first failure is not the known one")
    return 1


def report(args, seeds: range, counts: Counter, total: int, deadline: Deadline) -> int:
    """Print the counts and the summary, and check that the run accepted every kind of case."""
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
        f"{group}/{handler} (never generated)"
        for group, handlers in ALLOWED.items()
        for handler in handlers
        if (group, handler) not in seen
    ]
    rejected = sum(count for key, count in counts.items() if key[2] == "rejected")
    share = 100 * rejected / total
    deadline.left()
    print(
        f"summary: {total} cases agree, {rejected} rejected on both sides ({share:.0f}%),"
        f" seeds {seeds.start}-{seeds.stop - 1}, EthLib {args.expect_ethlib},"
        f" consensus-specs {args.expect_spec}, {deadline.elapsed():.0f} s"
    )
    if missing:
        # Every case agrees, so this is too little coverage, not a difference from the spec.
        print(f"COVERAGE FAIL (no difference found): nothing accepted for {', '.join(missing)}")
        return 2
    return 0


def worker(args: argparse.Namespace, deadline: Deadline) -> int:
    """The whole run: setup, generation, replay and comparison, with the report."""
    seeds = seed_range(args.seeds)
    if args.control is None and seeds != MEASURED:
        raise RunError(
            f"FAIL seeds: the measured run uses exactly {MEASURED.start}-{MEASURED.stop - 1}"
        )
    if set(seeds) & GENERATED_BEFORE:
        raise RunError("FAIL seeds: 1000-1004, 3000, 3001, 3003 and 3004 were generated before")
    if args.control is not None and set(seeds) & set(MEASURED):
        raise RunError(
            f"FAIL control: its seeds must lie outside {MEASURED.start}-{MEASURED.stop - 1}"
        )
    if args.out.exists() or args.spec_dir.exists():
        raise RunError("FAIL output: give a new directory for the cases and for the specification")
    head = clean_head(ETHLIB, deadline)
    if not model_matches(ETHLIB, args.expect_ethlib, deadline):
        raise RunError("FAIL pins: the EthLib checkout is not its pin with these scripts")
    print(
        f"pins: EthLib {args.expect_ethlib} (checkout {head}), consensus-specs {args.expect_spec}"
    )
    spec = setup(args, deadline)

    generator = [str(spec["python"]), str(HERE / "generate.py"), "cases", "--spec-root"]
    generator += [str(spec["root"]), str(args.out), str(seeds.start), str(seeds.stop - 1)]
    run(generator, deadline, "generation", cwd=spec["root"])
    problems = inventory_problems(args.out, seeds, args.expect_spec, spec["root"])
    if problems:
        raise RunError("\n".join(f"FAIL cases: {problem}" for problem in problems))
    digests = json.loads((args.out / "manifest.json").read_text())["cases"]
    cases = [args.out / name for name in sorted(digests, key=order)]
    print(f"generated {len(cases)} cases by {deadline.elapsed():.0f} s")

    target = known_case(args, cases) if args.control else None
    if args.control == "spec-byte" and target is not None:
        # One byte of the first state after a step changes: its first field, `genesis_time`.
        data = bytearray((target / "post.ssz").read_bytes())
        data[0] ^= 1
        (target / "post.ssz").write_bytes(bytes(data))
        digests[str(target.relative_to(args.out))] = GENERATE.digests(target)
        print(f"control: changed byte 0 of {target.relative_to(args.out)}/post.ssz")

    counts, failed, detail = replay_cases(args, deadline, cases, digests, spec)
    if failed is not None:
        print(f"FAIL {failed} {detail}")
        if (args.out / failed / "case.json").exists():
            meta = json.loads((args.out / failed / "case.json").read_text())
            print(f"  seed {meta['seed']}, config {json.dumps(meta['config'], sort_keys=True)}")
            print(f"  features {json.dumps(meta['features'], sort_keys=True)}")
            print(f"  inputs kept in {args.out / failed}")
    if args.control is not None:
        return control_verdict(args, failed, detail, target)
    if failed is not None:
        return 1
    return report(args, seeds, counts, len(cases), deadline)


def parser() -> argparse.ArgumentParser:
    """The arguments of the run."""
    parsed = argparse.ArgumentParser(description=__doc__)
    parsed.add_argument("--seeds", default=f"{MEASURED.start}-{MEASURED.stop - 1}")
    parsed.add_argument("--out", required=True, type=Path, help="a new directory for the cases")
    parsed.add_argument("--spec-dir", required=True, type=Path, help="a new directory for the spec")
    parsed.add_argument("--spec-url", default=SPEC_URL)
    parsed.add_argument("--expect-ethlib", required=True, help="the EthLib commit of the pair")
    parsed.add_argument("--expect-spec", required=True, help="the consensus-specs commit")
    parsed.add_argument(
        "--time-limit",
        type=int,
        default=6 * 3600,
        help="seconds for the whole run, setup included; every process stops at the limit",
    )
    parsed.add_argument("--control", choices=["spec-byte", "wrong-rule"])
    return parsed


def supervise(argv: list[str], limit: int) -> int:
    """Run the worker in a process group of its own, and stop the whole group at the limit."""
    end = time.time() + limit
    child = subprocess.Popen(
        [sys.executable, str(Path(__file__).resolve()), *argv],
        env={**os.environ, DEADLINE: repr(end)},
        start_new_session=True,
    )
    try:
        code: int | None = child.wait(timeout=limit)
    except subprocess.TimeoutExpired:
        code = None
    finally:
        # Every process of the run is in the worker's group, also one that outlived its parent.
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(child.pid, signal.SIGKILL)
        child.wait()
    if code is None:
        print(f"FAIL time: the run passed its limit of {limit} s; every process of it was stopped")
        return 1
    return code


def main() -> int:
    """Supervise the run, or, inside the supervisor, run it."""
    if not __debug__:
        print("FAIL python: run without -O, which removes the assertions")
        return 1
    args = parser().parse_args()
    if DEADLINE not in os.environ:
        sys.stdout.flush()
        return supervise(sys.argv[1:], args.time_limit)
    # Each line reaches the supervisor's output as soon as it is printed.
    if isinstance(sys.stdout, io.TextIOWrapper):
        sys.stdout.reconfigure(line_buffering=True)
    # The generator runs in the specification's directory, so the paths are absolute.
    args.out, args.spec_dir = args.out.resolve(), args.spec_dir.resolve()
    deadline = Deadline(float(os.environ[DEADLINE]))
    try:
        return worker(args, deadline)
    except RunError as failure:
        print(failure)
        return 1


if __name__ == "__main__":
    sys.exit(main())
