"""Generate seeded Izar cases with the specification, replay them through EthLib and compare."""

# One command runs the whole sequence under one time limit; README.md gives it.
# It clones and builds the specification at its pin, and builds the modules of Replay.lean.
# It writes the cases, then replays and compares them one at a time.
# It prints one line for each case, PASS or FAIL with the first differing field, then a summary.
# It exits 0 when every case passes, and 1 on a difference or any other failure.
# It exits 2 when every case agrees but too few are accepted, and 3 on an unclassified pair.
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
from dataclasses import dataclass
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

# The fields of an upgraded state that the size of the core decides.
# They are the attesting sets, and the PTC window drawn from them.
# The proposer lookahead reads every candidate, and the upgrade sets the core entry balance to 0.
CORE_FIELDS = ("state.ptc_window", "state.attesting_sets")

# The complete records that Replay.lean writes, and its acknowledgement of a case.
REJECTED = re.compile(
    r"rejected\ncode: ([0-9]{1,3})\nerror: ([^\n]+)\n"
    r"(?:processing_fails: (true|false)\n(?:unchecked: ([0-9]{1,3}) ([^\n]+)\n)?)?"
)
HARNESS = re.compile(r"harness\n([^\n]+)\n")
DONE = re.compile(r"done [0-9]+ ms (.+)")

# The errors of EthLib that answer each rejection site of the specification at its pin.
# A site is the function and the source line of the raising statement in `izar/minimal.py`.
# An error is the constructor of `TransitionError`, or `accessor.` and that of `AccessorError`.
# The map covers the sites that the generated cases can reach; any other site is unclassified.
SITES = {
    ("compute_shuffled_index", "assert index < index_count"): ("accessor.shuffle",),
    ("get_block_root_at_slot", "assert slot < state.slot <= slot + SLOTS_PER_HISTORICAL_ROOT"): (
        "accessor.slotOutOfRange",
    ),
    ("state_transition", "assert verify_block_signature(state, signed_block)"): (
        "invalidBlockSignature",
    ),
    ("state_transition", "assert block.state_root == hash_tree_root(state)"): ("wrongStateRoot",),
    ("process_slots", "assert state.slot < slot"): ("slotNotAfter",),
    ("process_block_header", "assert block.slot == state.slot"): ("slotMismatch",),
    ("process_block_header", "assert block.slot > state.latest_block_header.slot"): ("notNewer",),
    ("process_block_header", "assert block.proposer_index == get_beacon_proposer_index(state)"): (
        "wrongProposer",
    ),
    (
        "process_block_header",
        "assert block.parent_root == hash_tree_root(state.latest_block_header)",
    ): ("wrongParent",),
    ("process_block_header", "assert not proposer.slashed"): ("proposerSlashed",),
    ("process_randao", "assert is_valid_vrf_proof("): ("invalidRandaoReveal",),
    ("process_operations", "assert has_valid_signature_counts(body)"): ("tooManyOperations",),
    (
        "process_operations",
        "assert orbit_signature_count <= MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK",
    ): ("tooManyOperations",),
    ("process_proposer_slashing", "assert header_1.slot == header_2.slot"): ("headerSlotsDiffer",),
    ("process_proposer_slashing", "assert header_1.proposer_index == header_2.proposer_index"): (
        "headerProposersDiffer",
    ),
    ("process_proposer_slashing", "assert header_1 != header_2"): ("sameHeaders",),
    (
        "process_proposer_slashing",
        "assert is_slashable_validator(proposer, get_current_epoch(state))",
    ): ("notSlashable",),
    (
        "process_proposer_slashing",
        "assert xmss_verify(proposer.pubkey, signing_root, signed_header.signature)",
    ): ("invalidHeaderSignature",),
    (
        "process_attester_slashing",
        "assert is_slashable_attestation_data(attestation_1.data, attestation_2.data)",
    ): ("notSlashableData",),
    ("process_attester_slashing", "assert is_valid_indexed_attestation(state, attestation_1)"): (
        "invalidIndexedAttestation",
    ),
    ("process_attester_slashing", "assert is_valid_indexed_attestation(state, attestation_2)"): (
        "invalidIndexedAttestation",
    ),
    ("process_attester_slashing", "assert slashed_any"): ("noneSlashed",),
    (
        "process_attestation",
        "assert data.target.epoch in (get_previous_epoch(state), get_current_epoch(state))",
    ): ("attestationTargetNotRecent",),
    ("process_attestation", "assert data.target.epoch == compute_epoch_at_slot(data.slot)"): (
        "attestationTargetNotSlotEpoch",
    ),
    ("process_attestation", "assert data.slot + MIN_ATTESTATION_INCLUSION_DELAY <= state.slot"): (
        "attestationTooEarly",
    ),
    ("process_attestation", "assert data.index < 2"): ("attestationIndexAboveOne",),
    (
        "process_attestation",
        "assert committee_index < get_committee_count_per_slot(state, data.target.epoch)",
    ): ("committeeIndexOutOfRange",),
    ("process_attestation", "assert len(committee_attesters) > 0"): ("noCommitteeAttester",),
    ("process_attestation", "assert len(attestation.aggregation_bits) == committee_offset"): (
        "aggregationBitsLength",
    ),
    (
        "process_attestation",
        "assert is_valid_indexed_attestation(state, get_indexed_attestation(state, attestation))",
    ): ("invalidAttestation",),
    (
        "get_unslashed_participating_indices",
        "assert epoch in (get_previous_epoch(state), get_current_epoch(state))",
    ): ("accessor.epochNotRecent",),
    ("get_attestation_participation_flag_indices", "assert data.index == 0"): (
        "accessor.sameSlotIndexNotZero",
    ),
    ("get_attestation_participation_flag_indices", "assert is_matching_source"): (
        "accessor.wrongSource",
    ),
    ("get_validators_sweep_withdrawals", "assert len(prior_withdrawals) < withdrawals_limit"): (
        "priorWithdrawalsAtLimit",
    ),
    ("get_pending_partial_withdrawals", "assert len(prior_withdrawals) <= withdrawals_limit"): (
        "priorWithdrawalsAtLimit",
    ),
    ("compute_balance_weighted_selection", "assert total > 0"): ("accessor.noCandidates",),
    ("get_ptc", "assert epoch >= config.GLOAS_FORK_EPOCH"): ("accessor.ptcSlotOutOfRange",),
    ("get_ptc", "assert epoch + 1 == state_epoch"): ("accessor.ptcSlotOutOfRange",),
    ("get_ptc", "assert epoch <= state_epoch + MIN_SEED_LOOKAHEAD"): (
        "accessor.ptcSlotOutOfRange",
    ),
    ("settle_builder_payment", "assert payment_index < len(state.builder_pending_payments)"): (
        "accessor.paymentIndexOutOfRange",
    ),
    ("process_parent_execution_payload", "assert requests == ExecutionRequests.empty()"): (
        "parentRequestsNotEmpty",
    ),
    (
        "process_parent_execution_payload",
        "assert hash_tree_root(requests) == parent_bid.execution_requests_root",
    ): ("wrongParentRequestsRoot",),
    ("get_builder_withdrawals", "assert len(prior_withdrawals) <= withdrawals_limit"): (
        "priorWithdrawalsAtLimit",
    ),
    ("get_builders_sweep_withdrawals", "assert len(prior_withdrawals) <= withdrawals_limit"): (
        "priorWithdrawalsAtLimit",
    ),
    ("process_execution_payload_bid", "assert amount == 0"): ("selfBuildBidPaid",),
    ("process_execution_payload_bid", "assert signed_bid.signature == XMSSSignature()"): (
        "selfBuildBidPaid",
    ),
    ("process_execution_payload_bid", "assert is_active_builder(state, builder_index)"): (
        "builderNotActive",
    ),
    (
        "process_execution_payload_bid",
        "assert state.builders[builder_index].version == PAYLOAD_BUILDER_VERSION",
    ): ("notPayloadBuilder",),
    (
        "process_execution_payload_bid",
        "assert can_builder_cover_bid(state, builder_index, amount)",
    ): ("bidNotCovered",),
    (
        "process_execution_payload_bid",
        "assert verify_execution_payload_bid_signature(state, signed_bid)",
    ): ("invalidBidSignature",),
    ("process_execution_payload_bid", "assert ("): ("tooManyBlobCommitments",),
    ("process_execution_payload_bid", "assert bid.slot == state.slot"): ("bidWrongSlot",),
    ("process_execution_payload_bid", "assert state.slot > GENESIS_SLOT"): ("bidAtGenesis",),
    ("process_execution_payload_bid", "assert bid.parent_block_hash == state.latest_block_hash"): (
        "bidWrongParentHash",
    ),
    ("process_execution_payload_bid", "assert bid.block_hash != bid.parent_block_hash"): (
        "bidRepeatsParentHash",
    ),
    (
        "process_execution_payload_bid",
        "assert bid.parent_block_root == get_block_root_at_slot(state, state.slot - 1)",
    ): ("bidWrongParentRoot",),
    (
        "process_execution_payload_bid",
        "assert bid.prev_randao == get_randao_mix(state, get_current_epoch(state))",
    ): ("bidWrongRandao",),
    ("get_attesting_set", "assert attesting_set.epoch == epoch"): ("accessor.attestingSetNotHeld",),
}
TRANSITION = re.compile(r"TransitionError\.([A-Za-z0-9]+)")
ACCESSOR = re.compile(r"AccessorError\.([A-Za-z0-9]+)")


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
    names: dict[str, list[str]] = {}
    for name in sorted(listed & found):
        seed, group, handler, case = name.split("/")
        meta = json.loads((root / name / "case.json").read_text())
        if (str(meta["seed"]), meta["group"], meta["handler"]) != (seed, group, handler):
            problems.append(f"{name} says it is {meta['seed']}/{meta['group']}/{meta['handler']}")
        if group not in ALLOWED or handler not in ALLOWED[group]:
            problems.append(f"{name} is not a case that the generator writes")
        counts[(seed, group, handler)] += 1
        if group == "fork":
            names.setdefault(seed, []).append(case.split("_", 1)[1])
    for seed in map(str, seeds):
        if sorted(names.get(seed, [])) != ["fork_random", "fork_swarm"]:
            problems.append(f"seed {seed} does not have exactly one of each upgrade case")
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


def constructor(code: int, message: str) -> str | None:
    """The constructor of an EthLib error from its code and message, or None if it is not there."""
    found = (ACCESSOR if code == 1 else TRANSITION).search(message)
    if found is None:
        return None
    return f"accessor.{found.group(1)}" if code == 1 else found.group(1)


def pairing(site: dict, code: int, message: str) -> tuple[str, str] | None:
    """
    How an error of EthLib fails to answer the specification's rejection, or None when it answers.

    The result is a category and a line.
    The category is `rejection` for an error that the site does not allow.
    It is `unclassified` for a site or an error that the map does not know.
    """
    spec = (
        f"the specification's {site['kind']} in {site['function']} at line {site['line']}"
        f" ({site.get('source', '')})"
    )
    ethlib = f"EthLib's error {code} {message}"
    name = constructor(code, message)
    allowed = SITES.get((site["function"], site.get("source", "")))
    if allowed is None or name is None:
        return "unclassified", f"unclassified rejection pair: {spec}; {ethlib}"
    if name not in allowed:
        return "rejection", f"rejections differ: {spec} allows {', '.join(allowed)}; {ethlib}"
    return None


def compare(case: Path, meta: dict, spec: dict, deadline: Deadline) -> tuple[str, str]:
    """
    How EthLib's outcome of a case compares with the specification's: a category and a line.

    The categories are `pass` and `harness`, and `decision` for an acceptance on one side only.
    They are also `difference` for a state that differs, and `rejection` for different reasons.
    The last is `unclassified`, for a rejection pair that the map of sites does not know.
    """
    kind, parts = read_record(case)
    if kind == "harness":
        return "harness", f"harness error: {parts}"
    if meta["rejected"]:
        if kind == "post":
            return "decision", "the specification rejects, EthLib accepts"
        code, message, fails, unchecked = parts
        problem = pairing(meta["rejected_at"], code, message)
        if problem is not None:
            return problem
        if meta["handler"] != "blocks":
            if fails is not None:
                return "harness", "harness error: a block flag on a case without blocks"
            return "pass", "rejected"
        expected = str(meta["processing_fails"]).lower()
        if fails != expected:
            return "decision", f"processing_fails: the specification {expected}, EthLib {fails}"
        if unchecked is not None:
            problem = pairing(meta["unchecked_at"], *unchecked)
            if problem is not None:
                return problem[0], f"without the checks, {problem[1]}"
        return "pass", "rejected"
    if kind != "post":
        return "decision", "the specification accepts, EthLib rejects"
    expected_bytes = (case / "post.ssz").read_bytes()
    if expected_bytes == (case / "ethlib.ssz").read_bytes():
        # An accepted step that leaves the state as it was, such as an ignored request.
        unchanged = expected_bytes == (case / "pre.ssz").read_bytes()
        return "pass", "unchanged" if unchanged else "accepted"
    command = [str(spec["python"]), str(HERE / "generate.py"), "diff"]
    command += ["--spec-root", str(spec["root"]), str(case)]
    lines = run(command, deadline, "difference").strip().splitlines()
    if not lines or not lines[-1].startswith("state"):
        raise RunError("FAIL difference: the field that differs could not be named")
    return "difference", lines[-1]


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


@dataclass
class Replayed:
    """The end of a replay: the counts, the first failure if any, and how the runner ended."""

    counts: Counter
    failed: str | None = None
    category: str = "pass"
    detail: str = ""
    # Why the runner did not end cleanly after the last case it ran, or None when it did.
    shutdown: str | None = None


def replay_cases(
    args: argparse.Namespace, deadline: Deadline, cases: list[Path], digests: dict, spec: dict
) -> Replayed:
    """Replay and compare the cases one at a time to the first failure, then end the runner."""
    replay = HERE / "Replay.lean"
    if args.control == "wrong-rule":
        text = replay.read_text()
        if text.count(CORRECT_RULE) != 1:
            raise RunError("FAIL control: the planted rule no longer matches Replay.lean")
        replay = args.out / "control-Replay.lean"
        replay.write_text(text.replace(CORRECT_RULE, WRONG_RULE))
        print(f"control: planted a core one seat larger in {replay.name}")
    result = Replayed(Counter())
    with (args.out / "replay.log").open("w") as log:
        lean = Lean(replay, log)
        try:
            for case in cases:
                name = str(case.relative_to(args.out))
                category, detail = run_case(lean, case, name, digests, spec, deadline)
                if category != "pass":
                    result.failed, result.category, result.detail = name, category, detail
                    break
                print(f"PASS {name} {detail}")
                meta = json.loads((case / "case.json").read_text())
                result.counts[(meta["group"], meta["handler"], detail)] += 1
            # The runner must end its output and exit with 0, also after a failure.
            # The first failure stays the one reported.
            try:
                result.shutdown = lean.finish(deadline)
            except (RunError, OSError) as error:
                result.shutdown = str(error)
            if result.failed is None and result.shutdown is not None:
                result.failed, result.category = "(after the last case)", "harness"
                result.detail = f"harness error: {result.shutdown}"
            return result
        finally:
            lean.kill()


def run_case(
    lean: "Lean", case: Path, name: str, digests: dict, spec: dict, deadline: Deadline
) -> tuple[str, str]:
    """Replay one case and compare it: a category and a line, as `compare` gives them."""
    try:
        if any(case.glob("ethlib.*")):
            return "harness", "harness error: an outcome was there before the replay"
        if GENERATE.digests(case) != digests[name]:
            return "harness", "harness error: the case changed after generation"
        lean.send(str(case), deadline)
        line = lean.receive(deadline)
        done = DONE.fullmatch(line or "")
        if done is None or done.group(1) != str(case):
            detail = (
                "the replay's output ended before it acknowledged the case"
                if line is None
                else f"the replay answered {line!r}"
            )
            return "harness", f"harness error: {detail}; see replay.log"
        meta = json.loads((case / "case.json").read_text())
        return compare(case, meta, spec, deadline)
    except (RunError, OSError) as error:
        return "harness", f"harness error: {error}"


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


def control_verdict(args, result: Replayed, target: Path | None) -> int:
    """Whether a negative control failed first at its known case and field, and ended its runner."""
    if target is None:
        print(f"CONTROL {args.control} FAILED: its seeds give no case that it can check")
        return 1
    field = result.detail.split(" ")[0]
    if args.control == "spec-byte":
        expected = field == "state.genesis_time"
    else:
        expected = any(
            field == prefix or field.startswith((f"{prefix}.", f"{prefix}["))
            for prefix in CORE_FIELDS
        )
    known = (
        result.failed == str(target.relative_to(args.out))
        and result.category == "difference"
        and expected
    )
    if known and result.shutdown is None:
        print(f"CONTROL {args.control} saw the known failure in {target.relative_to(args.out)}")
        return 0
    if known:
        print(f"CONTROL {args.control} FAILED: the runner then failed: {result.shutdown}")
        return 1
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
    problem = GENERATE.seed_problem(seeds.start, seeds.stop - 1)
    if problem is not None:
        raise RunError(f"FAIL seeds: {problem}")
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

    result = replay_cases(args, deadline, cases, digests, spec)
    if result.failed is not None:
        label = "UNCLASSIFIED" if result.category == "unclassified" else "FAIL"
        print(f"{label} {result.failed} {result.detail}")
        if (args.out / result.failed / "case.json").exists():
            meta = json.loads((args.out / result.failed / "case.json").read_text())
            print(f"  seed {meta['seed']}, config {json.dumps(meta['config'], sort_keys=True)}")
            print(f"  features {json.dumps(meta['features'], sort_keys=True)}")
            print(f"  inputs kept in {args.out / result.failed}")
        if result.shutdown is not None and result.category != "harness":
            print(f"  the runner then failed too: {result.shutdown}")
    if args.control is not None:
        return control_verdict(args, result, target)
    if result.failed is not None:
        return 3 if result.category == "unclassified" else 1
    return report(args, seeds, result.counts, len(cases), deadline)


# What the time limit guarantees, for the help, the timeout report and the README.
GUARANTEE = (
    "every process in the run's process group stops at the limit, on TERM, HUP or INT, and when"
    " the run ends; a process that leaves that group, or a SIGKILL of the supervisor, is not"
    " covered, and README.md gives a wrapper command that covers both"
)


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
        help=f"seconds for the whole run, setup included: {GUARANTEE}",
    )
    parsed.add_argument("--control", choices=["spec-byte", "wrong-rule"])
    # The supervisor passes the absolute deadline to the worker that it starts.
    parsed.add_argument("--worker-deadline", type=float, help=argparse.SUPPRESS)
    return parsed


class StoppedError(Exception):
    """The supervisor received a signal to stop."""


def supervise(argv: list[str], limit: int) -> int:
    """Run the worker in a process group of its own, and stop the whole group at the limit."""
    end = time.time() + limit

    def stop(number: int, _frame: object) -> None:
        raise StoppedError(signal.Signals(number).name)

    for number in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(number, stop)
    child = subprocess.Popen(
        [sys.executable, str(Path(__file__).resolve()), *argv, "--worker-deadline", repr(end)],
        start_new_session=True,
    )
    code: int | None = None
    reason = f"the run passed its limit of {limit} s"
    try:
        code = child.wait(timeout=limit)
    except subprocess.TimeoutExpired:
        pass
    except StoppedError as signalled:
        reason = f"the supervisor received {signalled}"
    finally:
        # Every process of the run is in the worker's group, also one that outlived its parent.
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(child.pid, signal.SIGKILL)
        try:
            child.wait(timeout=30)
        except subprocess.TimeoutExpired:
            print("FAIL time: the worker could not be reaped after it was killed")
    if code is None:
        print(f"FAIL time: {reason}; {GUARANTEE}")
        return 1
    return code


def main() -> int:
    """Supervise the run, or, inside the supervisor, run it."""
    if not __debug__:
        print("FAIL python: run without -O, which removes the assertions")
        return 1
    args = parser().parse_args()
    if args.worker_deadline is None:
        sys.stdout.flush()
        return supervise(sys.argv[1:], args.time_limit)
    # Each line reaches the supervisor's output as soon as it is printed.
    if isinstance(sys.stdout, io.TextIOWrapper):
        sys.stdout.reconfigure(line_buffering=True)
    # The generator runs in the specification's directory, so the paths are absolute.
    args.out, args.spec_dir = args.out.resolve(), args.spec_dir.resolve()
    deadline = Deadline(args.worker_deadline)
    try:
        return worker(args, deadline)
    except RunError as failure:
        print(failure)
        return 1


if __name__ == "__main__":
    sys.exit(main())
