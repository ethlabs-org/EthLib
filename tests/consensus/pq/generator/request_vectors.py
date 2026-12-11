"""Write the PQ request reference tests from the executable PQ specification."""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ElementTree
from collections import Counter
from pathlib import Path
from typing import NamedTuple

# The commit of ethlabs-org/consensus-specs, on its branch pq-orbit, whose tests give the cases.
SPEC_COMMIT = "3d396fa7aa211340a13948141768e13859c0d17e"
SOURCE = f"# Source: ethlabs-org/consensus-specs, branch pq-orbit at {SPEC_COMMIT}"
FORK = "pq"
PRESETS = ("minimal", "mainnet")
# The request handlers, each with the container of its request.
HANDLERS = {
    "validator_preregistration_request": "ValidatorPreregistrationRequest",
    "builder_preregistration_request": "BuilderPreregistrationRequest",
    "voluntary_exit_request": "VoluntaryExitRequest",
    "withdrawal_request": "WithdrawalRequest",
    "consolidation_request": "ConsolidationRequest",
    "builder_deposit_request": "BuilderDepositRequest",
    "builder_exit_request": "BuilderExitRequest",
}

GENERATOR = Path(__file__).resolve().parent
# The tests of this directory that run inside the specification, and the list of tests left out.
PACKAGE = GENERATOR / "pq_request_vectors"
SKIPPED = GENERATOR / "request_vectors_skipped.txt"
CHECK = GENERATOR / "check_request_vectors.py"
# The test directory of the specification, and its Python package.
TESTS = Path("tests/core/pyspec/eth_consensus_specs/test")
TESTS_PACKAGE = "eth_consensus_specs.test."


class Test(NamedTuple):
    """A test of one preset: its module, its name, its outcome and the reason of a skip."""

    module: str
    name: str
    outcome: str
    reason: str

    @property
    def handler(self) -> str:
        """The handler that the reference-test plugin derives from the name of the module."""
        return self.module.rsplit(".", 1)[-1].removeprefix("test_process_")

    @property
    def case(self) -> str:
        """The name of the case that the test writes."""
        return self.name.removeprefix("test_")


class Case(NamedTuple):
    """A case of one preset: the test that wrote it, and its directory."""

    preset: str
    test: Test
    directory: Path

    @property
    def path(self) -> Path:
        """The path of the case under the output directory."""
        return case_path(self.preset, self.test.handler, self.test.case)


def case_path(preset: str, handler: str, case: str) -> Path:
    """The path of a case of a request handler, as the reference-test plugin writes it."""
    return Path(preset) / FORK / "operations" / handler / "pyspec_tests" / case


def fail(message: str) -> SystemExit:
    """An exit with a message, and no case written."""
    return SystemExit(f"request_vectors.py: {message}")


def skipped_tests() -> list[str]:
    """The tests that the generator does not run, each as its module path and its name."""
    lines = SKIPPED.read_text(encoding="utf-8").splitlines()
    return [line.strip() for line in lines if line.strip() and not line.startswith("#")]


def check_checkout(specs: Path) -> None:
    """Stop unless the specification is at the pinned commit with the tests linked in."""
    head = subprocess.run(
        ["git", "-C", str(specs), "rev-parse", "HEAD"], capture_output=True, text=True, check=True
    ).stdout.strip()
    if head != SPEC_COMMIT:
        raise fail(f"the specification is at {head}, and the cases are pinned to {SPEC_COMMIT}")
    link = specs / TESTS / PACKAGE.name
    if not link.is_dir() or link.resolve() != PACKAGE:
        raise fail(f"link the tests first: ln -s {PACKAGE} {link}")


def handler_modules(specs: Path) -> list[str]:
    """The test modules of the request handlers, as paths from the root of the specification."""
    modules: list[str] = []
    for handler in HANDLERS:
        found = sorted((specs / TESTS).glob(f"*/block_processing/test_process_{handler}.py"))
        if not found:
            raise fail(f"no test module of {handler}")
        modules += [path.relative_to(specs).as_posix() for path in found]
    return modules


def deselections(specs: Path, preset: str, modules: list[str]) -> list[str]:
    """The node of each left-out test in one preset."""
    nodes = []
    for entry in skipped_tests():
        module, name = entry.split("::")
        path = (TESTS / module).as_posix()
        # An entry that names no test would leave nothing out, in silence.
        if path not in modules or f"def {name}(" not in (specs / path).read_text(encoding="utf-8"):
            raise fail(f"{SKIPPED.name} names {entry}, which is no test of the request handlers")
        nodes.append(f"{path}::{name}[{preset}]")
    return nodes


def run_tests(specs: Path, preset: str, raw: Path, report: Path, jobs: int) -> None:
    """Run the tests of the request handlers in one preset, and write every case they yield."""
    modules = handler_modules(specs)
    command = [
        *("uv", "run", "pytest", "-p", "no:cacheprovider", "-n", str(jobs), "--dist=worksteal"),
        *(f"--preset={preset}", f"--fork={FORK}", "--reftests", f"--reftests-output={raw}"),
        f"--junitxml={report}",
        *(f"--deselect={node}" for node in deselections(specs, preset, modules)),
        *modules,
    ]
    environment = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    if subprocess.run(command, cwd=specs, env=environment, check=False).returncode != 0:
        raise fail(f"the {preset} tests of the specification do not all pass")


def outcomes(report: Path) -> list[Test]:
    """The tests of a run, from its JUnit report."""
    tests = []
    for element in ElementTree.parse(report).iter("testcase"):
        classname, name = element.get("classname", ""), element.get("name", "")
        if TESTS_PACKAGE not in classname:
            raise fail(f"the report names {classname}, which is no test of the specification")
        outcome, reason = "passed", ""
        for child in element:
            if child.tag in ("failure", "error"):
                outcome = "failed"
            elif child.tag == "skipped":
                outcome, reason = "skipped", child.get("message", "")
        # The name of a test ends with its preset in brackets.
        module = TESTS_PACKAGE + classname.split(TESTS_PACKAGE, 1)[1]
        tests.append(Test(module, name.split("[", 1)[0], outcome, reason))
    return tests


def collect(raw: Path, preset: str, tests: list[Test]) -> tuple[list[Case], list[Test]]:
    """The cases of a run, and the passed tests that yield no state and no request."""
    passed = [test for test in tests if test.outcome == "passed"]
    names = Counter((test.handler, test.case) for test in passed)
    for (handler, case), count in names.items():
        if count > 1:
            raise fail(f"{count} tests write the {preset} case {handler}/{case}")
    cases: list[Case] = []
    empty: list[Test] = []
    for test in passed:
        directory = raw / case_path(preset, test.handler, test.case)
        if not directory.is_dir():
            raise fail(f"{test.module}::{test.name} passes in {preset} and writes no case")
        files = {path.name for path in directory.iterdir()}
        if {"pre.ssz_snappy", f"{test.handler}.ssz_snappy"} <= files:
            cases.append(Case(preset, test, directory))
        else:
            empty.append(test)
    # A directory that no passed test wrote would be a case of unknown origin.
    written = {path.relative_to(raw) for path in (raw / preset).glob("*/*/*/*/*")}
    expected = {case_path(preset, test.handler, test.case) for test in passed}
    if written != expected:
        raise fail(
            f"the {preset} run wrote {sorted(written - expected)}, which no test accounts for"
        )
    return sorted(cases, key=lambda case: case.path), empty


def first_with_post(cases: list[Case]) -> list[Case]:
    """The first case of each handler, in name order, that has a post state."""
    kept: dict[str, Case] = {}
    for case in cases:
        if (case.directory / "post.ssz_snappy").exists():
            kept.setdefault(case.test.handler, case)
    return list(kept.values())


def check(specs: Path, cases: list[Case], plan: Path) -> None:
    """Stop unless the specification gives each case again, outside the reference-test plugin."""
    entries = [
        {
            "directory": str(case.directory),
            "preset": case.preset,
            "handler": case.test.handler,
            "container": HANDLERS[case.test.handler],
            "module": case.test.module,
            "test": case.test.name,
            "name": case.test.case,
        }
        for case in cases
    ]
    plan.write_text(json.dumps(entries), encoding="utf-8")
    command = ["uv", "run", "python", str(CHECK), str(plan)]
    # A helper of the specification imports another from the root of the checkout, as under pytest.
    environment = {**os.environ, "PYTHONPATH": str(specs)}
    if subprocess.run(command, cwd=specs, env=environment, check=False).returncode != 0:
        raise fail("the specification does not give each case again, so no case is written")


def write(out: Path, cases: list[Case]) -> None:
    """Copy the cases under the output directory, and list the digest of each file."""
    for case in cases:
        shutil.copytree(case.directory, out / case.path)
    files = sorted(path for path in out.rglob("*") if path.is_file())
    lines = [SOURCE]
    for path in files:
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        lines.append(f"{digest}  {path.relative_to(out).as_posix()}")
    (out / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")


def report(
    kept: dict[str, list[Case]], empty: dict[str, list[Test]], tests: dict[str, list[Test]]
) -> None:
    """Print the count of cases of each handler, and each test that gives no case."""
    for preset, cases in kept.items():
        counts = Counter(case.test.handler for case in cases)
        print(f"{preset}: {len(cases)} cases")
        for handler in HANDLERS:
            print(f"  {handler}: {counts[handler]}")
    print(f"not run, as {SKIPPED.name} lists them: {len(skipped_tests())} tests")
    for preset in kept:
        for test in empty[preset]:
            print(f"no state and no request, {preset}: {test.module}::{test.name}")
        for test in tests[preset]:
            if test.outcome == "skipped":
                print(f"skipped by the specification, {preset}: {test.module}::{test.name}")
                print(f"  {test.reason}")


def main() -> int:
    """Run the tests of the request handlers, check their cases, and write them."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--specs", type=Path, required=True, help="a checkout of the specification")
    parser.add_argument("--out", type=Path, required=True, help="an empty directory for the cases")
    parser.add_argument("--jobs", type=int, default=4, help="the number of pytest workers")
    arguments = parser.parse_args()
    specs, out = arguments.specs.resolve(), arguments.out.resolve()
    if out.exists() and any(out.iterdir()):
        raise fail(f"{out} is not empty")
    check_checkout(specs)
    with tempfile.TemporaryDirectory() as work:
        raw = Path(work) / "raw"
        kept: dict[str, list[Case]] = {}
        empty: dict[str, list[Test]] = {}
        tests: dict[str, list[Test]] = {}
        for preset in PRESETS:
            junit = Path(work) / f"{preset}.xml"
            run_tests(specs, preset, raw, junit, arguments.jobs)
            tests[preset] = outcomes(junit)
            cases, empty[preset] = collect(raw, preset, tests[preset])
            # The mainnet preset keeps a slice: one case of each handler.
            kept[preset] = cases if preset == "minimal" else first_with_post(cases)
        selected = [case for cases in kept.values() for case in cases]
        check(specs, selected, Path(work) / "plan.json")
        out.mkdir(parents=True, exist_ok=True)
        write(out, selected)
    report(kept, empty, tests)
    return 0


if __name__ == "__main__":
    sys.exit(main())
