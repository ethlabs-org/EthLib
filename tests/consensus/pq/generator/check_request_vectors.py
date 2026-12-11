"""Check PQ request reference tests against the executable PQ specification."""

import importlib
import json
import sys
from pathlib import Path
from types import ModuleType

from eth_consensus_specs.debug.tools import get_ssz_object_from_ssz_encoded
from eth_consensus_specs.test import context
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.utils import bls, xmss

# A test of the specification yields its case only in generator mode.
# The mode is read when the module of the test is imported, so it is set before any such import.
context.is_generator = True

# The errors that the tests of the specification take as the rejection of an operation.
REJECTIONS = (AssertionError, IndexError)


def _types(spec: ModuleType, case: dict[str, str]) -> dict[str, type]:
    """The SSZ type of each SSZ file of a case, by the name of the file."""
    request = getattr(spec, case["container"])
    return {"pre": spec.BeaconState, "post": spec.BeaconState, case["handler"]: request}


def _files(case: dict[str, str]) -> dict[str, Path]:
    """The SSZ files of a case, by their names."""
    paths = sorted(Path(case["directory"]).glob("*.ssz_snappy"))
    return {path.name.removesuffix(".ssz_snappy"): path for path in paths}


def _signatures_checked(case: dict[str, str]) -> bool:
    """Whether a case runs with the signature checks on."""
    meta = Path(case["directory"]) / "meta.yaml"
    # Setting 2 marks placeholder signatures, which the case must not check.
    return not meta.exists() or "bls_setting: 2" not in meta.read_text()


def replay(spec: ModuleType, case: dict[str, str]) -> list[str]:
    """The problems of a case when the step of the specification runs on its files."""
    types, files = _types(spec, case), _files(case)
    handler = case["handler"]
    for name in ("pre", handler):
        if name not in files:
            return [f"the case has no file of {name}"]
    state = get_ssz_object_from_ssz_encoded(files["pre"], types["pre"])
    request = get_ssz_object_from_ssz_encoded(files[handler], types[handler])
    bls.bls_active = xmss.xmss_active = _signatures_checked(case)
    try:
        getattr(spec, f"process_{handler}")(state, request)
    except REJECTIONS:
        rejected = True
    else:
        rejected = False
    finally:
        bls.bls_active = xmss.xmss_active = True
    if "post" not in files:
        return [] if rejected else ["the step accepts a case that has no post state"]
    if rejected:
        return ["the step rejects a case that has a post state"]
    post = get_ssz_object_from_ssz_encoded(files["post"], types["post"])
    if state.encode_bytes() != post.encode_bytes():
        return ["the step gives another state than the post state of the case"]
    return []


def rerun(spec: ModuleType, case: dict[str, str]) -> list[str]:
    """The problems of a case against a direct call of the test that wrote it."""
    test = getattr(importlib.import_module(case["module"]), case["test"])
    # Called outside pytest, the test returns the parts that it yields at each fork.
    parts = list(test(phase=PQ, preset=case["preset"])[PQ])
    yielded = {name: data for name, kind, data in parts if kind == "ssz"}
    types, files = _types(spec, case), _files(case)
    problems = []
    if set(yielded) != set(files):
        problems.append(f"the test yields {sorted(yielded)}, and the case holds {sorted(files)}")
    for name in sorted(set(yielded) & set(files)):
        stored = get_ssz_object_from_ssz_encoded(files[name], types[name])
        if stored.encode_bytes() != yielded[name]:
            problems.append(f"the test yields another value of {name} than the case holds")
    return problems


def plan(path: Path) -> list[dict[str, str]]:
    """The cases of a plan, each with the fields that the generator wrote."""
    entries = json.loads(path.read_text(encoding="utf-8"))
    assert isinstance(entries, list)
    return [{str(key): str(value) for key, value in dict(entry).items()} for entry in entries]


def main() -> int:
    """Check each case of the plan that the first argument names, and print each problem."""
    cases = plan(Path(sys.argv[1]))
    count = 0
    for case in cases:
        spec = importlib.import_module(f"eth_consensus_specs.{PQ}.{case['preset']}")
        for problem in (*replay(spec, case), *rerun(spec, case)):
            print(f"{case['preset']}/{case['handler']}/{case['name']}: {problem}", file=sys.stderr)
            count += 1
    print(f"Checked {len(cases)} cases against the specification: {count} problems.")
    return 1 if count else 0


if __name__ == "__main__":
    sys.exit(main())
