"""Choose the few cases of the Izar reference tests that the repository holds, and copy them."""

# Usage: python izar_select.py TREE COVERAGE PYSPEC
#
# TREE is the `tree` that `izar_reftests.py` wrote, and COVERAGE the directory of its `--coverage`.
# PYSPEC is `tests/consensus/pq/pyspec` of an EthLib checkout.
# The cases that PYSPEC holds already stay, and count toward what is covered.
#
# The chosen cases cover, of all that the generated Izar cases cover:
#
# - each handler of each runner;
# - each outcome and reason of each gossip topic;
# - each line, branch and raise site that a test runs after the first part of its vector;
# - each limit of an SSZ list, with the case at it and the case above it.
#
# Cases are added one at a time, the one with the most uncovered items for each new byte first.

import hashlib
import json
import re
import shutil
import sys
from pathlib import Path

REASON = re.compile(r"expected:\s*(\w+)(?:,\s*reason:\s*([^}]*))?")


def cases_of(pyspec):
    """The case directories of a tree, as paths relative to it."""
    return sorted(path.relative_to(pyspec) for path in pyspec.glob("*/*/*/*/*/*") if path.is_dir())


def files_of(case):
    return sorted(path for path in case.iterdir() if path.name != "value.yaml")


def items_of(tree, relative, reached):
    """What one case covers."""
    preset, fork, runner, handler, suite, name = relative.parts
    items = set(reached.get((preset, runner, handler, suite, name), ()))
    items.add(("handler", fork, runner, handler))
    meta = tree / relative / "meta.yaml"
    if runner == "networking" and meta.exists():
        text = " ".join(meta.read_text().split())
        for outcome, reason in REASON.findall(text):
            items.add(("gossip", fork, handler, outcome, reason.strip().strip("\"'")))
    if suite == "ssz_limit":
        items.add(("limit", fork, handler, name))
    return items


def main():
    tree, coverage, pyspec = (Path(argument).resolve() for argument in sys.argv[1:4])
    full = tree / "pyspec"
    reached = {}
    for record in sorted(coverage.glob("*.jsonl")):
        for line in record.read_text().splitlines():
            entry = json.loads(line)
            items = reached.setdefault(tuple(entry["case"]), set())
            items.update(tuple(item) for item in entry["reached"])

    held = cases_of(pyspec)
    # The full tree holds each unchanged case of the repository, and a changed one is a fault.
    for relative in held:
        for path in files_of(pyspec / relative):
            other = full / relative / path.name
            if not other.exists() or other.read_bytes() != path.read_bytes():
                sys.exit(f"{relative / path.name} differs from the generated file")

    candidates = [case for case in cases_of(full) if case.parts[1] == "izar"]
    covers = {case: items_of(full, case, reached) for case in candidates}
    universe = set().union(*covers.values())
    covered = set()
    seen = set()
    for relative in held:
        covered |= items_of(full, relative, reached)
        seen |= {hashlib.sha256(p.read_bytes()).hexdigest() for p in files_of(pyspec / relative)}

    digests = {
        case: [(hashlib.sha256(p.read_bytes()).hexdigest(), p.stat().st_size) for p in files]
        for case, files in ((case, files_of(full / case)) for case in candidates)
    }
    number = {item: index for index, item in enumerate(sorted(universe, key=repr))}
    masks = {case: sum(1 << number[item] for item in covers[case]) for case in candidates}
    missing = sum(1 << number[item] for item in universe - covered)
    chosen = []
    added = 0
    while missing:
        best = None
        for case in candidates:
            gain = (masks[case] & missing).bit_count()
            if not gain:
                continue
            cost = sum(size for digest, size in digests[case] if digest not in seen) + 1
            if best is None or gain * best[1] > best[0] * cost:
                best = (gain, cost, case)
        _, cost, case = best
        chosen.append(case)
        added += cost - 1
        seen |= {digest for digest, _ in digests[case]}
        missing &= ~masks[case]

    for relative in chosen:
        target = pyspec / relative
        if target.exists():
            continue
        target.mkdir(parents=True)
        for path in files_of(full / relative):
            shutil.copyfile(path, target / path.name)

    kinds = {}
    for item in universe:
        kinds[item[0]] = kinds.get(item[0], 0) + 1
    per_runner = {}
    for case in chosen:
        per_runner[case.parts[2]] = per_runner.get(case.parts[2], 0) + 1
    print(f"covered items: {kinds}")
    print(f"cases held before: {len(held)}, added: {len(chosen)} {per_runner}")
    print(f"new unique bytes: {added}")


if __name__ == "__main__":
    main()
