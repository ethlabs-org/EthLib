"""Regenerate every case of the specification's Izar reference tests, and pack them."""

# Usage: python izar_reftests.py SPEC OUT [--preset P] [--workers N] [--coverage DIR]
#
# SPEC is a clean checkout of ethlabs-org/consensus-specs at the commit `PIN`, after `make build`.
# OUT is an empty directory.
# `OUT/tree` receives the cases, laid out as `tests/consensus/pq` holds them.
# `OUT/izar-reftests-<PIN>-<P>.tar.gz` is that tree, packed.
# P is `minimal`, the default, or `mainnet`; the recorded unit tests run on minimal alone.
# The same files give the same bytes of the archive.
# With `--coverage`, `izar_coverage_recorder.py` records what each case runs.

import argparse
import gzip
import hashlib
import os
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

PIN = "3c62d1ab78cc9f016540ca4bcbbae6f805238b11"
HERE = Path(__file__).resolve().parent
SPEC_TESTS = "tests/core/pyspec/eth_consensus_specs"
# The tests of EIP-8560 at the forks before Izar, and no other test.
BOUNDARY = "before_activation or at_activation_epoch or attester_slashing_activation_epoch"
UNIT_TESTS = [
    f"{SPEC_TESTS}/test/izar/unittests/validator/test_validator.py",
    f"{SPEC_TESTS}/test/izar/unittests/test_networking.py",
]


def git(spec, *arguments):
    return subprocess.check_output(["git", "-C", str(spec), *arguments], text=True).strip()


def pytest(spec, log, plugins, arguments, environment, preset="minimal"):
    """Run the specification's tests, with the plugins of this directory."""
    command = ["uv", "run", "--frozen", "pytest", "-p", "no:cacheprovider", f"--preset={preset}"]
    for plugin in plugins:
        command += ["-p", plugin]
    path = os.pathsep.join([str(HERE), os.environ.get("PYTHONPATH", "")])
    full = {**os.environ, "PYTHONPATH": path, "PYTHONDONTWRITEBYTECODE": "1", **environment}
    with log.open("w") as out:
        subprocess.run(command + arguments, cwd=spec, env=full, stdout=out, stderr=out, check=True)
    print(f"{log.name}: {log.read_text().strip().splitlines()[-1]}", flush=True)


def generate(spec, out, workers, coverage, preset):
    reftests = out / "reftests"
    plugins = ["izar_coverage_recorder"] if coverage else []
    recorded = {"ETHLIB_COVERAGE": str(coverage)} if coverage else {}
    vectors = ["--reftests", f"--reftests-output={reftests}"]
    parallel = ["-n", str(workers), "--dist=worksteal"]
    pytest(
        spec,
        out / "izar.log",
        plugins,
        [*parallel, "--fork=izar", *vectors, SPEC_TESTS],
        recorded,
        preset,
    )
    for fork in ("fulu", "gloas", "heze"):
        pytest(
            spec,
            out / f"{fork}.log",
            plugins,
            [f"--fork={fork}", "-k", BOUNDARY, *vectors, SPEC_TESTS],
            recorded,
            preset,
        )
    if preset != "minimal":
        return
    pytest(
        spec,
        out / "unittests.log",
        ["izar_unittest_vectors"],
        ["--fork=izar", *UNIT_TESTS],
        {"ETHLIB_VECTORS": str(out / "unittests")},
    )


def assemble(out, preset):
    """Lay the cases out as `tests/consensus/pq` holds them."""
    tree = out / "tree"
    shutil.copytree(out / "reftests", tree / "pyspec")
    # No reader needs the readable form of an SSZ value, and it is most of the bytes.
    for value in tree.glob("pyspec/*/*/ssz_static/*/*/*/value.yaml"):
        value.unlink()
    if preset != "minimal":
        return tree
    shutil.copytree(
        out / "unittests" / "gossip",
        tree / "pyspec" / "minimal" / "izar" / "networking",
        dirs_exist_ok=True,
    )
    shutil.copytree(
        out / "unittests" / "validator", tree / "unittests" / "minimal" / "izar" / "validator"
    )
    return tree


def pack(tree, archive):
    """Pack the files of a tree with fixed order, times, owners and modes."""
    with archive.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
            # Some case paths are longer than the USTAR format can name.
            with tarfile.open(fileobj=compressed, mode="w", format=tarfile.GNU_FORMAT) as tar:
                for path in sorted(tree.rglob("*"), key=lambda p: p.relative_to(tree).as_posix()):
                    if not path.is_file():
                        continue
                    entry = tarfile.TarInfo(path.relative_to(tree).as_posix())
                    entry.size = path.stat().st_size
                    entry.mode = 0o644
                    with path.open("rb") as data:
                        tar.addfile(entry, data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("spec", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--preset", choices=["minimal", "mainnet"], default="minimal")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--coverage", type=Path)
    options = parser.parse_args()
    spec, out = options.spec.resolve(), options.out.resolve()
    if git(spec, "rev-parse", "HEAD") != PIN or git(spec, "status", "--porcelain"):
        sys.exit(f"{spec} is not a clean checkout of {PIN}")
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        sys.exit(f"{out} is not empty")
    coverage = options.coverage.resolve() if options.coverage else None
    generate(spec, out, options.workers, coverage, options.preset)
    tree = assemble(out, options.preset)
    archive = out / f"izar-reftests-{PIN[:9]}-{options.preset}.tar.gz"
    pack(tree, archive)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    files = sum(1 for path in tree.rglob("*") if path.is_file())
    print(f"{archive.name}: {files} files, size {archive.stat().st_size}, sha256 {digest}")


if __name__ == "__main__":
    main()
