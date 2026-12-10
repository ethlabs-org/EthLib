#!/usr/bin/env bash
# From the EthLib checkout to test: bash /path/to/xmss-review/run.sh SPEC OUTPUT
set -euo pipefail
harness=$(cd "$(dirname "$0")" && pwd)
spec=$(realpath "$1")
out=$(realpath -m "$2")
test "$(git -C "$spec" rev-parse HEAD)" = 01c5c89433cd1c4602b5d08104ece6adb996987a
mkdir "$out"
py="$spec/.venv/bin/python"
export PYTHONPATH="$spec/tests/core/pyspec"
export LAKE_RESTORE_ARTIFACTS=true
lake build --wfail Exports
uv venv --python "$py" "$out/venv"
# Setuptools can otherwise reuse build/lib's previous extension after a Lean-only change.
mkdir "$out/package"
git archive HEAD | tar -x -C "$out/package"
ln -s "$PWD/.lake" "$out/package/.lake"
ETHLIB_SKIP_LAKE=1 uv pip install --no-cache --no-deps --python "$out/venv/bin/python" "$out/package"
site=$("$out/venv/bin/python" -c 'import sysconfig; print(sysconfig.get_path("purelib"))')
export PYTHONPATH="$site:$PYTHONPATH"
"$py" "$harness/fixture.py" "$out"
"$py" "$harness/compare.py" "$out" "$out/indexed"
lake env lean --run "$harness/Check.lean" "$out/indexed"
"$py" "$harness/layout.py" "$out" write
lake env lean --run "$harness/Layout.lean" "$out"
"$py" "$harness/layout.py" "$out" read
"$py" "$harness/export.py" "$out"
"$py" "$harness/coverage.py" "$out"
lake env lean --run "$harness/Floor.lean" "$out"
