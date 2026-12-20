"""The `ethlib-statetest` command on a state test of the release archive of execution-specs."""

import pytest

from ethlib.execution.tools.statetest import main

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"
FIXTURE = (
    "fixtures/state_tests/for_amsterdam/cancun/eip1153_tstore/basic_tload/basic_tload_works.json"
)
# The post state root that the fixture gives for its one entry.
ROOT = "0xb5785c9c56ef8005a6d4826d4e2ade7370b3ddd51276adc6eb814ba864e4dccf"

pytestmark = pytest.mark.archive(ARCHIVE, FIXTURE)


def test_reaches_the_root(archive, capsys) -> None:
    assert main(["--trace", str(archive / FIXTURE)]) == 0
    out, err = capsys.readouterr()
    assert f'"pass":true,"stateRoot":"{ROOT}","fork":"Amsterdam"' in out
    # The trace ends with the EIP-3155 summary, which gives the same root.
    assert f'"stateRoot":"{ROOT}"' in err.splitlines()[-1]
