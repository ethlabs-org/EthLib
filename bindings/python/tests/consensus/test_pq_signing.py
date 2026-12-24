"""The leanXMSS signatures of the validator duties from Izar, through the signature export."""

# The cases are those of `tests/consensus/pq/minimal/izar/signing`.
# The Izar specification wrote them at `3c2f7efb5`.
# `tests/consensus/pq/README.md` describes them.

from pathlib import Path

import pytest

from ethlib import consensus
from raising import raises

CASES = Path(__file__).resolve().parents[4] / "tests/consensus/pq/minimal/izar/signing"
# The script that wrote the cases puts Izar at epoch 2, and every earlier fork at epoch 0.
SCHEDULE = {
    f"{fork}_FORK_EPOCH": "0"
    for fork in (
        "ALTAIR",
        "BELLATRIX",
        "CAPELLA",
        "DENEB",
        "ELECTRA",
        "FULU",
        "GLOAS",
        "HEZE",
    )
} | {"IZAR_FORK_EPOCH": "2"}
# The duties of the export that sign with leanXMSS; the builder's duties have no export.
DUTIES = ("block", "attestation", "payload_attestation_message", "proposer_preferences")


def _data(case: Path) -> dict[str, str]:
    lines = (case / "data.yaml").read_text().splitlines()
    return {key: value.strip("'") for key, value in (line.split(": ", 1) for line in lines)}


def _sign(case: Path, data: dict[str, str]) -> bytes:
    return consensus.get_validator_signature(
        "minimal",
        "pq",
        (case / "pre.ssz").read_bytes(),
        case.parent.name,
        (case / "object.ssz").read_bytes(),
        bytes.fromhex(data["privkey"][2:]),
        SCHEDULE,
        leaf_index=int(data["leaf_index"]),
        key_leaves=(int(data["key_first_leaf"]), int(data["key_last_leaf"])),
    )


@pytest.mark.parametrize(
    "case",
    [case for duty in DUTIES for case in sorted((CASES / duty).iterdir())],
    ids=lambda case: f"{case.parent.name}/{case.name}",
)
def test_duty_signature(case: Path):
    data = _data(case)
    if data.get("raises") == "true":
        # A leaf outside the key: the signer's error, code 16.
        message = f"XMSS: EthLib.Consensus.XmssSignError.leafOutsideKey {data['leaf_index']}"
        with raises(consensus.ValidatorDutyError, message) as info:
            _sign(case, data)
        assert info.value.code == 16
    else:
        assert _sign(case, data) == bytes.fromhex(data["signature"][2:])


def _block_case() -> tuple[bytes, bytes]:
    case = CASES / "block" / "leaf_5"
    return (case / "pre.ssz").read_bytes(), (case / "object.ssz").read_bytes()


def test_pq_needs_a_leaf_index():
    pre, block = _block_case()
    with raises(consensus.ValidatorDutyError, "from Izar a duty signs at a leaf index") as info:
        consensus.get_validator_signature("minimal", "pq", pre, "block", block, bytes(32), SCHEDULE)
    assert info.value.code == 0


def test_pq_has_no_randao_signature():
    pre, block = _block_case()
    with raises(consensus.ValidatorDutyError, "no duty randao signs with leanXMSS at pq") as info:
        consensus.get_validator_signature(
            "minimal", "pq", pre, "randao", block, bytes(32), SCHEDULE, leaf_index=5
        )
    assert info.value.code == 0


def test_pq_key_leaves_in_order():
    pre, block = _block_case()
    with raises(consensus.ValidatorDutyError, "the key leaves 5 to 4 are out of order") as info:
        consensus.get_validator_signature(
            "minimal", "pq", pre, "block", block, bytes(32), SCHEDULE, 5, (5, 4)
        )
    assert info.value.code == 0
