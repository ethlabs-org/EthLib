"""Price the PQ pin past depth 4 (pq-orbit-swarm task 198) on mainnet rows."""

# `python3 deep_pin.py > deep_pin.md` writes the committed output.
# It reads the shared split of `../pq-ring-fcr-p-allowance/pin_allowance.py` unchanged.
# Every amount is an exact integer in Gwei, printed in ETH.
# The rows are stress rows, not reached states; cohort, due keys, bridge and separator are 0.

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path


def shared():
    """Load the shared split, `../pq-ring-fcr-p-allowance/pin_allowance.py`."""
    path = Path(__file__).parents[1] / "pq-ring-fcr-p-allowance" / "pin_allowance.py"
    spec = importlib.util.spec_from_file_location("pin_allowance", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


PA = shared()
# This tool is historical: it prices the former 8,192 ETH cap at sizes 6,144 and 2,048 only.
# Its own constants are at those values, so it rejects other parameters rather than print a hybrid.
if (PA.CAP, PA.CORE, PA.SEATS) != (8192, 6144, 2048):
    sys.exit("deep_pin.py is historical: run it without PIN_CAP, PIN_CORE and PIN_ORBIT")
GWEI = PA.GWEI
# The opening bank and the core entry churn per epoch on mainnet, in ETH.
OPENING, CHURN = 8192, 512
# Exit and consolidation churn per epoch at the largest PQ total, and two overshoots, in ETH.
ENVELOPE_EPOCH, OVERSHOOTS = 2048 + 1024, 2 * 8192


def falls_extra(depth):
    """`pinDeepFalls`: the enumerated falls extra over shape (a), 12 at depth 5."""
    return 5 + 7 * (depth - 4) + 3 * ((depth - 4) * (depth - 5) // 2)


def rises_extra(depth):
    """The enumerated rises extra over shape (a), 10 at depth 5."""
    return 4 * depth - 10


def ends(depth):
    """`pinDeepEnds`: the call's end reserves that pay the branches' ends, 14 at depth 5."""
    return max((9 * depth - 17 + 1) // 2, (6 * depth - 10 + falls_extra(depth) + 2) // 3)


def post_envelope(depth):
    """`pinPostEnvelope` in ETH: the counted branch's bookings after the split."""
    return 0 if depth <= 5 else ENVELOPE_EPOCH * (depth - 5) + OVERSHOOTS


def core_charge(depth):
    """`pinDeepCoreCharge depth 0` in ETH."""
    return 6 * (OPENING + depth * CHURN) + 5 * post_envelope(depth)


def interim(groups, churn, core_joining, depth):
    """`pinDeepAllowance` as it lands: `pinDeepEnds` quorum reserves of the call's epoch end."""
    reserve = PA.quorum_reserve(groups, churn, core_joining)
    return max(reserve, ends(depth) * reserve)


def with_parts(groups, churn, core_joining, depth):
    """The deep allowance on task 324's parts: shape (a) plus the enumerated extras."""
    parts = {}
    gain, loss = PA.gain_loss(groups, churn, core_joining, pin=True, parts=parts)
    falls = parts["falls"]
    rise = parts["bands"] + parts["proposer"] + parts["whistleblower"] + parts["churn"]
    full_gain, full_loss = PA.gain_loss(groups, churn, core_joining)
    call = 2 * full_gain + 3 * full_loss
    return (
        PA.shape_a(gain, loss, depth, call) + falls_extra(depth) * falls + rises_extra(depth) * rise
    )


def rows():
    """Name, groups, deposit churn, `coreJoining`, C0 and the call's turnover in ETH."""
    threshold = PA.ROWS[0]
    groups, churn = PA.free_seat_layout(32, 1)
    return [
        threshold,
        ("Free seat, light orbit (32 ETH)", groups, churn, 8192 * GWEI, 982_880, 8192),
    ]


def total(row, depth, allowance):
    """The pin reserve past depth 4 at a depth, in Gwei."""
    _, groups, churn, core_joining, _, turnover = row
    return allowance(groups, churn, core_joining, depth) + (core_charge(depth) + turnover) * GWEI


def main():
    """Print the tables."""
    share = Fraction(8, 10)
    out = [
        "# The PQ pin past depth 4 on mainnet rows",
        "",
        "Output of `deep_pin.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0.",
        "",
        "| Row | Depth | Interim form | Margin used | With task 324's parts | Margin used |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for row in rows():
        margin = (3 * share - 2) * row[4] * GWEI
        for depth in (5, 6):
            a, b = total(row, depth, interim), total(row, depth, with_parts)
            out.append(
                f"| {row[0]} | {depth} | {PA.eth(a)} | {float(a / margin) * 100:.2f}% |"
                f" {PA.eth(b)} | {float(b / margin) * 100:.2f}% |"
            )
    out += [
        "",
        "Depth 6 needs stage 2's post-split queue law; its rows show the charge, not a proof.",
        "The free seat's slack at depth 6 with task 324's parts:"
        f" {PA.eth(int((3 * share - 2) * rows()[1][4] * GWEI - total(rows()[1], 6, with_parts)))}.",
        "",
        "Stage 2 on the threshold row, with task 324's parts:",
        "",
        "| Depth | Total | Margin used |",
        "|---:|---:|---:|",
    ]
    threshold = rows()[0]
    margin = (3 * share - 2) * threshold[4] * GWEI
    for depth in (8, 16, 32, 41, 42):
        b = total(threshold, depth, with_parts)
        out.append(f"| {depth} | {PA.eth(b)} | {float(b / margin) * 100:.2f}% |")
    print("\n".join(out))


if __name__ == "__main__":
    main()
