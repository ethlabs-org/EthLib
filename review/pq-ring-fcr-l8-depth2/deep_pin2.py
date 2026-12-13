"""
Price the PQ pin past depth 5 (pq-orbit-swarm task 338) on the mainnet Threshold row.

`python3 deep_pin2.py > deep_pin2.md` writes the committed output.
It reads the shared split of `../pq-ring-fcr-p-allowance/pin_allowance.py` unchanged.
Every amount is an exact integer in Gwei, printed in ETH.
The row is a stress row, not a reached state; cohort, due keys, bridge and separator are 0.
"""

import importlib.util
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
GWEI = PA.GWEI
# The opening bank and the core entry churn per epoch on mainnet, in ETH.
OPENING, CHURN = 8192, 512
# Exit and consolidation churn per epoch at the largest PQ total, and two overshoots, in ETH.
# From PQ the active set is the attesting set, so no churn reads a larger total.
ENVELOPE_EPOCH, OVERSHOOTS = 2048 + 1024, 2 * 8192
# MAX_SEED_LOOKAHEAD and MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS on mainnet.
SEED, DEPOSIT_CHURN = 4, 256
# The largest rise coefficients per epoch end, on A and on B (task 198's enumeration).
RISE_A, RISE_B = 3, 6


def post_envelope(depth):
    """`pinExitEnvelope (depth - 5)` in ETH: B's exits booked at or after the split."""
    return 0 if depth <= 5 else ENVELOPE_EPOCH * (depth - 5) + OVERSHOOTS


def core_charge(depth):
    """`pinDeepCoreCharge depth 0` in ETH, with the post-split envelope."""
    return 6 * (OPENING + depth * CHURN) + 5 * post_envelope(depth)


def unfixed_ends(depth):
    """
    The ends of one branch whose window passes the epoch that their start fixes.

    The window ends at `c + depth - 1`; an end at `c + e` fixes activity through `c + e + SEED`.
    """
    return max(0, depth - 1 - SEED)


def unfixed_rise(depth):
    """
    The departed-key rise past the fixed epoch, in ETH, charged on its own.

    A key funded at such an end activates after the end's fixed epoch, so it is no riser there.
    Its rise is a processed deposit, at most `DEPOSIT_CHURN` per end; it takes the end's largest
    rise coefficient, 3 on A and 6 on B. The deposit carry at the split is 0 on the steady row.
    """
    return (RISE_A + RISE_B) * DEPOSIT_CHURN * unfixed_ends(depth)


def linear_falls(depth):
    """The linear falls extra `6 * depth - 9`, with its per-key lemma."""
    return 6 * depth - 9


def rises_extra(depth):
    """The rises extra over shape (a), `4 * depth - 10`, enumerated to depth 11."""
    return 4 * depth - 10


def parts_allowance(groups, churn, core_joining, depth):
    """The deep allowance on task 324's parts: shape (a), linear falls, the rises extra."""
    parts = {}
    gain, loss = PA.gain_loss(groups, churn, core_joining, pin=True, parts=parts)
    falls = parts["falls"]
    rise = parts["bands"] + parts["proposer"] + parts["whistleblower"] + parts["churn"]
    full_gain, full_loss = PA.gain_loss(groups, churn, core_joining)
    call = 2 * full_gain + 3 * full_loss
    return (
        PA.shape_a(gain, loss, depth, call)
        + linear_falls(depth) * falls
        + rises_extra(depth) * rise
    )


def interim_ends(depth):
    """The call's end reserves that pay shape (a) and the linear extras, in the interim form."""
    rises = (depth - 2) * 2 + (depth - 1) * 3 + rises_extra(depth)
    falls = (depth - 2) * 4 + (depth - 1) * 2 + linear_falls(depth)
    return max(-(-rises // 2), -(-falls // 3))


def interim_allowance(groups, churn, core_joining, depth):
    """The interim form: `interim_ends` quorum reserves of the call's epoch end."""
    reserve = PA.quorum_reserve(groups, churn, core_joining)
    return max(reserve, interim_ends(depth) * reserve)


def total(depth, allowance, surcharge):
    """The pin reserve at a depth on the Threshold row, in Gwei."""
    _, groups, churn, core_joining, _, turnover = PA.ROWS[0]
    extra = unfixed_rise(depth) if surcharge else 0
    return (
        allowance(groups, churn, core_joining, depth)
        + (core_charge(depth) + turnover + extra) * GWEI
    )


def last_depth(allowance, surcharge, margin):
    """The deepest depth at which the Threshold row's reserve is below the margin."""
    last = 4
    for depth in range(5, 257):
        if total(depth, allowance, surcharge) < margin:
            last = depth
    return last


def main():
    """Print the tables."""
    c0 = PA.ROWS[0][4]
    margin = (3 * Fraction(8, 10) - 2) * c0 * GWEI
    out = [
        "# The PQ pin past depth 5 on the Threshold row",
        "",
        "Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0"
        f" ({PA.eth(int(margin))} ETH).",
        "",
        "| Depth | Post-split envelope | Rise past the fixed epoch | Parts form | Margin used |"
        " Interim form | Margin used |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for depth in (5, 6, 7, 8, 12, 16, 24, 32, 36, 40, 41, 42):
        parts = total(depth, parts_allowance, True)
        interim = total(depth, interim_allowance, True)
        out.append(
            f"| {depth} | {5 * post_envelope(depth):,} | {unfixed_rise(depth):,} |"
            f" {PA.eth(parts)} | {float(parts / margin) * 100:.2f}% |"
            f" {PA.eth(interim)} | {float(interim / margin) * 100:.2f}% |"
        )
    out += [
        "",
        "The deepest depth below the margin:",
        "",
        "| Form | With the rise charged | Without it |",
        "|---|---:|---:|",
        f"| Parts | {last_depth(parts_allowance, True, margin)} |"
        f" {last_depth(parts_allowance, False, margin)} |",
        f"| Interim | {last_depth(interim_allowance, True, margin)} |"
        f" {last_depth(interim_allowance, False, margin)} |",
    ]
    print("\n".join(out))


if __name__ == "__main__":
    main()
