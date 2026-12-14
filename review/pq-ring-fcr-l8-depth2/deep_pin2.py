"""Price the PQ pin past depth 5 (pq-orbit-swarm task 338) on the mainnet rows."""

# `python3 deep_pin2.py > deep_pin2.md` writes the committed output.
# It reads the shared split of `../pq-ring-fcr-p-allowance/pin_allowance.py` unchanged.
# Every amount is an exact integer in Gwei, printed in ETH.
# The rows are stress rows, not reached states.
# On the Threshold row cohort, due keys, bridge and separator are 0.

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
# MAX_PENDING_DEPOSITS_PER_EPOCH funded keys per end, each rounding up by at most the upward band.
FUNDED_BANDS = 16 * 5 // 4  # 16 keys at 1.25 ETH (pq-orbit-swarm task 350)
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
    Its rise is a processed deposit, at most `DEPOSIT_CHURN` per end.
    Each of at most 16 funded keys per end can also round up by the upward band, 1.25 ETH.
    It takes the end's largest rise coefficient, 3 on A and 6 on B.
    The deposit carry at the finalized state is 0 on the steady row.
    """
    return (RISE_A + RISE_B) * (DEPOSIT_CHURN + FUNDED_BANDS) * unfixed_ends(depth)


def linear_falls(depth):
    """The proved falls extra: the enumerated 12 at depth 5, `6 * depth - 15` from depth 6."""
    return 12 if depth <= 5 else 6 * depth - 15


def booking_repricing(groups, churn, core_joining, depth):
    """
    The repricing of B's bookings after the split, `5 * (pinPrice - booked)`, in Gwei.

    A booked key's effective balance can fall between the split and its booking.
    That fall is at most the row's falls per end over B's `depth - 1` ends.
    `pinDeepAllowance` charges it at every deep depth, 5 included, as `5 * (d - 1) * F`.
    """
    parts = {}
    PA.gain_loss(groups, churn, core_joining, pin=True, parts=parts)
    return 5 * parts["falls"] * (depth - 1)


def rises_extra(depth):
    """The rises extra over shape (a), `4 * depth - 10`, enumerated to depth 11."""
    return 4 * depth - 10


def parts_allowance(groups, churn, core_joining, depth):
    """
    The deep allowance on task 324's parts, as `pinDeepAllowance` reads them.

    It is the larger of the call's quorum reserve and `pinDeepWeightedEnds`.
    That is shape (a) with the proved falls and the rises extra on the kept rises.
    The steady rows hold no due key, so `12 * pinDueCaps` adds nothing.
    """
    parts = {}
    gain, loss = PA.gain_loss(groups, churn, core_joining, pin=True, parts=parts)
    falls = parts["falls"]
    rise = parts["bands"] + parts["proposer"] + parts["whistleblower"] + parts["churn"]
    full_gain, full_loss = PA.gain_loss(groups, churn, core_joining)
    call = 2 * full_gain + 3 * full_loss
    ends = (depth - 2) * (2 * gain + 4 * loss) + (depth - 1) * (3 * gain + 2 * loss)
    return max(call, ends + linear_falls(depth) * falls + rises_extra(depth) * rise)


def interim_ends(depth):
    """The call's end reserves that pay shape (a) and the extras, in the former interim form."""
    rises = (depth - 2) * 2 + (depth - 1) * 3 + rises_extra(depth)
    falls = (depth - 2) * 4 + (depth - 1) * 2 + linear_falls(depth)
    return max(-(-rises // 2), -(-falls // 3))


def interim_allowance(groups, churn, core_joining, depth):
    """The former interim form: `interim_ends` quorum reserves of the call's epoch end."""
    reserve = PA.quorum_reserve(groups, churn, core_joining)
    return max(reserve, interim_ends(depth) * reserve)


# The consolidation inflow's deep coefficient, A's 3 plus B's 6 (`PinDeepGeneric.riseShared_le`).
INFLOW_COEFFICIENT = 3 + 6
# One consolidation that consumed churn of earlier epochs lands whole: MAX_EFFECTIVE_BALANCE_PQ.
INFLOW_SPILL = 8192


# The measure is min(max(effective, balance), cap) at `fin`. The effective-balance update caps
# the effective balance and not the balance, so no band bounds the excess below the cap. It is
# measured instead: at mainnet slot 15,862,059 (epoch 495,689) the queue's 23,957
# unslashed sources hold 803,146 ETH effective and 170.5 ETH above it in total, at most 1.224 ETH
# each (pq-orbit-swarm task 349). The total bounds any window's excess, in Gwei.
INFLOW_EXCESS = 170_500_000_000
# The largest measure of any 41-epoch window of the queue at slot 15,866,634 (task 350), in Gwei.
INFLOW_OBSERVED_MASS = 18_986_462_064_552


def consolidation_inflow(depth, churn_per_epoch):
    """
    The deep inflow term `9 * (k * C + 8,192 ETH + excess)` with `k = d - 2`, in Gwei.

    The excess of the measure over the booked effective stake is the measured one.
    The steady rows hold no queued consolidation, so it is 0 there.
    It is conditional on the chained-inflow and booking invariant (task 350).
    """
    booked = ((depth - 2) * churn_per_epoch + INFLOW_SPILL) * GWEI
    return INFLOW_COEFFICIENT * (booked + INFLOW_EXCESS)


def total(depth, allowance, surcharge, row=0):
    """The pin reserve at a depth on a row, the Threshold row by default, in Gwei."""
    _, groups, churn, core_joining, _, turnover = PA.ROWS[row]
    extra = unfixed_rise(depth) if surcharge else 0
    return (
        allowance(groups, churn, core_joining, depth)
        + booking_repricing(groups, churn, core_joining, depth)
        + (core_charge(depth) + turnover + extra) * GWEI
    )


def last_depth(allowance, surcharge, margin, row=0):
    """The deepest depth at which a row's reserve is below the margin."""
    last = 4
    for depth in range(5, 257):
        if total(depth, allowance, surcharge, row) < margin:
            last = depth
    return last


def row_margin(row):
    """The 80% vote margin of a row, `(3 * 0.8 - 2) * C0`, in Gwei."""
    return (3 * Fraction(8, 10) - 2) * PA.ROWS[row][4] * GWEI


def main():
    """Print the tables."""
    c0 = PA.ROWS[0][4]
    margin = (3 * Fraction(8, 10) - 2) * c0 * GWEI
    out = [
        "# The PQ pin past depth 5 on the Threshold row, on the parts allowance in force",
        "",
        "Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0"
        f" ({PA.eth(int(margin))} ETH).",
        "",
        "| Depth | Post-split envelope | Rise past the fixed epoch | Booking repricing |"
        " Parts form (in force) | Margin used | Former interim form | Margin used |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    _, groups, churn, core_joining, _, _ = PA.ROWS[0]
    for depth in (5, 6, 7, 8, 12, 16, 24, 32, 36, 40, 41, 42):
        parts = total(depth, parts_allowance, True)
        interim = total(depth, interim_allowance, True)
        out.append(
            f"| {depth} | {5 * post_envelope(depth):,} | {unfixed_rise(depth):,} |"
            f" {PA.eth(booking_repricing(groups, churn, core_joining, depth))} |"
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
        f"| Former interim | {last_depth(interim_allowance, True, margin)} |"
        f" {last_depth(interim_allowance, False, margin)} |",
        "",
        "The booking repricing is `5 * F * (d - 1)` on rows whose falls per end `F` are not 0."
        " The deepest depth below each row's 80% margin, with every charge:",
        "",
        "| Row | Parts form (in force) | Former interim form |",
        "|---|---:|---:|",
    ]
    for row, entry in enumerate(PA.ROWS):
        out.append(
            f"| {entry[0]} | {last_depth(parts_allowance, True, row_margin(row), row)} |"
            f" {last_depth(interim_allowance, True, row_margin(row), row)} |"
        )
    # A check row with falls: the Threshold row with each key 1 ETH below its effective balance.
    falling = [PA.group(6144, 2048, 2047 * GWEI, 8192)]
    parts = {}
    PA.gain_loss(falling, churn, core_joining, pin=True, parts=parts)
    falls = parts["falls"]
    out += [
        "",
        "A check row with falls, not a steady row: the Threshold row with each key's balance"
        " 1 ETH below its effective balance."
        f" Its falls per end are F = {PA.eth(falls)} ETH.",
        "The booking repricing matches `pinDeepAllowance`'s `5 * (pinDepth - 1) * F`:",
        "",
        "| Depth | `5 * (d - 1) * F` | Script |",
        "|---:|---:|---:|",
    ]
    for depth in (5, 6, 40):
        lean = 5 * (depth - 1) * falls
        script = booking_repricing(falling, churn, core_joining, depth)
        assert script == lean
        out.append(f"| {depth} | {PA.eth(lean)} | {PA.eth(script)} |")
    # The queue-heavy windows: the inflow at three churn readings, conditional.
    reach = 192, 1024
    out += [
        "",
        "With a consolidation queue, not a steady row: the Threshold row with the inflow term"
        f" `{INFLOW_COEFFICIENT} * ((d - 2) * C + {INFLOW_SPILL:,} + excess)`."
        " Each source counts at min(max(effective, balance), cap) at the finalized state. No band"
        " bounds the excess over the effective balance, so it is measured:"
        f" {PA.eth(INFLOW_EXCESS)} ETH over the whole mainnet queue at slot 15,862,059."
        " C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ"
        f" consolidation churn. The observed column charges {INFLOW_COEFFICIENT} times"
        f" {PA.eth(INFLOW_OBSERVED_MASS)} ETH, the largest measure of a 41-epoch window of the"
        " queue at slot 15,866,634. The figures are conditional on the chained-inflow and"
        " booking invariant.",
        "",
        "| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ]
    observed = INFLOW_COEFFICIENT * INFLOW_OBSERVED_MASS
    for depth in (5, 8, 16, 24, 32, 36, 39, 40):
        base = total(depth, parts_allowance, True)
        cells = [consolidation_inflow(depth, c) for c in reach] + [observed]
        out.append(
            f"| {depth} |"
            + "".join(
                f" {PA.eth(cell)} | {float((base + cell) / margin) * 100:.2f}% |" for cell in cells
            )
        )
    fits = [
        max(d for d in range(5, 257) if total(d, parts_allowance, True) + term(d) < margin)
        for term in [lambda d, c=c: consolidation_inflow(d, c) for c in reach]
        + [lambda d: observed]
    ]
    out += [
        "",
        f"The deepest depth below the margin: {fits[0]} (C = 192), {fits[1]} (C = 1,024),"
        f" {fits[2]} (observed).",
    ]
    print("\n".join(out))


if __name__ == "__main__":
    main()
