"""Price the PQ pin past depth 5 (pq-orbit-swarm task 338) on the mainnet rows."""

# `python3 deep_pin2.py > deep_pin2.md` writes the committed output.
# Its first section is the capped ring of pq-orbit c49bb00df, at the environment's sizes.
# The capped environment, at the sizes of pq-orbit fb56b74f1, reprices the shared rows too:
# `PIN_CAP=2048 PIN_CORE=7168 PIN_ORBIT=1024 python3 deep_pin2.py > deep_pin2_electra.md`.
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
# The cap `MAX_EFFECTIVE_BALANCE_PQ` in ETH, on each basis.
# The pq-orbit line keeps Electra's 2,048 ETH: the capped ring is the headline basis.
# The shared rows read the cap of `pin_allowance.py`: 8,192 ETH, the former basis, by default.
# `PIN_CAP=2048` reprices them on the capped ring too.
RING_CAP, WIDE_CAP = 2048, PA.CAP
# `CORE_SIZE` and `ORBIT_SIZE` of the environment, from the shared split, and the churn quotients.
CORE_SIZE, ORBIT_SIZE = PA.CORE, PA.SEATS
RING_SIZE, EXIT_QUOTIENT, CONSOLIDATION_QUOTIENT = CORE_SIZE + ORBIT_SIZE, 2**15, 2**16


def opening(cap):
    """
    The core's opening bank in ETH: three caps (pq-orbit 5f07d0fe8).

    Before 5f07d0fe8 it was one cap.
    """
    return 3 * cap


def core_churn(cap):
    """
    `pinCoreChurn` in ETH: the exit churn at the largest PQ total (pq-orbit 5f07d0fe8).

    Before 5f07d0fe8 it was half the consolidation churn.
    """
    return RING_SIZE * cap // EXIT_QUOTIENT


def envelope_epoch(cap):
    """
    The exit and consolidation churn of one epoch at the largest PQ total, in ETH.

    From PQ the active set is the attesting set, so no churn reads a larger total.
    """
    total = RING_SIZE * cap
    return total // EXIT_QUOTIENT + total // CONSOLIDATION_QUOTIENT


# MAX_SEED_LOOKAHEAD and MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS on mainnet.
SEED, DEPOSIT_CHURN = 4, 256
# MAX_PENDING_DEPOSITS_PER_EPOCH funded keys per end, each rounding up by at most the upward band.
FUNDED_BANDS = 16 * 5 // 4  # 16 keys at 1.25 ETH (pq-orbit-swarm task 350)
# The largest rise coefficients per epoch end, on A and on B (task 198's enumeration).
RISE_A, RISE_B = 3, 6


def post_envelope(depth, cap=WIDE_CAP):
    """
    `pinExitEnvelope (depth - 5)` in ETH: B's exits booked at or after the split.

    It adds two caps for the exit and the consolidation that overshoot their churn.
    """
    return 0 if depth <= 5 else envelope_epoch(cap) * (depth - 5) + 2 * cap


def core_charge(depth, cap=WIDE_CAP):
    """`pinDeepCoreCharge depth 0` in ETH, with the post-split envelope."""
    return 6 * (opening(cap) + depth * core_churn(cap)) + 5 * post_envelope(depth, cap)


def unfixed_ends(depth):
    """
    The ends of one branch whose window passes the epoch that their start fixes.

    The window ends at `c + depth - 1`; an end at `c + e` fixes activity through `c + e + SEED`.
    """
    return max(0, depth - 1 - SEED)


def charged_ends(depth):
    """
    The ends of one branch that `pinDepartedRise` charges: every end, `depth - 1`.

    Before pq-orbit-swarm task 350 it charged only the unfixed ends, `unfixed_ends(depth)`.
    """
    return max(0, depth - 1)


def unfixed_rise(depth):
    """
    The departed-key rise at every end, in ETH, charged on its own.

    A key funded past the end's fixed epoch is no riser there.
    At the first `SEED + 1` ends a deep key not activated by the fixed epoch can be funded too.
    Its rise is a processed deposit, at most `DEPOSIT_CHURN` per end.
    Each of at most 16 funded keys per end can also round up by the upward band, 1.25 ETH.
    It takes the end's largest rise coefficient, 3 on A and 6 on B.
    The deposit carry at the finalized state is 0 on the steady row.
    """
    return (RISE_A + RISE_B) * (DEPOSIT_CHURN + FUNDED_BANDS) * charged_ends(depth)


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
    The steady rows hold no due key, so `(12 + 5) * pinDueCaps` adds nothing.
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


# The measure is min(max(effective, balance), cap) at `fin`.
# The effective-balance update caps the effective balance and not the balance.
# So no band bounds the excess below the cap, and it is measured instead.
# At mainnet slot 15,862,059 (epoch 495,689) the queue holds 23,957 unslashed sources.
# They hold 803,146 ETH effective and 170.5 ETH above it, at most 1.224 ETH each (task 349).
# The total bounds any window's excess, in Gwei.
INFLOW_EXCESS = 170_500_000_000
# The observed window: of the queue at head slot 15,889,396, the 41-epoch one with the most mass.
# The mass counts one upward band per entry, in Gwei (task 350).
# It holds 537 of the queue's 38,722 unslashed entries.
INFLOW_OBSERVED_MASS = 19_171_300_748_426
INFLOW_OBSERVED_ENTRIES = 537
# `pinDeepAllowance` also charges one upward band per charged entry, at the same coefficient.
UPWARD_BAND = 5 * GWEI // 4
# The churn rows bound a window's entries by `Run.consolidationEntries_le_pq` (task 495).
# The queue at the window's start holds the one entry that consumed churn of earlier epochs.
# The carry is 0, and the window's churn is `(depth - 2) * C`.
# `p` is `exitFloor`: `EJECTION_BALANCE - EFFECTIVE_BALANCE_INCREMENT`, 15 ETH on mainnet.
# `cheap(p)` is the run's own count of bookings below `p`, observed, not a property.
EXIT_FLOOR = 15 * GWEI


def inflow_entries(depth, churn_per_epoch, cheap=0):
    """
    The charged entries of a window by `Run.consolidationEntries_le_pq`.

    The queue at the window's start holds the one spilled entry, and the carry is 0.
    The window's churn is `(depth - 2) * churn_per_epoch`, over `exitFloor`.
    `cheap` is the run's observed count of bookings below `exitFloor`.
    """
    return 1 + (depth - 2) * churn_per_epoch * GWEI // EXIT_FLOOR + cheap


def consolidation_inflow(depth, churn_per_epoch, cap=RING_CAP, cheap=0):
    """
    The deep inflow term `9 * (k * C + cap + excess + band * entries)` with `k = d - 2`, in Gwei.

    One consolidation that consumed churn of earlier epochs lands whole, at most the cap.

    The excess of the measure over the booked effective stake is the measured one.
    Each charged entry adds one upward band, its target's hysteresis slack (task 350).
    The entry count is task 495's bound, with `cheap(exitFloor)` observed.
    The steady rows hold no queued consolidation, so it is 0 there.
    It is conditional on the chained-inflow and booking invariant (task 350).
    """
    booked = ((depth - 2) * churn_per_epoch + cap) * GWEI
    bands = UPWARD_BAND * inflow_entries(depth, churn_per_epoch, cheap)
    return INFLOW_COEFFICIENT * (booked + INFLOW_EXCESS + bands)


def observed_inflow():
    """The observed window's term: its measure and one upward band per entry, at `3 + 6`."""
    return INFLOW_COEFFICIENT * (INFLOW_OBSERVED_MASS + UPWARD_BAND * INFLOW_OBSERVED_ENTRIES)


def total(depth, allowance, surcharge, row=0, cap=WIDE_CAP):
    """The pin reserve at a depth on a row, the Threshold row by default, in Gwei."""
    _, groups, churn, core_joining, _, turnover = row if isinstance(row, tuple) else PA.ROWS[row]
    extra = unfixed_rise(depth) if surcharge else 0
    return (
        allowance(groups, churn, core_joining, depth)
        + booking_repricing(groups, churn, core_joining, depth)
        + (core_charge(depth, cap) + turnover + extra) * GWEI
    )


def last_depth(allowance, surcharge, margin, row=0, cap=WIDE_CAP):
    """
    The deepest depth from 5 at which a row's reserve is below the margin, or 4 if none.

    Depth 4 is not tested here; `pin_allowance.py` prices it.
    """
    last = 4
    for depth in range(5, 257):
        if total(depth, allowance, surcharge, row, cap) < margin:
            last = depth
    return last


def shown(depth):
    """A deepest depth as printed; at another cap than 8,192 ETH, 4 reads as none from 5."""
    return "none from 5" if depth == 4 and PA.CAP != 8192 else str(depth)


def row_margin(row):
    """The 80% vote margin of a row, `(3 * 0.8 - 2) * C0`, in Gwei."""
    return (3 * Fraction(8, 10) - 2) * PA.ROWS[row][4] * GWEI


# The headline row: a full core of `CORE_SIZE` keys at the 2,048 ETH cap, each 1.25 ETH over.
RING_ROW = (
    "Capped ring, full core",
    [PA.group(CORE_SIZE, RING_CAP, (RING_CAP + 1) * GWEI + GWEI // 4 + 1, RING_CAP)],
    256 * GWEI,
    0,
    CORE_SIZE * RING_CAP,
    0,
)
# Its 80% vote margin reads its own core stake, `(3 * 0.8 - 2) * C0`, in Gwei.
RING_MARGIN = (3 * Fraction(8, 10) - 2) * RING_ROW[4] * GWEI


def ring_section(margin):
    """The headline tables, on the capped ring with a full core."""
    reach = RING_ROW[4] // CONSOLIDATION_QUOTIENT, RING_SIZE * RING_CAP // CONSOLIDATION_QUOTIENT

    def at(depth, surcharge=True):
        return total(depth, parts_allowance, surcharge, RING_ROW, RING_CAP)

    out = [
        f"## The capped ring, full core: the headline basis ({RING_CAP:,} ETH cap)",
        "",
        f"A full core of {CORE_SIZE:,} keys at {RING_CAP:,} ETH, each at its cap, so no key rises."
        " The core charge, its opening bank and the exit envelope read the same cap."
        f" Its 80% margin is {PA.eth(int(margin))} ETH, of its core's"
        f" {CORE_SIZE * RING_CAP:,} ETH.",
        "",
        "| Depth | Post-split envelope | Departed rise, every end | Parts form (in force) |"
        " Margin used |",
        "|---:|---:|---:|---:|---:|",
    ]
    for depth in (5, 6, 8, 12, 16, 24, 32, 36, 40, 41):
        out.append(
            f"| {depth} | {5 * post_envelope(depth, RING_CAP):,} | {unfixed_rise(depth):,} |"
            f" {PA.eth(at(depth))} | {float(at(depth) / margin) * 100:.2f}% |"
        )
    last = max([d for d in range(5, 257) if at(d) < margin] + [4])
    out += [
        "",
        f"The deepest depth below the margin: {last}.",
        "",
        "With a consolidation queue, on the same row: the inflow term"
        f" `{INFLOW_COEFFICIENT} * ((d - 2) * C + {RING_CAP:,} + excess + 1.25 * entries)`,"
        " with `entries = 1 + (d - 2) * C / 15 + cheap`, one upward band per charged entry."
        " The count is `Run.consolidationEntries_le_pq` (task 495) at `p = exitFloor` = 15 ETH:"
        " the 1 is the entry that consumed churn of earlier epochs, the carry is 0, and `cheap`"
        " is the run's observed count of bookings below 15 ETH. These rows take `cheap` = 0, an"
        " observed term owned by the row, not a protocol property."
        f" C = {reach[0]} ETH is the row's total over 2^16; C = {reach[1]} ETH is the largest"
        " consolidation churn at the capped ring's largest total."
        " The observed column is the mainnet window, as in the section below."
        " The figures are conditional on the chained-inflow and booking invariant.",
        "",
        f"| Depth | C = {reach[0]} | Margin used | C = {reach[1]} | Margin used | Observed |"
        " Margin used |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ]
    observed = observed_inflow()

    def churn_term(churn):
        return lambda depth: consolidation_inflow(depth, churn, RING_CAP)

    def observed_term(_depth):
        return observed

    terms = [churn_term(reach[0]), churn_term(reach[1]), observed_term]
    for depth in (5, 8, 16, 24, 32, 36, 39, 40):
        out.append(
            f"| {depth} |"
            + "".join(
                f" {PA.eth(t(depth))} | {float((at(depth) + t(depth)) / margin) * 100:.2f}% |"
                for t in terms
            )
        )
    fits = [max([d for d in range(5, 257) if at(d) + t(d) < margin] + [4]) for t in terms]
    out += [
        "",
        f"The deepest depth below the margin: {fits[0]} (C = {reach[0]}),"
        f" {fits[1]} (C = {reach[1]}), {fits[2]} (observed).",
    ]
    return out


def main():
    """Print the tables."""
    c0 = PA.ROWS[0][4]
    margin = (3 * Fraction(8, 10) - 2) * c0 * GWEI
    out = [
        "# The PQ pin past depth 5, on the parts allowance in force",
        "",
        "Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0"
        f" ({PA.eth(int(margin))} ETH).",
        "",
    ]
    out += ring_section(RING_MARGIN)
    out += [
        "",
        f"## The shared rows at the {WIDE_CAP:,} ETH cap"
        + (" (the former basis, labelled)" if WIDE_CAP == 8192 else ""),
        "",
        f"The shared Threshold row, whose keys hold 2,048 ETH under a {WIDE_CAP:,} ETH cap.",
        "",
        "| Depth | Post-split envelope | Departed rise, every end | Booking repricing |"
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
        f"| Parts | {shown(last_depth(parts_allowance, True, margin))} |"
        f" {shown(last_depth(parts_allowance, False, margin))} |",
        f"| Former interim | {shown(last_depth(interim_allowance, True, margin))} |"
        f" {shown(last_depth(interim_allowance, False, margin))} |",
        "",
        "The booking repricing is `5 * F * (d - 1)` on rows whose falls per end `F` are not 0."
        " The deepest depth below each row's 80% margin, with every charge:",
        "",
        "| Row | Parts form (in force) | Former interim form |",
        "|---|---:|---:|",
    ]
    for row, entry in enumerate(PA.ROWS):
        out.append(
            f"| {entry[0]} | {shown(last_depth(parts_allowance, True, row_margin(row), row))} |"
            f" {shown(last_depth(interim_allowance, True, row_margin(row), row))} |"
        )
    # A check row with falls: the Threshold row with each key 1 ETH below its effective balance.
    falling = [PA.group(PA.CORE, 2048, 2047 * GWEI, PA.CAP)]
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
        f" `{INFLOW_COEFFICIENT} * ((d - 2) * C + {WIDE_CAP:,} + excess + 1.25 * entries)`."
        " Each source counts at min(max(effective, balance), cap) at the finalized state. No band"
        " bounds the excess over the effective balance, so it is measured:"
        f" {PA.eth(INFLOW_EXCESS)} ETH over the whole mainnet queue at slot 15,862,059."
        " Each charged entry adds one upward band, 1.25 ETH. The window's entries are bounded by"
        " `Run.consolidationEntries_le_pq` (task 495) at `p = exitFloor` = 15 ETH: the one entry"
        " that consumed churn of earlier epochs, the window's booked churn over 15 ETH, and the"
        " run's observed count of bookings below 15 ETH, `cheap`, which these rows take as 0."
        " C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ"
        f" consolidation churn. The observed column charges {INFLOW_COEFFICIENT} times"
        f" {PA.eth(INFLOW_OBSERVED_MASS)} ETH, the largest measure of a 41-epoch window of the"
        f" queue at head slot 15,889,396, and {INFLOW_OBSERVED_ENTRIES} bands for its entries;"
        " the window maximizes its measure plus its bands."
        " The figures are conditional on the chained-inflow and booking invariant.",
        "",
        "| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |",
        "|---:|---:|---:|---:|---:|---:|---:|",
    ]
    observed = observed_inflow()
    for depth in (5, 8, 16, 24, 32, 36, 39, 40):
        base = total(depth, parts_allowance, True)
        cells = [consolidation_inflow(depth, c, WIDE_CAP) for c in reach] + [observed]
        out.append(
            f"| {depth} |"
            + "".join(
                f" {PA.eth(cell)} | {float((base + cell) / margin) * 100:.2f}% |" for cell in cells
            )
        )
    fits = [
        max(d for d in range(5, 257) if total(d, parts_allowance, True) + term(d) < margin)
        for term in [lambda d, c=c: consolidation_inflow(d, c, WIDE_CAP) for c in reach]
        + [lambda d: observed]
    ]
    out += [
        "",
        f"The deepest depth below the margin: {fits[0]} (C = 192), {fits[1]} (C = 1,024),"
        f" {fits[2]} (observed).",
    ]
    print("\n".join(out))


if __name__ == "__main__":
    PA.require("deep_pin2.py", [{}, PA.CAPPED_ENV], [()])
    main()
