"""Compute the fit of `BridgeFits` in the mainnet rows of EthLib PR 69's reserve table."""

# `BridgeFits` is EthLib PR 72's, landed at 928210b00 (Lean as at 43143d2d4).
# It asks that a sum is at most `pinCallAllowance`.
# The sum is the ledger bridge, plus each branch's `Run.pinEndReserve`, plus `6 · pinUplift`.
# A branch's `Run.pinEndReserve` is one quorum reserve for each epoch end that the branch crosses.
# Each of those reserves is read against `fin`.
# The allowance is the form that the integrator ruled on task 319, as EthLib PR 77 codes it.
# PR 77 landed at 6e3917bd3, and its pin Lean equals that of 57bf85636.
# The allowance's first term is `(2·d − 3)` quorum reserves of the call's state at a full epoch.
# Those reserves are read against `fin`.
# The allowance also includes `pinBridgeBound` and `pinSeparatorTerm` read at `fin`.
# It also includes `6 · pinCohort`.
# In a steady row with the call at its epoch's last slot it equals PR 72's coded allowance.
# `python3 bridge_fit.py > bridge_fit.md` writes the committed output.
# Every amount is an exact integer in Gwei, printed in ETH.

import os
import sys
from fractions import Fraction

GWEI = 10**9

# This tool is historical: it prices the former 8,192 ETH cap at sizes 6,144 and 2,048 only.
# Its own constants are at those values, so it rejects other parameters rather than print a hybrid.
HISTORICAL = {"PIN_CAP": "8192", "PIN_CORE": "6144", "PIN_ORBIT": "2048"}
if any(os.environ.get(name, value) != value for name, value in HISTORICAL.items()):
    sys.exit("bridge_fit.py is historical: run it without PIN_CAP, PIN_CORE and PIN_ORBIT")

# `MAX_EFFECTIVE_BALANCE_PQ` on mainnet, in ETH: the opening bank of each branch.
CAP_PQ = 8192
# `pinCoreChurn_mainnet`: the core entry churn per epoch, in ETH.
CORE_CHURN = 512
# `pinExitEnvelope`: an exit churn of 2,048 ETH and a consolidation churn of 1,024 ETH per epoch.
ENVELOPE_PER_EPOCH = 2048 + 1024


def exit_envelope(depth):
    """Return `pinExitEnvelope config preset depth` on mainnet, in ETH."""
    return depth * ENVELOPE_PER_EPOCH + 2 * CAP_PQ


def core_charge(depth, cohort=0):
    """Return `pinCoreCharge config preset depth cohort` on mainnet, in ETH."""
    return 5 * (CAP_PQ + depth * CORE_CHURN) + 7 * (exit_envelope(depth) + cohort)


# The kernel checks `pinCoreCharge_mainnet_four` and `pinCoreCharge_mainnet_stress` give these.
assert core_charge(4) == 251904
assert core_charge(0) == 155648

# The rows of PQ-FORK's reserve table, which EthLib PR 69 computed.
# The reserve is `quorumReserve` at the last slot of an epoch, in Gwei.
# C0, the core's stake, and the call's turnover are in ETH, as PQ-FORK's slack table reads them.
# The 512-compounding row's turnover is 3 · 512 · 32 ETH: its entrants displaced 512 members.
# The last two fields describe one hypothetical cohort member: its cap and its uplift, in ETH.
# Under the ruled allowance `6 · pinCohort` charges its cap; `BridgeFits` charges its uplift.
# The free-seat row states no cap for its seats, so it has none.
ROWS = [
    ("Threshold", 12_582_912, 23_769_589_465_088, 0, 8192, 8192 - 2048),
    ("Quiet", 196_608, 18_737_679_801_632, 0, 32, 0),
    ("512 compounding", 196_608, 18_743_444_110_112, 3 * 512 * 32, 2048, 2048 - 32),
    ("Both orbits of 8,192 ETH", 196_608, 56_477_579_537_056, 0, 8192, 0),
    ("Free seat", 982_880, 18_854_770_479_672, 8192, None, None),
]

# The eight-validator trace of task 270, the conditional separator, from a split S at epoch c.
# Each validator has 2,048 ETH effective at `fin` and a partial of 1,984 ETH due in `fin`'s queue.
# A block of c pays the partials, and the update at the end of c admits the eight at 64 ETH.
TRACE_KEYS = 8
TRACE_DUE = 1984
TRACE_BALANCE = 2048
TRACE_AFTER = TRACE_BALANCE - TRACE_DUE
# Branch B weighs the admissions once, and branch A twice.
ADMIT_B = TRACE_KEYS * (TRACE_BALANCE - TRACE_AFTER)
ADMIT_A = 2 * ADMIT_B
assert (ADMIT_B, ADMIT_A, ADMIT_A + ADMIT_B) == (15872, 31744, 47616)
# `pinBridgeBound`: three times the amounts due at `fin`.
BRIDGE_BOUND = 3 * TRACE_KEYS * TRACE_DUE
# `pinSeparatorTerm`: six times the whole balance at `fin` of each validator with a partial due.
# The integrator ruled this form until task 324 proves the per-key decomposition.
SEPARATOR_TERM = 6 * TRACE_KEYS * TRACE_BALANCE
assert (BRIDGE_BOUND, SEPARATOR_TERM) == (47616, 98304)


def trace_reserve(after_c):
    """
    Return what the eight validators add to `quorumReserve` at a state of the trace, in ETH.

    Every reserve reads the partials due in `fin`'s queue.
    So `fall` charges the whole effective balance, three times in the loss.
    In epoch c that is 2,048 ETH each; after the end of c it is 64 ETH each.
    """
    return 3 * TRACE_KEYS * (TRACE_AFTER if after_c else TRACE_BALANCE)


def overlay_ends(count):
    """Return what the trace adds to the end reserves of a branch that crosses `count` ends."""
    if count == 0:
        return 0
    return trace_reserve(False) + (count - 1) * trace_reserve(True)


PARTICIPATION = [Fraction(8, 10), Fraction(9, 10)]


def allowance_factor(depth):
    """Return the quorum reserves that `pinCallAllowance` pays for, as PR 72 codes it."""
    return max(1, 2 * depth - 3)


def end_counts(depth):
    """
    Yield the epoch ends that branch A and branch B can cross from the split.

    The call is at `c0 + d − 2` for a finalized epoch `c0`, and the split is at or after `c0`.
    Branch A crosses `epoch(call) − epoch(split)` ends.
    The counted state is at the call's epoch or the next, so B crosses as many or one more.
    The last pair is the maximum count.
    """
    for a in range(depth - 1):
        for b in (a, a + 1):
            yield a, b


def trace_bridge(a, b):
    """
    Return the trace's bridge in ETH for a split at c, with `a` and `b` ends on A and B.

    A branch's ledger has one update fewer than its ends (`PinBranchUpdates`).
    The admission at the end of c is its first update, so it needs two ends on that branch.
    """
    return (ADMIT_A if a >= 2 else 0) + (ADMIT_B if b >= 2 else 0)


def ruled_allowance(reserve, depth, overlay, after_c):
    """
    Return the ruled `pinCallAllowance` in Gwei, as EthLib PR 77 codes it.

    The call's reserve is read at a full epoch, against `fin`, at the row's own state.
    In the trace the call's state holds the eight validators, after the end of c or in c.
    The cohort is empty, so `6 · pinCohort` is 0.
    """
    if not overlay:
        return allowance_factor(depth) * reserve
    call = reserve + trace_reserve(after_c) * GWEI
    return allowance_factor(depth) * call + (BRIDGE_BOUND + SEPARATOR_TERM) * GWEI


def eth(gwei):
    """Print an amount in Gwei as ETH with nine decimals."""
    sign = "−" if gwei < 0 else ""
    whole, frac = divmod(abs(gwei), GWEI)
    return f"{sign}{whole:,}.{frac:09d}"


def table(lines, header, rows):
    """Append a Markdown table with a header and right-aligned figures."""
    lines.append("| " + " | ".join(header) + " |")
    lines.append("|---" + "|---:" * (len(header) - 1) + "|")
    lines.extend("| " + " | ".join(row) + " |" for row in rows)
    lines.append("")


def fit_rows():
    """Yield the terms and the slack of `BridgeFits` for each row, depth, case and count of ends."""
    for name, _core, reserve, *_ in ROWS:
        for depth in (4, 2):
            for overlay in (False, True):
                for a, b in end_counts(depth):
                    allowance = ruled_allowance(reserve, depth, overlay, a >= 1)
                    ends = (a + b) * reserve
                    bridge = 0
                    if overlay:
                        ends += (overlay_ends(a) + overlay_ends(b)) * GWEI
                        bridge = trace_bridge(a, b) * GWEI
                    yield [
                        name,
                        str(depth),
                        "trace" if overlay else "steady",
                        f"{a}, {b}",
                        eth(allowance),
                        eth(ends),
                        eth(bridge),
                        eth(allowance - ends - bridge),
                    ]


# A hypothetical input, not a row as stated: one member of the row's 8,192 ETH orbits.
# It misses its source and target flags, at 246 Gwei per increment and the orbit factor C / K.
C, K = 1_056_356, 2048
FLAG_WEIGHTS = (15, 26)
DOWNWARD_BAND = GWEI // 4


def orbit_drops(effective, per_increment, epochs):
    """
    Return the effective balances in Gwei after each of `epochs` scaled penalties.

    Each flag's delta is scaled by `C / K` and floored, as `scaleOrbitDeltas` does.
    It is computed at the current effective balance.
    The balance starts at the effective balance.
    """
    balance = eb = effective * GWEI
    out = []
    for _ in range(epochs):
        base = eb // GWEI * per_increment
        balance -= sum(base * weight // 64 * C // K for weight in FLAG_WEIGHTS)
        if balance + DOWNWARD_BAND < eb:
            eb = balance - balance % GWEI
        out.append(eb)
    return out


def margin_rows():
    """Yield the vote margin that each pin reserve leaves, for each row and depth."""
    for name, core, reserve, turnover, cap, _uplift in ROWS:
        for depth in (4, 2):
            margins = [(3 * p - 2) * core * GWEI for p in PARTICIPATION]
            assert all(m.denominator == 1 for m in margins)
            margins = [int(m) for m in margins]
            base = (core_charge(depth) + turnover) * GWEI
            steady = ruled_allowance(reserve, depth, False, True)
            # At the maximum count the call is after the end of c only from depth 3.
            trace = ruled_allowance(reserve, depth, True, depth >= 3)
            # One cohort member adds its cap seven times to the core charge.
            # It adds it six times to the allowance, through `6 · pinCohort`.
            member = None if cap is None else 13 * cap * GWEI
            row = [name, str(depth), *map(eth, margins), eth(base), eth(steady)]
            row += [eth(m - base - steady) for m in margins]
            row += [eth(trace)] + [eth(m - base - trace) for m in margins]
            row += ["n/a" if member is None else eth(m - base - steady - member) for m in margins]
            yield row


def check_trace():
    """Check the integrator's accounting of the trace at depth 4, at the maximum count."""
    reserve = ROWS[0][2]
    rise = ruled_allowance(reserve, 4, True, True) - ruled_allowance(reserve, 4, False, True)
    ends = overlay_ends(2) + overlay_ends(3) + trace_bridge(2, 3)
    assert (rise, ends) == (153600 * GWEI, 150528), (rise, ends)


def main():
    """Print the output."""
    check_trace()
    out = [
        "# `BridgeFits` on the mainnet rows of EthLib PR 69",
        "",
        "Output of `bridge_fit.py`: `python3 bridge_fit.py > bridge_fit.md` writes it again.",
        "`BridgeFits` of EthLib PR 72 (landed head 928210b00), against the ruled allowance as",
        "EthLib PR 77 codes it (landed at 6e3917bd3).",
        "Amounts are in ETH, exact to the Gwei.",
        "",
        "## The slack of `BridgeFits`, by the epoch ends each branch crosses",
        "",
        "Steady: each row as stated; every end reserve and the call's full-epoch reserve, read",
        "against `fin` with nothing queued, equal the row's reserve, and the cohort is empty.",
        "Trace: the same row with the eight-validator trace of task 270 queued at `fin`, a split",
        "at its epoch c; conditional, since no row is shown to reach it.",
        "Its terms are added to the steady state; it is not a state priced end to end.",
        "Every reserve then reads the eight at their own state: 3 · 8 · 2,048 in epoch c and",
        "3 · 8 · 64 after its end, for the call's reserve and each branch's end reserves alike.",
        "The allowance adds `pinBridgeBound` (47,616) and `pinSeparatorTerm` (6 · 8 · 2,048).",
        "`A, B` are the ends crossed; the last pair at each depth is the maximum count.",
        "Participation is not an input of `BridgeFits`.",
        "",
    ]
    header = ["Row", "Depth", "Case", "A, B", "Allowance", "End reserves", "Bridge", "Slack"]
    table(out, header, fit_rows())
    out += [
        "## A hypothetical input: one 8,192 ETH orbit member that misses its flags",
        "",
        "Not a row as stated.",
        "Branch A's ledger has one update at the maximum count, so A can price an admission",
        "after one penalty only; B's second update can see a second penalty only if the member",
        "is in both orbits, which the row's disjoint adjacent orbits do not give.",
        "",
    ]
    drops = orbit_drops(8192, 246, 2)
    first, second = (8192 * GWEI - eb for eb in drops)
    hypo = [
        ["Effective after one penalty", eth(drops[0])],
        ["Effective after two penalties", eth(drops[1])],
        ["Admission contribution, A at update 1 and B at update 2", eth(2 * first + second)],
        ["Admission contribution, both at update 1", eth(3 * first)],
    ]
    table(out, ["Quantity", "ETH"], hypo)
    out += [
        "## The vote margin left by the pin reserve",
        "",
        "The margin is `(3p − 2) · C0`; the base is `pinCoreCharge` with an empty cohort plus",
        "`pinTurnover`; the allowance is the ruled one at the maximum count.",
        "Trace: the allowance with the trace queued at `fin`; the call is after the end of c at",
        "depth 4 and in c at depth 2.",
        "The last two columns add one hypothetical steady cohort member: 13 · cap.",
        "A negative figure is a non-confirming row.",
        "",
    ]
    header = ["Row", "Depth", "Margin 80%", "Margin 90%", "Core charge + turnover"]
    header += ["Allowance", "Left 80%", "Left 90%", "Allowance, trace"]
    header += ["Left 80%, trace", "Left 90%, trace", "Left 80%, one member"]
    table(out, header + ["Left 90%, one member"], margin_rows())
    print("\n".join(out).rstrip())


if __name__ == "__main__":
    main()
