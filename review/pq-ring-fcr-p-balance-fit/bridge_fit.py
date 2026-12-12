"""
Compute the fit of `BridgeFits` in the mainnet rows of EthLib PR 69's reserve table.

The terms are those of EthLib PR 72 at its landed head 928210b00, merged into pq-ring in 801de960a.
Its Lean equals that of 43143d2d4 apart from comments.
`pinCallAllowance` is `max 1 (2·d − 3)` quorum reserves of the call's state, read against `anc`.
`BridgeFits` asks that the ledger bridge, plus each branch's `Run.pinEndReserve` (one quorum
reserve for each epoch end that the branch crosses, read against `fin`), plus `6 · pinUplift`,
is at most that allowance.
`python3 bridge_fit.py > bridge_fit.md` writes the committed output.
Every amount is an exact integer in Gwei, printed in ETH.
"""

from fractions import Fraction

GWEI = 10**9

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
# The free-seat row states no cap for its seats, so it has none.
ROWS = [
    ("Threshold", 12_582_912, 23_769_589_465_088, 0, 8192, 8192 - 2048),
    ("Quiet", 196_608, 18_737_679_801_632, 0, 32, 0),
    ("512 compounding", 196_608, 18_743_444_110_112, 3 * 512 * 32, 2048, 2048 - 32),
    ("Both orbits of 8,192 ETH", 196_608, 56_477_579_537_056, 0, 8192, 0),
    ("Free seat", 982_880, 18_854_770_479_672, 8192, None, None),
]

# The conditional separator of PQ-FORK's ledger-bridge entry, from a split S at epoch c.
# Eight validators drop from 2,048 ETH to 64 ETH at the end of c, and the update there admits them.
# Branch B weighs the admissions once, and branch A twice.
ADMIT_B = 8 * (2048 - 64)
ADMIT_A = 2 * ADMIT_B
assert (ADMIT_B, ADMIT_A, ADMIT_A + ADMIT_B) == (15872, 31744, 47616)
# At the end of c each of the eight has 2,048 ETH effective and 64 ETH actual.
# `fin` holds its due partial of 1,984 ETH, so `fall` charges its whole 2,048 ETH, three times.
# That sits inside the reserve of that one epoch end, once for each branch that crosses it.
SEPARATOR_FALL = 3 * 8 * 2048

PARTICIPATION = [Fraction(8, 10), Fraction(9, 10)]


def allowance_factor(depth):
    """Return the quorum reserves that `pinCallAllowance` pays for, as PR 72 codes it."""
    return max(1, 2 * depth - 3)


def end_counts(depth):
    """
    Yield the epoch ends that branch A and branch B can cross from the split.

    The call is at `c0 + d − 2` for a finalized epoch `c0`, and the split is at or after `c0`.
    Branch A crosses `epoch(call) − epoch(split)` ends; the counted state is at the call's epoch
    or the next, so B crosses as many or one more.
    The last pair is the maximum count.
    """
    for a in range(depth - 1):
        for b in (a, a + 1):
            yield a, b


def separator_terms(a, b):
    """
    Return the separator's bridge and its falls on A and on B, in ETH, for a split at c.

    A branch's ledger has one update fewer than its epoch ends (`PinBranchUpdates`).
    The admission at the end of c is its first update, so it needs two ends on that branch.
    The fall needs the branch to cross the end of c, its first end.
    """
    bridge = (ADMIT_A if a >= 2 else 0) + (ADMIT_B if b >= 2 else 0)
    return bridge, SEPARATOR_FALL * (a >= 1), SEPARATOR_FALL * (b >= 1)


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
    """Yield the terms and the slack of `BridgeFits` for each row, depth and count of ends."""
    for name, _core, reserve, *_ in ROWS:
        for depth in (4, 2):
            allowance = allowance_factor(depth) * reserve
            for a, b in end_counts(depth):
                spare = allowance - (a + b) * reserve
                bridge, fall_a, fall_b = separator_terms(a, b)
                extra = (bridge + fall_a + fall_b) * GWEI
                floor = allowance - extra
                yield [
                    name,
                    str(depth),
                    f"{a}, {b}",
                    eth(allowance),
                    eth((a + b) * reserve),
                    eth(spare),
                    f"{bridge:,}",
                    f"{fall_a:,}",
                    f"{fall_b:,}",
                    eth(spare - extra),
                    eth(floor),
                ]


# A hypothetical input, not a row as stated: one member of the row's 8,192 ETH orbits.
# It misses its source and target flags, at 246 Gwei per increment and the orbit factor C / K.
C, K = 1_056_356, 2048
FLAG_WEIGHTS = (15, 26)
DOWNWARD_BAND = GWEI // 4


def orbit_drops(effective, per_increment, epochs):
    """
    Return the effective balances in Gwei after each of `epochs` scaled penalties.

    Each flag's delta is scaled by `C / K` and floored, as `scaleOrbitDeltas` does, at the
    current effective balance; the balance starts at the effective balance.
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
    for name, core, reserve, turnover, cap, uplift in ROWS:
        for depth in (4, 2):
            margins = [(3 * p - 2) * core * GWEI for p in PARTICIPATION]
            assert all(m.denominator == 1 for m in margins)
            margins = [int(m) for m in margins]
            base = (core_charge(depth) + turnover) * GWEI
            coded = allowance_factor(depth) * reserve
            # The ruled restatement: the bridge's and both separator falls' maximum-count values.
            a, b = list(end_counts(depth))[-1]
            bridge, fall_a, fall_b = separator_terms(a, b)
            restated = coded + (bridge + fall_a + fall_b) * GWEI
            # One cohort member adds its cap seven times to the core charge.
            # It adds its uplift six times to the allowance.
            member = None if cap is None else (7 * cap + 6 * uplift) * GWEI
            row = [name, str(depth), *map(eth, margins), eth(base), eth(coded)]
            row += [eth(m - base - coded) for m in margins]
            row += [eth(restated)] + [eth(m - base - restated) for m in margins]
            row += ["n/a" if member is None else eth(m - base - restated - member) for m in margins]
            yield row


def main():
    """Print the output."""
    out = [
        "# `BridgeFits` on the mainnet rows of EthLib PR 69",
        "",
        "Output of `bridge_fit.py`: `python3 bridge_fit.py > bridge_fit.md` writes it again.",
        "Terms of EthLib PR 72 at its landed head 928210b00 (Lean as at 43143d2d4).",
        "Amounts are in ETH, exact to the Gwei.",
        "",
        "## The slack of `BridgeFits` in each steady row, by the epoch ends each branch crosses",
        "",
        "Each row is a steady state: every end reserve, read against `fin` with nothing queued,",
        "equals the row's reserve, and the call is at its epoch's last slot.",
        "At an earlier slot the allowance is smaller (PQ-FORK, the slot finding of task 319).",
        "The cohort is empty, so `6 · pinUplift` is 0, and nothing departs.",
        "`A, B` are the ends crossed; the last pair at each depth is the maximum count.",
        "Spare is the allowance less the end reserves: the slack with no bridge and no uplift.",
        "The separator columns are conditional: they hold only for a split at the separator's",
        "epoch c on a registry that has such a continuation, which no row is shown to have.",
        "Its falls sit inside the reserve of the end of c, above that end's steady reserve,",
        "on the assumption that its eight positions have no fall in the steady end.",
        "The last column is an upper bound on the slack: it charges only the bridge and falls.",
        "Participation is not an input of `BridgeFits`.",
        "",
    ]
    header = ["Row", "Depth", "A, B", "Allowance", "End reserves", "Spare"]
    header += ["Separator bridge", "Fall on A", "Fall on B", "Slack with separator"]
    table(out, header + ["Slack at most: other ends at 0"], fit_rows())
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
        "## The vote margin left by the pin reserve, coded and as restated",
        "",
        "The margin is `(3p − 2) · C0`; the base is `pinCoreCharge` with an empty cohort plus",
        "`pinTurnover`.",
        "Coded: `pinCallAllowance` at the maximum count, as PR 72 codes it.",
        "Restated: the ruled form, plus the separator's bridge (47,616 at depth 4, 0 at depth 2)",
        "and its falls on each branch that crosses the end of c, at their maximum-count values.",
        "Those are the separator's figures, not proved bounds, and `6 · upliftBound` is 0.",
        "The last two columns add one hypothetical cohort member: 7 · cap + 6 · uplift.",
        "A negative figure is a non-confirming row.",
        "",
    ]
    header = ["Row", "Depth", "Margin 80%", "Margin 90%", "Core charge + turnover"]
    header += ["Coded allowance", "Left 80%", "Left 90%", "Restated allowance"]
    header += ["Left 80%", "Left 90%", "Left 80%, one member", "Left 90%, one member"]
    table(out, header, margin_rows())
    print("\n".join(out).rstrip())


if __name__ == "__main__":
    main()
