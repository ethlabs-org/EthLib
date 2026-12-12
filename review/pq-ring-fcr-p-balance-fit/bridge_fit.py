"""
Compute the fit of `BridgeFits` in the mainnet rows of EthLib PR 69's reserve table.

The statement is pq-orbit-swarm task 319's: `pinCallAllowance = (2·pinDepth − 3) · quorumReserve`.
`BridgeFits` asks that the ledger bridge, both branches' reserves at their epoch ends, and six
times the cohort's cap uplift are at most that allowance.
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


def core_charge(depth):
    """Return `pinCoreCharge config preset depth 0` on mainnet, in ETH."""
    return 5 * (CAP_PQ + depth * CORE_CHURN) + 7 * exit_envelope(depth)


# The kernel checks `pinCoreCharge_mainnet_four` and `pinCoreCharge_mainnet_stress` give these.
assert core_charge(4) == 251904
assert core_charge(0) == 155648

# The rows of PQ-FORK's reserve table, which EthLib PR 69 computed.
# The reserve is `quorumReserve` at the call's state, in Gwei.
# C0, the core's stake, and the call's turnover, as task 319's ruling reads it, are in ETH.
# The last field is a validator's cap above its effective balance, the uplift of one cohort member.
ROWS = [
    ("Threshold", 12_582_912, 23_769_589_465_088, 0, "6,144 (cap 8,192, effective 2,048)"),
    ("Quiet", 196_608, 18_737_679_801_632, 0, "0 (cap 32, effective 32)"),
    ("512 compounding", 196_608, 18_743_444_110_112, 0, "2,016 (cap 2,048, effective 32)"),
    ("Both orbits of 8,192 ETH", 196_608, 56_477_579_537_056, 0, "0 (cap = effective)"),
    ("Free seat", 982_880, 18_854_770_479_672, 8192, "cap − 160 (the row states no cap)"),
]

# The separator of PQ-FORK's ledger-bridge entry admits eight validators.
# Each is priced at 2,048 ETH at `pinPrice` and at 64 ETH at its update's input.
# Branch B weighs the admissions once, and branch A twice.
SEPARATOR_B = 8 * (2048 - 64)
SEPARATOR_A = 2 * SEPARATOR_B
assert (SEPARATOR_B, SEPARATOR_A, SEPARATOR_A + SEPARATOR_B) == (15872, 31744, 47616)

PARTICIPATION = [Fraction(8, 10), Fraction(9, 10)]

# In the rows as stated, a validator outside the core can be admitted after the split.
# Each entry is the row's base reward per increment in Gwei and that validator's effective balance.
# In the threshold and free-seat rows every validator is in the core by E + 1.
CANDIDATES = {
    "Threshold": None,
    "Quiet": (347, 32),
    "512 compounding": (347, 32),
    "Both orbits of 8,192 ETH": (246, 8192),
    "Free seat": None,
}
# The orbit factor `C / K` of the rows of 1,062,500 validators.
C, K = 1_056_356, 2048
# The PQ weights of the source and target flags, out of 64.
FLAG_WEIGHTS = (15, 26)
DOWNWARD_BAND = GWEI // 4


def orbit_penalty(per_increment, effective):
    """
    Return an orbit member's penalty in Gwei for missing its source and target flags in one epoch.

    Each flag's delta is scaled by `C / K` and floored, as `scaleOrbitDeltas` does.
    The inactivity scores are 0 in every row.
    """
    base = effective * per_increment
    return sum(base * weight // 64 * C // K for weight in FLAG_WEIGHTS)


def effective_after(effective, penalty, epochs):
    """
    Return the effective balance in Gwei after `epochs` epoch ends that each take `penalty`.

    The balance starts at the effective balance.
    The hysteresis lowers the effective balance only when the balance is a band below it.
    """
    balance = eb = effective * GWEI
    for _ in range(epochs):
        balance -= penalty
        if balance + DOWNWARD_BAND < eb:
            eb = balance - balance % GWEI
    return eb


def stated_bridge(name):
    """
    Return the bridge of a row as stated at depth 4, and the penalty per epoch, in Gwei.

    An orbit member misses its flags in each epoch after the split.
    Both branches admit it at the update that ends branch A, after two epoch ends.
    Its price at the split is its effective balance there, and at the update's input it is lower.
    Branch A weighs it twice and B once.
    A branch's entry budget of 8,192 + 4 · 512 ETH admits one such validator of 8,192 ETH.
    That needs a core entry bank that covers it.
    """
    row = CANDIDATES[name]
    if row is None:
        return 0, 0
    per_increment, effective = row
    penalty = orbit_penalty(per_increment, effective)
    drop = effective * GWEI - effective_after(effective, penalty, 2)
    return 3 * drop, penalty


def allowance_factor(depth):
    """Return the epoch ends that `pinCallAllowance` pays for, as PR 72 codes it."""
    return max(1, 2 * depth - 3)


def ends(depth):
    """
    Return the most epoch ends that branch A and branch B cross from the split.

    Branch A ends at the call's state and B at the counted state.
    The split is at or after the finalized state's epoch `c`, and the call is at `c + d − 2`.
    The counted state is at most one epoch after the call's.
    """
    return max(0, depth - 2), max(0, depth - 1)


def eth(gwei):
    """Print an amount in Gwei as ETH with nine decimals."""
    sign = "−" if gwei < 0 else ""
    whole, frac = divmod(abs(gwei), GWEI)
    return f"{sign}{whole:,}.{frac:09d}"


def bridge_cases(name, depth):
    """Return each case of the bridge in Gwei, with the epoch ends that branch B crosses."""
    a_ends, b_ends = ends(depth)
    if depth <= 2:
        # Both branches' ledgers end in the split's epoch, so no core update falls in them.
        return [("no core update in either branch", 0, b_ends)]
    both = (SEPARATOR_A + SEPARATOR_B) * GWEI
    return [
        ("row as stated", stated_bridge(name)[0], b_ends),
        ("separator on branch B only", SEPARATOR_B * GWEI, b_ends),
        ("separator on both branches, B one epoch past the call", both, b_ends),
        ("separator on both branches, counted state = call's state", both, a_ends),
    ]


def table(lines, header, rows):
    """Append a Markdown table with a header and right-aligned figures."""
    lines.append("| " + " | ".join(header) + " |")
    lines.append("|---" + "|---:" * (len(header) - 1) + "|")
    lines.extend("| " + " | ".join(row) + " |" for row in rows)
    lines.append("")


def fit_rows():
    """Yield the terms and the slack of `BridgeFits` for each row, depth and case."""
    for name, _core, reserve, _turnover, _uplift in ROWS:
        for depth in (4, 2):
            a_ends, _ = ends(depth)
            allowance = allowance_factor(depth) * reserve
            for label, bridge, b_ends in bridge_cases(name, depth):
                slack = allowance - (bridge + (a_ends + b_ends) * reserve)
                yield [
                    f"{name} ({label})",
                    str(depth),
                    eth(allowance),
                    f"{a_ends} × = {eth(a_ends * reserve)}",
                    f"{b_ends} × = {eth(b_ends * reserve)}",
                    eth(bridge),
                    "0",
                    eth(slack),
                    eth(slack),
                ]


def penalty_rows():
    """Yield the penalty of an orbit member of each row and the bridge it gives."""
    for name, *_ in ROWS:
        row = CANDIDATES[name]
        if row is None:
            yield [name, "no validator outside the core", "", eth(0)]
            continue
        bridge, penalty = stated_bridge(name)
        yield [name, eth(penalty), eth(effective_after(row[1], penalty, 2)), eth(bridge)]


def margin_rows():
    """Yield the vote margin that the pin reserve leaves in each row, at each depth."""
    separator = (SEPARATOR_A + SEPARATOR_B) * GWEI
    for name, core, reserve, turnover, _uplift in ROWS:
        for depth in (4, 2):
            margins = [(3 * p - 2) * core * GWEI for p in PARTICIPATION]
            assert all(m.denominator == 1 for m in margins)
            margins = [int(m) for m in margins]
            pin = allowance_factor(depth) * reserve + (core_charge(depth) + turnover) * GWEI
            left = [m - pin for m in margins]
            paid = [x - separator for x in left] if depth > 2 else left
            yield [name, str(depth), *map(eth, margins), eth(pin), *map(eth, left + paid)]


def main():
    """Print the output."""
    out = [
        "# `BridgeFits` on the mainnet rows of EthLib PR 69",
        "",
        "Output of `bridge_fit.py`: `python3 bridge_fit.py > bridge_fit.md` writes it again.",
        "Amounts are in ETH, exact to the Gwei.",
        "A negative slack is a shortfall, where `BridgeFits` is false.",
        "",
        "## Terms by row and depth",
        "",
        "Each row is a steady state: the quorum reserve at every epoch end equals the call's.",
        "Nothing exits in the window, so the cohort is empty and `6 · pinUplift` is 0.",
        "In the rows as stated nothing is queued and nothing departs.",
        "The bridge is then the price drop of an admitted orbit member that missed its flags.",
        "Participation does not enter `BridgeFits`, so the slack is the same at 80% and 90%.",
        "",
    ]
    header = ["Row", "Depth", "Allowance", "Branch A", "Branch B", "Bridge", "6 · uplift"]
    table(out, header + ["Slack at 80%", "Slack at 90%"], fit_rows())
    out += ["## The rows as stated: an orbit member's penalty and the bridge it gives", ""]
    header = ["Row", "Penalty per orbit epoch", "Effective after 2 epoch ends", "Bridge at depth 4"]
    table(out, header, penalty_rows())
    out += [
        "## The uplift of one cohort member",
        "",
        "`pinUplift` charges each cohort member its cap above its effective balance at the split.",
        "It is 0 in the rows as stated; this is the cost of one member, in ETH.",
        "",
    ]
    uplifts = []
    for name, *_, uplift in ROWS:
        first = uplift.split(" ")[0].replace(",", "")
        six = f"{6 * int(first):,}" if first.isdigit() else "6 × (cap − 160)"
        uplifts.append([name, uplift, six])
    table(out, ["Row", "Uplift", "Times six"], uplifts)
    out += [
        "## For sizing only: the vote margin that the pin reserve leaves",
        "",
        "Not part of `BridgeFits`.",
        "The margin is `(3p − 2) · C0`.",
        "Within depth 4 the pin reserve is `pinCallAllowance + pinCoreCharge + pinTurnover`.",
        "The last two columns also pay the separator's 47,616 ETH from the margin at depth 4.",
        "",
    ]
    header = ["Row", "Depth", "Margin 80%", "Margin 90%", "Pin reserve", "Left 80%", "Left 90%"]
    table(out, header + ["Left 80%, bridge paid", "Left 90%, bridge paid"], margin_rows())
    print("\n".join(out).rstrip())


if __name__ == "__main__":
    main()
