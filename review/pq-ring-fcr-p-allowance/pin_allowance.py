"""
Compute the restated PQ pin allowance of pq-orbit-swarm task 319's follow-up on the rows of
EthLib PR 69's reserve table, against the vote margin.

`python3 pin_allowance.py > pin_allowance.md` writes the committed output.
Every amount is an exact integer in Gwei, printed in ETH.
The figures are maximum-count: every epoch end that a branch can cross is charged.
The rows are stress rows, not reachable witnesses.

The model of `quorumReserve` is written from its definition, apart from the code.
It reads a state at the last slot of its epoch, so `nP = 32`, as `atEpochEnd` does on mainnet.
The overlay columns add the trace's terms to the steady state; they are not a priced state.
Inputs, every row: mainnet, a full epoch of blocks, no queued deposits or consolidations, no carry,
inactivity scores 0, nobody slashed, everyone active in E − 1, E and E + 1.
"""

from fractions import Fraction
from math import isqrt

GWEI = 10**9
INC = GWEI
UPWARD_BAND = 5 * GWEI // 4
DOWNWARD_BAND = GWEI // 4
SLOTS = 32
# The orbit factor ⌈C / K⌉ of the rows of 1,062,500 validators.
ORBIT = 516


def per_increment(total):
    """`getBaseRewardPerIncrement` at a total in Gwei."""
    return INC * 64 // isqrt(total)


def group(count, effective, actual=None, cap=None, scale=1, attester=1):
    """A set of `count` equal validators; balances in ETH, the actual balance in Gwei."""
    actual = effective * GWEI if actual is None else actual
    return {
        "n": count,
        "eff": effective * GWEI,
        "act": actual,
        "cap": (cap or effective) * GWEI,
        "scale": scale,
        "att": attester,
    }


def quorum_reserve(groups, churn, core_joining, n_p=SLOTS):
    """`quorumReserve` from PQ: `2 · gain + 3 · loss`, at `nP = n_p` blocks counted."""
    stake = sum(g["n"] * g["eff"] for g in groups)
    rate = per_increment(stake)
    crossing = credit_max = falls = proposer = 0
    for g in groups:
        base = g["eff"] // INC * rate
        # The PQ flags weigh 56 of 64, scaled by the orbit factor.
        credit = base * g["scale"] * 56 // 64
        credit_max = max(credit_max, credit)
        if g["eff"] < g["cap"]:
            top = g["act"] + credit
            if g["eff"] + UPWARD_BAND < top:
                crossing += g["n"] * (top - g["eff"])
        elif UPWARD_BAND < credit:
            crossing += g["n"] * credit
        # The base penalty and the inactivity term at score 0.
        penalty = base * g["scale"] + g["eff"] * 4 // (4 * 16777216)
        low = min(g["act"], g["eff"]) - penalty
        if not g["eff"] <= low + DOWNWARD_BAND:
            falls += g["n"] * (g["eff"] - (low - low % INC))
        proposer += g["n"] * base * g["att"]
    whistleblower = stake // 4096
    transfers = churn + proposer + whistleblower
    # 16 pending deposits, 32 proposers; 16 withdrawals and 2 consolidation requests per payload.
    debited = 18 * n_p
    gain = core_joining + (
        (48 + debited) * UPWARD_BAND + debited * credit_max + crossing + transfers
    )
    mask = min(proposer, 8 * (8192 - 32) * GWEI)
    loss = falls + n_p * (INC + 2 * DOWNWARD_BAND) + mask
    return 2 * gain + 3 * loss


N = 1_062_500
# Name, groups, deposit churn, `coreJoining`, C0 and the call's turnover in ETH.
ROWS = [
    (
        "Threshold",
        [group(6144, 2048, 2049 * GWEI + GWEI // 4 + 1, 8192)],
        256 * GWEI,
        0,
        12_582_912,
        0,
    ),
    (
        "Quiet",
        [group(4096, 32, attester=ORBIT), group(6144, 32), group(N - 10240, 32)],
        128 * GWEI,
        0,
        196_608,
        0,
    ),
    # 512 orbit(E − 1) members entered core(E), which equals core(E + 1).
    # They displaced 512 members of core(E − 1) at 32 ETH, so the turnover is 3 · 512 · 32 ETH.
    (
        "512 compounding",
        [
            group(512, 32, cap=2048, scale=ORBIT, attester=ORBIT),
            group(3584, 32, attester=ORBIT),
            group(6144 - 512, 32),
            group(N - 10240 + 512, 32),
        ],
        128 * GWEI,
        0,
        196_608,
        3 * 512 * 32,
    ),
    (
        "Both orbits of 8,192 ETH",
        [group(4096, 8192, attester=ORBIT), group(6144, 32), group(N - 10240, 32)],
        256 * GWEI,
        0,
        196_608,
        0,
    ),
    ("Free seat", [group(6143, 160), group(1, 8192)], 128 * GWEI, 8192 * GWEI, 982_880, 8192),
]
EXPECTED = [
    23_769_589_465_088,
    18_737_679_801_632,
    18_743_444_110_112,
    56_477_579_537_056,
    18_854_770_479_672,
]

# Task 270's eight-validator trace: eight 1,984 ETH partials in `fin`'s queue, from 2,048 ETH.
TRACE_KEYS = 8
TRACE_AMOUNT = 1984 * GWEI
TRACE_BALANCE = 2048 * GWEI
# The trace's partials fall due in the call's epoch E, as an offset from E.
TRACE_DUE = 0
# The windows the Lean reads, as offsets from E.
# `quorumReserve` takes partials due by E; `pinPartialsDue`, so both new terms, those due by E + 1.
RESERVE_WINDOW = 0
TERMS_WINDOW = 1


def core_charge(depth):
    """`pinCoreCharge config preset depth 0` on mainnet, in ETH."""
    return 5 * (8192 + 512 * depth) + 7 * (2 * 8192 + depth * (2048 + 1024))


def allowance(reserve, depth, overlay):
    """
    `pinCallAllowance` in Gwei, with the eight-validator trace's partials queued or not.

    With the trace this is the steady state plus the trace's additive terms,
    not a reachable state priced end to end.
    """
    ends = max(1, 2 * depth - 3)
    bridge = separator = 0
    if overlay and TRACE_DUE <= RESERVE_WINDOW:
        # The reserve's fall for the eight, as ruled: 64 ETH at depth 4, 2,048 ETH at depth 2.
        # It is added, not recomputed; penalties and rounding are not modelled.
        reserve += 3 * TRACE_KEYS * (64 if depth >= 3 else 2048) * GWEI
    if overlay and TRACE_DUE <= TERMS_WINDOW:
        # `pinBridgeBound` is three times the amounts due.
        # `pinSeparatorTerm` is six times their validators' effective balances at `fin`.
        bridge = 3 * TRACE_KEYS * TRACE_AMOUNT
        separator = 6 * TRACE_KEYS * TRACE_BALANCE
    return ends * reserve + bridge + separator


def eth(gwei):
    """An amount in Gwei as ETH with nine decimals."""
    sign = "−" if gwei < 0 else ""
    whole, frac = divmod(abs(int(gwei)), GWEI)
    return f"{sign}{whole:,}.{frac:09d}"


def main():
    """Print the table."""
    assert core_charge(4) == 251_904 and core_charge(2) == 203_776
    out = [
        "# The restated PQ pin allowance on the mainnet rows of EthLib PR 69",
        "",
        "Output of `pin_allowance.py`. Amounts are in ETH, exact to the Gwei, maximum-count.",
        "The pin reserve is the allowance, the core charge at an empty cohort and the turnover.",
        "The slack is the vote margin `(3p − 2) · C0` less the pin reserve.",
        "Nothing is queued in the steady rows, so the bridge and separator terms are 0.",
        "The overlay queues the eight-validator trace: 1,984 ETH each in `fin`'s queue, due in E.",
        "The overlay columns are the steady state plus the trace's additive terms,"
        " not a reachable state priced end to end.",
        "`quorumReserve` reads partials due by E; the bridge and separator terms read those due"
        " by E + 1, as the Lean does.",
        "",
        "| Row | Depth | Quorum reserve, full epoch | Allowance | Core charge + turnover |"
        " Slack 80% | Slack 90% | Overlay slack 80% | Overlay slack 90% |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for (name, groups, churn, joining, core, turnover), expected in zip(
        ROWS, EXPECTED, strict=True
    ):
        reserve = quorum_reserve(groups, churn, joining)
        assert reserve == expected, name
        for depth in (4, 2):
            fixed = (core_charge(depth) + turnover) * GWEI
            cells = []
            for overlay in (False, True):
                pin = allowance(reserve, depth, overlay) + fixed
                for share in (Fraction(8, 10), Fraction(9, 10)):
                    cells.append(eth((3 * share - 2) * core * GWEI - pin))
            out.append(
                f"| {name} | {depth} | {eth(reserve)} | "
                f"{eth(allowance(reserve, depth, False))} | {eth(fixed)} | "
                + " | ".join(cells)
                + " |"
            )
    print("\n".join(out))


if __name__ == "__main__":
    main()
