"""Compute the restated PQ pin allowance of pq-orbit-swarm task 319's follow-up."""

# It is computed on the rows of EthLib PR 69's reserve table, against the vote margin.
#
# `python3 pin_allowance.py > pin_allowance.md` writes the committed output.
# The capped ring of pq-orbit c49bb00df:
# `PIN_CAP=2048 PIN_CORE=7168 PIN_ORBIT=1024 python3 pin_allowance.py > pin_allowance_electra.md`.
# `python3 pin_allowance.py block-bound > block_bound.md` writes pq-orbit-swarm task 327's pricing.
# That pricing is of the per-block whistleblower bound.
# Every amount is an exact integer in Gwei, printed in ETH.
# The figures are maximum-count: every epoch end that a branch can cross is charged.
# The rows are stress rows, not reachable witnesses.
#
# The model of `quorumReserve` is written from its definition, apart from the code.
# It reads a state at the last slot of its epoch, so `nP = 32`, as `atEpochEnd` does on mainnet.
# The overlay columns add the trace's terms to the steady state; they are not a priced state.
# Inputs, every row:
# - mainnet, a full epoch of blocks, no queued deposits or consolidations, no carry;
# - inactivity scores 0, nobody slashed, everyone active in E − 1, E and E + 1.

import os
import sys
from fractions import Fraction
from math import isqrt

GWEI = 10**9
INC = GWEI
UPWARD_BAND = 5 * GWEI // 4
DOWNWARD_BAND = GWEI // 4
SLOTS = 32
# The published `PIN_` environments, matched exactly on the raw variables.
# No `PIN_` variable gives the historical tables; this one gives the capped `_electra` tables.
CAPPED_ENV = {"PIN_CAP": "2048", "PIN_CORE": "7168", "PIN_ORBIT": "1024"}
PINS = {name: value for name, value in os.environ.items() if name.startswith("PIN_")}


def require(script, environments, arguments):
    """Exit with an error, before any output, unless the environment and arguments are published."""
    if PINS not in environments:
        sys.exit(f"{script}: unpublished PIN_ environment {PINS}")
    if tuple(sys.argv[1:]) not in arguments:
        sys.exit(f"{script}: unpublished arguments {sys.argv[1:]}")


# Every reader of this file accepts at most these two environments.
if PINS not in ({}, CAPPED_ENV):
    sys.exit(f"unpublished PIN_ environment {PINS}: use none or {CAPPED_ENV}")
# The core and orbit sizes of the rows, `CORE_SIZE` and `ORBIT_SIZE`.
# They are 6,144 and 2,048 until pq-orbit fb56b74f1, and 7,168 and 1,024 since.
CORE = int(PINS.get("PIN_CORE", 6144))
SEATS = int(PINS.get("PIN_ORBIT", 2048))
# The rows' registry of 1,062,500 validators.
N = 1_062_500
# The orbit factor ⌈C / K⌉ of those rows: 516 at the sizes before fb56b74f1.
ORBIT = -(-(N - CORE) // SEATS)
# The largest effective balance on mainnet, in ETH: 8,192 before pq-orbit c49bb00df, 2,048 since.
CAP = int(PINS.get("PIN_CAP", 8192))
# The exit and consolidation churn per epoch at the largest PQ total, every seat at the cap.
EXIT_CHURN = (CORE + SEATS) * CAP // 32768
CONSOLIDATION_CHURN = (CORE + SEATS) * CAP // 65536
# The active stake of the free seat in the full registry, in millions of ETH, for labels.
ACTIVE = f"{((CORE - 1) * 160 + CAP + (N - CORE) * 32) / 10**6:.1f}M"


def per_increment(total):
    """`getBaseRewardPerIncrement` at a total in Gwei."""
    return INC * 64 // isqrt(total)


def group(count, effective, actual=None, cap=None, scale=1, attester=1, pin=None):
    """
    A set of `count` equal validators; balances in ETH, the actual balance in Gwei.

    `pin` is the orbit scale of the pin-only end reserve of pq-orbit-swarm task 324's option (i).
    It scales every member of the end's previous orbit; it defaults to `scale`.
    """
    actual = effective * GWEI if actual is None else actual
    return {
        "n": count,
        "eff": effective * GWEI,
        "act": actual,
        "cap": (cap or effective) * GWEI,
        "scale": scale,
        "att": attester,
        "pin": scale if pin is None else pin,
    }


def quorum_reserve(groups, churn, core_joining, n_p=SLOTS):
    """`quorumReserve` from PQ: `2 · gain + 3 · loss`, at `nP = n_p` blocks counted."""
    gain, loss = gain_loss(groups, churn, core_joining, n_p)
    return 2 * gain + 3 * loss


# The PQ slashing caps of pq-orbit-swarm task 327, mainnet.
WHISTLEBLOWER_REWARD_QUOTIENT = 4096
MAX_EFFECTIVE_BALANCE_PQ = CAP * GWEI
MAX_PROPOSER_SLASHINGS = 16
MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK = 128
# An attester slashing slashes only keys in both of its attestations, so each costs two signatures.
SLASHED_PER_BLOCK = MAX_PROPOSER_SLASHINGS + MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK // 2


def block_whistleblower(n_p, slashed=SLASHED_PER_BLOCK):
    """The per-block bound on `n_p` PQ blocks' whistleblower and proposer shares, in Gwei."""
    return n_p * slashed * (MAX_EFFECTIVE_BALANCE_PQ // WHISTLEBLOWER_REWARD_QUOTIENT)


def gain_loss(
    groups,
    churn,
    core_joining,
    n_p=SLOTS,
    pin=False,
    block=None,
    cap=None,
    joining=0,
    parts=None,
    pending=(),
):
    """
    The `gain` and `loss` of `quorumReserve` from PQ, at `nP = n_p` blocks counted.

    `pin` reads the pin-only orbit scale.
    `block`, if set, is the number of keys a PQ block can slash.
    The whistleblower term is then the smaller of the stake and per-block bounds.
    `cap`, if set, caps a block's whistleblower reward in Gwei, the same way.
    `joining` is `joiningStake` in Gwei: the keys active at E + 1 and not at E.
    `parts`, if a dict, receives the terms of `gain` and `loss`.
    `pending` lists the effective balances, in Gwei, of risers not yet active.
    From task 324's accepted change, the pin-only credit maximum also reads them, at orbit scale 1.
    """
    stake = sum(g["n"] * g["eff"] for g in groups)
    rate = per_increment(stake)
    crossing = credit_max = falls = proposer = 0
    for g in groups:
        base = g["eff"] // INC * rate
        scale = g["pin"] if pin else g["scale"]
        # The PQ flags weigh 56 of 64, scaled by the orbit factor.
        credit = base * scale * 56 // 64
        credit_max = max(credit_max, credit)
        if g["eff"] < g["cap"]:
            top = g["act"] + credit
            if g["eff"] + UPWARD_BAND < top:
                crossing += g["n"] * (top - g["eff"])
        elif UPWARD_BAND < credit:
            crossing += g["n"] * credit
        # The base penalty and the inactivity term at score 0.
        penalty = base * scale + g["eff"] * 4 // (4 * 16777216)
        low = min(g["act"], g["eff"]) - penalty
        if not g["eff"] <= low + DOWNWARD_BAND:
            falls += g["n"] * (g["eff"] - (low - low % INC))
        proposer += g["n"] * base * g["att"]
    if pin:
        # A pending riser is in no previous orbit, so its scale is 1.
        for eff in pending:
            credit_max = max(credit_max, eff // INC * rate * 56 // 64)
    whistleblower = stake // WHISTLEBLOWER_REWARD_QUOTIENT
    if block is not None:
        whistleblower = min(whistleblower, block_whistleblower(n_p, block))
    if cap is not None:
        whistleblower = min(whistleblower, n_p * cap)
    transfers = churn + proposer + whistleblower
    # 16 pending deposits, 32 proposers; 16 withdrawals and 2 consolidation requests per payload.
    debited = 18 * n_p
    gain = (
        joining
        + core_joining
        + ((48 + debited) * UPWARD_BAND + debited * credit_max + crossing + transfers)
    )
    mask = min(proposer, 8 * (CAP - 32) * GWEI)
    loss = falls + n_p * (INC + 2 * DOWNWARD_BAND) + mask
    if parts is not None:
        parts.update(
            joining=joining,
            core_joining=core_joining,
            bands=(48 + debited) * UPWARD_BAND + debited * credit_max + crossing,
            churn=churn,
            proposer=proposer,
            whistleblower=whistleblower,
            falls=falls,
            slots=n_p * (INC + 2 * DOWNWARD_BAND),
            mask=mask,
        )
    return gain, loss


def churn_gloas(attesting):
    """`depositChurnLimitAtFork` from Gloas on mainnet, at an attesting total in Gwei."""
    churn = min(256 * GWEI, max(128 * GWEI, attesting // 32768))
    return churn - churn % INC


# Name, groups, deposit churn, `coreJoining`, C0 and the call's turnover in ETH.
ROWS = [
    (
        "Threshold",
        [group(CORE, 2048, 2049 * GWEI + GWEI // 4 + 1, CAP)],
        256 * GWEI,
        0,
        CORE * 2048,
        0,
    ),
    (
        "Quiet",
        [group(2 * SEATS, 32, attester=ORBIT), group(CORE, 32), group(N - CORE - 2 * SEATS, 32)],
        128 * GWEI,
        0,
        CORE * 32,
        0,
    ),
    # 512 orbit(E − 1) members entered core(E), which equals core(E + 1).
    # They displaced 512 members of core(E − 1) at 32 ETH, so the turnover is 3 · 512 · 32 ETH.
    (
        "512 compounding",
        [
            group(512, 32, cap=2048, scale=ORBIT, attester=ORBIT),
            group(2 * SEATS - 512, 32, attester=ORBIT),
            group(CORE - 512, 32),
            group(N - CORE - 2 * SEATS + 512, 32),
        ],
        128 * GWEI,
        0,
        CORE * 32,
        3 * 512 * 32,
    ),
    (
        f"Both orbits of {CAP:,} ETH",
        [group(2 * SEATS, CAP, attester=ORBIT), group(CORE, 32), group(N - CORE - 2 * SEATS, 32)],
        # The deposit churn reads the current set: the core and one orbit.
        churn_gloas((CORE * 32 + SEATS * CAP) * GWEI),
        0,
        CORE * 32,
        0,
    ),
    (
        "Free seat",
        [group(CORE - 1, 160), group(1, CAP)],
        128 * GWEI,
        CAP * GWEI,
        (CORE - 1) * 160,
        CAP,
    ),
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


# The opening bank and the core entry churn per epoch on mainnet, in ETH (pq-orbit 5f07d0fe8).
# The bank is below three PQ caps, and the churn is the exit churn at the largest PQ total.
# Before 5f07d0fe8 they were 8,192 and 512 ETH (half the consolidation churn).
OPENING = 3 * CAP
CORE_CHURN = EXIT_CHURN


def core_charge(depth, opening=None, churn=None):
    """
    `pinCoreCharge config preset depth 0` on mainnet, in ETH.

    `opening` and `churn` default to `OPENING` and `CORE_CHURN`.

    The task 324 check passes the rule before pq-orbit 5f07d0fe8: 8,192 and 512 ETH.
    """
    opening = OPENING if opening is None else opening
    churn = CORE_CHURN if churn is None else churn
    return 5 * (opening + churn * depth) + 7 * exit_envelope(depth)


def allowance(reserve, depth, overlay):
    """
    `pinCallAllowance` in Gwei, with the eight-validator trace's partials queued or not.

    With the trace this is the steady state plus the trace's additive terms.
    It is not a reachable state priced end to end.
    """
    ends = max(1, 2 * depth - 3)
    bridge = separator = 0
    if overlay and TRACE_DUE <= RESERVE_WINDOW:
        # The reserve's fall for the eight, as ruled: 64 ETH at depth 4, 2,048 ETH at depth 2.
        # It is added, not recomputed; penalties and rounding are not modelled.
        reserve += 3 * TRACE_KEYS * (64 if depth >= 3 else 2048) * GWEI
    if overlay and TRACE_DUE <= TERMS_WINDOW:
        # The bridge term is three times the amounts due.
        # `pinSeparatorTerm` is six times their validators' effective balances at `fin`.
        bridge = 3 * TRACE_KEYS * TRACE_AMOUNT
        separator = 6 * TRACE_KEYS * TRACE_BALANCE
    return ends * reserve + bridge + separator


def eth(gwei):
    """An amount in Gwei as ETH with nine decimals."""
    sign = "−" if gwei < 0 else ""
    whole, frac = divmod(abs(int(gwei)), GWEI)
    return f"{sign}{whole:,}.{frac:09d}"


def free_seat_layout(balance, orbits):
    """
    The free seat with a full previous orbit of `SEATS` keys at `balance` ETH.

    It is as repriced in pq-orbit-swarm task 324.
    It is the `CORE - 1` × 160 ETH core and its `CAP` ETH entrant.
    The current orbit holds the entrant and `SEATS - 1` keys at `balance`.
    With one orbit those are previous-orbit keys; with two orbits they are other keys.
    `⌈C / K⌉ = 2` in both.
    """
    groups = [group(CORE - 1, 160), group(1, CAP, attester=2)]
    if orbits == 1:
        groups.append(group(SEATS, balance, attester=2, pin=2))
    else:
        groups += [group(SEATS, balance, attester=2, pin=2), group(SEATS - 1, balance, attester=2)]
    attesting = ((CORE - 1) * 160 + CAP + (SEATS - 1) * balance) * GWEI
    return groups, churn_gloas(attesting)


def shape_b(gain, loss, depth):
    """Today's allowance: `max 1 (2d − 3)` end reserves of `2 · gain + 3 · loss`."""
    return max(1, 2 * depth - 3) * (2 * gain + 3 * loss)


def shape_a(gain, loss, depth, call):
    """Task 324's per-branch weights: A crosses d − 2 ends, B crosses d − 1, floored at `call`."""
    return max(call, (depth - 2) * (2 * gain + 4 * loss) + (depth - 1) * (3 * gain + 2 * loss))


def block_bound_rows():
    """Each row's name, groups, churn, `coreJoining`, C0 and turnover: PR 69's, then task 324's."""
    rows = [(name, *rest) for name, *rest in ROWS]
    # The free seat on a registry of N validators: the others are active 32 ETH keys in no set.
    # They raise the active stake but not the deposit churn.
    seat = [group(CORE - 1, 160), group(1, CAP), group(N - CORE, 32)]
    rows.append(
        ("Free seat, N validators active", seat, 128 * GWEI, CAP * GWEI, (CORE - 1) * 160, CAP)
    )
    for orbits in (1, 2):
        for balance in sorted({32, 2048, CAP}):
            groups, churn = free_seat_layout(balance, orbits)
            label = "one orbit" if orbits == 1 else "two orbits"
            rows.append(
                (
                    f"Free seat, {label} of {balance:,} ETH",
                    groups,
                    churn,
                    CAP * GWEI,
                    (CORE - 1) * 160,
                    CAP,
                )
            )
    return rows


def block_bound(slashed=SLASHED_PER_BLOCK):
    """Print the free seat and PR 69 rows before and after the per-block whistleblower bound."""
    out = [
        "# The per-block whistleblower bound on the PQ pin (pq-orbit-swarm task 327)",
        "",
        "Output of `pin_allowance.py block-bound`. ETH, exact to the Gwei, maximum-count, steady.",
        f"A PQ block slashes at most {slashed} keys and credits at most"
        f" {eth(block_whistleblower(1, slashed))} ETH;"
        f" a full-epoch end at most {eth(block_whistleblower(SLOTS, slashed))} ETH.",
        "Before: `active stake / WHISTLEBLOWER_REWARD_QUOTIENT`. After: the smaller of that and"
        " the per-block bound.",
        "(b) is today's allowance; (a)+(i) is task 324's ruled shape with the pin-only"
        " orbit scale.",
        "",
        "| Row | Shape | d | Whistleblower before | after | Slack 80% before | after |"
        " Slack 90% before | after | Status change |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---|",
    ]
    flips = []
    for name, groups, churn, joining, core, turnover in block_bound_rows():
        stake = sum(g["n"] * g["eff"] for g in groups)
        wb = (stake // WHISTLEBLOWER_REWARD_QUOTIENT,)
        wb += (min(wb[0], block_whistleblower(SLOTS, slashed)),)
        for shape in ("(b)", "(a)+(i)"):
            for depth in (4, 2):
                fixed = (core_charge(depth) + turnover) * GWEI
                cells = {}
                for after in (False, True):
                    block = slashed if after else None
                    gain, loss = gain_loss(groups, churn, joining, block=block)
                    if shape == "(b)":
                        allow = shape_b(gain, loss, depth)
                    else:
                        pin_gain, pin_loss = gain_loss(
                            groups, churn, joining, pin=True, block=block
                        )
                        allow = shape_a(pin_gain, pin_loss, depth, 2 * gain + 3 * loss)
                    for share in (Fraction(8, 10), Fraction(9, 10)):
                        cells[share, after] = (3 * share - 2) * core * GWEI - allow - fixed
                changed = [
                    f"{int(share * 100)}%"
                    for share in (Fraction(8, 10), Fraction(9, 10))
                    if (cells[share, False] >= 0) != (cells[share, True] >= 0)
                ]
                flips += [(name, shape, depth, c) for c in changed]
                out.append(
                    f"| {name} | {shape} | {depth} | {eth(wb[0])} | {eth(wb[1])} | "
                    + " | ".join(
                        eth(cells[share, after])
                        for share in (Fraction(8, 10), Fraction(9, 10))
                        for after in (False, True)
                    )
                    + f" | {', '.join(changed) or 'none'} |"
                )
    return out, flips


def main():
    """Print the table."""
    if (CAP, OPENING, CORE_CHURN, CORE) == (8192, 3 * 8192, 2048, 6144):
        assert core_charge(4) == 364_544 and core_charge(2) == 301_056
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
        assert (CAP, CORE, SEATS) != (8192, 6144, 2048) or reserve == expected, name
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


# Task 324's repriced free seat at d4 / 80% under (a)+(i), in Gwei.
# pq-orbit-swarm task 324, comments 7656720504 and 7656734273.
TASK_324 = {
    (1, 32): 10_564_815_878_292,
    (1, 2048): -3_036_238_304_364,
    (1, 8192): -44_472_835_112_300,
    (2, 32): 10_355_044_555_480,
    (2, 2048): -16_421_120_899_820,
    (2, 8192): -97_864_856_006_764,
}


def main_block_bound():
    """Print the per-block table, after checking the model against task 324's figures."""
    for (orbits, balance), expected in (
        TASK_324.items() if (CAP, CORE, SEATS) == (8192, 6144, 2048) else ()
    ):
        groups, churn = free_seat_layout(balance, orbits)
        gain, loss = gain_loss(groups, churn, 8192 * GWEI)
        pin_gain, pin_loss = gain_loss(groups, churn, 8192 * GWEI, pin=True)
        allow = shape_a(pin_gain, pin_loss, 4, 2 * gain + 3 * loss)
        # Task 324 priced the core charge of the rule before pq-orbit 5f07d0fe8.
        slack = (
            Fraction(4, 10) * (CORE - 1) * 160 * GWEI
            - allow
            - (core_charge(4, opening=8192, churn=512) + 8192) * GWEI
        )
        assert slack == expected, (orbits, balance)
    out, flips = block_bound()
    out += ["", f"Rows that change status: {len(flips)}."]
    # "One key per counted signature, plus the proposer slashings" is looser and flips none either.
    _, loose = block_bound(MAX_PROPOSER_SLASHINGS + MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK)
    out.append(
        f"With {MAX_PROPOSER_SLASHINGS + MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK}"
        f" keys per block instead: {len(loose)}."
    )
    print("\n".join(out))


# Protocol candidates for the whistleblower reward from PQ, as a cap per block in Gwei.
CANDIDATES = [
    ("(1) zero", 0),
    ("(2) 32 ETH per block", 32 * GWEI),
    ("(2′) 1,032.4 ETH per end", 1_032_400_000_000 // SLOTS),
]


def main_candidates():
    """Print the free seat under each whistleblower candidate, on shape (a) with option (i)."""
    grid = [(4, Fraction(8, 10)), (4, Fraction(9, 10)), (2, Fraction(8, 10)), (2, Fraction(9, 10))]
    head = " | ".join(f"d{d} / {int(share * 100)}%" for d, share in grid)
    out = [
        "# Whistleblower reward candidates from PQ on the free seat (pq-orbit-swarm task 327)",
        "",
        "Output of `pin_allowance.py candidates`. ETH, exact to the Gwei,"
        " shape (a) with option (i).",
        "Each cell is `landed → candidate`; ⇄ marks a sign change. Only the whistleblower term of",
        "`gain` changes: the reward is the smaller of the landed stake term and the cap per block.",
        "",
        f"| Layout | Whistleblower per end | Candidate | {head} |",
        "|---|---:|---|" + "---:|" * len(grid),
    ]
    flips = []
    for orbits in (1, 2):
        for balance in sorted({32, 2048, CAP}):
            groups, churn = free_seat_layout(balance, orbits)
            label = f"{'one orbit' if orbits == 1 else 'two orbits'} of {balance:,} ETH"
            stake = sum(g["n"] * g["eff"] for g in groups)

            def slack(depth, share, cap, groups=groups, churn=churn):
                gain, loss = gain_loss(groups, churn, CAP * GWEI, cap=cap)
                pin_gain, pin_loss = gain_loss(groups, churn, CAP * GWEI, pin=True, cap=cap)
                allow = shape_a(pin_gain, pin_loss, depth, 2 * gain + 3 * loss)
                fixed = (core_charge(depth) + CAP) * GWEI
                return (3 * share - 2) * (CORE - 1) * 160 * GWEI - allow - fixed

            for name, cap in CANDIDATES:
                cells = []
                for depth, share in grid:
                    before, after = slack(depth, share, None), slack(depth, share, cap)
                    mark = ""
                    if (before >= 0) != (after >= 0):
                        mark = " ⇄"
                        flips.append((label, name, depth, share))
                    cells.append(f"{eth(before)} → {eth(after)}{mark}")
                wb = stake // WHISTLEBLOWER_REWARD_QUOTIENT
                out.append(
                    f"| {label} | {eth(wb)} → {eth(min(wb, SLOTS * cap))} | {name} | "
                    + " | ".join(cells)
                    + " |"
                )
    out += ["", "Sign changes:"] + [
        f"- {label}, {name}, d{d} / {int(share * 100)}%" for label, name, d, share in flips
    ]
    print("\n".join(out))


def exit_envelope(depth):
    """`pinExitEnvelope config preset depth` on mainnet, in ETH."""
    return depth * (EXIT_CHURN + CONSOLIDATION_CHURN) + 2 * CAP


def admit_bound(depth):
    """
    What one branch's core updates can admit over `depth` epochs, in ETH.

    The opening bank, the core entry churn and the departures, as `pinCoreCharge` counts them.
    """
    return OPENING + depth * CORE_CHURN + exit_envelope(depth)


def reach_joining(joining, depth, in_next_core=0):
    """
    Pq-orbit-swarm task 329's tightened `joining`, in Gwei, for joiners that activate at E + 1.

    From PQ the quorum counts the core alone (`justificationVoters`, `get_fork_choice_indices`).
    At depth 2 the finalized epoch is E, so core(E) and core(E + 1) are fixed before the split.
    At depth 2 the call holds them: a joiner counts only if it is in core(E + 1) there.
    From depth 3 a branch writes core(E + 1) after the split.
    From depth 3 any unslashed joiner that is not exiting is a candidate.
    So from depth 3 only the branch's entry budget bounds the joiners it can count.
    """
    if depth <= 2:
        return min(joining, in_next_core)
    return min(joining, admit_bound(depth) * GWEI)


# The joiners priced: none, a steady queue of 128 ETH of 32 ETH keys, one 8,192 ETH key at E + 1.
JOINERS = [
    ("no joiner", 0),
    ("128 ETH/epoch queue", 128 * GWEI),
    (f"{CAP:,} ETH at E+1", CAP * GWEI),
]
# The combinations: tightened joining, and the whistleblower reward from PQ as a cap per block.
COMBOS = [
    ("landed", False, None),
    ("(b) reach", True, None),
    ("WB 0", False, 0),
    ("WB 32/block", False, 32 * GWEI),
    ("(b) + WB 0", True, 0),
    ("(b) + WB 32/block", True, 32 * GWEI),
]


def reach_layouts():
    """Name, groups, churn, `coreJoining`, C0 and turnover of the rows task 329 prices."""
    light, light_churn = free_seat_layout(32, 1)
    seat = [group(CORE - 1, 160), group(1, CAP), group(N - CORE, 32)]
    return [
        ("Free seat, light orbit", light, light_churn, CAP * GWEI, (CORE - 1) * 160, CAP),
        (f"Free seat, {ACTIVE} ETH active", seat, 128 * GWEI, CAP * GWEI, (CORE - 1) * 160, CAP),
        ROWS[0],
    ]


def reach_slack(layout, depth, share, joining, tight, cap):
    """The vote margin less the pin reserve on shape (a) with option (i), in Gwei."""
    _, groups, churn, core_joining, core, turnover = layout
    join = reach_joining(joining, depth) if tight else joining
    gain, loss = gain_loss(groups, churn, core_joining, cap=cap, joining=join)
    pin_gain, pin_loss = gain_loss(groups, churn, core_joining, pin=True, cap=cap, joining=join)
    allow = shape_a(pin_gain, pin_loss, depth, 2 * gain + 3 * loss)
    return (3 * share - 2) * core * GWEI - allow - (core_charge(depth) + turnover) * GWEI


def attribution(depth):
    """The free seat's terms at the full registry's active stake, shape (a), option (i), in Gwei."""
    _, groups, churn, core_joining, core, turnover = reach_layouts()[1]
    parts = {}
    gain_loss(groups, churn, core_joining, pin=True, parts=parts)
    g, l_ = 5 * depth - 7, 6 * depth - 10
    rest = parts["core_joining"] + parts["bands"] + parts["churn"] + parts["proposer"]
    return [
        ("joining (no joiner)", g * parts["joining"]),
        ("whistleblower", g * parts["whistleblower"]),
        ("core joining", g * parts["core_joining"]),
        (
            "rest of gain: bands, credit maximum, deposit churn",
            g * (parts["bands"] + parts["churn"]),
        ),
        ("rest of gain: proposer credit", g * parts["proposer"]),
        ("loss", l_ * (parts["falls"] + parts["slots"] + parts["mask"])),
        ("cohort, bridge and separator terms", 0),
        ("core charge and turnover", (core_charge(depth) + turnover) * GWEI),
        ("vote margin at 80%", -Fraction(4, 10) * core * GWEI),
    ], rest


def main_joining_reach():
    """Print task 329's attribution and its table of joining and whistleblower combinations."""
    grid = [(4, Fraction(8, 10)), (4, Fraction(9, 10)), (2, Fraction(8, 10)), (2, Fraction(9, 10))]
    out = [
        "# Joining reach and the whistleblower options (pq-orbit-swarm tasks 327 and 329)",
        "",
        "Output of `pin_allowance.py joining-reach`. ETH, exact to the Gwei, shape (a) with"
        " option (i).",
        "",
        f"## The free seat's allowance at {ACTIVE} ETH active, by term",
        "",
        "| Term | d4 | d2 |",
        "|---|---:|---:|",
    ]
    for (name, four), (_, two) in zip(attribution(4)[0], attribution(2)[0], strict=True):
        out.append(f"| {name} | {eth(four)} | {eth(two)} |")
    out += [
        "",
        "## Margins: each combination beside the landed rule; ⇄ marks a sign change",
        "",
        "| Row | Joiner | Cell | " + " | ".join(name for name, _, _ in COMBOS) + " |",
        "|---|---|---|" + "---:|" * len(COMBOS),
    ]
    flips = []
    for layout in reach_layouts():
        for joiner, joining in JOINERS:
            for depth, share in grid:
                cells = []
                landed = reach_slack(layout, depth, share, joining, False, None)
                for name, tight, cap in COMBOS:
                    value = reach_slack(layout, depth, share, joining, tight, cap)
                    mark = ""
                    if (landed >= 0) != (value >= 0):
                        mark = " ⇄"
                        flips.append(
                            f"{layout[0]}, {joiner}, d{depth} / {int(share * 100)}%, {name}"
                        )
                    cells.append(eth(value) + mark)
                out.append(
                    f"| {layout[0]} | {joiner} | d{depth} / {int(share * 100)}% | "
                    + " | ".join(cells)
                    + " |"
                )
    out += ["", f"Sign changes: {len(flips)}."] + [f"- {flip}" for flip in flips]
    print("\n".join(out))


def topup_bound(depth):
    """
    The top-ups a scheduled key can apply between `fin` and the last end read, in Gwei.

    Pending deposits apply only in epoch transitions.
    There are d − 2 of them between `fin` (epoch E + 2 − d) and the end of E.
    With no carry in these rows, the top-ups that each such transition applies are bounded.
    The bound is `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS` = 256 ETH.
    """
    return max(0, depth - 2) * 256 * GWEI


# Scheduled at `fin`: effective balance at `fin` and room below the key's cap, per end, in Gwei.
SCHEDULED = [
    ("nothing scheduled", 0, 0),
    ("128 ETH/epoch queue (32 ETH, 0x01)", 128 * GWEI, 0),
    (f"{CAP:,} ETH key at E+1", CAP * GWEI, 0),
]


def main_joining_fin():
    """Print the free seat with `joining` read at `fin` as the activations scheduled there."""
    grid = [(4, Fraction(8, 10)), (4, Fraction(9, 10)), (2, Fraction(8, 10)), (2, Fraction(9, 10))]
    rules = [
        ("today's joining", lambda s, room, d: s),
        (
            "at fin, top-ups to the cap",
            lambda s, room, d: s + min(room, topup_bound(d) if s else 0),
        ),
        ("at fin, top-ups uncapped", lambda s, room, d: s + (topup_bound(d) if s else 0)),
    ]
    out = [
        "# `joining` read at `fin` (pq-orbit-swarm task 329)",
        "",
        "Output of `pin_allowance.py joining-fin`. ETH, exact to the Gwei, shape (a) with"
        " option (i).",
        "⇄ marks a sign change against today's joining with today's whistleblower credit.",
        "",
        "| Row | Scheduled | Whistleblower | Cell | " + " | ".join(r[0] for r in rules) + " |",
        "|---|---|---|---|" + "---:|" * len(rules),
    ]
    flips = []
    for layout in reach_layouts()[:2]:
        for name, stake, room in SCHEDULED:
            for wb, cap in (("today", None), ("zero", 0)):
                for depth, share in grid:
                    base = reach_slack(layout, depth, share, stake, False, None)
                    cells = []
                    for rule, joining in rules:
                        value = reach_slack(
                            layout, depth, share, joining(stake, room, depth), False, cap
                        )
                        mark = ""
                        if (base >= 0) != (value >= 0):
                            mark = " ⇄"
                            flips.append(f"{layout[0]}, {name}, WB {wb}, d{depth}, {rule}")
                        cells.append(eth(value) + mark)
                    out.append(
                        f"| {layout[0]} | {name} | {wb} | d{depth} / {int(share * 100)}% | "
                        + " | ".join(cells)
                        + " |"
                    )
    out += ["", f"Sign changes: {len(flips)}."] + [f"- {flip}" for flip in flips]
    print("\n".join(out))


# The pending risers of each joiner, in Gwei: the queue's 32 ETH keys, or the 8,192 ETH key.
PENDING = {0: (), 128 * GWEI: (32 * GWEI,), CAP * GWEI: (CAP * GWEI,)}


def credit_max_slack(layout, depth, share, joining, pending):
    """The vote margin less the pin reserve, with `pending` read by the credit maximum, in Gwei."""
    _, groups, churn, core_joining, core, turnover = layout
    gain, loss = gain_loss(groups, churn, core_joining, joining=joining)
    pin_gain, pin_loss = gain_loss(
        groups, churn, core_joining, pin=True, joining=joining, pending=pending
    )
    rise = pin_gain - joining - core_joining
    weighted = (depth - 2) * (2 * pin_gain + 4 * pin_loss) + (depth - 1) * (
        3 * pin_gain + 2 * pin_loss
    )
    allow = max(2 * gain + 3 * loss, weighted + 3 * (depth - 2) * rise)
    return (3 * share - 2) * core * GWEI - allow - (core_charge(depth) + turnover) * GWEI


def main_credit_max():
    """Print the cost of the pin-only credit maximum reading the pending risers."""
    grid = [(4, Fraction(8, 10)), (4, Fraction(9, 10)), (2, Fraction(8, 10)), (2, Fraction(9, 10))]
    out = [
        "# The credit maximum over the risers (pq-orbit-swarm task 324)",
        "",
        "Output of `pin_allowance.py credit-max`. ETH, exact to the Gwei, shape (a) with option (i)"
        " and the 3·(d − 2)·R kept rises.",
        "Old: the credit maximum reads the keys active at E + 1. New: also the pending risers.",
        "",
        "| Row | Joiner | Cell | G per end, old | G per end, new | Margin, old | Margin, new |",
        "|---|---|---|---:|---:|---:|---:|",
    ]
    for layout in reach_layouts():
        _, groups, churn, core_joining, _, _ = layout
        for joiner, joining in JOINERS:
            pending = PENDING[joining]
            old_gain, _ = gain_loss(groups, churn, core_joining, pin=True, joining=joining)
            new_gain, _ = gain_loss(
                groups, churn, core_joining, pin=True, joining=joining, pending=pending
            )
            for depth, share in grid:
                old = credit_max_slack(layout, depth, share, joining, ())
                new = credit_max_slack(layout, depth, share, joining, pending)
                out.append(
                    f"| {layout[0]} | {joiner} | d{depth} / {int(share * 100)}% | "
                    f"{eth(old_gain)} | {eth(new_gain)} | {eth(old)} | {eth(new)} |"
                )
    print("\n".join(out))


if __name__ == "__main__":
    modes = {
        "block-bound": main_block_bound,
        "candidates": main_candidates,
        "joining-reach": main_joining_reach,
        "joining-fin": main_joining_fin,
        "credit-max": main_credit_max,
    }
    # The main table is published in both environments.
    # The modes' outputs are historical, at the 8,192 ETH cap and the sizes 6,144 and 2,048.
    # Some of their inputs are constants at those values, so they accept no `PIN_` variable.
    if PINS:
        require("pin_allowance.py", [CAPPED_ENV], [()])
    else:
        require("pin_allowance.py", [{}], [()] + [(mode,) for mode in modes])
    modes[sys.argv[1]]() if sys.argv[1:] else main()
