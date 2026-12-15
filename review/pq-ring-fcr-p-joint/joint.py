"""Price pq-orbit-swarm task 331's joint allocation on the free seat at depth 4."""

# `python3 joint.py > joint.md` writes the committed output.
# On the capped ring of pq-orbit c49bb00df, at the sizes of pq-orbit fb56b74f1:
# `PIN_CAP=2048 PIN_CORE=7168 PIN_ORBIT=1024 python3 joint.py > joint_electra.md`.
# It reads the shared split of `../pq-ring-fcr-p-allowance/pin_allowance.py` unchanged.
# Every amount is an exact integer in Gwei, printed in ETH.
# The rows are stress rows, not reached states.
# The allowance is shape (a) on the pin-only split, plus `5 · F + 6 · R` at depth 4.
# F is the falls part of `loss`; R is `gain − joining − coreJoining`, which keeps the deposit churn.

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
core_charge, eth, free_seat_layout = PA.core_charge, PA.eth, PA.free_seat_layout
gain_loss, reach_layouts, reach_slack, shape_a = (
    PA.gain_loss,
    PA.reach_layouts,
    PA.reach_slack,
    PA.shape_a,
)

# The extra weights at depth 4: on falls +1, +3 and +1, on rises +3 and +3.
FALLS, RISES = 5, 6
# The uplift coefficients of the cohort and of the due class at depths 4 and 2.
COHORT, DUE = {4: 8, 2: 5}, {4: 9, 2: 6}
# The cohort trace: one member, with its split balance and cap in ETH.
MEMBERS = [(32, PA.CAP), (2048, PA.CAP), (32, 32)]
# The eight-key partial-due trace: 2,048 ETH keys at the cap `PA.CAP`, 1,984 ETH due at `fin`.
TRACE_KEYS, TRACE_CAP, TRACE_BALANCE, TRACE_DUE = 8, PA.CAP * GWEI, 2048 * GWEI, 1984 * GWEI


def extras(groups, churn, core_joining, cap=None, joining=0):
    """The terms F, R, `gain` and `loss` of the pin-only split, in Gwei."""
    parts = {}
    gain, loss = gain_loss(
        groups, churn, core_joining, pin=True, cap=cap, joining=joining, parts=parts
    )
    rise = parts["bands"] + parts["proposer"] + parts["whistleblower"] + parts["churn"]
    return parts["falls"], rise, gain, loss


def light_slack(depth, share):
    """The light-orbit free seat's slack on shape (a) with option (i), in Gwei."""
    groups, churn = free_seat_layout(32, 1)
    gain, loss = gain_loss(groups, churn, PA.CAP * GWEI)
    pin_gain, pin_loss = gain_loss(groups, churn, PA.CAP * GWEI, pin=True)
    allow = shape_a(pin_gain, pin_loss, depth, 2 * gain + 3 * loss)
    return (
        (3 * share - 2) * (PA.CORE - 1) * 160 * GWEI - allow - (core_charge(depth) + PA.CAP) * GWEI
    )


def rows():
    """Name, slack before the extras at a share, and the split's arguments."""
    groups, churn = free_seat_layout(32, 1)
    big = reach_layouts()[1]
    _, big_groups, big_churn, big_join, _, _ = big
    out = [("Light orbit (32 ETH)", lambda s: light_slack(4, s), (groups, churn, PA.CAP * GWEI))]
    for label, cap, joining in (
        (f"{PA.ACTIVE} ETH active", None, 0),
        (f"{PA.ACTIVE} ETH, whistleblower reward 0", 0, 0),
        (f"{PA.ACTIVE} ETH, reward 0, 128 ETH/epoch activations", 0, 128 * GWEI),
        (f"{PA.ACTIVE} ETH, reward 0, one {PA.CAP:,} ETH key at E+1", 0, PA.CAP * GWEI),
    ):

        def slack(share, c=cap, j=joining):
            return reach_slack(big, 4, share, j, False, c)

        out.append((label, slack, (big_groups, big_churn, big_join, cap, joining)))
    return out


def main():
    """Print the tables."""
    out = [
        "# Task 331's joint allocation on the free seat at depth 4",
        "",
        "Output of `joint.py`. ETH, exact to the Gwei, maximum-count, steady.",
        "",
        "| Row | F | R | 80%, shape (a) | 80%, + 5·F + 6·R | 90%, + 5·F + 6·R |"
        " 80%, + 5·F + 6·gain | 80%, + 5·loss + 6·R |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for label, slack, args in rows():
        falls, rise, gain, loss = extras(*args)
        low, high = slack(Fraction(8, 10)), slack(Fraction(9, 10))
        charge = FALLS * falls + RISES * rise
        out.append(
            f"| {label} | {eth(falls)} | {eth(rise)} | {eth(low)} | {eth(low - charge)} |"
            f" {eth(high - charge)} | {eth(low - FALLS * falls - RISES * gain)} |"
            f" {eth(low - FALLS * loss - RISES * rise)} |"
        )
    groups, churn = free_seat_layout(32, 1)
    _, rise, _, _ = extras(groups, churn, PA.CAP * GWEI)
    envelope = 5 * TRACE_KEYS * (TRACE_DUE + GWEI - 1)
    separator = 6 * TRACE_KEYS * TRACE_BALANCE
    out += [
        "",
        "The eight-key partial-due trace on the light-orbit seat: a three-term sensitivity.",
        "The end reserves are held steady; the trace keys do not enter the call's loss or F.",
        "",
        "| Depth | Share | Steady | Envelope | Separator | Due class | Slack |",
        "|---:|---|---:|---:|---:|---:|---:|",
    ]
    for depth in (4, 2):
        for share in (Fraction(8, 10), Fraction(9, 10)):
            steady = light_slack(depth, share) - (RISES * rise if depth == 4 else 0)
            due = DUE[depth] * TRACE_KEYS * TRACE_CAP
            out.append(
                f"| {depth} | {int(share * 100)}% | {eth(steady)} | {eth(envelope)} |"
                f" {eth(separator)} | {eth(due)} | {eth(steady - envelope - separator - due)} |"
            )
    out += [
        "",
        "One cohort member on the light-orbit seat.",
        "The uplift slack charges only the coefficient times the cap.",
        "It holds the core charge's cohort at zero.",
        "The total adds `pinCoreCharge`'s `7 · pinCohort`, other inputs fixed.",
        "",
        "| Member (split, cap) | Depth | Share | Steady | Uplift charge | Uplift slack |"
        " Total slack |",
        "|---|---:|---|---:|---:|---:|---:|",
    ]
    for balance, cap in MEMBERS:
        for depth in (4, 2):
            for share in (Fraction(8, 10), Fraction(9, 10)):
                steady = light_slack(depth, share) - (RISES * rise if depth == 4 else 0)
                charge = COHORT[depth] * cap * GWEI
                out.append(
                    f"| {balance:,} / {cap:,} ETH | {depth} | {int(share * 100)}% | {eth(steady)} |"
                    f" {eth(charge)} | {eth(steady - charge)} |"
                    f" {eth(steady - charge - 7 * cap * GWEI)} |"
                )
    print("\n".join(out))


if __name__ == "__main__":
    PA.require("joint.py", [{}, PA.CAPPED_ENV], [()])
    main()
