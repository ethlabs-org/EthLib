"""Estimate how much top-ups of absent core members delay a PQ leak's two thirds."""

# `python3 topup.py > topup.md` writes the committed output (pq-orbit-swarm task 430).
# That output is at the former `CORE_SIZE` of 6,144.
# `PIN_CORE=7168 python3 topup.py > topup_7168.md` writes it at 7,168 (pq-orbit-swarm task 456).
# The figures are scenario-specific estimates, not proved and not a general delay bound.
# They are idealized: each epoch the churn is shared continuously over every absent member.
# The PQ queue applies at most 16 deposits an epoch, each to one key.
# So a real backlog cannot spread like this.
# The figures do not say that a backlog buys these delays at these costs.
# The recovery theorems exclude this case through `unnamed` and `untargeted`.
# Population: a mainnet core of `CORE` members at the cap of 2,048 ETH, all at score zero.
# One half or one third, rounded down, stays online and keeps its stake.
# The rest are absent.
# Queue: while finality stalls, `process_pending_deposits` stops at the first unfinalized deposit.
# So the top-ups must already sit at the head of the pending deposits.
# They are a backlog requested before the last finalization, at least the deposits counted below.
# New requests made during the leak are not applied while finality stalls.
# Allocation: 256 ETH an epoch, the activation churn, shared equally, in Gwei rounded down.
# 256 ETH is the cap of the PQ deposit churn; the model does not lower it as absent stake leaks.
# Excess balance: in the "refill to the cap" column a member nets only what refills it to the cap.
# That is the case where the sweep withdraws any excess.
# In the "no sweep" column every deposit is credited, so a balance can exceed the cap.
# Each epoch an absent member gains the score bias and pays `effective * score // 2^26`.
# It then takes its deposit and updates its effective balance with both bands.
# Justification reads the effective balances before each epoch's penalties.

import os
import sys

GWEI = 10**9
INCREMENT = GWEI
CAP = 2048 * GWEI
# `CORE_SIZE`, 6,144 before pq-orbit fb56b74f1 and 7,168 since.
# It accepts no argument, and no `PIN_` variable or exactly `PIN_CORE=7168`; it refuses the rest.
PINS = {name: value for name, value in os.environ.items() if name.startswith("PIN_")}
if PINS not in ({}, {"PIN_CORE": "7168"}) or sys.argv[1:]:
    sys.exit("topup.py accepts no argument, and no PIN_ variable or exactly PIN_CORE=7168")
CORE = int(PINS.get("PIN_CORE", 6144))
CHURN = 256 * GWEI
EPOCH_MINUTES = 6.4


def epochs_to_two_thirds(absent, churn, sweep):
    """Epochs until the online members hold two thirds, and the net Gwei credited."""
    online = CORE - absent
    balance = effective = CAP
    score = paid = 0
    for epoch in range(1, 100_000):
        if 3 * online * CAP >= 2 * (online * CAP + absent * effective):
            return epoch - 1, paid
        score += 4
        balance -= effective * score // 2**26
        share = churn // absent
        if sweep:
            share = min(share, max(CAP - balance, 0))
        balance += share
        paid += share * absent
        if balance + INCREMENT // 4 < effective or effective + 5 * INCREMENT // 4 < balance:
            effective = min(balance - balance % INCREMENT, CAP)
    raise AssertionError("no recovery")


print("| Online share | No top-ups | Idealized, refill to the cap | Idealized, no sweep |")
print("|---|---|---|---|")
for label, absent in (("1/2", CORE - CORE // 2), ("1/3", CORE - CORE // 3)):
    base, _ = epochs_to_two_thirds(absent, 0, True)
    cells = []
    for sweep in (True, False):
        epochs, paid = epochs_to_two_thirds(absent, CHURN, sweep)
        days = (epochs - base) * EPOCH_MINUTES / 60 / 24
        cells.append(f"{epochs:,} (+{epochs - base:,}, {days:.1f} days; {paid // GWEI:,} ETH net)")
    print(f"| {label} | {base:,} | {cells[0]} | {cells[1]} |")
