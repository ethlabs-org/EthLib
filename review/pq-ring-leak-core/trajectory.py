"""Estimate the epochs a PQ leak takes to give two thirds of a frozen core to its online members."""

# `python3 trajectory.py > trajectory.md` writes the committed output (pq-orbit-swarm task 430).
# The figures are computed estimates, not proved.
# The proved bounds are `leakEpochs_mainnet_half` and `leakEpochs_mainnet_third`.
# They are in `EthLib/Consensus/Proofs/Transition/InactivityLeakCore.lean`.
# The constants are those of mainnet, and every member of the core sits at the cap of 2,048 ETH.
# The online members keep their stake.
# Each absent member starts with a score of zero.
# Each epoch it gains the score bias and pays `effective * score // (bias * quotient)`.
# It then updates its effective balance with the downward band.
# Justification reads the effective balances before each epoch's penalties.
# The flag penalties are left out unless asked for, so the first column is an upper estimate.

import math
import os
import sys

# It reads no parameter: it accepts no argument and no `PIN_` variable.
if any(name.startswith("PIN_") for name in os.environ) or sys.argv[1:]:
    sys.exit("trajectory.py accepts no argument and no PIN_ variable")

GWEI = 10**9
INCREMENT = GWEI
BIAS = 4
QUOTIENT = 2**24
DOWNWARD = INCREMENT // 4
CAP = 2048 * GWEI
EPOCH_MINUTES = 6.4
WEIGHTS = (15, 26)
DENOMINATOR = 64


def epochs_to_two_thirds(online, flags=False, active_stake=2**25 * GWEI):
    """Epochs until three times the online stake is at least twice the core's stake."""
    balance = effective = CAP
    score = 0
    per_increment = INCREMENT * 64 // math.isqrt(active_stake)
    for epoch in range(1, 100_000):
        if 3 * online * CAP >= 2 * (online * CAP + (1 - online) * effective):
            return epoch - 1
        score += BIAS
        penalty = effective * score // (BIAS * QUOTIENT)
        if flags:
            base = effective // INCREMENT * per_increment
            penalty += sum(base * weight // DENOMINATOR for weight in WEIGHTS)
        balance = max(0, balance - penalty)
        if balance + DOWNWARD < effective:
            effective = min(balance - balance % INCREMENT, CAP)
    raise AssertionError("no recovery")


def continuous(online):
    """The continuous estimate, from `balance(n) = cap * exp(-n^2 / 2^25)`."""
    return math.sqrt(2**25 * math.log((1 - online) / (online / 2)))


print("| Online share | Inactivity only | With flag penalties at 2^25 ETH | Continuous |")
print("|---|---|---|---|")
for label, online in (("1/2", 1 / 2), ("1/3", 1 / 3)):
    exact = epochs_to_two_thirds(online)
    flagged = epochs_to_two_thirds(online, flags=True)
    days = exact * EPOCH_MINUTES / 60 / 24
    estimate = continuous(online)
    print(f"| {label} | {exact:,} epochs ({days:.1f} days) | {flagged:,} | {estimate:,.0f} |")
