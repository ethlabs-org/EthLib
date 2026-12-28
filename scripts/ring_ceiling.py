"""Mainnet figures for `accountable_share_at_ceiling`."""

# This is arithmetic on the Lean definitions, not a Lean result.
#
# It evaluates `ringCeiling` (EthLib/Consensus/Proofs/RingGrowth.lean) at one mainnet state.
# Then it prices `directChargesPqAt` at that ceiling and reads the accountable share.
#
# The state is the beacon state at slot 15,935,584, the first slot of epoch 497,987.
#
# Izar's rules are applied to it.
# Its amounts were read from that state and are written below, in Gwei.
#
# These inputs are assumptions, not measurements:
#
# - The core entry bank is full, at 24,576 ETH, since the bank does not exist before Izar.
# - The opening surplus is 35,800 ETH, an estimate from an earlier state before Izar.
# - The two orbits that the state holds are priced at twice the seats.
# The share is (core - charges) / (3 * core).
#
# A window passes when the charges are at most 30% of the core.
#
# The script prints two sets of figures, and neither is a guaranteed share.
#
# The first takes every charge that the theorem observes at the shared state or on a branch as zero.
#
# So it covers the fixed charges only.
#
# The second also deducts two observed charges that are positive at this state with no events.
#
# One is the `windowTerm` of each recent unslashed reference key, for a full core, doubled.
#
# The other is the consolidation carry above the cap at the ceiling, counted four times.
#
# The theorem's other observed charges can lower both sets further.
#
# Run it with Python 3.10 or later, and only the standard library.

from math import isqrt

GWEI = 10**9
CORE_SIZE = 7168
ORBIT_SIZE = 1024
MAX_IZAR = 8192 * GWEI
INCREMENT = GWEI
UPWARD_BAND = 5 * GWEI // 4
BASE_REWARD_FACTOR = 64
# WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA - 2, the divisor of the slashing share.
SLASHING_DIVISOR = 4096 - 2
# INACTIVITY_SCORE_BIAS * INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.
LEAK_DIVISOR = 4 * 2**24
SCORE_BIAS = 4
DEPOSIT_CHURN = 256 * GWEI
NEW_KEYS_PER_EPOCH = 16
REQUESTS_PER_EPOCH = 2 * 32
WITHDRAWAL_DELAY = 256
SLASHINGS_VECTOR = 8192
RING_ROOM = (CORE_SIZE + ORBIT_SIZE) * MAX_IZAR

# The state at epoch 497,987.
NOW = 497_987
CORE = 14_244_362 * GWEI
SEATS = 1_890_731 * GWEI
HELD_ORBITS = 2 * SEATS
REGISTRY = 44_670_090 * GWEI
STEADY = 41_559_499 * GWEI
STEADY_COUNT = 605_603
DRAWABLE = 679_071
HELD_UPLIFT = (671_861 + ORBIT_SIZE - 1) // ORBIT_SIZE
BANK = 3 * MAX_IZAR
DEPOSIT_CARRY = 1_692_775_929
CONSOLIDATION_CARRY = 378 * GWEI
EXIT_BACKLOG = 95_971_980_690_532
MAX_SCORE = 20
SURPLUS = 35_800 * GWEI
# The earliest consolidation epoch is 501,384, and a source withdraws 256 epochs after it.
LANDING = max(501_384, NOW + 1 + 4) + WITHDRAWAL_DELAY - NOW


def queued_by(window: int) -> int:
    """The reserves of the queued sources that can withdraw within the window."""
    if window <= 860:
        return 360_490_336_198_068
    if window <= 967:
        return 405_328_065_761_277
    if window <= 1100:
        return 461_050_297_133_128
    return 1_530_663_322_973_807


def exit_churn(stake: int) -> int:
    """The exit churn at a stake, at least 128 ETH, in whole ETH."""
    return max(128 * GWEI, stake // 32768) // GWEI * GWEI


def consolidation_churn(stake: int) -> int:
    """The consolidation churn at a stake, in whole ETH."""
    return stake // 65536 // GWEI * GWEI


def known_observed(window: int) -> int:
    """Two observed charges that are positive at this state even with no events."""
    stake = ring_ceiling(window)
    carry = 4 * max(0, CONSOLIDATION_CARRY - consolidation_churn(stake))
    rises = 2 * CORE_SIZE * (3 * GWEI // 2)
    return carry + rises


def direct_charges(window: int, stake: int) -> int:
    """`directChargesPqAt`: six exit and four consolidation churns an epoch, and a fixed part."""
    rate = 6 * exit_churn(stake) + 4 * consolidation_churn(stake)
    return window * rate + 14 * MAX_IZAR + 4 * (3 * GWEI // 2) * CORE_SIZE + INCREMENT


def ring_growth(window: int, stake: int) -> int:
    """`ringGrowth` at the state, for a window and the stake that the churns read."""
    entries = BANK + window * exit_churn(stake)
    landing = max(0, window + 1 - LANDING)
    landed = CONSOLIDATION_CARRY + MAX_IZAR + landing * consolidation_churn(stake)
    left = CONSOLIDATION_CARRY + MAX_IZAR + window * consolidation_churn(stake)
    source_rise = REQUESTS_PER_EPOCH * max(0, window - WITHDRAWAL_DELAY) * UPWARD_BAND
    funded = DEPOSIT_CARRY + window * DEPOSIT_CHURN + queued_by(window) + landed
    funded += source_rise + SURPLUS
    candidates = DRAWABLE + window * NEW_KEYS_PER_EPOCH
    uplift = max(1, HELD_UPLIFT, (candidates + ORBIT_SIZE - 1) // ORBIT_SIZE)
    base = REGISTRY + funded
    orbit = SEATS + entries // 2 + ORBIT_SIZE * UPWARD_BAND + funded
    rate_all = (window + 2) * BASE_REWARD_FACTOR * uplift
    rate_extra = (window + 2) * BASE_REWARD_FACTOR * (uplift - 1)
    root_spend = rate_all + rate_all // SLASHING_DIVISOR + 1

    def paid(root: int) -> int:
        # `paidWithin`: without enough root it is 2^64, which no total reaches.
        if root <= root_spend:
            return 2**64
        earned = (window + 2) * BASE_REWARD_FACTOR * base + rate_extra * orbit
        earned += 2 * BASE_REWARD_FACTOR * (uplift - 1) * HELD_ORBITS
        return (earned + rate_all * (base // SLASHING_DIVISOR + 1)) // (root - root_spend)

    def slashed(root: int) -> int:
        # `slashingWithin`.
        return (base + paid(root)) // SLASHING_DIVISOR

    leak = min(LEAK_DIVISOR, window * MAX_SCORE + SCORE_BIAS * (window * (window + 1) // 2))
    if SLASHINGS_VECTOR // 2 <= window:
        kept = 0
    else:
        # The steady effective stake is taken equal to the steady stake.
        kept = STEADY - STEADY * leak // LEAK_DIVISOR - 2 * INCREMENT * STEADY_COUNT
        kept = max(0, kept - EXIT_BACKLOG - window * exit_churn(stake) - left)
    # The floor at a quarter of the kept stake.
    root = isqrt(kept // 4)
    failed = root <= root_spend or kept // 2 < paid(root) + slashed(root)
    floor = 0 if failed else kept // 4
    root = isqrt(floor)
    payments = min(2**64, slashed(root) + paid(root))
    growth = CORE + SEATS + UPWARD_BAND * CORE_SIZE + entries + funded + payments
    return max(INCREMENT, growth)


def ring_ceiling(window: int) -> int:
    """The least stake that the growth does not pass, by iterating up from zero, or the room."""
    stake = 0
    while True:
        grown = min(RING_ROOM, ring_growth(window, stake))
        if grown <= stake:
            return stake
        stake = grown


def share(window: int, observed: bool = False) -> float:
    """The share of the core over a window, in percent, with or without the known charges."""
    charges = direct_charges(window, ring_ceiling(window))
    if observed:
        charges += known_observed(window)
    return 100 * (CORE - charges) / (3 * CORE)


def passes(window: int, observed: bool = False) -> bool:
    """Whether the charges of a window are at most 30% of the core."""
    charges = direct_charges(window, ring_ceiling(window))
    if observed:
        charges += known_observed(window)
    return 10 * charges <= 3 * CORE


def longest_window(observed: bool = False) -> int:
    """The longest window that passes, by bisection."""
    low, high = 1, 2000
    while low < high:
        middle = (low + high + 1) // 2
        low, high = (middle, high) if passes(middle, observed) else (low, middle - 1)
    return low


if __name__ == "__main__":
    print("Fixed charges only, every observed charge at zero:")
    for window in (860, 967):
        ceiling = ring_ceiling(window) // GWEI
        print(f"  {window} epochs: ceiling {ceiling:,} ETH, share {share(window):.2f}%")
    print(f"  longest window with charges at most 30% of the core: {longest_window()} epochs")
    print("With the two known observed charges deducted:")
    for window in (860, 967):
        print(f"  {window} epochs: share {share(window, observed=True):.2f}%")
    print(f"  longest window with charges at most 30% of the core: {longest_window(True)} epochs")
