"""Write the PQ weak subjectivity period known answers from the executable specification."""

# Each case holds a mainnet PQ state, snappy-compressed.
# Its current attesting set holds a full core and a full orbit.
# Its `data.yaml` holds the period that `compute_weak_subjectivity_period` returns there.
# It also holds the core and active totals and the four churn limits that the period reads.
#
# The capped ring holds every member at 2,048 ETH. The second case holds the orbit at 32 ETH.
# The nine `core_*` cases hold the core at 1,024, 512 or 128 ETH a member (pq-orbit-swarm task 489).
# Their orbit is capped at 2,048 ETH, at the core's balance, or at 32 ETH.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases, with_presets
from eth_consensus_specs.test.helpers.constants import MAINNET, PQ

import snappy

OUT = Path(os.environ["PQ_VECTORS_OUT"])

WS = OUT / "mainnet/pq/weak_subjectivity/period"


def write_ring(spec, state, name, orbit_balance, core_balance=None):
    """Fill the current attesting set with a full core and a full orbit.

    Each core member holds `core_balance`, or 2,048 ETH when it is not given.
    """
    core_size = int(spec.config.CORE_SIZE)
    orbit_size = int(spec.config.ORBIT_SIZE)
    cap = int(spec.MAX_EFFECTIVE_BALANCE_ELECTRA)
    template = state.validators[0].copy()
    template.activation_eligibility_epoch = 0
    template.activation_epoch = 0
    template.exit_epoch = spec.FAR_FUTURE_EPOCH
    template.withdrawable_epoch = spec.FAR_FUTURE_EPOCH
    template.slashed = False
    validators = []
    balances = []
    for index in range(core_size + orbit_size):
        validator = template.copy()
        core_amount = cap if core_balance is None else core_balance
        amount = core_amount if index < core_size else orbit_balance
        validator.effective_balance = amount
        # Distinct keys, though the period reads none.
        key = bytes(template.pubkey)
        validator.pubkey = type(template.pubkey)(index.to_bytes(8, "little") + key[8:])
        validators.append(validator)
        balances.append(amount)
    state.validators = validators
    state.balances = balances
    epoch = spec.get_current_epoch(state)
    state.attesting_sets[epoch % spec.ATTESTING_SET_EPOCHS] = spec.AttestingSet(
        epoch=epoch,
        core=list(range(core_size)),
        orbit=list(range(core_size, core_size + orbit_size)),
        orbit_candidate_count=orbit_size,
    )
    period = int(spec.compute_weak_subjectivity_period(state))
    directory = WS / name
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "state.ssz_snappy").write_bytes(snappy.compress(state.encode_bytes()))
    data = {
        "total_core_balance": int(spec.get_total_core_balance(state)),
        "total_active_balance": int(spec.get_total_active_balance(state)),
        "exit_churn_limit": int(spec.get_exit_churn_limit(state)),
        "activation_churn_limit": int(spec.get_activation_churn_limit(state)),
        "consolidation_churn_limit": int(spec.get_consolidation_churn_limit(state)),
        "core_entry_churn_limit": int(spec.get_core_entry_churn_limit(state)),
        "period": period,
    }
    lines = "".join(f"{key}: {value}\n" for key, value in data.items())
    (directory / "data.yaml").write_text(lines)
    return data


@with_phases([PQ])
@with_presets([MAINNET], reason="the reference states have mainnet's core and orbit sizes")
@spec_state_test
def test_ws_period_capped_ring(spec, state):
    """A full core and orbit at 2,048 ETH: the core holds 14,680,064 ETH."""
    data = write_ring(spec, state, "capped_ring", int(spec.MAX_EFFECTIVE_BALANCE_ELECTRA))
    assert data["total_core_balance"] == 14_680_064 * 10**9
    assert data["period"] > int(spec.config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)


@with_phases([PQ])
@with_presets([MAINNET], reason="the reference states have mainnet's core and orbit sizes")
@spec_state_test
def test_ws_period_orbit_32_eth(spec, state):
    """A full core at 2,048 ETH and a full orbit at 32 ETH."""
    data = write_ring(spec, state, "orbit_32_eth", 32 * 10**9)
    assert data["total_core_balance"] == 14_680_064 * 10**9
    assert data["total_active_balance"] == (14_680_064 + 1024 * 32) * 10**9


ETH = 10**9

# Each row holds a name, the core and orbit balances in ETH, three churn limits and the period.
# The churn limits are the exit, activation and consolidation ones in ETH, or None if not pinned.
CORE_ROWS = [
    ("core_1024_capped_orbit", 1024, 2048, (288, 256, 144), 965),
    ("core_1024_uniform_ring", 1024, 1024, (256, 256, 128), 1037),
    ("core_1024_orbit_32_eth", 1024, 32, None, 1146),
    ("core_512_capped_orbit", 512, 2048, (176, 176, 88), 824),
    ("core_512_uniform_ring", 512, 512, (128, 128, 64), 1037),
    ("core_512_orbit_32_eth", 512, 32, None, 1065),
    ("core_128_capped_orbit", 128, 2048, (128, 128, 46), 467),
    ("core_128_uniform_ring", 128, 128, (128, 128, 16), 501),
    ("core_128_orbit_32_eth", 128, 32, None, 504),
]


def check_core_row(spec, state, row):
    name, core, orbit, churns, period = row
    data = write_ring(spec, state, name, orbit * ETH, core * ETH)
    core_size = int(spec.config.CORE_SIZE)
    orbit_size = int(spec.config.ORBIT_SIZE)
    assert data["total_core_balance"] == core_size * core * ETH
    assert data["total_active_balance"] == (core_size * core + orbit_size * orbit) * ETH
    if churns is not None:
        exit_churn, activation_churn, consolidation_churn = churns
        assert data["exit_churn_limit"] == exit_churn * ETH
        assert data["activation_churn_limit"] == activation_churn * ETH
        assert data["consolidation_churn_limit"] == consolidation_churn * ETH
    assert data["period"] == period


@with_phases([PQ])
@with_presets([MAINNET], reason="the reference states have mainnet's core and orbit sizes")
@spec_state_test
def test_ws_period_core_rows(spec, state):
    """Nine rings: a core at 1,024, 512 or 128 ETH, and a capped, uniform or 32 ETH orbit."""
    for row in CORE_ROWS:
        check_core_row(spec, state.copy(), row)
