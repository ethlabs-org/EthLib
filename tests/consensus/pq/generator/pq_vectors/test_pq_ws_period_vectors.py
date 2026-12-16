"""Write the PQ weak subjectivity period known answers from the executable specification."""

# Each case holds a mainnet PQ state, snappy-compressed.
# Its current attesting set holds a full core and a full orbit.
# Its `data.yaml` holds the period that `compute_weak_subjectivity_period` returns there.
# It also holds the core and active totals and the four churn limits that the period reads.
#
# The capped ring holds every member at 2,048 ETH. The second case holds the orbit at 32 ETH.

import os
from pathlib import Path

from eth_consensus_specs.test.context import spec_state_test, with_phases, with_presets
from eth_consensus_specs.test.helpers.constants import MAINNET, PQ

import snappy

OUT = Path(os.environ["PQ_VECTORS_OUT"])

WS = OUT / "mainnet/pq/weak_subjectivity/period"


def write_ring(spec, state, name, orbit_balance):
    """Fill the current attesting set with a full core at 2,048 ETH and a full orbit."""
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
        amount = cap if index < core_size else orbit_balance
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
