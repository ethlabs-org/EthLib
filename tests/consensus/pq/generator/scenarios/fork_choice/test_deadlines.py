"""The deadlines of a slot, which Gloas moves for three duties and adds for the payload."""

# The specification's tests read these deadlines only to choose a time, and record none of them.

from eth_consensus_specs.test.context import spec_configured_state_test, with_fulu_and_later
from eth_consensus_specs.test.helpers.forks import is_post_gloas, is_post_izar


def deadlines(spec):
    """The deadlines that the specification defines at a fork, by the name of their function."""
    names = ["get_proposer_reorg_cutoff_ms", "get_attestation_due_ms"]
    # Izar has no aggregates and no sync committee.
    if not is_post_izar(spec):
        names += ["get_aggregate_due_ms", "get_sync_message_due_ms", "get_contribution_due_ms"]
    if is_post_gloas(spec):
        names += ["get_payload_due_ms", "get_payload_attestation_due_ms"]
    return names


# In the configurations several duties share a deadline.
# Here each has its own, so that a duty with the deadline of another gives another number.
# In a slot of 6,000 ms or of 12,000 ms, some of them round down and the others round up.
DISTINCT = {
    "PROPOSER_REORG_CUTOFF_BPS": 1667,
    "ATTESTATION_DUE_BPS": 3334,
    "AGGREGATE_DUE_BPS": 6668,
    "SYNC_MESSAGE_DUE_BPS": 3337,
    "CONTRIBUTION_DUE_BPS": 6671,
    "ATTESTATION_DUE_BPS_GLOAS": 2501,
    "AGGREGATE_DUE_BPS_GLOAS": 5002,
    "SYNC_MESSAGE_DUE_BPS_GLOAS": 2503,
    "CONTRIBUTION_DUE_BPS_GLOAS": 5004,
    "PAYLOAD_DUE_BPS": 7506,
    "PAYLOAD_ATTESTATION_DUE_BPS": 7508,
}


def run_deadlines(spec):
    # No other deadline is defined at the fork.
    assert {name for name in dir(spec) if name.endswith("_due_ms")} <= set(deadlines(spec))
    yield "deadlines", "data", {name: int(getattr(spec, name)()) for name in deadlines(spec)}


@with_fulu_and_later
@spec_configured_state_test({}, activate_at_genesis=True)
def test_configured(spec, state):
    yield from run_deadlines(spec)


@with_fulu_and_later
@spec_configured_state_test(DISTINCT, activate_at_genesis=True)
def test_distinct(spec, state):
    yield from run_deadlines(spec)
