"""Reference tests of `process_builder_preregistration_request` at PQ."""

from eth_consensus_specs.test.context import MINIMAL, spec_state_test, with_phases, with_presets
from eth_consensus_specs.test.helpers.constants import PQ
from eth_consensus_specs.test.pq.block_processing.test_process_builder_deposit_request import (
    ADDRESS,
    OTHER_ADDRESS,
    builder_credentials,
    builder_index_of,
    fresh_key,
    prepare_xmss_builder_deposit_request,
)

# The specification at the pinned commit tests this step inside its builder deposit tests.
# Those tests yield no state, so they give no reference test of the step.
# The tests below build their states with the helpers of those tests.
# Each one yields the state on both sides of one call of the step.


def prepare_builder_preregistration_request(spec, pubkey, address=ADDRESS):
    """A preregistration of an XMSS public key, with builder credentials of an address."""
    return spec.BuilderPreregistrationRequest(
        pubkey=pubkey, withdrawal_credentials=builder_credentials(spec, address)
    )


def run_builder_preregistration_request_processing(spec, state, request, valid=True):
    """Run `process_builder_preregistration_request`, and yield the states and the request.

    The function never raises.
    When `valid` is false, the request must leave the state unchanged.
    """
    pre_state = state.copy()

    yield "pre", state
    yield "builder_preregistration_request", request

    spec.process_builder_preregistration_request(state, request)

    yield "post", state

    if not valid:
        assert state == pre_state


@with_phases([PQ])
@spec_state_test
def test_builder_preregistration_request(spec, state):
    """A key that no builder holds is stored, as `test_builder_preregistration_stored` checks."""
    request = prepare_builder_preregistration_request(spec, fresh_key(state))

    yield from run_builder_preregistration_request_processing(spec, state, request)

    assert list(state.builder_preregistrations) == [
        spec.BuilderPreregistration(
            pubkey=request.pubkey,
            withdrawal_credentials=request.withdrawal_credentials,
            expiry_epoch=spec.get_current_epoch(state) + spec.PREREGISTRATION_EXPIRY_EPOCHS,
        )
    ]


@with_phases([PQ])
@with_presets([MINIMAL], reason="fills the preregistrations")
@spec_state_test
def test_builder_preregistration_request_full(spec, state):
    """A request is ignored when the state holds `PREREGISTRATIONS_LIMIT` preregistrations."""
    for index in range(spec.PREREGISTRATIONS_LIMIT):
        state.builder_preregistrations.append(
            spec.BuilderPreregistration(pubkey=index.to_bytes(36, "little"))
        )
    request = prepare_builder_preregistration_request(spec, fresh_key(state))

    yield from run_builder_preregistration_request_processing(spec, state, request, valid=False)


@with_phases([PQ])
@spec_state_test
def test_builder_preregistration_request_already_preregistered(spec, state):
    """A second preregistration of a key does not replace the first."""
    pubkey = fresh_key(state)
    spec.process_builder_preregistration_request(
        state, prepare_builder_preregistration_request(spec, pubkey)
    )
    request = prepare_builder_preregistration_request(spec, pubkey, OTHER_ADDRESS)

    yield from run_builder_preregistration_request_processing(spec, state, request, valid=False)


@with_phases([PQ])
@spec_state_test
def test_builder_preregistration_request_registered_key(spec, state):
    """The key of a builder is refused.

    The key is the first of `test_builder_preregistration_refuses_taken_keys`.
    """
    request = prepare_builder_preregistration_request(spec, state.builders[0].pubkey)

    yield from run_builder_preregistration_request_processing(spec, state, request, valid=False)


@with_phases([PQ])
@spec_state_test
def test_builder_preregistration_request_deposited_key(spec, state):
    """The key that a builder deposit named is refused.

    The key is the second of `test_builder_preregistration_refuses_taken_keys`.
    """
    pubkey = fresh_key(state)
    spec.process_builder_deposit_request(state, prepare_xmss_builder_deposit_request(spec, pubkey))
    assert pubkey in [builder.pubkey for builder in state.builders]
    request = prepare_builder_preregistration_request(spec, pubkey)

    yield from run_builder_preregistration_request_processing(spec, state, request, valid=False)


@with_phases([PQ])
@spec_state_test
def test_builder_preregistration_request_returning_builder(spec, state):
    """A former builder whose index was reused preregisters its key again.

    The state follows `test_returning_builder_preregisters_against_front_run`.
    """
    pubkey = fresh_key(state)
    other = fresh_key(state, 1)
    deposit = prepare_xmss_builder_deposit_request(spec, pubkey)
    spec.process_builder_deposit_request(state, deposit)
    first = builder_index_of(state, deposit)
    # The builder exits and is swept, and its index goes to another builder.
    spec.initiate_builder_exit(state, first)
    state.builders[first].balance = 0
    state.builders[first].withdrawable_epoch = spec.get_current_epoch(state)
    spec.process_builder_deposit_request(state, prepare_xmss_builder_deposit_request(spec, other))
    assert pubkey not in [builder.pubkey for builder in state.builders]
    request = prepare_builder_preregistration_request(spec, pubkey)

    yield from run_builder_preregistration_request_processing(spec, state, request)

    stored = spec.get_builder_preregistration(state, pubkey)
    assert stored is not None
    assert stored.withdrawal_credentials == request.withdrawal_credentials
    assert stored.expiry_epoch == spec.get_current_epoch(state) + spec.PREREGISTRATION_EXPIRY_EPOCHS
