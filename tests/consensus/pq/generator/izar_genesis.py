"""The Izar state at genesis and its two votes of slot 0, for the genesis-slot tests of PR 6077."""

# The first test is `test_is_valid_single_attestation_for_block__genesis_slot`.
# The second is its `_payload_present` form.
# Both are in `test/izar/unittests/validator/test_validator.py`.
# They start from the genesis state of `spec_state_test`, not from the anchor at slot 16.
# The collector cases and the block case build the same state, votes and attestation here.
# So the block carries what the collector returns.

from eth_consensus_specs.test.helpers.attestations import build_attestation_data
from eth_consensus_specs.test.helpers.genesis import create_genesis_state
from izar_vectors import VALIDATORS, izar, sign, xmss

# The slot of the proposal that collects the votes of slot 0.
PROPOSAL_SLOT = 1


def genesis_state():
    """The genesis state of `spec_state_test` for Izar: 64 validators, 8 builders, slot 0."""
    balances = [izar.MAX_EFFECTIVE_BALANCE] * (int(izar.SLOTS_PER_EPOCH) * 8)
    assert len(balances) == VALIDATORS
    return create_genesis_state(
        spec=izar,
        validator_balances=balances,
        activation_threshold=izar.MIN_ACTIVATION_BALANCE,
        builder_count=8,
    )


def genesis_vote(state, index, leaf):
    """The vote of slot 0 of the first member of the first committee, with a data index.

    It is signed after its index is set, with the attester's own key, at its own leaf.
    """
    assert xmss.xmss_active
    data = build_attestation_data(izar, state, state.slot, 0)
    data.index = index
    attester = izar.get_beacon_committee(state, data.slot, izar.CommitteeIndex(0))[0]
    signature = sign(state, attester, data, izar.DOMAIN_BEACON_ATTESTER, data.target.epoch, leaf)
    # The signature itself verifies, so a case can reject the vote only for its data.
    domain = izar.get_domain(state, izar.DOMAIN_BEACON_ATTESTER, data.target.epoch)
    message = izar.compute_signing_root(data, domain)
    assert izar.xmss_verify(state.validators[attester].pubkey, message, signature)
    return izar.SingleAttestation(
        committee_index=0, attester_index=attester, data=data, signature=signature
    )


def genesis_votes():
    """The genesis state, the proposal state of slot 1, and the votes with data index 0 and 1."""
    state = genesis_state()
    assert state.slot == 0
    proposal = state.copy()
    izar.process_slots(proposal, izar.Slot(PROPOSAL_SLOT))
    votes = [genesis_vote(state, 0, 0), genesis_vote(state, 1, 1)]
    # The asserts below are the preconditions of the tests.
    # The target is the current epoch, 0, and the source is the current justified checkpoint.
    # A vote of slot 0 is for the block of its own slot.
    assert izar.get_current_epoch(proposal) == 0
    for vote in votes:
        assert vote.data.slot == 0 and vote.data.target.epoch == 0
        assert vote.data.source == proposal.current_justified_checkpoint
        assert izar.is_attestation_same_slot(proposal, vote.data)
    return state, proposal, votes


def genesis_attestations(proposal, vote):
    """The attestations that the proposal collects from the index-0 vote alone.

    The expectation is independent: one attestation of the vote's data and signature.
    Only the bit of the first seat of committee 0 is set, and only committee 0 is marked.
    """
    result = izar.compute_block_attestations(proposal, [vote], [])
    committee = izar.get_beacon_committee(proposal, vote.data.slot, izar.CommitteeIndex(0))
    assert len(result) == 1
    (attestation,) = result
    assert attestation.data == vote.data
    assert [bool(bit) for bit in attestation.aggregation_bits] == [True] + [False] * (
        len(committee) - 1
    )
    assert [index for index, bit in enumerate(attestation.committee_bits) if bit] == [0]
    assert list(attestation.signature) == [vote.signature]
    return result
