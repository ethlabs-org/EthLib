"""Write the cases of `minimal/izar` with the Izar executable specification."""

import hashlib
import sys
from dataclasses import fields
from pathlib import Path

from eth_consensus_specs.heze import minimal as heze
from eth_consensus_specs.izar import minimal as izar
from eth_consensus_specs.test.helpers.genesis import create_genesis_state
from eth_consensus_specs.utils import bls, xmss

import snappy

OUT = Path(sys.argv[1]) / "minimal" / "izar"
VALIDATORS = 64
# The one validator that every slashing names.
OFFENDER = 5
FORK_EPOCH = 2
FORK_SLOT = FORK_EPOCH * int(izar.SLOTS_PER_EPOCH)

EARLIER_FORKS = ("ALTAIR", "BELLATRIX", "CAPELLA", "DENEB", "ELECTRA", "FULU", "GLOAS", "HEZE")
schedule = {f"{fork}_FORK_EPOCH": 0 for fork in EARLIER_FORKS}
heze.config = heze.config._replace(**{key: heze.Epoch(0) for key in schedule})
izar.config = izar.config._replace(
    **{key: izar.Epoch(0) for key in schedule}, IZAR_FORK_EPOCH=izar.Epoch(FORK_EPOCH)
)


# Every call of `xmss_verify` since the last case: the SHA-256 of its input, and its verdict.
verifications = {}
library_verify = xmss.Verify


def recorded_verify(pubkey, message, signature):
    verdict = library_verify(pubkey, message, signature)
    # The three parts have fixed lengths, 40, 40 and 2264 bytes, so the hash binds each of them.
    data = bytes(pubkey) + bytes(message) + bytes(signature)
    verifications[hashlib.sha256(data).hexdigest()] = verdict
    return verdict


xmss.Verify = recorded_verify


def privkey(index):
    return index + 1


# The proposer boost reads the ancestor at the end of the epoch before the previous one.
# So the block is two epochs after the anchor, which is then that ancestor.
BLOCK_SLOT = izar.Slot(FORK_SLOT + 2 * int(izar.SLOTS_PER_EPOCH) + 1)

# One VRF branch serves every validator, since a validator proposes at one slot.
VRF_PROOF = izar.VRFProof(
    data=[izar.Bytes40(b"\x07" * 40)] + [izar.Bytes40()] * int(izar.VRF_TREE_DEPTH)
)


def vrf_root(slot):
    """The root under which the branch reveals its secret at a slot."""
    value = izar.compute_vrf_leaf(VRF_PROOF[0], izar.Uint64(slot))
    for height in range(izar.VRF_TREE_DEPTH):
        node = VRF_PROOF[height + 1]
        value = izar.shake256(node + value if slot // (2**height) % 2 else value + node)
    return value


def heze_anchor():
    """The Heze state at the fork slot, with 64 registered validators."""
    bls.bls_active = False
    pre = create_genesis_state(
        heze, [heze.MAX_EFFECTIVE_BALANCE] * VALIDATORS, heze.MAX_EFFECTIVE_BALANCE
    )
    heze.process_slots(pre, heze.Slot(FORK_SLOT))
    root = vrf_root(BLOCK_SLOT)
    for index in range(VALIDATORS):
        pre.validators[index].withdrawal_credentials = b"\x01" + b"\x00" * 11 + b"\x33" * 20
        pre.validator_pq_registrations.append(
            heze.ValidatorPQRegistration(
                validator_index=index,
                target_index=index,
                slot=0,
                sweep_threshold=0,
                pq_data=bytes(xmss.SkToPk(privkey(index))) + bytes(root),
            )
        )
    return pre


def izar_anchor():
    """The upgraded state of 64 registered validators, and a block with that state."""
    state = izar.upgrade_to_izar(heze_anchor())
    body = izar.BeaconBlockBody()
    state.latest_block_header = izar.BeaconBlockHeader(
        slot=state.slot, body_root=izar.hash_tree_root(body)
    )
    anchor = izar.BeaconBlock(slot=state.slot, state_root=izar.hash_tree_root(state), body=body)
    return state, anchor


def sign(state, index, obj, domain_type, epoch, leaf):
    domain = izar.get_domain(state, domain_type, epoch)
    message = izar.compute_signing_root(obj, domain)
    return izar.XMSSSignature(
        izar.xmss_sign(izar.Bytes32(privkey(index).to_bytes(32, "big")), leaf, message)
    )


def next_block(anchor_state, anchor, domain_type=izar.DOMAIN_BEACON_PROPOSER):
    """A self-built block on the anchor, signed by its proposer under a domain."""
    state = anchor_state.copy()
    izar.process_slots(state, BLOCK_SLOT)
    proposer = izar.get_beacon_proposer_index(state)
    bid = izar.ExecutionPayloadBid(
        parent_block_hash=state.latest_block_hash,
        parent_block_root=izar.hash_tree_root(anchor),
        block_hash=b"\x22" * 32,
        prev_randao=izar.get_randao_mix(state, izar.get_current_epoch(state)),
        gas_limit=state.latest_execution_payload_bid.gas_limit,
        builder_index=izar.BUILDER_INDEX_SELF_BUILD,
        slot=BLOCK_SLOT,
        execution_requests_root=izar.hash_tree_root(izar.ExecutionRequests()),
    )
    block = izar.BeaconBlock(
        slot=BLOCK_SLOT,
        proposer_index=proposer,
        parent_root=izar.hash_tree_root(anchor),
        body=izar.BeaconBlockBody(
            randao_reveal=VRF_PROOF,
            signed_execution_payload_bid=izar.SignedExecutionPayloadBid(message=bid),
        ),
    )
    izar.process_block(state, block)
    block.state_root = izar.hash_tree_root(state)
    epoch = izar.get_current_epoch(state)
    signature = sign(state, proposer, block, domain_type, epoch, 1)
    return izar.SignedBeaconBlock(message=block, signature=signature)


def double_vote(state, first, second, broken=False):
    """A slashing of two votes with one target, each signed by the validators it names."""

    def vote(indices, head):
        data = izar.AttestationData(
            slot=state.slot,
            beacon_block_root=head * 32,
            source=state.current_justified_checkpoint,
            target=izar.Checkpoint(epoch=FORK_EPOCH, root=head * 32),
        )
        signatures = [
            sign(state, index, data, izar.DOMAIN_BEACON_ATTESTER, data.target.epoch, 2)
            for index in indices
        ]
        if broken:
            signatures[0] = izar.XMSSSignature()
        return izar.IndexedAttestation(
            attesting_indices=izar.AttestingIndices(data=indices),
            data=data,
            signature=izar.XMSSSignatures(data=signatures),
        )

    return izar.AttesterSlashing(
        attestation_1=vote(first, b"\x01"), attestation_2=vote(second, b"\x02")
    )


def write(case, data, **objects):
    path = OUT / case
    path.mkdir(parents=True, exist_ok=True)
    for name, obj in objects.items():
        (path / f"{name}.ssz_snappy").write_bytes(snappy.compress(izar.ssz_serialize(obj)))
    lines = [f"{key}: {value}\n" for key, value in data.items()]
    (path / "data.yaml").write_text("".join(lines))
    calls = [f"'0x{digest}': {str(verdict).lower()}\n" for digest, verdict in verifications.items()]
    (path / "xmss_verify.yaml").write_text("".join(calls))
    verifications.clear()


def write_on_block(state, anchor):
    """The block that the store takes, and the state after it."""
    block = next_block(state, anchor)
    store = izar.get_forkchoice_store(state, anchor)
    izar.on_tick(store, izar.compute_time_at_slot_ms(store.genesis_time_ms, BLOCK_SLOT))
    izar.on_block(store, block)
    root = izar.hash_tree_root(block.message)
    assert store.blocks[root] == block.message
    timeliness = store.payload_timeliness_vote[root]
    availability = store.payload_data_availability_vote[root]
    assert set(timeliness) == set(availability) == {None}
    digest = izar.compute_fork_digest(state.genesis_validators_root, izar.Epoch(FORK_EPOCH))
    write(
        "fork_choice/on_block/izar_block",
        {
            "time_ms": store.time_ms,
            "block_root": f"'0x{bytes(root).hex()}'",
            "head_root": f"'0x{bytes(izar.get_head(store).root).hex()}'",
            "state_root": f"'0x{bytes(izar.hash_tree_root(store.block_states[root])).hex()}'",
            "empty_timeliness_votes": len(timeliness),
            "empty_availability_votes": len(availability),
            "fork_digest": f"'0x{bytes(digest).hex()}'",
        },
        anchor_state=state,
        anchor_block=anchor,
        block=block,
    )
    return block, store.block_states[root]


def write_rejected_block(case, state, anchor, block):
    """A block that the store rejects for the signature of its proposer."""
    store = izar.get_forkchoice_store(state, anchor)
    izar.on_tick(store, izar.compute_time_at_slot_ms(store.genesis_time_ms, BLOCK_SLOT))
    try:
        izar.on_block(store, block)
    except AssertionError:
        assert list(verifications.values()) == [False]
    else:
        raise ValueError(f"{case} is accepted")
    data = {"time_ms": store.time_ms, "raises": "AssertionError"}
    write(
        f"fork_choice/on_block/{case}", data, anchor_state=state, anchor_block=anchor, block=block
    )


def write_envelope(case, state, block, domain_type):
    """The envelope of a self-built block, signed by the proposer under a domain."""
    bid = state.latest_execution_payload_bid
    envelope = izar.ExecutionPayloadEnvelope(
        payload=izar.ExecutionPayload(
            parent_hash=state.latest_block_hash,
            prev_randao=bid.prev_randao,
            gas_limit=bid.gas_limit,
            timestamp=izar.compute_time_at_slot(state.genesis_time, state.slot),
            block_hash=bid.block_hash,
            withdrawals=state.payload_expected_withdrawals,
            slot_number=state.slot,
        ),
        builder_index=izar.BUILDER_INDEX_SELF_BUILD,
        beacon_block_root=izar.hash_tree_root(block.message),
        parent_beacon_block_root=block.message.parent_root,
    )
    epoch = izar.get_current_epoch(state)
    signature = sign(state, block.message.proposer_index, envelope, domain_type, epoch, 3)
    signed = izar.SignedExecutionPayloadEnvelope(message=envelope, signature=signature)
    data = {"outcome": "accept"}
    try:
        izar.verify_execution_payload_envelope(state, signed, izar.EXECUTION_ENGINE)
    except AssertionError:
        assert list(verifications.values()) == [False]
        data = {"raises": "AssertionError"}
    write(f"operations/execution_payload_envelope/{case}", data, pre=state, signed_envelope=signed)


def write_slashing(case, state, slashing):
    post = state.copy()
    try:
        izar.process_attester_slashing(post, slashing)
    except (AssertionError, IndexError) as error:
        data = {"raises": type(error).__name__}
        write(f"operations/attester_slashing/{case}", data, pre=state, attester_slashing=slashing)
    else:
        root = f"'0x{bytes(izar.hash_tree_root(post)).hex()}'"
        data = {"post_root": root}
        write(f"operations/attester_slashing/{case}", data, pre=state, attester_slashing=slashing)


def write_gossip(topic, case, state, anchor, message, time_ms):
    """What the checks of a topic answer to a message, on the store of the anchor."""
    store = izar.get_forkchoice_store(state, anchor)
    validate = getattr(izar, f"validate_{topic}_gossip")
    seen = izar.Seen(**{field.name: set() for field in fields(izar.Seen)})
    data = {"time_ms": time_ms, "outcome": "accept", "reason": "none"}
    try:
        validate(seen, store, message, izar.Uint64(time_ms))
    except izar.GossipIgnore as error:
        data.update(outcome="ignore", reason=str(error))
    except izar.GossipReject as error:
        data.update(outcome="reject", reason=str(error))
    write(
        f"gossip/{topic}/{case}",
        data,
        anchor_state=state,
        anchor_block=anchor,
        **{topic: message},
    )
    return data


def block_vote(state, anchor):
    """An attestation of the first committee at the anchor slot, signed by each of its members."""
    epoch = izar.compute_epoch_at_slot(state.slot)
    committee = izar.get_beacon_committee(state, state.slot, izar.CommitteeIndex(0))
    data = izar.AttestationData(
        slot=state.slot,
        index=0,
        beacon_block_root=izar.hash_tree_root(anchor),
        source=state.current_justified_checkpoint,
        target=izar.Checkpoint(epoch=epoch, root=izar.hash_tree_root(anchor)),
    )
    empty = [False] * (int(izar.MAX_COMMITTEES_PER_SLOT) - 1)
    return izar.Attestation(
        aggregation_bits=izar.AggregationBits(data=[True] * len(committee)),
        data=data,
        signature=izar.XMSSSignatures(
            data=[
                sign(state, index, data, izar.DOMAIN_BEACON_ATTESTER, epoch, 3)
                for index in committee
            ]
        ),
        committee_bits=izar.CommitteeBits(data=[True] + empty),
    )


def drop_last_signature(signed):
    signed.signature = izar.XMSSSignatures(data=list(signed.signature)[:-1])


def append_signature(signed):
    signatures = list(signed.signature)
    signed.signature = izar.XMSSSignatures(data=[*signatures, signatures[0]])


def write_block_gossip(state, anchor, block):
    """A block below, at and above the limit on the signatures of its slashings.

    Then blocks whose attestation or slashing has one signature for each set bit or index.
    Each of those also has a form with one signature fewer, and one with one more.
    Then blocks that fail two checks, each rejected for the first.
    """
    start = izar.seconds_to_milliseconds(state.genesis_time)
    time_ms = int(izar.compute_time_at_slot_ms(start, BLOCK_SLOT))
    write_gossip("beacon_block", "valid", state, anchor, block, time_ms)
    half = int(izar.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK) // 2
    epoch = izar.compute_epoch_at_slot(BLOCK_SLOT)

    def signed_with(attestations=(), slashings=(), parent=None):
        # The topic counts the signatures, and leaves the operations to the block's own checks.
        message = block.message.copy()
        if parent is not None:
            message.parent_root = parent
        message.body.attestations = izar.Attestations(data=list(attestations))
        message.body.attester_slashings = izar.AttesterSlashings(data=list(slashings))
        signature = sign(
            state, message.proposer_index, message, izar.DOMAIN_BEACON_PROPOSER, epoch, 1
        )
        return izar.SignedBeaconBlock(message=message, signature=signature)

    for case, first in (("signatures_at_limit", half), ("too_many_signatures", half + 1)):
        slashing = double_vote(state, list(range(first)), list(range(half)))
        signed = signed_with(slashings=[slashing])
        write_gossip("beacon_block", case, state, anchor, signed, time_ms)

    wrong = "attestation has the wrong number of signatures"
    for case, change, reason in (
        ("valid_attestation_signatures", None, "none"),
        ("attestation_one_signature_short", drop_last_signature, wrong),
        ("attestation_one_signature_extra", append_signature, wrong),
    ):
        vote = block_vote(state, anchor)
        if change:
            change(vote)
        signed = signed_with(attestations=[vote])
        data = write_gossip("beacon_block", case, state, anchor, signed, time_ms)
        assert data["reason"] == reason, (case, data)
    for case, number, change in (
        ("valid_attester_slashing_signatures", 1, None),
        ("attester_slashing_one_signature_short_1", 1, drop_last_signature),
        ("attester_slashing_one_signature_short_2", 2, drop_last_signature),
        ("attester_slashing_one_signature_extra_1", 1, append_signature),
        ("attester_slashing_one_signature_extra_2", 2, append_signature),
    ):
        slashing = double_vote(state, [OFFENDER, OFFENDER + 1], [OFFENDER, OFFENDER + 1])
        if change:
            change((slashing.attestation_1, slashing.attestation_2)[number - 1])
        signed = signed_with(slashings=[slashing])
        data = write_gossip("beacon_block", case, state, anchor, signed, time_ms)
        reason = f"attester slashing attestation {number} has the wrong number of signatures"
        assert data["reason"] == (reason if change else "none"), (case, data)

    def short_vote(bits):
        # The topic never verifies an attestation's signatures, so empty ones stand in for them.
        return izar.Attestation(
            aggregation_bits=izar.AggregationBits(data=[True] * bits),
            signature=izar.XMSSSignatures(data=[izar.XMSSSignature()] * (bits - 1)),
        )

    def shortened(first, second, numbers):
        slashing = double_vote(state, first, second)
        for number in numbers:
            drop_last_signature((slashing.attestation_1, slashing.attestation_2)[number - 1])
        return slashing

    def write_rejected(case, signed, reason):
        data = write_gossip("beacon_block", case, state, anchor, signed, time_ms)
        assert (data["outcome"], data["reason"]) == ("reject", reason), (case, data)
        # Each check that fails comes before the proposer's signature, so nothing is verified.
        trace = OUT / "gossip" / "beacon_block" / case / "xmss_verify.yaml"
        assert trace.read_text() == "", case

    # Blocks that fail two checks: the topic gives the reason of the first in its order.
    too_many = "too many signatures"
    unknown = izar.Root(b"\x09" * 32)
    assert unknown != block.message.parent_root
    # 65 slashing signatures, one over their limit, ahead of an attestation one signature short.
    over = double_vote(state, list(range(half + 1)), list(range(half)))
    write_rejected(
        "too_many_signatures_before_attestation_signatures",
        signed_with(attestations=[short_vote(2)], slashings=[over]),
        too_many,
    )
    # 129 set bits, one over the limit, in an attestation with 128 signatures.
    bits = int(izar.MAX_ATTESTATION_SIGNATURES_PER_BLOCK) + 1
    encoded = izar.ssz_serialize(signed_with(attestations=[short_vote(bits)]))
    decoded = izar.ssz_deserialize(izar.SignedBeaconBlock, encoded)
    wide = decoded.message.body.attestations[0]
    assert len(wide.aggregation_bits) == bits
    assert izar.get_set_bit_count(wide.aggregation_bits) == bits
    assert len(wide.signature) == bits - 1
    write_rejected(
        "too_many_attestation_signatures_before_attestation_signatures", decoded, too_many
    )
    write_rejected(
        "attestation_signatures_before_attester_slashing_signatures",
        signed_with(attestations=[short_vote(2)], slashings=[shortened([0, 1], [0, 1], [1])]),
        wrong,
    )
    write_rejected(
        "attester_slashing_both_attestations_one_signature_short",
        signed_with(slashings=[shortened([0, 1], [0, 1], [1, 2])]),
        "attester slashing attestation 1 has the wrong number of signatures",
    )
    # Attestation 2 of the first slashing comes before attestation 1 of the second.
    write_rejected(
        "attester_slashing_signatures_in_slashing_order",
        signed_with(slashings=[shortened([0, 1], [0, 1], [2]), shortened([2, 3], [2, 3], [1])]),
        "attester slashing attestation 2 has the wrong number of signatures",
    )
    write_rejected(
        "attestation_signatures_before_unknown_parent",
        signed_with(attestations=[short_vote(2)], parent=unknown),
        wrong,
    )
    write_rejected(
        "too_many_signatures_before_unknown_parent",
        signed_with(slashings=[over], parent=unknown),
        too_many,
    )


def main():
    state, anchor = izar_anchor()
    block, block_state = write_on_block(state, anchor)
    write_envelope("self_build", block_state, block, izar.DOMAIN_BEACON_BUILDER)
    write_envelope("wrong_message", block_state, block, izar.DOMAIN_BEACON_PROPOSER)

    # The proposer signs under the domain of attesters, so it signs another message.
    wrong_domain = next_block(state, anchor, izar.DOMAIN_BEACON_ATTESTER)
    write_rejected_block("wrong_message", state, anchor, wrong_domain)
    # The registry gives the proposer the key of the next validator.
    proposer = int(block.message.proposer_index)
    other = state.copy()
    other.validators[proposer].pubkey = state.validators[(proposer + 1) % VALIDATORS].pubkey
    other_anchor = anchor.copy()
    other_anchor.state_root = izar.hash_tree_root(other)
    wrong_key = next_block(other, other_anchor)
    assert wrong_key.message.proposer_index == proposer
    write_rejected_block("wrong_key", other, other_anchor, wrong_key)

    last, past = VALIDATORS - 1, VALIDATORS
    write_slashing("last_index", state, double_vote(state, [OFFENDER, last], [OFFENDER]))
    outside = double_vote(state, [OFFENDER, past], [OFFENDER])
    write_slashing("index_past_registry", state, outside)
    broken = double_vote(state, [OFFENDER, past], [OFFENDER], broken=True)
    write_slashing("invalid_signature_before_index_past_registry", state, broken)
    # The votes that `state` accepts, against another key and against another signing domain.
    votes = double_vote(state, [OFFENDER], [OFFENDER])
    other = state.copy()
    other.validators[OFFENDER].pubkey = state.validators[OFFENDER + 1].pubkey
    write_slashing("wrong_key", other, votes)
    other = state.copy()
    other.genesis_validators_root = izar.Root(b"\x01" * 32)
    write_slashing("wrong_message", other, votes)

    start = izar.compute_time_at_slot_ms(
        izar.seconds_to_milliseconds(state.genesis_time), izar.Slot(FORK_SLOT)
    )
    # On minimal the pause never starts before Izar. Sample both sides of the clock boundary.
    boundary = int(start) - int(izar.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY)
    valid = double_vote(state, [OFFENDER], [OFFENDER])
    limit = int(izar.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK)
    over = double_vote(state, list(range(limit // 2 + 1)), list(range(limit // 2)))
    # The two lists together count against the limit, however they share it.
    at_limit = double_vote(state, list(range(limit // 2)), list(range(limit // 2)))
    uneven = double_vote(state, [0], list(range(limit)))
    for case, slashing, time_ms in [
        ("before_fork_epoch", valid, boundary - 1),
        ("at_fork_epoch", valid, boundary),
        ("too_many_signatures_before_fork_epoch", over, boundary - 1),
        ("too_many_signatures_at_fork_epoch", over, boundary),
        ("signatures_at_limit", at_limit, boundary),
        ("too_many_signatures_uneven", uneven, boundary),
    ]:
        write_gossip("attester_slashing", case, state, anchor, slashing, time_ms)
    write_block_gossip(state, anchor, block)


if __name__ == "__main__":
    main()
