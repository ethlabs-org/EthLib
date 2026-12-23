"""Write the cases of `minimal/izar` with the Izar executable specification."""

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


def privkey(index):
    return index + 1


# The proposer boost reads the ancestor at the end of the epoch before the previous one.
# So the block is two epochs after the anchor, which is then that ancestor.
BLOCK_SLOT = izar.Slot(FORK_SLOT + 2 * int(izar.SLOTS_PER_EPOCH) + 1)

# One VRF branch serves every validator, since the block is at one slot.
VRF_PROOF = izar.VRFProof(
    data=[izar.Bytes40(b"\x07" * 40)] + [izar.Bytes40()] * int(izar.VRF_TREE_DEPTH)
)


def vrf_root():
    value = izar.compute_vrf_leaf(VRF_PROOF[0], izar.Uint64(BLOCK_SLOT))
    for height in range(izar.VRF_TREE_DEPTH):
        node = VRF_PROOF[height + 1]
        value = izar.shake256(node + value if BLOCK_SLOT // (2**height) % 2 else value + node)
    return value


def izar_anchor():
    """The upgraded state of 64 registered validators, and a block with that state."""
    bls.bls_active = False
    pre = create_genesis_state(
        heze, [heze.MAX_EFFECTIVE_BALANCE] * VALIDATORS, heze.MAX_EFFECTIVE_BALANCE
    )
    heze.process_slots(pre, heze.Slot(FORK_SLOT))
    root = vrf_root()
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
    state = izar.upgrade_to_izar(pre)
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


def next_block(anchor_state, anchor):
    """A self-built block on the anchor, signed by its proposer."""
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
    signature = sign(state, proposer, block, izar.DOMAIN_BEACON_PROPOSER, epoch, 1)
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


def write_on_block(state, anchor):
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


def write_gossip(case, state, anchor, slashing, time_ms):
    store = izar.get_forkchoice_store(state, anchor)
    seen = izar.Seen(**{field.name: set() for field in fields(izar.Seen)})
    data = {"time_ms": time_ms, "outcome": "accept", "reason": "none"}
    try:
        izar.validate_attester_slashing_gossip(seen, store, slashing, izar.Uint64(time_ms))
    except izar.GossipIgnore as error:
        data.update(outcome="ignore", reason=str(error))
    except izar.GossipReject as error:
        data.update(outcome="reject", reason=str(error))
    write(
        f"gossip/attester_slashing/{case}",
        data,
        anchor_state=state,
        anchor_block=anchor,
        attester_slashing=slashing,
    )


def main():
    state, anchor = izar_anchor()
    write_on_block(state, anchor)

    last, past = VALIDATORS - 1, VALIDATORS
    write_slashing("last_index", state, double_vote(state, [OFFENDER, last], [OFFENDER]))
    outside = double_vote(state, [OFFENDER, past], [OFFENDER])
    write_slashing("index_past_registry", state, outside)
    broken = double_vote(state, [OFFENDER, past], [OFFENDER], broken=True)
    write_slashing("invalid_signature_before_index_past_registry", state, broken)

    start = izar.compute_time_at_slot_ms(
        izar.seconds_to_milliseconds(state.genesis_time), izar.Slot(FORK_SLOT)
    )
    # The clock may run ahead, so the topic opens that much before the fork epoch.
    opens = int(start) - int(izar.config.MAXIMUM_GOSSIP_CLOCK_DISPARITY)
    valid = double_vote(state, [OFFENDER], [OFFENDER])
    limit = int(izar.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK)
    over = double_vote(state, list(range(limit // 2 + 1)), list(range(limit // 2)))
    write_gossip("before_fork_epoch", state, anchor, valid, opens - 1)
    write_gossip("at_fork_epoch", state, anchor, valid, opens)
    write_gossip("too_many_signatures_before_fork_epoch", state, anchor, over, opens - 1)
    write_gossip("too_many_signatures_at_fork_epoch", state, anchor, over, opens)


main()
