"""Write the cases of the validator and builder duties with the Izar executable specification."""

# They cover the signature checks, the signing duties and the attestations that a proposer collects.
# They also cover the roots of the attestation types, and the weak subjectivity period.

import contextlib

from eth_consensus_specs.izar import mainnet
from izar_genesis import genesis_attestations, genesis_votes
from izar_vectors import (
    OUT,
    VALIDATORS,
    double_vote,
    izar,
    izar_anchor,
    privkey,
    sign,
    xmss,
)
from ssz.exceptions import SSZValueError

import snappy

ETH = 10**9
# The leaves of a test key are 0 to 1,023, and the high leaf is the last one.
LAST_LEAF = xmss.TEST_KEY_LEAVES - 1
LEAVES = (5, LAST_LEAF)
BUILDER_KEY = 100


def seed(number):
    return izar.Bytes32(privkey(number).to_bytes(32, "big"))


def write(case, data, **objects):
    """A case of plain SSZ objects and a `data.yaml`."""
    path = OUT / case
    path.mkdir(parents=True)
    for name, obj in objects.items():
        (path / f"{name}.ssz").write_bytes(izar.ssz_serialize(obj))
    (path / "data.yaml").write_text("".join(f"{key}: {value}\n" for key, value in data.items()))


def duty_state():
    """The state of the anchor, with a builder that has an XMSS key, and with its block."""
    state, anchor = izar_anchor()
    state.builders = izar.Builders(
        data=[
            izar.Builder(
                pubkey=xmss.SkToPk(privkey(BUILDER_KEY)),
                version=0,
                execution_address=b"\x55" * 20,
                balance=50 * ETH,
                deposit_epoch=0,
                withdrawable_epoch=izar.FAR_FUTURE_EPOCH,
            )
        ]
    )
    anchor.state_root = izar.hash_tree_root(state)
    return state, anchor


# The objects that the duties sign


def envelope(state, builder_index):
    return izar.ExecutionPayloadEnvelope(
        payload=izar.ExecutionPayload(gas_limit=30_000_000, slot_number=state.slot),
        builder_index=builder_index,
        beacon_block_root=b"\x11" * 32,
        parent_beacon_block_root=state.latest_block_header.parent_root,
    )


def ptc_message(state):
    return izar.PayloadAttestationMessage(
        validator_index=0,
        data=izar.PayloadAttestationData(
            beacon_block_root=b"\x22" * 32,
            slot=state.slot,
            payload_present=True,
            blob_data_available=False,
        ),
    )


def preferences(state, anchor, leaf):
    """The signed preferences of validator 0, as its duty returns them.

    The slot is two epochs on, so that its dependent root is that of the anchor.
    """
    return izar.get_signed_proposer_preferences(
        izar.get_forkchoice_store(state, anchor),
        state,
        izar.hash_tree_root(anchor),
        izar.Slot(state.slot + 2 * izar.SLOTS_PER_EPOCH),
        izar.ValidatorIndex(0),
        izar.ExecutionAddress(b"\x44" * 20),
        izar.Uint64(30_000_000),
        seed(0),
        izar.Uint64(leaf),
    )


def write_signatures(state, anchor):
    """The checks of three signed messages, at two leaves of the key and by another key."""

    def message_check(message):
        domain = izar.get_domain(
            state, izar.DOMAIN_PTC_ATTESTER, izar.compute_epoch_at_slot(message.data.slot)
        )
        root = izar.compute_signing_root(message.data, domain)
        # The check of `on_payload_attestation_message`.
        return izar.xmss_verify(
            state.validators[message.validator_index].pubkey, root, message.signature
        )

    def preferences_check(signed):
        epoch = izar.compute_epoch_at_slot(signed.message.proposal_slot)
        domain = izar.compute_domain(
            izar.DOMAIN_PROPOSER_PREFERENCES,
            izar.compute_fork_version(epoch),
            state.genesis_validators_root,
        )
        root = izar.compute_signing_root(signed.message, domain)
        # The check of the `proposer_preferences` topic.
        pubkey = state.validators[signed.message.validator_index].pubkey
        return izar.xmss_verify(pubkey, root, signed.signature)

    def write_case(kind, name, signed, check, expected):
        output = check(signed)
        assert output == expected, name
        data = {"output": str(output).lower()}
        write(f"signatures/{kind}/{name}", data, pre=state, **{f"signed_{kind}": signed})

    proposer = int(state.latest_block_header.proposer_index)
    own = envelope(state, izar.BUILDER_INDEX_SELF_BUILD)
    for name, message, number, leaf, expected in [
        ("self_build", own, proposer, 5, True),
        ("self_build_high_leaf", own, proposer, LAST_LEAF, True),
        ("self_build_other_key", own, proposer + 1, 5, False),
        ("builder", envelope(state, 0), BUILDER_KEY, 5, True),
        ("builder_other_key", envelope(state, 0), proposer, 5, False),
    ]:
        signature = izar.get_execution_payload_envelope_signature(
            state, message, seed(number), izar.Uint64(leaf)
        )
        signed = izar.SignedExecutionPayloadEnvelope(message=message, signature=signature)
        write_case(
            "execution_payload_envelope",
            name,
            signed,
            lambda one: izar.verify_execution_payload_envelope_signature(state, one),
            expected,
        )
    message = ptc_message(state)
    signed = preferences(state, anchor, 5)
    domain = izar.compute_domain(
        izar.DOMAIN_PROPOSER_PREFERENCES,
        izar.compute_fork_version(izar.get_current_epoch(state)),
        state.genesis_validators_root,
    )
    root = izar.compute_signing_root(signed.message, domain)
    for name, number, leaf, expected in [
        ("valid", 0, 5, True),
        ("high_leaf", 0, LAST_LEAF, True),
        ("other_key", 1, 5, False),
    ]:
        vote = message.copy()
        vote.signature = izar.get_payload_attestation_message_signature(
            state, message, seed(number), izar.Uint64(leaf)
        )
        write_case("payload_attestation_message", name, vote, message_check, expected)
        choice = signed.copy()
        choice.signature = izar.xmss_sign(seed(number), izar.Uint64(leaf), root)
        write_case("proposer_preferences", name, choice, preferences_check, expected)


def write_signing(state, anchor):
    """The signature of each duty, at two leaves, and one leaf that the key does not have."""

    def write_case(duty, name, obj, number, leaf, signature):
        data = {
            "privkey": f"'0x{bytes(seed(number)).hex()}'",
            "leaf_index": leaf,
            "key_first_leaf": 0,
            "key_last_leaf": LAST_LEAF,
        }
        if signature is None:
            data["raises"] = "true"
        else:
            data["signature"] = f"'0x{bytes(signature).hex()}'"
        write(f"signing/{duty}/{name}", data, pre=state, object=obj)

    block = izar.BeaconBlock(
        slot=state.slot + 1, proposer_index=state.proposer_lookahead[1], parent_root=b"\x66" * 32
    )
    member = izar.get_beacon_committee(state, state.slot, izar.CommitteeIndex(0))[0]
    vote = izar.AttestationData(
        slot=state.slot,
        beacon_block_root=b"\x01" * 32,
        source=state.current_justified_checkpoint,
        target=izar.Checkpoint(epoch=izar.get_current_epoch(state), root=b"\x02" * 32),
    )
    bid = izar.ExecutionPayloadBid(
        slot=state.slot, builder_index=0, value=ETH, block_hash=b"\x22" * 32
    )
    duties = [
        ("block", block, int(block.proposer_index), izar.get_block_signature),
        ("attestation", vote, int(member), izar.get_attestation_signature),
        (
            "payload_attestation_message",
            ptc_message(state),
            0,
            izar.get_payload_attestation_message_signature,
        ),
        ("execution_payload_bid", bid, BUILDER_KEY, izar.get_execution_payload_bid_signature),
        (
            "execution_payload_envelope",
            envelope(state, izar.BUILDER_INDEX_SELF_BUILD),
            int(state.latest_block_header.proposer_index),
            izar.get_execution_payload_envelope_signature,
        ),
    ]
    for leaf in LEAVES:
        for duty, obj, number, duty_signature in duties:
            signature = duty_signature(state, obj, seed(number), izar.Uint64(leaf))
            write_case(duty, f"leaf_{leaf}", obj, number, leaf, signature)
        signed = preferences(state, anchor, leaf)
        case = ("proposer_preferences", f"leaf_{leaf}", signed.message, 0, leaf)
        write_case(*case, signed.signature)
    # The library refuses this leaf; the test helper would take it modulo the size of the key.
    with contextlib.suppress(BaseException):
        xmss._secret_key(bytes(seed(0))).sign(bytes(40), LAST_LEAF + 1)
        raise SystemExit("the library signed outside the key")
    write_case("block", "leaf_outside_key", block, int(block.proposer_index), LAST_LEAF + 1, None)


# Attestations


def singles_of(state, slot, signed=False, **changes):
    """The single attestation of each attester of a slot, in the order of its committees."""
    epoch = izar.compute_epoch_at_slot(slot)
    data = izar.AttestationData(
        slot=slot,
        beacon_block_root=b"\x01" * 32,
        source=state.current_justified_checkpoint,
        target=izar.Checkpoint(epoch=epoch, root=b"\x02" * 32),
    )
    for field, value in changes.items():
        setattr(data, field, value)
    singles = []
    for number in range(izar.get_committee_count_per_slot(state, epoch)):
        for index in izar.get_beacon_committee(state, slot, izar.CommitteeIndex(number)):
            tag = (int(slot) * 1000 + int(index)).to_bytes(4, "big")
            signature = izar.XMSSSignature(tag * (int(izar.XMSS_SIGNATURE_SIZE) // 4))
            if signed:
                signature = sign(state, index, data, izar.DOMAIN_BEACON_ATTESTER, epoch, 4)
            singles.append(
                izar.SingleAttestation(
                    committee_index=number, attester_index=index, data=data, signature=signature
                )
            )
    return singles


def proposal_state(state, slot):
    """The state that the proposer of `slot` builds its block on: `state` processed to `slot`."""
    proposal = state.copy()
    izar.process_slots(proposal, izar.Slot(slot))
    return proposal


def write_collector(state):
    """The calls of `compute_block_attestations`, most of them with placeholder signatures.

    The single attestations are made on `state`, and the proposer collects them on a later state.
    """
    limits = {
        "max_attestation_signatures_per_block": "MAX_ATTESTATION_SIGNATURES_PER_BLOCK",
        "max_attestations": "MAX_ATTESTATIONS_IZAR",
        "max_orbit_attestation_signatures_per_block": "MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK",
    }

    def write_call(name, pre, singles, slashings=(), xmss_active=False, count=None, **lowered):
        """Run a call, and write it; `count` is the signatures that it returns, or none."""
        held = {field: getattr(izar, field) for field in lowered}
        for field, value in lowered.items():
            setattr(izar, field, izar.Uint64(value))
        xmss.xmss_active = xmss_active
        data = {key: int(getattr(izar, field)) for key, field in limits.items()}
        data["limits_lowered"] = str(bool(lowered)).lower()
        data["xmss_active"] = str(xmss_active).lower()
        try:
            result = izar.compute_block_attestations(pre, singles, slashings)
        except SSZValueError:
            # The unsigned budget is below zero.
            assert count is None, name
            data["raises"] = "true"
        else:
            taken = sum(sum(map(bool, one.aggregation_bits)) for one in result)
            assert taken == count, (name, taken)
        xmss.xmss_active = True
        for field, value in held.items():
            setattr(izar, field, value)
        path = OUT / "validator/block_attestations" / name
        path.mkdir(parents=True)
        files = {
            "pre": izar.ssz_serialize(pre),
            # A list of fixed-size containers is encoded as their encodings in order.
            "single_attestations": b"".join(izar.ssz_serialize(single) for single in singles),
            "attester_slashings": izar.ssz_serialize(izar.AttesterSlashings(data=list(slashings))),
        }
        if count is not None:
            files["attestations"] = izar.ssz_serialize(izar.Attestations(data=result))
        for file, value in files.items():
            (path / f"{file}.ssz_snappy").write_bytes(snappy.compress(value))
        lines = [f"{key}: {value}\n" for key, value in data.items()]
        (path / "data.yaml").write_text("".join(lines))

    def slashing(first, second=None):
        """A slashing of the first validators; its signatures are placeholders."""
        votes = [
            izar.IndexedAttestation(
                attesting_indices=izar.AttestingIndices(data=list(range(size))),
                data=izar.AttestationData(beacon_block_root=root * 32),
                signature=izar.XMSSSignatures(data=[izar.XMSSSignature()] * size),
            )
            for root, size in ((b"\x01", first), (b"\x02", first if second is None else second))
        ]
        return izar.AttesterSlashing(attestation_1=votes[0], attestation_2=votes[1])

    start = int(state.slot)
    limit = int(izar.MAX_ATTESTATION_SIGNATURES_PER_BLOCK)
    epoch_slots = int(izar.SLOTS_PER_EPOCH)
    # The votes are at the eight slots of the anchor's epoch, from its first slot.
    # On minimal an epoch has 8 slots, so the first proposal after all of them is the first slot
    # of the next epoch: slot 24 for the anchor at slot 16, epoch 2.
    assert start % epoch_slots == 0 and epoch_slots == 8
    proposal = proposal_state(state, start + epoch_slots)
    vote_epoch = izar.get_current_epoch(state)
    # Their targets are the proposal's previous epoch, so their source must be its previous
    # justified checkpoint, which is the anchor's current one after the epoch processing.
    assert izar.get_previous_epoch(proposal) == vote_epoch
    assert proposal.previous_justified_checkpoint == state.current_justified_checkpoint
    # Three votes of each attester of the epoch, 192 in all, over 24 attestation data.
    everyone = [
        single
        for index in range(3)
        for slot in range(start, start + epoch_slots)
        for single in singles_of(state, izar.Slot(slot), beacon_block_root=bytes([index + 1]) * 32)
    ]
    assert len(everyone) == 3 * VALIDATORS
    write_call("fill_the_signature_limit", proposal, everyone, count=limit)
    write_call("leave_room_for_slashing", proposal, everyone, [slashing(1)], count=limit - 2)
    # A slashing takes one signature for each index of each of its attestations.
    write_call("slashing_of_three_indices", proposal, everyone, [slashing(3)], count=limit - 6)
    write_call("slashings_at_the_limit", proposal, everyone, [slashing(limit // 2)], count=0)
    quarter = int(izar.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK) // 4
    most = [slashing(quarter)] * 2
    at_limit = limit - 4 * quarter
    write_call("slashings_at_the_slashing_limit", proposal, everyone, most, count=at_limit)
    over = [slashing(limit // 2 + 1, limit // 2)]
    write_call("slashings_over_the_limit", proposal, everyone, over)

    first = singles_of(state, izar.Slot(start))
    second = singles_of(state, izar.Slot(start + 1))
    mixed = [second[3], first[5], first[0], second[3], second[0], first[5]]
    write_call("out_of_order_with_repeats", proposal, mixed, count=4)
    lowered = {"MAX_ATTESTATION_SIGNATURES_PER_BLOCK": 3}
    write_call("stop_at_signature_limit", proposal, [*first, *second], count=3, **lowered)
    # A second data takes no place, and later votes for the first data still do.
    lowered = {"MAX_ATTESTATIONS_IZAR": 1}
    alternating = [vote for pair in zip(first, second, strict=True) for vote in pair]
    write_call("stop_at_attestation_limit", proposal, alternating, count=len(first), **lowered)
    write_call("no_single_attestation", proposal, [], count=0)
    stranger, no_committee = first[0].copy(), first[1].copy()
    stranger.attester_index = second[0].attester_index
    no_committee.committee_index = 3
    outside = [stranger, no_committee, first[2]]
    write_call("skip_attester_outside_committee", proposal, outside, count=1)

    # The first three attesters are in the orbit; the third is skipped, and the core is not.
    # The collector reads the orbit of the epoch of the votes' slot, the proposal's previous epoch.
    orbit = proposal.copy()
    members = [single.attester_index for single in first[:3]]
    held = izar.get_attesting_set(orbit, vote_epoch)
    held.core = izar.AttestingSetIndices(data=[one for one in held.core if one not in members])
    held.orbit = izar.AttestingSetIndices(data=sorted(members))
    lowered = {"MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK": 2}
    write_call("stop_at_orbit_limit", orbit, first, count=len(first) - 1, **lowered)
    write_call("orbit_below_limit", orbit, first, count=len(first))

    signed = singles_of(state, izar.Slot(start), signed=True)[:3]
    signed[1].signature = signed[0].signature
    write_call("skip_signature_of_other_key", proposal, signed, xmss_active=True, count=2)

    write_inclusion(state, write_call, stranger)
    return write_call


def write_inclusion(state, write_call, stranger):
    """The calls of the upstream tests of `is_valid_single_attestation_for_block` (PR 6077).

    Each single is the vote of the first member of the first committee of the anchor's slot, made on
    the anchor at slot 16, unless a case says otherwise. The proposer collects it on a later state.
    Each case states which singles are valid and the data of the attestations, independently of
    the function under test.
    The two genesis-slot tests need an Izar state at slot 0, which the anchor is not; Lean checks
    cover their data checks. Test 10 also has an empty collector result. Test 9's eligibility, one
    output and successful block processing remain outstanding.
    """
    start = int(state.slot)
    epoch_slots = int(izar.SLOTS_PER_EPOCH)

    def vote(on, slot, member=0, signed=False, **changes):
        epoch = izar.compute_epoch_at_slot(izar.Slot(slot))
        data = izar.AttestationData(
            slot=slot,
            beacon_block_root=b"\x01" * 32,
            source=on.current_justified_checkpoint,
            target=izar.Checkpoint(epoch=epoch, root=b"\x02" * 32),
        )
        for field, value in changes.items():
            setattr(data, field, value)
        committee = izar.get_beacon_committee(on, izar.Slot(slot), izar.CommitteeIndex(0))
        index = committee[member]
        signature = izar.XMSSSignature(b"\x00" * int(izar.XMSS_SIGNATURE_SIZE))
        if signed:
            signature = sign(on, index, data, izar.DOMAIN_BEACON_ATTESTER, epoch, 4)
        return izar.SingleAttestation(
            committee_index=0, attester_index=index, data=data, signature=signature
        )

    def check(name, pre, singles, expected, data, xmss_active=False):
        """A case of `compute_block_attestations`.

        `expected` says which singles are valid for the block, and `data` the data of each
        attestation that the block holds, in order.
        """
        xmss.xmss_active = xmss_active
        valid = [bool(izar.is_valid_single_attestation_for_block(pre, one)) for one in singles]
        result = izar.compute_block_attestations(pre, singles, [])
        xmss.xmss_active = True
        assert valid == expected, (name, valid)
        assert [attestation.data for attestation in result] == data, name
        write_call(name, pre, singles, xmss_active=xmss_active, count=sum(expected))

    next_slot = proposal_state(state, start + 1)
    next_epoch = proposal_state(state, start + epoch_slots)
    epoch_after = proposal_state(state, start + 2 * epoch_slots)
    target = izar.get_current_epoch(state)
    assert izar.get_current_epoch(next_slot) == target
    assert izar.get_previous_epoch(next_epoch) == target
    assert izar.get_previous_epoch(epoch_after) == target + 1
    one = vote(state, start)
    signed = vote(state, start, signed=True)
    check("valid_previous_slot", next_slot, [signed], [True], [signed.data], xmss_active=True)
    later = izar.Checkpoint(epoch=target + 1, root=b"\x02" * 32)
    check("target_after_current_epoch", next_slot, [vote(state, start, target=later)], [False], [])
    check("target_not_epoch_of_slot", next_epoch, [vote(state, start, target=later)], [False], [])
    check("target_before_previous_epoch", epoch_after, [one], [False], [])
    check("before_inclusion_delay", next_slot, [vote(next_slot, start + 1)], [False], [])
    check("data_index_two", next_slot, [vote(state, start, index=2)], [False], [])
    # The vote is for the block of its own slot: the root at its slot, and another one before it.
    history = int(izar.SLOTS_PER_HISTORICAL_ROOT)
    same_slot = next_slot.copy()
    same_slot.block_roots[start % history] = b"\x31" * 32
    same_slot.block_roots[(start - 1) % history] = b"\x30" * 32
    own = vote(state, start, beacon_block_root=b"\x31" * 32, index=1)
    check("same_slot_index_one", same_slot, [own], [False], [])
    # A slot without a block: its root is the root of the slot before, so index 1 is allowed.
    empty = next_slot.copy()
    empty.block_roots[start % history] = b"\x30" * 32
    empty.block_roots[(start - 1) % history] = b"\x30" * 32
    previous_root = vote(state, start, beacon_block_root=b"\x30" * 32, index=1)
    check("empty_slot_index_one", empty, [previous_root], [True], [previous_root.data])
    # A late block: the vote is for the block of the slot before its own, with index 1.
    late = next_slot.copy()
    late.block_roots[start % history] = b"\x31" * 32
    late.block_roots[(start - 1) % history] = b"\x30" * 32
    check("late_block_index_one", late, [previous_root], [True], [previous_root.data])
    wrong = izar.Checkpoint(epoch=state.current_justified_checkpoint.epoch, root=b"\x42" * 32)
    mixed = [one, vote(state, start, member=1, source=wrong)]
    check("mixed_wrong_source", next_slot, mixed, [True, False], [mixed[0].data])
    outside = vote(state, start)
    outside.committee_index = izar.get_committee_count_per_slot(state, target)
    check("committee_index_at_count", next_slot, [outside], [False], [])
    check("attester_not_in_committee", next_slot, [stranger], [False], [])

    # One epoch later the target is the previous epoch, and the source must be the previous
    # justified checkpoint of the proposal, which is the anchor's current one.
    assert next_epoch.previous_justified_checkpoint == state.current_justified_checkpoint
    check("valid_previous_epoch", next_epoch, [one], [True], [one.data])
    check(
        "wrong_source_previous_epoch", next_epoch, [vote(state, start, source=wrong)], [False], []
    )
    # The same proposal with its two justified checkpoints set apart, so that a check that reads
    # the current one for a previous-epoch target fails one of the two votes.
    split = next_epoch.copy()
    split.current_justified_checkpoint = izar.Checkpoint(epoch=target, root=b"\x43" * 32)
    assert split.current_justified_checkpoint != split.previous_justified_checkpoint
    current_source = vote(state, start, source=split.current_justified_checkpoint)
    both = [one, current_source]
    check("previous_epoch_reads_previous_justified", split, both, [True, False], [one.data])


def write_genesis(write_call):
    """The two genesis-slot tests of PR 6077, on the Izar state at genesis, with real signatures.

    The index-0 vote of slot 0 is valid at slot 1 and makes one attestation. The re-signed
    index-1 vote is invalid only for its index, since a vote of slot 0 is for the block of its own
    slot, and makes none. These calls run after every other case of the script.
    """
    _, proposal, (zero, one) = genesis_votes()
    cases = (
        ("genesis_slot", zero, True, [zero.data]),
        ("genesis_slot_index_one", one, False, []),
    )
    for name, vote, valid, data in cases:
        assert bool(izar.is_valid_single_attestation_for_block(proposal, vote)) == valid, name
        result = izar.compute_block_attestations(proposal, [vote], [])
        assert [attestation.data for attestation in result] == data, name
        if valid:
            assert list(result) == list(genesis_attestations(proposal, vote)), name
        write_call(name, proposal, [vote], xmss_active=True, count=int(valid))


def write_roots(state):
    """The roots of an attestation, of its indexed form and of a slashing, with signatures."""

    def write_root(value):
        name = type(value).__name__
        path = OUT / "ssz_static" / name / "signature_list" / "signed"
        path.mkdir(parents=True)
        (path / "serialized.ssz").write_bytes(izar.ssz_serialize(value))
        root = bytes(izar.hash_tree_root(value)).hex()
        (path / "roots.yaml").write_text(f"root: '0x{root}'\n")

    group = singles_of(state, state.slot, signed=True)[:4]
    value = izar.compute_attestation_from_group(state, group)
    indexed = izar.get_indexed_attestation(state, value)
    assert izar.is_valid_indexed_attestation(state, indexed)
    write_root(value)
    write_root(indexed)
    write_root(double_vote(state, [5, 6], [5]))


# The weak subjectivity period

# The balances of a core member and of an orbit member in ETH, on mainnet.
RINGS = {
    "capped_ring": (2048, 2048),
    "orbit_32_eth": (2048, 32),
    "core_1024_capped_orbit": (1024, 2048),
    "core_1024_uniform_ring": (1024, 1024),
    "core_1024_orbit_32_eth": (1024, 32),
    "core_512_capped_orbit": (512, 2048),
    "core_512_uniform_ring": (512, 512),
    "core_512_orbit_32_eth": (512, 32),
    "core_128_capped_orbit": (128, 2048),
    "core_128_uniform_ring": (128, 128),
    "core_128_orbit_32_eth": (128, 32),
    # The highest effective balance of Izar.
    "highest_balance": (8192, 8192),
}


def write_period(name, core_balance, orbit_balance):
    """The period, and what it reads, of a state with a full core and a full orbit."""
    core, orbit = int(mainnet.config.CORE_SIZE), int(mainnet.config.ORBIT_SIZE)
    balances = [core_balance * ETH] * core + [orbit_balance * ETH] * orbit
    state = mainnet.BeaconState.empty()
    state.validators = mainnet.Validators(
        data=[
            mainnet.Validator(
                pubkey=index.to_bytes(8, "little") + bytes(32),
                max_effective_balance=balance,
                effective_balance=balance,
                exit_epoch=mainnet.FAR_FUTURE_EPOCH,
                withdrawable_epoch=mainnet.FAR_FUTURE_EPOCH,
            )
            for index, balance in enumerate(balances)
        ]
    )
    state.balances = mainnet.Balances(data=balances)
    state.attesting_sets[0] = mainnet.AttestingSet(
        epoch=0,
        core=mainnet.AttestingSetIndices(data=list(range(core))),
        orbit=mainnet.AttestingSetIndices(data=list(range(core, core + orbit))),
        orbit_candidate_count=orbit,
    )
    reads = {
        "total_core_balance": mainnet.get_total_core_balance,
        "total_active_balance": mainnet.get_total_active_balance,
        "exit_churn_limit": mainnet.get_exit_churn_limit,
        "activation_churn_limit": mainnet.get_activation_churn_limit,
        "consolidation_churn_limit": mainnet.get_consolidation_churn_limit,
        "core_entry_churn_limit": mainnet.get_core_entry_churn_limit,
        "period": mainnet.compute_weak_subjectivity_period,
    }
    path = OUT.parent.parent / "mainnet/izar/weak_subjectivity/period" / name
    path.mkdir(parents=True)
    (path / "state.ssz_snappy").write_bytes(snappy.compress(mainnet.ssz_serialize(state)))
    lines = [f"{key}: {int(read(state))}\n" for key, read in reads.items()]
    (path / "data.yaml").write_text("".join(lines))


def main():
    state, anchor = duty_state()
    write_signatures(state, anchor)
    write_signing(state, anchor)
    write_call = write_collector(state)
    write_roots(state)
    for name, balances in RINGS.items():
        write_period(name, *balances)
    write_genesis(write_call)


if __name__ == "__main__":
    main()
