"""The node that a proposer builds on, from Gloas on."""

# The specification's tests of `get_proposer_head` stop before Gloas.
# So no test covers its payload status, or the rules that Gloas and Izar change in it.
#
# The baseline is a late and weak head with a strong parent, on which the proposer re-orgs:
#
#     parent (slot s) --- head (slot s + 1) --- proposal (slot s + 2)
#
# The other tests depart from it.
# `fails` states which conditions of `get_proposer_head` fail, and the specification must agree.

from eth_consensus_specs.test.context import (
    fork_epochs_at_genesis,
    never_bls,
    spec_configured_state_test,
    spec_state_test,
    with_gloas_and_later,
    with_izar_and_later,
)
from eth_consensus_specs.test.helpers.attestations import (
    get_valid_attestations_at_slot,
)
from eth_consensus_specs.test.helpers.attester_slashings import (
    get_valid_attester_slashing_by_indices,
)
from eth_consensus_specs.test.helpers.block import build_empty_block
from eth_consensus_specs.test.helpers.constants import IZAR
from eth_consensus_specs.test.helpers.execution_payload import (
    build_signed_execution_payload_envelope,
    commit_bid_to_execution_payload,
)
from eth_consensus_specs.test.helpers.fork_choice import (
    add_attestations,
    add_attester_slashing,
    add_execution_payload,
    get_genesis_forkchoice_store_and_block,
    on_tick_and_append_step,
    tick_and_add_block,
    tick_store_to_slot,
)
from eth_consensus_specs.test.helpers.state import state_transition_and_sign_block, transition_to
from eth_utils import encode_hex


class Scenario:
    """A store with a parent, a head and votes, which a test changes step by step."""

    def __init__(self, spec, state):
        self.spec = spec
        self.state = state
        self.steps = []
        self.calls = []

    def start(self):
        state = self.state
        self.store, anchor_block = get_genesis_forkchoice_store_and_block(self.spec, state)
        yield "anchor_state", state.copy()
        yield "anchor_block", anchor_block
        tick_store_to_slot(self.spec, self.store, state.slot, self.steps)

    def tick(self, slot, seconds=0):
        """Set the clock to some seconds into a slot."""
        spec = self.spec
        time_ms = spec.compute_time_at_slot_ms(self.store.genesis_time_ms, spec.Slot(slot))
        on_tick_and_append_step(spec, self.store, time_ms + 1000 * seconds, self.steps)

    def block(self, state, slot, attestations=(), graffiti=0, parent_hash=None):
        """Add a block at ``slot``, and return its root and the state after it."""
        spec, state = self.spec, state.copy()
        block = build_empty_block(spec, state, slot=slot)
        block.body.graffiti = spec.Bytes32(bytes([graffiti]) * 32)
        for attestation in attestations:
            block.body.attestations.append(attestation)
        if parent_hash is not None:
            block.body.signed_execution_payload_bid.message.parent_block_hash = parent_hash
        commit_bid_to_execution_payload(spec, state, block)
        signed_block = state_transition_and_sign_block(spec, state, block)
        yield from tick_and_add_block(spec, self.store, signed_block, self.steps)
        return signed_block, state

    def votes(self, state, slot, root, count=None, skip=0, payload_index=0, among=None):
        """
        The votes of ``count`` members of the committees of a slot, after the first ``skip``.

        With ``among``, only its members count and vote.
        """
        spec = self.spec
        state = state.copy()
        transition_to(spec, state, slot)
        voters = self.committee(state, slot)
        if among is not None:
            voters &= among
        chosen = sorted(voters)[skip:][:count]
        return get_valid_attestations_at_slot(
            state,
            spec,
            slot,
            participation_fn=lambda _slot, _index, committee: set(committee) & set(chosen),
            beacon_block_root=root,
            payload_index=payload_index,
        )

    def committee(self, state, slot):
        """The members of the committees of a slot."""
        spec = self.spec
        epoch = spec.compute_epoch_at_slot(slot)
        return {
            member
            for index in range(spec.get_committee_count_per_slot(state, epoch))
            for member in spec.get_beacon_committee(state, slot, spec.CommitteeIndex(index))
        }

    def add_votes(self, votes):
        yield from add_attestations(self.spec, self.store, votes, self.steps)

    def slash(self, state, index):
        """Give the store two conflicting votes of a validator."""
        slashing = get_valid_attester_slashing_by_indices(
            self.spec, state, [index], signed_1=True, signed_2=True
        )
        yield from add_attester_slashing(self.spec, self.store, slashing, self.steps)

    def call(self, name, head, slot, proposer_head, fails=(), status=None, head_status=None):
        """
        Ask for the proposer head, given a node of ``head``, which is empty by default.

        ``fails`` holds the conditions that must fail, and the others must hold.
        """
        spec, store = self.spec, self.store
        slot = spec.Slot(slot)
        root = head.message.hash_tree_root()
        parent_root = head.message.parent_root
        parent = store.blocks[parent_root]
        conditions = {
            "head_late": spec.is_head_late(store, root),
            "ffg_competitive": spec.is_ffg_competitive(store, root, parent_root),
            "finalization_ok": spec.is_finalization_ok(store, slot),
            "proposing_on_time": spec.is_proposing_on_time(store),
            "parent_slot_ok": parent.slot + 1 == head.message.slot,
            "current_time_ok": head.message.slot + 1 == slot,
            "head_weak": spec.is_head_weak(store, root),
            "parent_strong": spec.is_parent_strong(store, root),
            "one_proposal": not spec.is_proposer_equivocation(store, root),
        }
        assert {key for key, holds in conditions.items() if not holds} == set(fails), conditions
        if head_status is None:
            head_status = spec.PAYLOAD_STATUS_EMPTY
        node = spec.ForkChoiceNode(root=root, payload_status=head_status)
        got = spec.get_proposer_head(store, node, slot)
        if proposer_head == "head":
            assert got == node
        else:
            assert got == spec.ForkChoiceNode(root=parent_root, payload_status=status)
        self.record(name, node, slot, got)

    def record(self, name, node, slot, got):
        def formatted(node):
            return {"root": encode_hex(node.root), "payload_status": int(node.payload_status)}

        answer = {"raises": True} if got is None else {"proposer_head": formatted(got)}
        self.calls.append({"name": name, "head": formatted(node), "slot": int(slot), **answer})

    def finish(self):
        yield "steps", self.steps
        yield "calls", self.calls


def run(
    spec,
    state,
    proposer_head,
    fails=(),
    start=1,
    head_offset=1,
    call_offset=1,
    seconds=0,
    late=True,
    full_parent=False,
    full_head=False,
    parent_votes=8,
    payload_index=0,
    head_votes=0,
    head_attestations=None,
    second_head=False,
):
    """
    Build the parent, the head and the votes, and make one call.

    The parent has the votes of its slot, and ``parent_votes`` of the 8 votes of the next slot.
    """
    scenario = Scenario(spec, state)
    yield from scenario.start()
    parent, parent_state = yield from scenario.block(state, start)
    parent_root = parent.message.hash_tree_root()
    if full_parent or payload_index:
        envelope = build_signed_execution_payload_envelope(spec, parent_state, parent_root, parent)
        yield from add_execution_payload(spec, scenario.store, envelope, scenario.steps)

    # The head arrives after the votes of its slot are due, unless it is on time.
    head_slot = start + head_offset
    scenario.tick(head_slot, seconds=2 if late else 0)
    parent_hash = parent.message.body.signed_execution_payload_bid.message.block_hash
    graffiti = [1, 2] if second_head else [1]
    heads = []
    for value in graffiti:
        head, head_state = yield from scenario.block(
            parent_state,
            head_slot,
            graffiti=value,
            parent_hash=parent_hash if full_parent else None,
        )
        heads.append(head)
    head = heads[0]
    head_status = spec.PAYLOAD_STATUS_EMPTY
    if full_head:
        envelope = build_signed_execution_payload_envelope(
            spec, head_state, head.message.hash_tree_root(), head
        )
        yield from add_execution_payload(spec, scenario.store, envelope, scenario.steps)
        head_status = spec.PAYLOAD_STATUS_FULL
    root = head.message.hash_tree_root()

    call_slot = head_slot + call_offset
    scenario.tick(call_slot, seconds=seconds)
    yield from scenario.add_votes(scenario.votes(parent_state, start, parent_root))
    if head_votes:
        yield from scenario.add_votes(scenario.votes(head_state, head_slot, root, head_votes))
    if parent_votes > head_votes:
        yield from scenario.add_votes(
            scenario.votes(
                parent_state,
                head_slot,
                parent_root,
                parent_votes - head_votes,
                skip=head_votes,
                payload_index=1 if full_parent else payload_index,
            )
        )
    status = spec.PAYLOAD_STATUS_FULL if full_parent else spec.PAYLOAD_STATUS_EMPTY
    scenario.call("call", head, call_slot, proposer_head, fails, status, head_status)
    yield from scenario.finish()


def proposer_head_test(fn):
    return with_gloas_and_later(spec_state_test(never_bls(fn)))


def late_cutoff_test(fn):
    """A test whose cutoff, 2,000 ms, comes after the votes of the slot are due, at 1,500 ms."""
    conf = {"PROPOSER_REORG_CUTOFF_BPS": 3334}
    configured = spec_configured_state_test(conf, activate_at_genesis=True)
    return with_gloas_and_later(configured(never_bls(fn)))


@proposer_head_test
def test_empty_parent(spec, state):
    """Every condition holds, and the head builds on the empty parent."""
    yield from run(spec, state, "parent")


@proposer_head_test
def test_full_parent(spec, state):
    """Every condition holds, and the head builds on the full parent."""
    yield from run(spec, state, "parent", full_parent=True)


@proposer_head_test
def test_proposal_starts_epoch(spec, state):
    """The proposal is the first slot of an epoch, which stops a re-org only before Fulu."""
    yield from run(spec, state, "parent", start=spec.SLOTS_PER_EPOCH - 2)


@proposer_head_test
def test_head_on_time(spec, state):
    yield from run(spec, state, "head", {"head_late"}, late=False)


@proposer_head_test
def test_full_head_on_time(spec, state):
    """The call gives the full node of the head, and gets that node back."""
    yield from run(spec, state, "head", {"head_late"}, late=False, full_head=True)


@proposer_head_test
def test_finalized_two_epochs_ago(spec, state):
    yield from run(spec, state, "parent", start=2 * spec.SLOTS_PER_EPOCH)


@proposer_head_test
def test_finalized_three_epochs_ago(spec, state):
    yield from run(spec, state, "head", {"finalization_ok"}, start=3 * spec.SLOTS_PER_EPOCH)


@late_cutoff_test
def test_proposer_at_cutoff(spec, state):
    assert spec.get_attestation_due_ms() < spec.get_proposer_reorg_cutoff_ms() == 2000
    yield from run(spec, state, "parent", seconds=2)


@late_cutoff_test
def test_proposer_after_cutoff(spec, state):
    yield from run(spec, state, "head", {"proposing_on_time"}, seconds=3)


@proposer_head_test
def test_empty_slot_before_head(spec, state):
    yield from run(spec, state, "head", {"parent_slot_ok"}, head_offset=2)


@proposer_head_test
def test_empty_slot_after_head(spec, state):
    yield from run(spec, state, "head", {"current_time_ok"}, call_offset=2)


@proposer_head_test
def test_head_with_one_vote(spec, state):
    """One vote of the 8 of a slot is 12.5%, below the threshold of 20%."""
    yield from run(spec, state, "parent", head_votes=1)


@proposer_head_test
def test_head_with_two_votes(spec, state):
    """Two votes of the 8 of a slot are 25%, above the threshold of 20%."""
    yield from run(spec, state, "head", {"head_weak"}, head_votes=2)


@proposer_head_test
def test_parent_with_thirteen_votes(spec, state):
    """13 votes are 162.5% of the 8 of a slot, above the threshold of 160%."""
    yield from run(spec, state, "parent", parent_votes=5)


@proposer_head_test
def test_parent_with_twelve_votes(spec, state):
    """12 votes are 150% of the 8 of a slot, below the threshold of 160%."""
    yield from run(spec, state, "head", {"parent_strong"}, parent_votes=4)


@proposer_head_test
def test_parent_votes_for_other_status(spec, state):
    """
    The head builds on the empty parent, and half of the votes are for the full parent.

    The votes count for the parent whatever its payload status.
    """
    yield from run(spec, state, "parent", payload_index=1)


@proposer_head_test
def test_equivocation_on_time(spec, state):
    """The head is on time, and its proposer proposed another block in its slot."""
    yield from run(
        spec, state, "parent", {"head_late", "one_proposal"}, late=False, second_head=True
    )


@proposer_head_test
def test_equivocation_with_two_votes(spec, state):
    yield from run(
        spec, state, "head", {"head_weak", "one_proposal"}, head_votes=2, second_head=True
    )


@proposer_head_test
def test_equivocation_and_empty_slot(spec, state):
    yield from run(
        spec, state, "head", {"current_time_ok", "one_proposal"}, call_offset=2, second_head=True
    )


# With an equivocation, the proposer re-orgs a weak head of the slot before.
# No other condition counts, once the proposer boost has worn off the head.


@proposer_head_test
def test_equivocation_and_empty_slot_before_head(spec, state):
    fails = {"parent_slot_ok", "one_proposal"}
    yield from run(spec, state, "parent", fails, head_offset=2, second_head=True)


@proposer_head_test
def test_equivocation_and_weak_parent(spec, state):
    fails = {"parent_strong", "one_proposal"}
    yield from run(spec, state, "parent", fails, parent_votes=4, second_head=True)


@proposer_head_test
def test_equivocation_and_late_proposer(spec, state):
    fails = {"proposing_on_time", "one_proposal"}
    yield from run(spec, state, "parent", fails, seconds=2, second_head=True)


@proposer_head_test
def test_equivocation_and_old_finality(spec, state):
    fails = {"finalization_ok", "one_proposal"}
    start = 3 * spec.SLOTS_PER_EPOCH
    yield from run(spec, state, "parent", fails, start=start, second_head=True)


def run_better_justification(spec, state, proposer_head, fails, second_head):
    """The attestations of the head justify the epoch, and its parent does not."""
    scenario = Scenario(spec, state)
    yield from scenario.start()
    slot = 2 * spec.SLOTS_PER_EPOCH
    block, state = yield from scenario.block(state, slot)
    # Each block carries the votes of the slot before it, 8 of the 64 votes of the epoch.
    # The block after six slots of votes has 48 votes, and 43 are two thirds.
    for index in range(1, 7):
        parent, parent_state = block, state
        root = block.message.hash_tree_root()
        votes = scenario.votes(state, slot, root)
        slot += 1
        scenario.tick(slot, seconds=2 if index == 6 else 0)
        block, state = yield from scenario.block(state, slot, attestations=votes)
    if second_head:
        yield from scenario.block(parent_state, slot, attestations=votes, graffiti=1)
    scenario.tick(slot + 1)
    parent_root = parent.message.hash_tree_root()
    yield from scenario.add_votes(scenario.votes(parent_state, slot, parent_root))
    status = spec.PAYLOAD_STATUS_EMPTY
    scenario.call("call", block, slot + 1, proposer_head, fails, status)
    yield from scenario.finish()


@proposer_head_test
def test_head_with_better_justification(spec, state):
    yield from run_better_justification(spec, state, "head", {"ffg_competitive"}, False)


@proposer_head_test
def test_equivocation_with_better_justification(spec, state):
    fails = {"ffg_competitive", "one_proposal"}
    yield from run_better_justification(spec, state, "parent", fails, True)


# Two blocks are an equivocation only when they have one slot and one proposer.
# In the next two tests the head is on time, so only an equivocation could re-org it.


@proposer_head_test
def test_other_proposer_of_slot(spec, state):
    """
    Another branch has a block in the slot of the head, from another proposer.

    The branches differ from epoch 0, so their proposers differ from epoch 2.
    """
    scenario = Scenario(spec, state)
    yield from scenario.start()
    _, branch = yield from scenario.block(state, 1)
    for slot in range(2 * spec.SLOTS_PER_EPOCH + 1, 3 * spec.SLOTS_PER_EPOCH - 1):
        proposers = {
            build_empty_block(spec, base, slot=slot).proposer_index for base in (state, branch)
        }
        if len(proposers) == 2:
            break
    assert len(proposers) == 2
    parent, parent_state = yield from scenario.block(branch, slot - 1)
    head, _ = yield from scenario.block(parent_state, slot)
    other, _ = yield from scenario.block(state, slot)
    assert other.message.slot == head.message.slot
    assert other.message.proposer_index != head.message.proposer_index
    yield from add_votes_for_parent(scenario, parent, parent_state)
    scenario.call("call", head, slot + 1, "head", {"head_late"})
    yield from scenario.finish()


def slots_of_one_proposer(spec, state):
    """Two slots with one proposer, on the chain whose first block is in the first of them."""
    # Later than epoch 2, finality is too old for a re-org.
    last = 3 * spec.SLOTS_PER_EPOCH - 2
    for first in range(1, last - 1):
        block = build_empty_block(spec, state, slot=first)
        branch = state.copy()
        state_transition_and_sign_block(spec, branch, block)
        for slot in range(first + 1, last + 1):
            transition_to(spec, branch, slot)
            if slot > first + 1 and spec.get_beacon_proposer_index(branch) == block.proposer_index:
                return first, slot
    raise ValueError("no validator proposes twice")


@proposer_head_test
def test_proposer_of_two_slots(spec, state):
    """The proposer of the head also proposed an earlier block, in its own slot."""
    scenario = Scenario(spec, state)
    yield from scenario.start()
    first, slot = slots_of_one_proposer(spec, state)
    earlier, state = yield from scenario.block(state, first)
    parent, parent_state = yield from scenario.block(state, slot - 1)
    head, _ = yield from scenario.block(parent_state, slot)
    assert earlier.message.proposer_index == head.message.proposer_index
    yield from add_votes_for_parent(scenario, parent, parent_state)
    scenario.call("call", head, slot + 1, "head", {"head_late"})
    yield from scenario.finish()


def add_votes_for_parent(scenario, parent, parent_state):
    """Tick to the proposal, and give the parent the votes of its slot and of the next one."""
    slot, root = parent.message.slot, parent.message.hash_tree_root()
    scenario.tick(slot + 2)
    yield from scenario.add_votes(scenario.votes(parent_state, slot, root))
    yield from scenario.add_votes(scenario.votes(parent_state, slot + 1, root))


@proposer_head_test
def test_boosted_head(spec, state):
    """The head still has the proposer boost, so the call raises."""
    scenario = Scenario(spec, state)
    yield from scenario.start()
    _, state = yield from scenario.block(state, 1)
    head, _ = yield from scenario.block(state, 2)
    root = head.message.hash_tree_root()
    assert scenario.store.proposer_boost_root == root
    node = spec.ForkChoiceNode(root=root, payload_status=spec.PAYLOAD_STATUS_EMPTY)
    try:
        spec.get_proposer_head(scenario.store, node, spec.Slot(3))
    except AssertionError:
        scenario.record("call", node, 3, None)
    else:
        raise ValueError("the call does not raise")
    yield from scenario.finish()


def run_equivocator(spec, state, choose, proposer_head, fails, head_votes):
    """The head has votes, and a member of the committees of its slot equivocates."""
    scenario = Scenario(spec, state)
    yield from scenario.start()
    parent, parent_state = yield from scenario.block(state, 1)
    parent_root = parent.message.hash_tree_root()
    scenario.tick(2, seconds=2)
    head, head_state = yield from scenario.block(parent_state, 2)
    scenario.tick(3)
    yield from scenario.add_votes(scenario.votes(parent_state, 1, parent_root))
    votes = scenario.votes(head_state, 2, head.message.hash_tree_root(), head_votes)
    if head_votes:
        yield from scenario.add_votes(votes)
    yield from scenario.add_votes(scenario.votes(parent_state, 2, parent_root, skip=head_votes))
    yield from scenario.slash(head_state, choose(sorted(scenario.committee(head_state, 2))))
    status = spec.PAYLOAD_STATUS_EMPTY
    scenario.call("call", head, 3, proposer_head, fails, status)
    yield from scenario.finish()


@proposer_head_test
def test_equivocating_voter(spec, state):
    """
    The head has one vote, and the last voter of its slot equivocates.

    That voter counts for the head, so the head has the weight of two votes.
    """
    yield from run_equivocator(
        spec, state, lambda committee: committee[-1], "head", {"head_weak"}, head_votes=1
    )


# From Izar only the core counts in fork choice, and committees also hold the orbit.
# With 40 validators in the core, the threshold of 20% is the balance of one of them.
SMALL_CORE = {**fork_epochs_at_genesis(IZAR), "CORE_SIZE": 40, "ORBIT_SIZE": 16}


@with_izar_and_later
@spec_configured_state_test(SMALL_CORE)
@never_bls
def test_equivocating_core_voter(spec, state):
    """A voter of the core equivocates, and counts for the head."""
    core = spec.get_fork_choice_indices(state)

    def choose(committee):
        return next(index for index in committee if index in core)

    yield from run_equivocator(spec, state, choose, "head", {"head_weak"}, head_votes=0)


@with_izar_and_later
@spec_configured_state_test(SMALL_CORE)
@never_bls
def test_equivocating_orbit_voter(spec, state):
    """A voter of the orbit equivocates, and does not count for the head."""
    core = spec.get_fork_choice_indices(state)

    def choose(committee):
        return next(index for index in committee if index not in core)

    yield from run_equivocator(spec, state, choose, "parent", (), head_votes=0)


def run_core_votes(spec, state, count, proposer_head, fails):
    """The parent has ``count`` votes of the core, and 8 are exactly the threshold of 160%."""
    core = spec.get_fork_choice_indices(state)
    scenario = Scenario(spec, state)
    yield from scenario.start()
    parent, parent_state = yield from scenario.block(state, 1)
    root = parent.message.hash_tree_root()
    scenario.tick(2, seconds=2)
    head, _ = yield from scenario.block(parent_state, 2)
    scenario.tick(3)
    first = len(scenario.committee(parent_state, 1) & core)
    yield from scenario.add_votes(scenario.votes(parent_state, 1, root, among=core))
    yield from scenario.add_votes(
        scenario.votes(parent_state, 2, root, count=count - first, among=core)
    )
    assert (
        spec.get_attestation_score(
            scenario.store,
            spec.ForkChoiceNode(root=root, payload_status=spec.PAYLOAD_STATUS_PENDING),
            state,
        )
        == count * 32 * 10**9
    )
    scenario.call("call", head, 3, proposer_head, fails, spec.PAYLOAD_STATUS_EMPTY)
    yield from scenario.finish()


@with_izar_and_later
@spec_configured_state_test(SMALL_CORE)
@never_bls
def test_parent_at_threshold(spec, state):
    yield from run_core_votes(spec, state, 8, "head", {"parent_strong"})


@with_izar_and_later
@spec_configured_state_test(SMALL_CORE)
@never_bls
def test_parent_past_threshold(spec, state):
    yield from run_core_votes(spec, state, 9, "parent", ())
