"""Record an attester slashing on which two readings of `on_attester_slashing` disagree."""

# The justified checkpoint is the first slot of epoch 2, and that slot has no block.
# So its root names the block of the last slot of epoch 1.
# The epoch transition between the two applies a pending deposit, which registers a validator.
# The state after the justified block does not hold that validator.
# The state of the checkpoint, at the start of epoch 2, does.
#
# Before Izar the handler reads the first state, and from Izar the second one.
# So Gloas and Heze reject a slashing of the new validator, though both its signatures verify.
# They accept a slashing of the same form of a validator that both states hold.
#
# The plugin of consensus-specs names the runner after this directory, `fork_choice`.
#
# In a checkout of ethereum/consensus-specs at df787fc2e, after `make build`:
#
#   for fork in gloas heze; do
#     .venv/bin/pytest -c /dev/null -p eth_consensus_specs.test.conftest \
#       --preset=minimal --fork=$fork --reftests --reftests-output="$OUT" \
#       "$GENERATOR/fork_choice/on_attester_slashing.py"
#   done

from eth_consensus_specs.test.context import (
    always_bls,
    spec_state_test,
    with_config_overrides,
    with_phases,
    with_presets,
)
from eth_consensus_specs.test.helpers.attestations import state_transition_with_full_block
from eth_consensus_specs.test.helpers.attester_slashings import (
    get_valid_attester_slashing_by_indices,
)
from eth_consensus_specs.test.helpers.constants import GLOAS, HEZE, MINIMAL
from eth_consensus_specs.test.helpers.deposits import prepare_pending_deposit
from eth_consensus_specs.test.helpers.fork_choice import (
    add_attester_slashing,
    get_attester_slashing_file_name,
    get_genesis_forkchoice_store_and_block,
    output_store_checks,
    tick_and_add_block,
)
from eth_consensus_specs.test.utils.manifest import manifest


@manifest(handler_name="on_attester_slashing", suite_name="ethlib_tests")
@with_phases([GLOAS, HEZE])
@with_presets([MINIMAL], reason="too slow")
@with_config_overrides({"GLOAS_FORK_EPOCH": 0})
@spec_state_test
@always_bls
def test_reads_state_after_justified_block(spec, state):
    steps = []
    new = len(state.validators)
    # The deposit needs two epochs of churn, so the transition to epoch 2 applies it.
    amount = spec.Gwei(2 * spec.get_activation_churn_limit(state))
    state.pending_deposits.append(prepare_pending_deposit(spec, new, amount, signed=True))
    store, anchor = get_genesis_forkchoice_store_and_block(spec, state)
    yield "anchor_state", state
    yield "anchor_block", anchor
    output_store_checks(spec, store, steps)

    # Blocks with every vote justify epoch 2, whose first slot stays empty.
    start = spec.compute_start_slot_at_epoch(spec.Epoch(2))
    while state.slot < start + spec.SLOTS_PER_EPOCH:
        if state.slot == start - 1:
            justified_root = spec.get_head(store).root
            spec.process_slots(state, start)
        signed = state_transition_with_full_block(spec, state, True, False)
        yield from tick_and_add_block(spec, store, signed, steps)
    checkpoint = store.justified_checkpoint
    assert checkpoint == spec.Checkpoint(epoch=2, root=justified_root)
    assert len(store.block_states[justified_root].validators) == new
    assert len(store.checkpoint_states[checkpoint].validators) == new + 1

    def slashing(index):
        return get_valid_attester_slashing_by_indices(
            spec, state, [index], signed_1=True, signed_2=True
        )

    fresh = slashing(new)
    for vote in (fresh.attestation_1, fresh.attestation_2):
        assert spec.is_valid_indexed_attestation(store.checkpoint_states[checkpoint], vote)
    name = get_attester_slashing_file_name(fresh)
    yield name, fresh
    try:
        spec.on_attester_slashing(store, fresh)
    except IndexError:
        steps.append({"attester_slashing": name, "valid": False})
    else:
        raise AssertionError("the specification accepts the slashing of the new validator")
    assert len(store.equivocating_indices) == 0

    yield from add_attester_slashing(spec, store, slashing(5), steps)
    assert store.equivocating_indices == {5}
    output_store_checks(spec, store, steps)
    yield "steps", steps
