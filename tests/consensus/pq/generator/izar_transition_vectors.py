"""Write the state transition cases of `minimal/izar` with the Izar executable specification."""

# They cover the upgrade from Heze, the block operations, the epoch steps, whole blocks and slots.

import contextlib
import random

from eth_consensus_specs.test.helpers.block import build_empty_block
from eth_consensus_specs.test.helpers.state import state_transition_and_sign_block
from eth_consensus_specs.utils import bls
from izar_genesis import genesis_attestations, genesis_votes
from izar_vectors import (
    FORK_EPOCH,
    FORK_SLOT,
    OUT,
    VALIDATORS,
    VRF_PROOF,
    double_vote,
    heze,
    heze_anchor,
    izar,
    privkey,
    sign,
    vrf_root,
    xmss,
)

import snappy

ETH = 10**9
FAR = izar.FAR_FUTURE_EPOCH
ADDRESS = b"\x33" * 20
OTHER_ADDRESS = b"\x44" * 20
# The state of the operations is at epoch 5: a validator active since epoch 2 is too young to exit.
STATE_SLOT = 5 * int(izar.SLOTS_PER_EPOCH) + 2
SIZES = {"CORE_SIZE": 40, "ORBIT_SIZE": 16}
OPERATION_CONFIG = {**SIZES, "SHARD_COMMITTEE_PERIOD": 4, "CONSOLIDATION_CHURN_LIMIT_QUOTIENT": 16}


@contextlib.contextmanager
def configured(values):
    """Run the specification with some values of its configuration replaced."""
    held = izar.config
    izar.config = held._replace(
        **{key: type(getattr(held, key))(value) for key, value in values.items()}
    )
    yield
    izar.config = held


def write(case, values, pre, post, **inputs):
    """A case in the layout of the reference tests; a step that fails has no state after it."""
    path = OUT / case
    path.mkdir(parents=True)
    for name, obj in {"pre": pre, **inputs, "post": post}.items():
        if obj is not None:
            data = snappy.compress(izar.ssz_serialize(obj))
            (path / f"{name}.ssz_snappy").write_bytes(data)
    if values:
        lines = [f"{key}: {value}\n" for key, value in values.items()]
        (path / "config.yaml").write_text("".join(lines))


def run(case, expected, step, pre):
    """The state after a step, checked against what the case is for.

    A step is `applied` when it changes the state, and `ignored` when it does not.
    """
    post = pre.copy()
    try:
        step(post)
    except AssertionError as error:
        if expected != "rejected":
            raise ValueError(f"{case} is rejected") from error
        return None
    outcome = "ignored" if post == pre else "applied"
    assert outcome == expected, f"{case} is {outcome}"
    return post


# The upgrade


def heze_state(balances=None, registered=range(VALIDATORS)):
    """The Heze state at the fork slot, with some validators registered at the first slot."""
    pre = HEZE.copy()
    pre.builders = heze.Builders()
    for index in range(VALIDATORS):
        amount = 32 * ETH if balances is None else balances[index] * ETH
        kind = b"\x01" if amount <= 32 * ETH else b"\x02"
        pre.validators[index].withdrawal_credentials = kind + b"\x00" * 11 + ADDRESS
        pre.validators[index].effective_balance = amount - amount % ETH
        pre.balances[index] = amount
    pre.finalized_checkpoint = heze.Checkpoint(epoch=1, root=b"\x0f" * 32)
    pre.validator_pq_registrations = heze.ValidatorPQRegistrations()
    for index in registered:
        register(pre, index)
    return pre


def register(pre, index, target=None, threshold=0, slot=0):
    pre.validator_pq_registrations.append(
        heze.ValidatorPQRegistration(
            validator_index=index,
            target_index=index if target is None else target,
            slot=slot,
            sweep_threshold=threshold,
            pq_data=PQ_DATA[index] if target is None else bytes(80),
        )
    )


def add_builder(pre, number, balance, withdrawable_epoch=FAR, registered=True, slot=0):
    pubkey = heze.BLSPubkey(bytes([0xA0 + number]) * 48)
    pre.builders.append(
        heze.Builder(
            pubkey=pubkey,
            version=0,
            execution_address=bytes([number]) * 20,
            balance=balance * ETH,
            deposit_epoch=0,
            withdrawable_epoch=withdrawable_epoch,
        )
    )
    if registered:
        pre.builder_pq_registrations.append(
            heze.BuilderPQRegistration(
                builder_pubkey=pubkey, pq_data=bytes([0x50 + number]) * 40, slot=slot
            )
        )


def pending_payment(spec, builder, amount, weight):
    withdrawal = spec.BuilderPendingWithdrawal(
        fee_recipient=OTHER_ADDRESS, amount=amount, builder_index=builder
    )
    return spec.BuilderPendingPayment(weight=weight, withdrawal=withdrawal, proposer_index=0)


def fork_sweep_thresholds():
    """Each side of the two bounds, no threshold, and one below the effective balance."""
    pre = heze_state([32, 32, 32, 32, 32, 32, 40, 40, 40] + [32] * (VALIDATORS - 9), range(9, 64))
    for index, threshold in enumerate([0, 31, 32, 33, 8192, 8193, 0, 39, 41]):
        register(pre, index, threshold=threshold)
    return pre


def fork_unfinalized_registrations():
    """A record counts at the finalized slot, and not one slot later."""
    pre = heze_state(registered=range(4, VALIDATORS))
    finalized = int(heze.SLOTS_PER_EPOCH)
    register(pre, 0, slot=finalized)
    register(pre, 1, slot=finalized + 1)
    # The two consolidations have a compounding target with room for both.
    pre.validators[4].withdrawal_credentials = b"\x02" + b"\x00" * 11 + ADDRESS
    register(pre, 2, target=4, slot=finalized)
    register(pre, 3, target=4, slot=finalized + 1)
    return pre


def fork_legacy_exits():
    """The exit and withdrawable epochs of validators without a registration."""
    pre = heze_state(registered=range(12, VALIDATORS))
    delay = int(izar.config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)
    epochs = [
        (FAR, FAR),
        (1, 257),
        (2, 258),
        (9, 265),
        # Withdrawable before the upgrade, at its epoch, and after the delay.
        (0, 1),
        (0, 2),
        (1, FORK_EPOCH + delay + 1),
    ]
    for index, (exit_epoch, withdrawable_epoch) in enumerate(epochs):
        pre.validators[index].exit_epoch = exit_epoch
        pre.validators[index].withdrawable_epoch = withdrawable_epoch
    # A slashed validator, one not yet active, and credentials with no execution address.
    pre.validators[7].slashed = True
    pre.validators[7].exit_epoch, pre.validators[7].withdrawable_epoch = 5, 60
    pre.validators[8].activation_epoch = 6
    pre.validators[9].withdrawal_credentials = b"\x00" + b"\x01" * 31
    # A registered validator keeps its exit, and its partial withdrawal.
    pre.validators[12].exit_epoch, pre.validators[12].withdrawable_epoch = 9, 265
    for index in (0, 13):
        pre.pending_partial_withdrawals.append(
            heze.PendingPartialWithdrawal(validator_index=index, amount=ETH, withdrawable_epoch=9)
        )
    return pre


def compound(pre, index, balance):
    pre.validators[index].withdrawal_credentials = b"\x02" + b"\x00" * 11 + ADDRESS
    pre.validators[index].effective_balance = balance * ETH
    pre.balances[index] = balance * ETH


def consolidate(pre, source, target):
    pre.pending_consolidations.append(
        heze.PendingConsolidation(source_index=source, target_index=target)
    )


def fork_consolidations():
    """Pending consolidations go first, then the registered ones, each up to the target's room."""
    pre = heze_state(registered=[*range(5, 10), *range(11, VALIDATORS)])
    compound(pre, 10, 40)
    # The target has 70 ETH of room below its threshold: two sources fit, and part of the third.
    register(pre, 10, threshold=110)
    register(pre, 0, target=10)
    register(pre, 1, target=10)
    # A pending source that exits is moved, less its pending partial withdrawal.
    pre.validators[2].exit_epoch, pre.validators[2].withdrawable_epoch = 7, 263
    pre.pending_partial_withdrawals.append(
        heze.PendingPartialWithdrawal(validator_index=2, amount=3 * ETH, withdrawable_epoch=9)
    )
    consolidate(pre, 2, 10)
    # A source with its own registration, whose activation epoch is the upgrade epoch.
    pre.validators[20].activation_epoch = FORK_EPOCH
    compound(pre, 21, 33)
    consolidate(pre, 20, 21)
    return pre


def fork_refused_consolidations():
    """Every reason for which the upgrade moves no balance."""
    pre = heze_state(registered=range(8, VALIDATORS))
    for target in range(40, 48):
        compound(pre, target, 32)
    pre.validators[0].activation_epoch = FORK_EPOCH + 1
    consolidate(pre, 0, 40)
    pre.validators[1].slashed = True
    pre.validators[1].exit_epoch, pre.validators[1].withdrawable_epoch = 5, 60
    consolidate(pre, 1, 41)
    pre.validators[42].exit_epoch, pre.validators[42].withdrawable_epoch = 5, 261
    consolidate(pre, 2, 42)
    # The target has no registration.
    consolidate(pre, 3, 7)
    # A registered consolidation whose source exits; a pending one would move.
    pre.validators[4].exit_epoch, pre.validators[4].withdrawable_epoch = 5, 261
    register(pre, 4, target=43)
    # The target is at its threshold.
    consolidate(pre, 5, 30)
    return pre


def heze_deposit(pubkey, kind=b"\x01", amount=32):
    return heze.PendingDeposit(
        pubkey=pubkey,
        withdrawal_credentials=kind + b"\x00" * 11 + ADDRESS,
        amount=amount * ETH,
        signature=b"\x09" * 96,
        slot=3,
    )


def write_leftover_deposits():
    """The deposits still pending at the upgrade, which it applies at once.

    The rule for a deposit to a new key may change, so its cases are all here, apart from others.
    Run `main` again after a change: these cases and the assertions below say what the rule is.
    """
    pre = heze_state(registered=range(1, VALIDATORS))
    # A top-up of a registered validator, and of validator 0, which the upgrade exits.
    pre.pending_deposits.append(heze_deposit(pre.validators[5].pubkey, amount=1))
    pre.pending_deposits.append(heze_deposit(pre.validators[0].pubkey, amount=2))
    post = write_fork("leftover_top_ups", pre)
    assert len(post.validators) == VALIDATORS and len(post.pending_deposits) == 0
    assert post.balances[5] == pre.balances[5] + ETH
    assert post.balances[0] == pre.balances[0] + 2 * ETH
    assert post.validators[0].exit_epoch == FORK_EPOCH
    assert post.deposit_balance_to_consume == 0

    pre = heze_state()
    new = b"\xab" * 48
    # A new key creates one exited validator for each of its withdrawal credentials.
    pre.pending_deposits.append(heze_deposit(new))
    pre.pending_deposits.append(heze_deposit(new, amount=3))
    pre.pending_deposits.append(heze_deposit(new, kind=b"\x02"))
    # A key in the form of an XMSS key is a new key like any other.
    pre.pending_deposits.append(heze_deposit(bytes(8) + b"\xcd" * 40))
    post = write_fork("leftover_new_keys_exited", pre)
    assert len(post.validators) == VALIDATORS + 3 and len(post.pending_deposits) == 0
    delay = int(izar.config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    for index, amount in zip(range(VALIDATORS, VALIDATORS + 3), (35, 32, 32), strict=True):
        validator = post.validators[index]
        assert post.balances[index] == amount * ETH
        assert validator.exit_epoch == FORK_EPOCH
        assert validator.withdrawable_epoch == FORK_EPOCH + delay
    first = post.validators[VALIDATORS]
    assert first.pubkey != post.validators[VALIDATORS + 1].pubkey
    assert first.vrf_root == izar.compute_legacy_vrf_root(new)

    pre = heze_state()
    # A deposit with BLS withdrawal credentials creates no validator, and is not refunded.
    pre.pending_deposits.append(heze_deposit(new, kind=b"\x00"))
    post = write_fork("leftover_bls_credentials_dropped", pre)
    assert len(post.validators) == VALIDATORS and len(post.pending_deposits) == 0
    assert sum(post.balances) == sum(pre.balances)


def fork_builders():
    """Builder keys and exits, and the payments on each side of the quorum."""
    pre = heze_state()
    # An unfinalized record counts for a builder.
    add_builder(pre, 1, 50, slot=FORK_SLOT - 1)
    add_builder(pre, 2, 60, registered=False)
    # One that exits loses its record, and keeps an earlier epoch.
    add_builder(pre, 3, 70, withdrawable_epoch=9)
    add_builder(pre, 4, 80, withdrawable_epoch=1, registered=False)
    quorum = int(heze.get_builder_payment_quorum_threshold(pre))
    rows = [(0, quorum), (1, quorum - 1), (1, quorum), (2, quorum), (2, quorum - 1)]
    for slot, (builder, weight) in enumerate(rows):
        pre.builder_pending_payments[slot] = pending_payment(
            heze, builder, (slot + 1) * ETH, weight
        )
    pre.builder_pending_withdrawals.append(
        heze.BuilderPendingWithdrawal(fee_recipient=ADDRESS, amount=7 * ETH, builder_index=1)
    )
    return pre


def fork_core_and_orbit():
    """The core is the largest candidates without an exit, and the orbit is drawn for each epoch."""
    rng = random.Random(1)
    pre = heze_state([rng.choice([32, 33, 40, 64, 64, 200]) for _ in range(VALIDATORS)])
    for index in range(0, 12, 3):
        # A large validator that exits is a candidate for the orbit alone.
        compound(pre, index, 300)
        pre.validators[index].exit_epoch = FORK_EPOCH + 1 + index % 2
        pre.validators[index].withdrawable_epoch = 300
        # One activated at the next epoch cannot take a seat of the kept core.
        compound(pre, index + 1, 400)
        pre.validators[index + 1].activation_epoch = FORK_EPOCH + 1
    return pre


def fork_queues():
    """The churn queues and the sweeps keep their place."""
    pre = heze_state()
    pre.deposit_balance_to_consume = 1 * ETH
    pre.exit_balance_to_consume = 2 * ETH
    pre.earliest_exit_epoch = 9
    pre.consolidation_balance_to_consume = 3 * ETH
    pre.earliest_consolidation_epoch = 11
    pre.next_withdrawal_index = 12
    pre.next_withdrawal_validator_index = 13
    pre.inactivity_scores[3] = 14
    pre.current_epoch_participation[4] = 7
    pre.slashings[1] = 5 * ETH
    return pre


def fork_random(seed):
    """A registry that mixes every rule of the upgrade."""
    rng = random.Random(seed)
    pre = heze_state([rng.choice([16, 31, 32, 32, 33, 64, 500]) for _ in range(VALIDATORS)], ())
    for index in range(VALIDATORS):
        validator = pre.validators[index]
        pre.balances[index] += rng.randrange(3 * ETH) if rng.random() < 0.5 else 0
        if rng.random() < 0.1:
            validator.withdrawal_credentials = b"\x00" + b"\x07" * 31
        if rng.random() < 0.1:
            validator.activation_epoch = rng.choice([1, 2, 3, 5])
        if rng.random() < 0.15:
            validator.exit_epoch = rng.choice([1, 2, 3, 9])
            validator.withdrawable_epoch = rng.choice([1, 2, 3, 300, 20000])
            validator.slashed = rng.random() < 0.3
        if rng.random() < 0.75:
            target = rng.randrange(VALIDATORS) if rng.random() < 0.2 else None
            target = None if target == index else target
            threshold = 0 if target is not None else rng.choice([0, 20, 32, 64, 1000, 9000])
            register(pre, index, target, threshold, rng.choice([0, 8, 9]))
        if rng.random() < 0.1:
            pre.pending_partial_withdrawals.append(
                heze.PendingPartialWithdrawal(
                    validator_index=index, amount=rng.randrange(40 * ETH), withdrawable_epoch=4
                )
            )
        if rng.random() < 0.1:
            consolidate(pre, index, rng.randrange(VALIDATORS))
        if rng.random() < 0.1:
            pre.pending_deposits.append(heze_deposit(validator.pubkey, amount=rng.randrange(9)))
    for number in range(8):
        epoch = rng.choice([FAR, FAR, 1, 2, 9])
        add_builder(pre, number, rng.randrange(90), epoch, rng.random() < 0.6, rng.randrange(16))
    quorum = int(heze.get_builder_payment_quorum_threshold(pre))
    for slot in range(len(pre.builder_pending_payments)):
        amount = rng.choice([0, 1, 5]) * ETH
        weight = quorum + rng.choice([-1, 0, 1])
        pre.builder_pending_payments[slot] = pending_payment(
            heze, rng.randrange(len(pre.builders)), amount, weight
        )
    return pre


def write_fork(name, pre, values=None, expected="applied"):
    values = SIZES if values is None else values
    post = None
    with configured(values):
        try:
            post = izar.upgrade_to_izar(pre.copy())
        except AssertionError:
            assert expected == "rejected", name
        else:
            assert expected == "applied", name
    write(f"fork/fork/pyspec_tests/{name}", values, pre, post)
    return post


def write_forks():
    # The configuration has a seat for every validator, so its orbit is empty.
    post = write_fork("every_validator_registered", heze_state(), {})
    assert int(izar.config.CORE_SIZE) >= VALIDATORS
    attesting_set = izar.get_attesting_set(post, izar.Epoch(FORK_EPOCH))
    assert len(attesting_set.core) == VALIDATORS and len(attesting_set.orbit) == 0
    write_fork("sweep_thresholds", fork_sweep_thresholds())
    write_fork("unfinalized_registrations_dropped", fork_unfinalized_registrations())
    write_fork("legacy_exits", fork_legacy_exits())
    post = write_fork("consolidations", fork_consolidations())
    # 40 + 29 + 32 + 9 ETH: the last source keeps the rest.
    assert post.balances[10] == 110 * ETH and post.balances[1] == 23 * ETH
    pre = fork_refused_consolidations()
    assert write_fork("refused_consolidations", pre).balances == pre.balances
    write_leftover_deposits()
    write_fork("builders", fork_builders())
    post = write_fork("core_and_orbit", fork_core_and_orbit(), {"CORE_SIZE": 24, "ORBIT_SIZE": 12})
    sets = [izar.get_attesting_set(post, izar.Epoch(FORK_EPOCH + step)) for step in range(2)]
    assert sets[0].core == sets[1].core and sets[0].orbit != sets[1].orbit
    # Each balance to consume keeps its value, except that of the deposits, which becomes zero.
    post = write_fork("queues_carried", fork_queues())
    assert post.deposit_balance_to_consume == 0 and fork_queues().deposit_balance_to_consume > 0
    assert post.exit_balance_to_consume == 2 * ETH
    # The fewest candidates that fill the committees of an epoch, and none.
    fewest = int(izar.SLOTS_PER_EPOCH)
    write_fork("fewest_registrations", heze_state(registered=range(VALIDATORS - fewest, 64)))
    write_fork("invalid_no_registration", heze_state(registered=()), expected="rejected")
    for seed in range(4):
        write_fork(f"random_{seed}", fork_random(seed), {"CORE_SIZE": 14, "ORBIT_SIZE": 6})


# The operations


def izar_state(slot=STATE_SLOT, values=None, unregistered=()):
    """An upgraded state epochs after the fork, with a core, an orbit and validators outside.

    The validators of `unregistered` have no registration, so the upgrade exits them.
    """
    rng = random.Random(7)
    balances = [rng.choice([32, 33, 40, 64, 200]) for _ in range(VALIDATORS)]
    pre = heze_state(balances, ())
    for index in range(VALIDATORS):
        if index not in unregistered:
            # Room above every balance, so that a consolidation has a target.
            register(pre, index, threshold=1000)
    for number in range(3):
        add_builder(pre, number, 50 + number)
    with configured(OPERATION_CONFIG if values is None else values):
        state = izar.upgrade_to_izar(pre)
        for builder in range(3):
            state.builders[builder].pubkey = BUILDER_KEYS[builder]
        izar.process_slots(state, izar.Slot(slot))
    state.finalized_checkpoint = izar.Checkpoint(
        epoch=izar.get_current_epoch(state) - 2, root=b"\x0f" * 32
    )
    return state


def key48(pubkey):
    """The form of an XMSS key in a request: eight zero bytes, then the key."""
    return bytes(8) + bytes(pubkey)


def write_operation(handler, name, expected, state, operation, values=None):
    values = OPERATION_CONFIG if values is None else values
    case = f"operations/{handler}/pyspec_tests/{name}"
    steps = {
        "attestation": lambda post: izar.process_attestation(
            post, operation, post.latest_block_header.slot
        ),
        "withdrawals": izar.process_withdrawals,
        "parent_execution_payload": lambda post: izar.process_parent_execution_payload(
            post, operation
        ),
    }
    process = getattr(izar, f"process_{handler}")
    with configured(values):
        post = run(case, expected, steps.get(handler, lambda s: process(s, operation)), state)
    inputs = {} if operation is None else {handler: operation}
    write(case, values, state, post, **inputs)
    return post


def variants(handler, state, base, rows):
    """One case for each row: a name, the outcome, changes of the request, and one of the state."""
    for name, expected, changes, mutate in rows:
        pre, request = state.copy(), base.copy()
        for field, value in changes.items():
            setattr(request, field, value)
        if mutate is not None:
            mutate(pre)
        write_operation(handler, name, expected, pre, request)


def set_validator(index, **values):
    def mutate(state):
        for field, value in values.items():
            setattr(state.validators[index], field, value)

    return mutate


def partial_withdrawal(index, amount=ETH):
    return izar.PendingPartialWithdrawal(
        validator_index=index, amount=amount, withdrawable_epoch=300
    )


def registration(index, pq_data, threshold):
    """A validator PQ registration request of a validator by its BLS key, from its address."""
    return heze.ValidatorPQRegistrationRequest(
        source_address=ADDRESS,
        validator_pubkey=HEZE.validators[index].pubkey,
        pq_data=pq_data,
        sweep_threshold=threshold,
    )


def write_registration_requests():
    """A late registration of a validator that the upgrade exited, and each reason to ignore one."""
    late = UNREGISTERED
    state = izar_state(unregistered=(late,))
    validator = state.validators[late]
    assert validator.pubkey == izar.compute_legacy_xmss_pubkey(HEZE.validators[late].pubkey)
    assert validator.exit_epoch != FAR and not validator.slashed
    epoch = izar.get_current_epoch(state)
    effective = int(validator.effective_balance) // ETH
    pq_data = bytes(LATE_KEY) + b"\x5a" * 40
    request = registration(late, pq_data, effective)

    def balance(amount):
        def mutate(pre):
            pre.balances[late] = amount

        return mutate

    def pending(pre):
        pre.pending_deposits.append(izar_deposit(key48(LATE_KEY), 32 * ETH))

    used = bytes(state.validators[3].pubkey) + b"\x5a" * 40
    post = write_operation(
        "validator_pq_registration_request", "late_registration", "applied", state, request
    )
    # The balance moves to a deposit for the new key, with the requested sweep threshold.
    assert post.balances[late] == 0
    deposit = post.pending_deposits[len(post.pending_deposits) - 1]
    assert deposit.pubkey == key48(LATE_KEY) and deposit.amount == state.balances[late]
    assert deposit.withdrawal_credentials[:3] == b"\x02" + effective.to_bytes(2, "little")
    assert bytes(deposit.signature) == b"\x5a" * 40 + bytes(56)
    rows = [
        ("threshold_above_effective_balance", "applied", {"sweep_threshold": 2048}, None),
        ("balance_at_activation_balance", "applied", {}, balance(32 * ETH)),
        ("balance_below_activation_balance", "ignored", {}, balance(32 * ETH - 1)),
        ("threshold_below_effective_balance", "ignored", {"sweep_threshold": effective - 1}, None),
        ("registered_validator", "ignored", {"validator_pubkey": HEZE.validators[3].pubkey}, None),
        ("wrong_address", "ignored", {"source_address": OTHER_ADDRESS}, None),
        ("slashed", "ignored", {}, set_validator(late, slashed=True)),
        ("last_epoch", "applied", {}, set_validator(late, withdrawable_epoch=epoch + 1)),
        ("withdrawable", "ignored", {}, set_validator(late, withdrawable_epoch=epoch)),
        ("consolidation", "ignored", {"pq_data": bytes(32) + b"\x01" * 48}, None),
        ("key_of_a_validator", "ignored", {"pq_data": used}, None),
        ("key_of_a_pending_deposit", "ignored", {}, pending),
    ]
    variants("validator_pq_registration_request", state, request, rows)


def write_removed_requests(state):
    """The requests of a full parent that Izar no longer processes, each alone."""
    credentials = b"\x01" + b"\x00" * 11 + ADDRESS
    builder_credentials = bytes(izar.BUILDER_WITHDRAWAL_PREFIX) + b"\x00" * 11 + ADDRESS
    known = state.builders[len(state.builders) - 2].pubkey
    deposits = [
        izar.DepositRequest(
            pubkey=pubkey,
            withdrawal_credentials=credentials,
            amount=32 * ETH,
            signature=b"\x09" * 96,
            index=number,
        )
        for number, pubkey in enumerate((key48(b"\x77" * 40), b"\xab" * 48))
    ]
    builder_deposits = [
        izar.BuilderDepositRequest(
            pubkey=pubkey,
            withdrawal_credentials=builder_credentials,
            amount=12 * ETH,
            signature=b"\x09" * 96,
        )
        for pubkey in (key48(b"\x78" * 40), key48(known), b"\xab" * 48)
    ]
    registrations = [
        heze.BuilderPQRegistrationRequest(
            source_address=ADDRESS, builder_pubkey=b"\xab" * 48, pq_data=b"\x01" * 40
        )
    ]
    rows = [
        ("deposit_requests_ignored", {"deposits": deposits}),
        ("builder_deposit_requests_ignored", {"builder_deposits": builder_deposits}),
        ("builder_registration_requests_ignored", {"builder_pq_registrations": registrations}),
    ]
    for name, lists in rows:
        requests = izar.ExecutionRequests()
        for field, data in lists.items():
            setattr(requests, field, type(getattr(requests, field))(data=data))
        pre = state.copy()
        pre.latest_execution_payload_bid.execution_requests_root = izar.hash_tree_root(requests)
        block = izar.BeaconBlock(
            slot=pre.slot,
            body=izar.BeaconBlockBody(
                signed_execution_payload_bid=izar.SignedExecutionPayloadBid(
                    message=izar.ExecutionPayloadBid(
                        parent_block_hash=pre.latest_execution_payload_bid.block_hash
                    )
                ),
                parent_execution_requests=requests,
            ),
        )
        post = write_operation("parent_execution_payload", name, "applied", pre, block)
        # The payload counts as available, and nothing else changes.
        expected = pre.copy()
        with configured(OPERATION_CONFIG):
            izar.apply_parent_execution_payload(expected, izar.ExecutionRequests())
        assert post == expected, name


def write_withdrawal_requests(state):
    index = state.balances.index(max(state.balances))
    request = izar.WithdrawalRequest(
        source_address=ADDRESS,
        validator_pubkey=key48(state.validators[index].pubkey),
        amount=5 * ETH,
    )

    def queue(count, who):
        def mutate(pre):
            for _ in range(count):
                pre.pending_partial_withdrawals.append(partial_withdrawal(who))

        return mutate

    def balance(amount):
        def mutate(pre):
            pre.balances[index] = amount

        return mutate

    legacy = {"validator_pubkey": b"\x01" + bytes(7) + bytes(state.validators[index].pubkey)}
    limit = int(izar.PENDING_PARTIAL_WITHDRAWALS_LIMIT)
    rows = [
        ("partial", "applied", {}, None),
        ("partial_above_excess", "applied", {"amount": 5000 * ETH}, queue(1, index)),
        ("full_exit", "applied", {"amount": 0}, None),
        ("full_exit_with_full_queue", "applied", {"amount": 0}, queue(limit, index + 1)),
        ("partial_with_full_queue", "ignored", {}, queue(limit, index + 1)),
        ("full_exit_with_pending_withdrawal", "ignored", {"amount": 0}, queue(1, index)),
        ("legacy_key", "ignored", legacy, None),
        ("unknown_key", "ignored", {"validator_pubkey": key48(b"\x77" * 40)}, None),
        ("wrong_address", "ignored", {"source_address": OTHER_ADDRESS}, None),
        ("not_active", "ignored", {}, set_validator(index, activation_epoch=6)),
        ("exit_initiated", "ignored", {}, set_validator(index, exit_epoch=9)),
        ("young_validator", "ignored", {}, set_validator(index, activation_epoch=2)),
        ("old_enough_validator", "applied", {}, set_validator(index, activation_epoch=1)),
        ("no_excess_balance", "ignored", {}, balance(32 * ETH)),
        ("one_gwei_of_excess", "applied", {}, balance(32 * ETH + 1)),
        (
            "low_effective_balance",
            "ignored",
            {},
            set_validator(index, effective_balance=31 * ETH),
        ),
    ]
    variants("withdrawal_request", state, request, rows)


def write_consolidation_requests(state):
    source, target = 3, 9
    validators = state.validators
    request = izar.ConsolidationRequest(
        source_address=ADDRESS,
        source_pubkey=key48(validators[source].pubkey),
        target_pubkey=key48(validators[target].pubkey),
    )
    total = int(state.balances[source] + state.balances[target])

    def cap(amount):
        # The target may pass its threshold by one increment; the sum is at a threshold in ETH.
        def mutate(pre):
            pre.balances[source] += amount - total
            pre.validators[target].max_effective_balance = 300 * ETH

        return mutate

    def pending(who):
        return lambda pre: pre.pending_partial_withdrawals.append(partial_withdrawal(who))

    def full(pre):
        for _ in range(int(izar.PENDING_CONSOLIDATIONS_LIMIT)):
            pre.pending_consolidations.append(
                izar.PendingConsolidation(source_index=20, target_index=21)
            )

    def low_churn(pre):
        for validator in pre.validators:
            validator.effective_balance = 8 * ETH

    rows = [
        ("valid", "applied", {}, None),
        ("source_is_target", "ignored", {"target_pubkey": request.source_pubkey}, None),
        ("legacy_source", "ignored", {"source_pubkey": b"\xab" * 48}, None),
        ("legacy_target", "ignored", {"target_pubkey": b"\xab" * 48}, None),
        ("unknown_source", "ignored", {"source_pubkey": key48(b"\x77" * 40)}, None),
        ("unknown_target", "ignored", {"target_pubkey": key48(b"\x77" * 40)}, None),
        ("wrong_address", "ignored", {"source_address": OTHER_ADDRESS}, None),
        (
            "target_with_other_address",
            "applied",
            {},
            set_validator(target, execution_address=OTHER_ADDRESS),
        ),
        ("at_target_threshold", "applied", {}, cap(301 * ETH)),
        ("above_target_threshold", "ignored", {}, cap(301 * ETH + 1)),
        ("source_not_active", "ignored", {}, set_validator(source, activation_epoch=6)),
        ("target_not_active", "ignored", {}, set_validator(target, activation_epoch=6)),
        ("source_exit_initiated", "ignored", {}, set_validator(source, exit_epoch=9)),
        ("target_exit_initiated", "ignored", {}, set_validator(target, exit_epoch=9)),
        ("young_source", "ignored", {}, set_validator(source, activation_epoch=2)),
        ("young_target", "applied", {}, set_validator(target, activation_epoch=2)),
        ("source_with_pending_withdrawal", "ignored", {}, pending(source)),
        ("target_with_pending_withdrawal", "applied", {}, pending(target)),
        ("full_queue", "ignored", {}, full),
        ("low_churn", "ignored", {}, low_churn),
    ]
    variants("consolidation_request", state, request, rows)


def write_builder_exit_requests(state):
    index = len(state.builders) - 2
    builder = state.builders[index]
    request = izar.BuilderExitRequest(
        source_address=builder.execution_address, pubkey=key48(builder.pubkey)
    )

    def change(**values):
        def mutate(pre):
            for field, value in values.items():
                setattr(pre.builders[index], field, value)

        return mutate

    def withdrawal(pre):
        pre.builder_pending_withdrawals.append(pending_payment(izar, index, ETH, 0).withdrawal)

    def payment(pre):
        pre.builder_pending_payments[3] = pending_payment(izar, index, ETH, 0)

    rows = [
        ("valid", "applied", {}, None),
        ("legacy_key", "ignored", {"pubkey": b"\x01" + bytes(7) + bytes(builder.pubkey)}, None),
        ("unknown_key", "ignored", {"pubkey": key48(b"\x77" * 40)}, None),
        ("wrong_address", "ignored", {"source_address": OTHER_ADDRESS}, None),
        ("deposit_not_finalized", "ignored", {}, change(deposit_epoch=3)),
        ("exit_initiated", "ignored", {}, change(withdrawable_epoch=9)),
        ("pending_withdrawal", "ignored", {}, withdrawal),
        ("pending_payment", "ignored", {}, payment),
    ]
    variants("builder_exit_request", state, request, rows)


# Attestations and slashings


def attestation(state, slot, members=None):
    """An attestation of the committees of a slot, signed by some of their members."""
    epoch = izar.compute_epoch_at_slot(slot)
    committees = [
        izar.get_beacon_committee(state, slot, izar.CommitteeIndex(number))
        for number in range(izar.get_committee_count_per_slot(state, epoch))
    ]
    if members is None:
        members = [index for committee in committees for index in committee]
    # The bits hold the committees that have a member, or the first one without any.
    named = [bool(set(committee) & set(members)) for committee in committees]
    if not members:
        named[0] = True
    listed = [index for held, one in zip(named, committees, strict=True) if held for index in one]
    current = epoch == izar.get_current_epoch(state)
    source = state.current_justified_checkpoint if current else state.previous_justified_checkpoint
    data = izar.AttestationData(
        slot=slot,
        index=0,
        beacon_block_root=izar.get_block_root_at_slot(state, slot),
        source=source,
        target=izar.Checkpoint(epoch=epoch, root=izar.get_block_root(state, epoch)),
    )
    empty = [False] * (int(izar.MAX_COMMITTEES_PER_SLOT) - len(named))
    return izar.Attestation(
        aggregation_bits=izar.AggregationBits(data=[index in members for index in listed]),
        data=data,
        signature=izar.XMSSSignatures(
            data=[
                sign(state, index, data, izar.DOMAIN_BEACON_ATTESTER, epoch, 4)
                for index in sorted(members)
            ]
        ),
        committee_bits=izar.CommitteeBits(data=named + empty),
    )


def write_attestations(state):
    def signatures(value, change):
        value = value.copy()
        value.signature = izar.XMSSSignatures(data=change(list(value.signature)))
        return value

    with configured(OPERATION_CONFIG):
        epoch = izar.get_current_epoch(state)
        orbit = izar.get_attesting_set(state, epoch).orbit
        previous_orbit = izar.get_attesting_set(state, izar.Epoch(epoch - 1)).orbit
        last = izar.Slot(state.slot - 1)
        committee = izar.get_beacon_committee(state, last, izar.CommitteeIndex(0))
        core = [index for index in committee if index not in orbit]
        in_orbit = [index for index in committee if index in orbit]
        assert core and in_orbit
        slots = range(int(state.slot) - 8, int(epoch) * 8)
        # A slot of the previous epoch whose committee has a member of its orbit.
        earlier, member = next(
            (izar.Slot(slot), index)
            for slot in slots
            for index in izar.get_beacon_committee(state, izar.Slot(slot), izar.CommitteeIndex(0))
            if index in previous_orbit
        )
        full = attestation(state, last)
        cases = [
            ("whole_committee", "applied", full),
            ("core_only", "applied", attestation(state, last, core)),
            ("orbit_only", "applied", attestation(state, last, in_orbit)),
            ("orbit_of_previous_epoch", "applied", attestation(state, earlier, [member])),
            (
                "invalid_one_signature_too_many",
                "rejected",
                signatures(full, lambda held: [*held, held[-1]]),
            ),
            (
                "invalid_one_signature_too_few",
                "rejected",
                signatures(full, lambda held: held[:-1]),
            ),
            (
                "invalid_signature_order",
                "rejected",
                signatures(full, lambda held: [held[1], held[0], *held[2:]]),
            ),
            ("invalid_no_attester", "rejected", attestation(state, last, [])),
        ]
        wrong = full.copy()
        wrong.data.target.epoch = epoch - 1
        cases.append(("invalid_target_epoch", "rejected", wrong))
        wrong = full.copy()
        wrong.committee_bits = izar.CommitteeBits(data=[False, True, False, False])
        cases.append(("invalid_committee_index", "rejected", wrong))
    for name, expected, value in cases:
        write_operation("attestation", name, expected, state, value)
    # The attestation of a builder's block adds the balances of its attesters to the payment.
    paid = state.copy()
    paid.block_roots[(int(last) - 1) % len(paid.block_roots)] = b"\x01" * 32
    place = int(izar.SLOTS_PER_EPOCH) + int(last) % int(izar.SLOTS_PER_EPOCH)
    paid.builder_pending_payments[place] = pending_payment(izar, 0, ETH, 0)
    post = write_operation("attestation", "builder_payment_weight", "applied", paid, full)
    assert post.builder_pending_payments[place].weight > 0


def write_slashings(state):
    with configured(OPERATION_CONFIG):
        epoch = izar.get_current_epoch(state)
        members = izar.get_active_validator_indices(state, epoch)
    outside = next(index for index in range(VALIDATORS) if index not in members)

    def slashing(index, signers=None, second=b"\x02"):
        signers = (index, index) if signers is None else signers
        headers = []
        for signer, body in zip(signers, (b"\x01", second), strict=True):
            header = izar.BeaconBlockHeader(
                slot=state.slot, proposer_index=index, body_root=body * 32
            )
            signature = sign(state, signer, header, izar.DOMAIN_BEACON_PROPOSER, epoch, 5)
            headers.append(izar.SignedBeaconBlockHeader(message=header, signature=signature))
        return izar.ProposerSlashing(signed_header_1=headers[0], signed_header_2=headers[1])

    paid = state.copy()
    paid.builder_pending_payments[2] = pending_payment(izar, 0, ETH, 9)
    paid.builder_pending_payments[2].proposer_index = outside
    withdrawn = state.copy()
    withdrawn.validators[outside].withdrawable_epoch = epoch
    cases = [
        ("outside_attesting_set", "applied", state, slashing(outside)),
        ("clears_builder_payment", "applied", paid, slashing(outside)),
        ("invalid_first_signature", "rejected", state, slashing(outside, (1, outside))),
        ("invalid_second_signature", "rejected", state, slashing(outside, (outside, 1))),
        ("invalid_same_header", "rejected", state, slashing(outside, second=b"\x01")),
        ("invalid_withdrawable_proposer", "rejected", withdrawn, slashing(outside)),
    ]
    for name, expected, pre, value in cases:
        write_operation("proposer_slashing", name, expected, pre, value)


def write_withdrawals(state):
    def full_parent(pre):
        pre.latest_block_hash = pre.latest_execution_payload_bid.block_hash

    builder = len(state.builders) - 1
    pre = state.copy()
    full_parent(pre)
    # The queue of an exited builder is longer than one payload, and it is paid its balance.
    pre.builders[builder].balance = 10 * ETH
    pre.builders[builder].withdrawable_epoch = 4
    for _ in range(4):
        pre.builder_pending_withdrawals.append(
            pending_payment(izar, builder, 2 * ETH, 0).withdrawal
        )
    for step in range(3):
        name = f"long_queue_of_exited_builder_step_{step}"
        pre = write_operation("withdrawals", name, "applied", pre, None)
        full_parent(pre)
    assert pre.builders[builder].balance == 0

    pre = state.copy()
    full_parent(pre)
    pre.balances[1] = 60 * ETH
    # A pending partial withdrawal that takes the excess, one that is not due, and one cut short.
    for index, epoch in ((1, 5), (2, 5), (3, 6)):
        withdrawal = partial_withdrawal(index, 50 * ETH)
        withdrawal.withdrawable_epoch = epoch
        pre.pending_partial_withdrawals.append(withdrawal)
    # The sweep: an exited validator, one above its threshold, and one at it.
    pre.next_withdrawal_validator_index = 60
    pre.validators[61].exit_epoch, pre.validators[61].withdrawable_epoch = 3, 5
    pre.validators[62].max_effective_balance = pre.validators[62].effective_balance = 32 * ETH
    pre.balances[62] = 32 * ETH
    pre.validators[63].max_effective_balance = pre.validators[63].effective_balance = 32 * ETH
    pre.balances[63] = 32 * ETH + 1
    post = write_operation("withdrawals", "partial_and_sweep", "applied", pre, None)
    assert len(post.payload_expected_withdrawals) == int(izar.MAX_WITHDRAWALS_PER_PAYLOAD)
    empty = pre.copy()
    empty.latest_block_hash = b"\x99" * 32
    write_operation("withdrawals", "empty_parent", "ignored", empty, None)


def write_operations():
    state = izar_state()
    write_registration_requests()
    write_removed_requests(state)
    write_withdrawal_requests(state)
    write_consolidation_requests(state)
    write_builder_exit_requests(state)
    write_attestations(state)
    write_slashings(state)
    write_withdrawals(state)


# The epoch steps


def write_epoch_step(handler, name, state, values=None, expected="applied"):
    values = SIZES if values is None else values
    case = f"epoch_processing/{handler}/pyspec_tests/{name}"
    process = getattr(izar, f"process_{handler}")
    with configured(values):
        post = run(case, expected, process, state)
    write(case, values, state, post)
    return post


def leaking_state(state):
    """The state three epochs later, with its attesting sets, in an inactivity leak."""
    late = state.copy()
    late.slot = izar.Slot(state.slot + 3 * int(izar.SLOTS_PER_EPOCH))
    late.finalized_checkpoint = izar.Checkpoint(epoch=0)
    for place in range(int(izar.ATTESTING_SET_EPOCHS)):
        late.attesting_sets[place].epoch += 3
    assert izar.is_in_inactivity_leak(late)
    return late


def write_attesting_set_updates():
    values = {"CORE_SIZE": 16, "ORBIT_SIZE": 12, "MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA": 200 * ETH}
    base = izar_state(slot=4 * 8 - 1, values=values)
    with configured(values):
        epoch = izar.Epoch(izar.get_current_epoch(base) + 2)
        core = list(izar.get_attesting_set(base, izar.Epoch(epoch - 1)).core)
    outside = [izar.ValidatorIndex(index) for index in range(VALIDATORS) if index not in core]
    # Every seat holds 100 ETH, and every validator outside 32 ETH, so no one waits.
    for index in range(VALIDATORS):
        base.validators[index].effective_balance = (100 if index in core else 32) * ETH
    first, second = outside[:2]

    def update(name, change, expect):
        state = base.copy()
        change(state)
        post = write_epoch_step("attesting_set_update", name, state, values)
        with configured(values):
            after = set(izar.get_attesting_set(post, epoch).core)
        entered, left = sorted(after - set(core)), sorted(set(core) - after)
        assert (entered, left, int(post.core_entry_balance)) == expect, (name, entered, left)
        return post

    def grow(index, amount, carried=0):
        def change(state):
            state.validators[index].effective_balance = amount * ETH
            state.core_entry_balance = carried * ETH

        return change

    def leave(index, slashed=False, exit_epoch=epoch):
        def change(state):
            state.validators[index].exit_epoch = exit_epoch
            state.validators[index].slashed = slashed

        return change

    def both(*changes):
        def change(state):
            for one in changes:
                one(state)

        return change

    # The lowest rank of the core leaves first.
    with configured(values):
        churn = int(izar.get_core_entry_churn_limit(base)) // ETH
        assert churn == 200
        last = sorted(core, key=lambda index: izar.get_core_rank(base, epoch, index))[-1]

    update("no_change", lambda state: None, ([], [], 0))
    # A displacement costs the entrant's balance and twice that of the validator it displaces.
    cost = 101 + 2 * 100
    short = grow(first, 101, cost - churn - 1)
    update("displacement_one_short", short, ([], [], (cost - 1) * ETH))
    update("displacement_at_budget", grow(first, 101, cost - churn), ([first], [last], 0))
    # The budget carries over only while someone waits.
    carried = grow(first, 101, 2 * cost)
    update("budget_dropped_without_entrant", carried, ([first], [last], 0))
    # A tie goes by the seed: the best entrant of equal balance displaces the last of the core.
    with configured(values):
        rank = {one: izar.get_core_rank(base, epoch, one)[1] for one in [*outside, last]}
    tied = next(index for index in outside if rank[index] < rank[last])
    update("tie_one_short", grow(tied, 100, 300 - churn - 1), ([], [], 299 * ETH))
    update("tie_at_budget", grow(tied, 100, 300 - churn), ([tied], [last], 0))
    # A free seat costs the entrant's balance alone.
    freed = leave(core[3])
    with configured(values):
        ranked = sorted(outside, key=lambda index: izar.get_core_rank(base, epoch, index))
    update("free_seat", freed, ([ranked[0]], [core[3]], 0))
    large = both(freed, grow(first, churn + 1))
    update("free_seat_one_short", large, ([], [core[3]], churn * ETH))
    exact = both(freed, grow(first, churn))
    update("free_seat_at_budget", exact, ([first], [core[3]], 0))
    # The first entrant in rank waits, so the next one does too.
    blocked = both(leave(core[3]), leave(core[4]), grow(first, churn + 1), grow(second, 40))
    update("no_entrant_passes_another", blocked, ([], sorted([core[3], core[4]]), churn * ETH))
    # A core validator stays until its exit epoch, slashed or not.
    update("exiting_core_validator_stays", leave(core[3], exit_epoch=epoch + 1), ([], [], 0))
    slashed = leave(core[3], slashed=True, exit_epoch=epoch + 1)
    update("slashed_core_validator_stays", slashed, ([], [], 0))
    missing = base.copy()
    missing.attesting_sets[(epoch - 1) % izar.ATTESTING_SET_EPOCHS].epoch = 0
    name = "invalid_previous_set_missing"
    write_epoch_step("attesting_set_update", name, missing, values, "rejected")
    exiting = both(grow(first, 101, cost), leave(first, exit_epoch=epoch + 1))
    update("exiting_candidate_does_not_enter", exiting, ([], [], 0))
    # A leak stops the entry and leaves the budget as it was.
    waiting = both(freed, grow(first, 101, 50))
    late = leaking_state(base)
    waiting(late)
    post = write_epoch_step("attesting_set_update", "leak_stops_entry", late, values)
    assert post.core_entry_balance == 50 * ETH
    emptied = late.copy()
    for index in core:
        emptied.validators[index].exit_epoch = 7
    post = write_epoch_step("attesting_set_update", "leak_fills_an_empty_core", emptied, values)
    with configured(values):
        assert len(izar.get_attesting_set(post, izar.Epoch(8)).core) > 0


def write_epoch_steps():
    last = 5 * int(izar.SLOTS_PER_EPOCH) - 1
    state = izar_state(slot=last, values=SIZES)
    with configured(SIZES):
        epoch = izar.get_current_epoch(state)
        sets = {
            when: izar.get_attesting_set(state, izar.Epoch(when)) for when in (epoch - 1, epoch)
        }

    # Votes for the target by some validators, in both epochs.
    def votes(voters, flags=7):
        pre = state.copy()
        for index in range(VALIDATORS):
            pre.previous_epoch_participation[index] = flags * (index in voters)
            pre.current_epoch_participation[index] = flags * (index in voters)
        return pre

    def balance_of(indices):
        return sum(int(state.validators[index].effective_balance) for index in indices)

    core = set(sets[epoch].core) & set(sets[epoch - 1].core)
    orbit = set(sets[epoch].orbit) | set(sets[epoch - 1].orbit)
    handler = "justification_and_finalization"
    post = write_epoch_step(handler, "core_justifies_without_orbit", votes(core))
    assert post.current_justified_checkpoint.epoch == epoch
    # The orbit and a third of the core hold two thirds of the whole set, but not of the core.
    ranked = sorted(core, key=lambda index: state.validators[index].effective_balance)
    some = []
    while balance_of([*some, ranked[-1]]) * 3 < balance_of(core) * 2:
        some.append(ranked.pop())
    assert balance_of({*some, *orbit}) * 3 >= balance_of(core | orbit) * 2
    pre = votes({*some, *orbit})
    pre.justification_bits[0] = True
    post = write_epoch_step(handler, "orbit_votes_do_not_justify", pre)
    assert post.current_justified_checkpoint.epoch != epoch

    handler = "rewards_and_penalties"
    everyone = set(range(VALIDATORS))
    write_epoch_step(handler, "every_vote", votes(everyone))
    write_epoch_step(handler, "no_vote", votes(()))
    write_epoch_step(handler, "source_votes_only", votes(everyone, 1))
    half = votes(set(range(0, VALIDATORS, 2)))
    for index in range(VALIDATORS):
        half.inactivity_scores[index] = 100 * index
    # A slashed member of the orbit pays the penalty of a flag without the factor of the orbit.
    for index in (sets[epoch - 1].core[0], sets[epoch - 1].orbit[0], sets[epoch - 1].orbit[1]):
        half.validators[index].slashed = True
        half.validators[index].withdrawable_epoch = 60
    write_epoch_step(handler, "half_of_the_votes_with_slashed", half)
    leaking = leaking_state(half)
    write_epoch_step(handler, "leak", leaking)
    write_epoch_step("inactivity_updates", "half_of_the_votes", half)
    write_epoch_step("inactivity_updates", "leak", leaking)

    # A slashed validator, and one that exits by then, propose no more.
    pre = state.copy()
    for index in range(0, VALIDATORS, 2):
        pre.validators[index].slashed = True
    for index in range(1, VALIDATORS, 4):
        pre.validators[index].exit_epoch = epoch + 2
    post = write_epoch_step("proposer_lookahead", "proposers_exclude_slashed", pre)
    assert all(index % 4 == 3 for index in post.proposer_lookahead[8:])
    # The window reads the attesting set that the step before it writes.
    write_epoch_step("ptc_window", "invalid_attesting_set_missing", state, expected="rejected")
    pre = state.copy()
    with configured(SIZES):
        izar.process_attesting_set_update(pre)
    write_epoch_step("ptc_window", "next_window", pre)
    empty = state.copy()
    for validator in empty.validators:
        validator.exit_epoch = epoch + 2
    name = "invalid_no_candidate"
    write_epoch_step("proposer_lookahead", name, empty, expected="rejected")

    write_pending_deposits(state)

    pre = state.copy()
    # A consolidation that is due, one of a slashed source, and one that is not due.
    for source, withdrawable, slashed in ((1, epoch + 1, False), (2, 99, True), (3, 99, False)):
        pre.validators[source].withdrawable_epoch = withdrawable
        pre.validators[source].slashed = slashed
        pre.pending_consolidations.append(
            izar.PendingConsolidation(source_index=source, target_index=30)
        )
    post = write_epoch_step("pending_consolidations", "due_slashed_and_not_due", pre)
    assert len(post.pending_consolidations) == 1

    pre = state.copy()
    with configured(SIZES):
        quorum = int(izar.get_builder_payment_quorum_threshold(pre))
    for place, weight in enumerate((quorum - 1, quorum, quorum + 1)):
        pre.builder_pending_payments[place] = pending_payment(izar, 0, (place + 1) * ETH, weight)
    pre.builder_pending_payments[9] = pending_payment(izar, 0, 9 * ETH, 0)
    write_epoch_step("builder_pending_payments", "quorum", pre)

    pre = state.copy()
    # The effective balance moves outside of the hysteresis, and never above the threshold.
    for index, (balance, limit) in enumerate(
        [(30 * ETH, 40), (32 * ETH - 1, 40), (90 * ETH, 40), (33 * ETH + ETH // 4 + 1, 40)]
    ):
        pre.validators[index].effective_balance = 32 * ETH
        pre.validators[index].max_effective_balance = limit * ETH
        pre.balances[index] = balance
    write_epoch_step("effective_balance_updates", "hysteresis_and_threshold", pre)

    pre = state.copy()
    pre.validators[1].effective_balance = 16 * ETH
    pre.validators[2].activation_eligibility_epoch = pre.validators[2].activation_epoch = FAR
    pre.validators[3].activation_eligibility_epoch = pre.finalized_checkpoint.epoch
    pre.validators[3].activation_epoch = FAR
    pre.validators[4].activation_eligibility_epoch = pre.finalized_checkpoint.epoch + 1
    pre.validators[4].activation_epoch = FAR
    write_epoch_step("registry_updates", "ejection_and_activation", pre)

    pre = state.copy()
    pre.validators[1].slashed = True
    pre.validators[1].withdrawable_epoch = epoch + int(izar.EPOCHS_PER_SLASHINGS_VECTOR) // 2
    pre.slashings[0] = 300 * ETH
    write_epoch_step("slashings", "penalty_at_half_way", pre)


def izar_deposit(pubkey, amount, credentials=b"\x01" + b"\x00" * 11 + ADDRESS, slot=3):
    # A late registration puts the VRF root of its validator first, then zero bytes.
    signature = b"\x5a" * 40 + bytes(56)
    return izar.PendingDeposit(
        pubkey=pubkey,
        withdrawal_credentials=credentials,
        amount=amount,
        signature=signature,
        slot=slot,
    )


def write_pending_deposits(state):
    """Each deposit of the queue, from a late registration, creates a validator without churn."""
    handler = "pending_deposits"

    def step(name, *deposits):
        pre = state.copy()
        for deposit in deposits:
            pre.pending_deposits.append(deposit)
        return write_epoch_step(handler, name, pre)

    def threshold(increments):
        return b"\x02" + increments.to_bytes(2, "little") + b"\x00" * 9 + ADDRESS

    def keys(first, count):
        return [key48(bytes([number]) * 40) for number in range(first, first + count)]

    post = step("new_validator", izar_deposit(key48(b"\x77" * 40), 32 * ETH))
    assert len(post.validators) == VALIDATORS + 1 and len(post.pending_deposits) == 0
    created = post.validators[VALIDATORS]
    assert created.pubkey == b"\x77" * 40 and created.vrf_root == b"\x5a" * 40
    assert created.activation_epoch == FAR and created.exit_epoch == FAR
    # The credentials name the sweep threshold; one out of range gives the highest.
    rows = [31, 32, 40, 8192, 8193]
    deposits = [
        izar_deposit(key, ETH + 1, threshold(increments))
        for key, increments in zip(keys(1, len(rows)), rows, strict=True)
    ]
    post = step("new_validators_with_thresholds", *deposits)
    held = [int(validator.max_effective_balance) // ETH for validator in post.validators][-5:]
    assert held == [8192, 32, 40, 8192, 8192]
    # The deposits are far above the churn of the preset, and none waits for it.
    with configured(SIZES):
        churn = int(izar.get_activation_churn_limit(state))
    large = [izar_deposit(key, 2048 * ETH, threshold(2048)) for key in keys(1, 3)]
    assert 2048 * ETH > churn
    post = step("no_churn", *large)
    assert len(post.validators) == VALIDATORS + 3 and len(post.pending_deposits) == 0
    assert post.deposit_balance_to_consume == state.deposit_balance_to_consume
    finalized = int(state.finalized_checkpoint.epoch) * int(izar.SLOTS_PER_EPOCH)
    late = keys(1, 2)
    queue = [
        izar_deposit(key, 32 * ETH, slot=finalized + delay)
        for key, delay in zip(late, (0, 1), strict=True)
    ]
    post = step("deposit_not_finalized", *queue)
    assert len(post.validators) == VALIDATORS + 1 and len(post.pending_deposits) == 1
    # The limit of the queue in each epoch is Izar's own, above that of earlier forks.
    limit = int(izar.MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR)
    assert limit > int(heze.MAX_PENDING_DEPOSITS_PER_EPOCH)
    post = step("deposits_at_limit", *[izar_deposit(key, 32 * ETH) for key in keys(1, limit)])
    assert len(post.validators) == VALIDATORS + limit and len(post.pending_deposits) == 0
    over = [izar_deposit(key, 32 * ETH) for key in keys(1, limit + 1)]
    post = step("deposit_limit", *over)
    assert len(post.validators) == VALIDATORS + limit and len(post.pending_deposits) == 1


# Blocks and slots


def set_vrf_root(state, slot):
    """Give the proposer of a slot the root of a proof that is valid at that slot."""
    ahead = state.copy()
    izar.process_slots(ahead, slot)
    proposer = izar.get_beacon_proposer_index(ahead)
    state.validators[proposer].vrf_root = vrf_root(slot)
    return proposer


def build_block(state, slot, requests=None, commit=None, full=True, bid=None, **body):
    """A block on a state, signed by its proposer; none of its checks is run.

    `requests` are those of the parent, and `commit` those that its own bid commits to.
    """
    state = state.copy()
    izar.process_slots(state, slot)
    parent = state.latest_execution_payload_bid
    message = izar.ExecutionPayloadBid(
        parent_block_hash=parent.block_hash if full else state.latest_block_hash,
        parent_block_root=izar.get_block_root_at_slot(state, izar.Slot(slot - 1)),
        block_hash=int(slot).to_bytes(32, "big"),
        prev_randao=izar.get_randao_mix(state, izar.get_current_epoch(state)),
        gas_limit=parent.gas_limit,
        builder_index=izar.BUILDER_INDEX_SELF_BUILD,
        slot=slot,
        execution_requests_root=izar.hash_tree_root(
            izar.ExecutionRequests() if commit is None else commit
        ),
    )
    signature = izar.XMSSSignature()
    if bid is not None:
        builder, value = bid
        message.builder_index, message.value = builder, value
        message.fee_recipient = OTHER_ADDRESS
        epoch = izar.get_current_epoch(state)
        signature = sign(state, 100 + builder, message, izar.DOMAIN_BEACON_BUILDER, epoch, 6)
    block = izar.BeaconBlock(
        slot=slot,
        proposer_index=izar.get_beacon_proposer_index(state),
        parent_root=izar.hash_tree_root(state.latest_block_header),
        body=izar.BeaconBlockBody(
            randao_reveal=VRF_PROOF.copy(),
            signed_execution_payload_bid=izar.SignedExecutionPayloadBid(
                message=message, signature=signature
            ),
            parent_execution_requests=izar.ExecutionRequests() if requests is None else requests,
            **body,
        ),
    )
    return block


def sign_block(state, block):
    """The signed block, with the state root that it gives when the state takes it."""
    state = state.copy()
    izar.process_slots(state, block.slot)
    with contextlib.suppress(AssertionError):
        izar.process_block(state, block)
        block.state_root = izar.hash_tree_root(state)
    epoch = izar.get_current_epoch(state)
    signature = sign(state, block.proposer_index, block, izar.DOMAIN_BEACON_PROPOSER, epoch, 7)
    return izar.SignedBeaconBlock(message=block, signature=signature)


def write_blocks(name, pre, blocks, expected="applied", values=None):
    """A case of signed blocks; only the last block of a rejected case fails."""
    values = OPERATION_CONFIG if values is None else values
    case = f"sanity/blocks/pyspec_tests/{name}"
    with configured(values):
        state = pre.copy()
        for block in blocks[:-1]:
            izar.state_transition(state, block)
        post = run(case, expected, lambda after: izar.state_transition(after, blocks[-1]), state)
        # A rejected block has no right state root, so the case says whether its processing fails.
        fails = False
        try:
            izar.state_transition(state, blocks[-1], validate_result=False)
        except AssertionError:
            fails = True
    inputs = {f"blocks_{number}": block for number, block in enumerate(blocks)}
    write(case, values, pre, post, **inputs)
    if post is None:
        line = f"processing_fails: {str(fails).lower()}\n"
        (OUT / case / "data.yaml").write_text(line)
    return post


def every_request(state):
    """Two requests of each type, one that changes the state and one that does not.

    Izar processes no deposit and no builder deposit, so neither of those changes the state.
    """
    validators, builder = state.validators, state.builders[len(state.builders) - 1]
    credentials = b"\x01" + b"\x00" * 11 + ADDRESS
    builder_credentials = bytes(izar.BUILDER_WITHDRAWAL_PREFIX) + b"\x00" * 11 + ADDRESS
    # The largest balance of a validator that the upgrade did not exit.
    balances = list(state.balances)
    balances[UNREGISTERED] = 0
    index = balances.index(max(balances))
    source, target = [who for who in (3, 9, 12, 15, 18) if who != index][:2]
    ignored = key48(b"\x66" * 40)

    def deposit(pubkey, number):
        return izar.DepositRequest(
            pubkey=pubkey,
            withdrawal_credentials=credentials,
            amount=32 * ETH,
            signature=b"\x09" * 96,
            index=number,
        )

    def builder_deposit(prefix):
        return izar.BuilderDepositRequest(
            pubkey=key48(b"\x78" * 40),
            withdrawal_credentials=prefix,
            amount=12 * ETH,
            signature=b"\x09" * 96,
        )

    def withdrawal(pubkey):
        return izar.WithdrawalRequest(
            source_address=ADDRESS, validator_pubkey=pubkey, amount=4 * ETH
        )

    def consolidation(target_pubkey):
        return izar.ConsolidationRequest(
            source_address=ADDRESS,
            source_pubkey=key48(validators[source].pubkey),
            target_pubkey=target_pubkey,
        )

    def exit_of_builder(address):
        return izar.BuilderExitRequest(source_address=address, pubkey=key48(builder.pubkey))

    def late_registration(address):
        request = registration(UNREGISTERED, bytes(LATE_KEY) + b"\x5a" * 40, 2048)
        request.source_address = address
        return request

    lists = izar.ExecutionRequests
    return lists(
        deposits=izar.DepositRequests(
            data=[deposit(b"\xab" * 48, 0), deposit(key48(b"\x77" * 40), 1)]
        ),
        withdrawals=izar.WithdrawalRequests(
            data=[withdrawal(ignored), withdrawal(key48(validators[index].pubkey))]
        ),
        consolidations=izar.ConsolidationRequests(
            data=[consolidation(ignored), consolidation(key48(validators[target].pubkey))]
        ),
        builder_deposits=izar.BuilderDepositRequests(
            data=[builder_deposit(credentials), builder_deposit(builder_credentials)]
        ),
        builder_exits=izar.BuilderExitRequests(
            data=[exit_of_builder(OTHER_ADDRESS), exit_of_builder(builder.execution_address)]
        ),
        validator_pq_registrations=izar.ValidatorPQRegistrationRequests(
            data=[late_registration(OTHER_ADDRESS), late_registration(ADDRESS)]
        ),
    )


def write_request_blocks(state):
    """A block commits to requests, and the block after it carries them."""
    first, second = izar.Slot(state.slot + 1), izar.Slot(state.slot + 2)
    with configured(OPERATION_CONFIG):
        pre = state.copy()
        assert set_vrf_root(pre, first) != set_vrf_root(pre, second)
        requests = every_request(pre)
        parent = sign_block(pre, build_block(pre, first, commit=requests, full=False))
        held = pre.copy()
        izar.state_transition(held, parent)
        child = sign_block(held, build_block(held, second, requests))
    post = write_blocks("every_request_type", pre, [parent, child])
    # The one new deposit is that of the late registration.
    assert len(post.pending_deposits) == len(pre.pending_deposits) + 1
    assert post.pending_deposits[len(post.pending_deposits) - 1].pubkey == key48(LATE_KEY)
    assert post.balances[UNREGISTERED] == 0 and len(post.validators) == len(pre.validators)
    assert len(post.pending_partial_withdrawals) == len(post.pending_consolidations) == 1
    assert len(post.builders) == len(pre.builders)
    assert post.builders[len(pre.builders) - 1].withdrawable_epoch != FAR
    # The validator that registers late was exited by the upgrade; the withdrawal exits another.
    exits = [validator.exit_epoch != FAR for validator in post.validators]
    assert sum(exits) == 2, sum(exits)

    # The parent's bid commits to each list, so a block with one request less of a type is rejected.
    lists = "deposits withdrawals consolidations builder_deposits builder_exits"
    lists += " validator_pq_registrations"
    for name in lists.split():
        short = requests.copy()
        setattr(short, name, type(getattr(short, name))(data=list(getattr(short, name))[1:]))
        with configured(OPERATION_CONFIG):
            block = sign_block(held, build_block(held, second, short))
        write_blocks(f"invalid_{name}_not_committed", held, [block], "rejected")
    with configured(OPERATION_CONFIG):
        empty = sign_block(held, build_block(held, second, full=False))
        invalid = sign_block(held, build_block(held, second, requests, full=False))
    write_blocks("empty_parent", held, [empty])
    write_blocks("invalid_requests_of_empty_parent", held, [invalid], "rejected")

    # The types that Izar no longer processes stay in the requests, and change nothing.
    removed = requests.copy()
    removed.withdrawals = izar.WithdrawalRequests()
    removed.consolidations = izar.ConsolidationRequests()
    removed.builder_exits = izar.BuilderExitRequests()
    removed.validator_pq_registrations = izar.ValidatorPQRegistrationRequests()
    removed.builder_pq_registrations = izar.BuilderPQRegistrationRequests(
        data=[
            heze.BuilderPQRegistrationRequest(
                source_address=ADDRESS, builder_pubkey=b"\xab" * 48, pq_data=b"\x01" * 40
            )
        ]
    )
    committed = held.copy()
    committed.latest_execution_payload_bid.execution_requests_root = izar.hash_tree_root(removed)
    with configured(OPERATION_CONFIG):
        block = sign_block(committed, build_block(committed, second, removed))
    post = write_blocks("removed_requests_have_no_effect", committed, [block])
    assert post.validators == committed.validators and post.builders == committed.builders
    assert post.pending_deposits == committed.pending_deposits

    # A parent before the fork commits to the same root, since the type did not change.
    def before_fork(value):
        pre = held.copy()
        bid = pre.latest_execution_payload_bid
        bid.slot = FORK_SLOT - 1
        bid.execution_requests_root = izar.hash_tree_root(value)
        with configured(OPERATION_CONFIG):
            return pre, sign_block(pre, build_block(pre, second, value))

    old = requests.copy()
    old.builder_pq_registrations = removed.builder_pq_registrations
    pre, block = before_fork(old)
    write_blocks("requests_of_parent_before_fork", pre, [block])
    return held, second


def write_other_blocks(state, slot):
    """Blocks with a builder's bid, attestations and slashings, and each check of a block."""

    def block(expected="applied", name=None, change=None, resign=True, pre=state, **parts):
        with configured(OPERATION_CONFIG):
            message = build_block(pre, slot, full=False, **parts)
            if change is not None:
                change(message)
            signed = sign_block(pre, message)
            if not resign:
                signed.signature = izar.XMSSSignature()
        return write_blocks(name, pre, [signed], expected)

    builder = len(state.builders) - 1
    with configured(OPERATION_CONFIG):
        ahead = state.copy()
        izar.process_slots(ahead, slot)
        votes = [attestation(ahead, izar.Slot(slot - 1)), attestation(ahead, izar.Slot(slot - 2))]
    attestations = izar.Attestations(data=votes)
    block(name="attestations_and_builder_bid", bid=(builder, 20 * ETH), attestations=attestations)
    # A builder keeps the lowest deposit, one ether, out of its bids.
    limit = int(state.builders[builder].balance) - int(izar.MIN_DEPOSIT_AMOUNT)
    block(name="bid_at_builder_balance", bid=(builder, limit))
    block("rejected", "invalid_bid_above_builder_balance", bid=(builder, limit + 1))
    exiting = state.copy()
    exiting.builders[builder].withdrawable_epoch = 9
    block("rejected", "invalid_bid_of_exiting_builder", bid=(builder, ETH), pre=exiting)
    other = state.copy()
    other.builders[builder].pubkey = state.builders[builder - 1].pubkey
    block("rejected", "invalid_bid_signature", bid=(builder, ETH), pre=other)

    def reveal(message):
        message.body.randao_reveal[1] = b"\x01" * 40

    def proposer(message):
        message.proposer_index = (message.proposer_index + 1) % VALIDATORS

    def parent(message):
        message.parent_root = b"\x01" * 32

    block("rejected", "invalid_vrf_proof", reveal)
    block("rejected", "invalid_proposer_index", proposer)
    block("rejected", "invalid_parent_root", parent)
    block("rejected", "invalid_signature", resign=False)
    with configured(OPERATION_CONFIG):
        message = build_block(state, slot, full=False)
        signed = sign_block(state, message)
        signed.message.state_root = b"\x01" * 32
        epoch = izar.compute_epoch_at_slot(slot)
        signed.signature = sign(
            ahead, message.proposer_index, message, izar.DOMAIN_BEACON_PROPOSER, epoch, 7
        )
    write_blocks("invalid_state_root", state, [signed], "rejected")

    # The limit on the signatures of the slashings, in one slashing and over many.
    limit = int(izar.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK)

    def slashings(first, second):
        members = list(range(first)), list(range(second))
        with configured(OPERATION_CONFIG):
            value = double_vote(ahead, *members)
        return izar.AttesterSlashings(data=[value])

    half = limit // 2
    block(name="slashing_signatures_at_limit", attester_slashings=slashings(half, half))
    with configured(OPERATION_CONFIG):
        each = [double_vote(ahead, [index], [index]) for index in range(half)]
    each = izar.AttesterSlashings(data=each)
    block(name="slashings_of_one_validator_at_limit", attester_slashings=each)
    over = slashings(half + 1, half)
    block("rejected", "invalid_slashing_signatures_one_over_limit", attester_slashings=over)


def write_signature_limits():
    """Blocks at the limits on attestation signatures, on those of the orbit, and one above."""

    def write_pair(kind, values, bodies):
        state = izar_state(slot=6 * int(izar.SLOTS_PER_EPOCH) - 1, values=values)
        slot = izar.Slot(state.slot + 1)
        with configured(values):
            set_vrf_root(state, slot)
            ahead = state.copy()
            izar.process_slots(ahead, slot)
            slots = [izar.Slot(slot - 8 + step) for step in range(8)]
            blocks = [
                sign_block(state, build_block(state, slot, full=False, **body))
                for body in bodies(ahead, slots)
            ]
        name = f"{kind}_attestation_signatures"
        write_blocks(f"{name}_at_limit", state, blocks[:1], values=values)
        write_blocks(f"invalid_{name}_over_limit", state, blocks[1:], "rejected", values)

    def orbit(ahead, slots):
        members = set(izar.get_attesting_set(ahead, izar.compute_epoch_at_slot(slots[0])).orbit)
        votes = [
            (one, index)
            for one in slots
            for number in range(izar.get_committee_count_per_slot(ahead, izar.Epoch(5)))
            for index in izar.get_beacon_committee(ahead, one, izar.CommitteeIndex(number))
            if index in members
        ]
        limit = int(izar.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK)
        for count in (limit, limit + 1):
            taken = {}
            for one, index in votes[:count]:
                taken.setdefault(one, []).append(index)
            data = [attestation(ahead, one, indices) for one, indices in taken.items()]
            yield {"attestations": izar.Attestations(data=data)}

    def total(ahead, slots):
        # A slashing of one validator has two signatures, and the attestations have the others.
        slashings = izar.AttesterSlashings(data=[double_vote(ahead, [1], [1])])
        votes = [attestation(ahead, one) for one in slots] * 2
        committees = [
            index
            for number in range(izar.get_committee_count_per_slot(ahead, izar.Epoch(5)))
            for index in izar.get_beacon_committee(ahead, slots[-1], izar.CommitteeIndex(number))
        ]
        for missing in (2, 1):
            last = attestation(ahead, slots[-1], committees[:-missing])
            attestations = izar.Attestations(data=[*votes[:-1], last])
            yield {"attestations": attestations, "attester_slashings": slashings}

    write_pair("orbit", {**OPERATION_CONFIG, "CORE_SIZE": 16, "ORBIT_SIZE": 48}, orbit)
    write_pair("total", {**OPERATION_CONFIG, "CORE_SIZE": VALIDATORS}, total)


def write_slots(name, state, slots, values, expected="applied"):
    case = f"sanity/slots/pyspec_tests/{name}"
    target = izar.Slot(state.slot + slots)
    with configured(values):
        post = run(case, expected, lambda after: izar.process_slots(after, target), state)
    write(case, values, state, post)
    (OUT / case / "slots.yaml").write_text(f"{slots}\n...\n")
    return post


def write_epochs():
    """Whole epoch transitions, in which the core and the orbit change."""
    values = {"CORE_SIZE": 16, "ORBIT_SIZE": 12, "MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA": 800 * ETH}
    state = izar_state(slot=3 * 8 + 5, values=values)
    with configured(values):
        core = set(izar.get_attesting_set(state, izar.Epoch(4)).core)
    outside = [index for index in range(VALIDATORS) if index not in core]
    # A balance rise takes one validator above the core, and an exit frees a seat.
    state.balances[outside[0]] += 300 * ETH
    leaver = min(core)
    state.validators[leaver].exit_epoch, state.validators[leaver].withdrawable_epoch = 5, 261
    for index in range(VALIDATORS):
        state.current_epoch_participation[index] = 7
    post = write_slots("core_and_orbit_change", state, 3 * 8, values)
    with configured(values):
        sets = [izar.get_attesting_set(post, izar.Epoch(epoch)) for epoch in (5, 6, 7)]
    assert outside[0] in sets[2].core and leaver not in sets[2].core
    assert len({tuple(held.orbit) for held in sets}) == 3
    # Without budget for a displacement the core keeps its members, and the balance is carried.
    low = {
        **values,
        "MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA": 64 * ETH,
        "CHURN_LIMIT_QUOTIENT_GLOAS": 64,
    }
    waiting = state.copy()
    waiting.validators[leaver].exit_epoch = waiting.validators[leaver].withdrawable_epoch = FAR
    waiting.validators[outside[0]].effective_balance = 700 * ETH
    waiting.balances[outside[0]] = 700 * ETH
    post = write_slots("entrant_waits_for_budget", waiting, 8, low)
    assert post.core_entry_balance > 0
    with configured(low):
        assert outside[0] not in izar.get_attesting_set(post, izar.Epoch(5)).core
    # The transition fails when no validator is left to propose.
    empty = state.copy()
    for validator in empty.validators:
        validator.exit_epoch = 5
    write_slots("invalid_no_candidate", empty, 8, values, "rejected")
    # A long run without votes reaches the inactivity leak.
    post = write_slots("leak", state, 6 * 8, values)
    with configured(values):
        assert izar.is_in_inactivity_leak(post)


def write_genesis_block():
    """The block of slot 1 on the Izar state at genesis, with the attestation of slot 0.

    It is the block of the genesis-slot test of PR 6077.
    It carries the attestation that the collector case `genesis_slot` returns.
    The test's helpers build and sign it, since the genesis state has their keys and VRF roots.
    This case runs after every other case.
    """
    state, proposal, (zero, _) = genesis_votes()
    attestations = genesis_attestations(proposal, zero)
    pre = state.copy()
    block = build_empty_block(izar, state, slot=proposal.slot)
    block.body.attestations = izar.Attestations(data=attestations)
    # The helpers sign only with their signature switch on, which `heze_anchor` turned off.
    held = bls.bls_active
    bls.bls_active = True
    signed = state_transition_and_sign_block(izar, state, block)
    bls.bls_active = held
    assert list(signed.message.body.attestations) == list(attestations)
    # The vote was timely for its source, target and head, so its attester has all three flags.
    assert state.current_epoch_participation[zero.attester_index] == 0b111
    post = write_blocks("genesis_slot_attestation", pre, [signed], values={})
    assert post == state


def main():
    write_forks()
    write_operations()
    write_attesting_set_updates()
    write_epoch_steps()
    held, slot = write_request_blocks(izar_state(unregistered=(UNREGISTERED,)))
    write_other_blocks(held, slot)
    write_signature_limits()
    write_epochs()
    write_genesis_block()


HEZE = heze_anchor()
PQ_DATA = [registration.pq_data for registration in HEZE.validator_pq_registrations]
# The keys of the builders are those of validators past the registry.
BUILDER_KEYS = [xmss.SkToPk(privkey(100 + index)) for index in range(3)]
# The validator that registers after the upgrade, and the key it registers.
UNREGISTERED = 40
LATE_KEY = xmss.SkToPk(privkey(200))


if __name__ == "__main__":
    main()
