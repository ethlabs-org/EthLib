"""Write seeded Izar cases with the executable specification, for replay through EthLib."""

# Run it in a consensus-specs checkout of the pinned commit, after `make build`:
#
#     uv run python "$ETHLIB/scripts/izar_seeded_replay/generate.py" "$OUT" FIRST LAST
#
# It writes the cases of the seeds FIRST to LAST, and `replay.py` calls it the same way.
# Each expected value is what the specification returned or raised; nothing here imports EthLib.

import importlib
import json
import random
import sys
import traceback
from collections.abc import Callable
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
GENERATOR = ROOT / "tests" / "consensus" / "pq" / "generator"

ETH = 10**9
VALIDATORS = 64

# The fixed vectors use the seeds 0 to 3, so seeded runs start above them.
LOWEST_SEED = 4

# The configuration values that a case may set, which `Replay.lean` reads as `known-answers` does.
CONFIG_KEYS = (
    "CORE_SIZE",
    "ORBIT_SIZE",
    "CONSOLIDATION_CHURN_LIMIT_QUOTIENT",
    "CHURN_LIMIT_QUOTIENT_GLOAS",
    "MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA",
    "MIN_VALIDATOR_WITHDRAWABILITY_DELAY",
    "SHARD_COMMITTEE_PERIOD",
)

# The features of swarm testing: each case turns each one on with probability one half.
FEATURES = (
    "orbit",
    "churn",
    "balances",
    "thresholds",
    "registrations",
    "credentials",
    "late_activation",
    "slashed",
    "exits",
    "pending_deposits",
    "partial_withdrawals",
    "consolidations",
    "builders",
    "builder_payments",
    "participation",
    "inactivity",
    "leak",
    "full_parent",
    "requests",
    "attestations",
    "proposer_slashing",
    "attester_slashing",
    "builder_bid",
    "invalid",
)

# The block operations of Izar, by the handler names of the reference tests.
# Voluntary exit and sweep-threshold requests are left out: PR 6069 removed them from Izar.
OPERATIONS = (
    "deposit_request",
    "withdrawal_request",
    "consolidation_request",
    "builder_deposit_request",
    "builder_exit_request",
    "attestation",
    "proposer_slashing",
    "attester_slashing",
    "withdrawals",
)

# The steps of `process_epoch` at Izar, in its order.
EPOCH_STEPS = (
    "justification_and_finalization",
    "inactivity_updates",
    "rewards_and_penalties",
    "registry_updates",
    "slashings",
    "pending_deposits",
    "pending_consolidations",
    "builder_pending_payments",
    "effective_balance_updates",
    "slashings_reset",
    "randao_mixes_reset",
    "historical_summaries_update",
    "participation_flag_updates",
    "proposer_lookahead",
    "attesting_set_update",
    "ptc_window",
)

# A failed assertion or a bad index is a rejection by the specification, as in its own tests.
REJECTIONS = (AssertionError, IndexError)


class Spec:
    """The specification's modules and the helpers of the fixed generators, loaded once."""

    def __init__(self, out: Path) -> None:
        """Import the fixed generators, which read their output directory from the arguments."""
        held = sys.argv
        sys.argv = [held[0], str(out / "unused")]
        sys.path.insert(0, str(GENERATOR))
        try:
            self.itv: Any = importlib.import_module("izar_transition_vectors")
            self.base: Any = importlib.import_module("izar_vectors")
        finally:
            sys.argv = held
        self.izar: Any = self.itv.izar
        self.heze: Any = self.itv.heze


def pick(rng: random.Random, features: dict[str, bool]) -> dict[str, bool]:
    """Turn each feature on with probability one half."""
    for name in FEATURES:
        features[name] = rng.random() < 0.5
    return features


def config_values(rng: random.Random, features: dict[str, bool]) -> dict[str, int]:
    """The configuration values of a case, from its features."""
    values: dict[str, int] = {"SHARD_COMMITTEE_PERIOD": 4}
    if features["orbit"]:
        core, orbit = rng.choice([(40, 16), (24, 12), (16, 12), (14, 6)])
        values.update(CORE_SIZE=core, ORBIT_SIZE=orbit)
    if features["churn"]:
        values["CONSOLIDATION_CHURN_LIMIT_QUOTIENT"] = rng.choice([16, 64])
        values["MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA"] = rng.choice([64, 200, 800]) * ETH
    assert set(values) <= set(CONFIG_KEYS)
    return values


def key48(pubkey: bytes) -> bytes:
    """The form of an XMSS key in a request: eight zero bytes, then the key."""
    return bytes(8) + bytes(pubkey)


def some(rng: random.Random, count: int, share: float = 0.15) -> list[int]:
    """A random share of the validator indices."""
    return [index for index in range(count) if rng.random() < share]


def izar_state(spec: Spec, rng: random.Random, features: dict[str, bool], values: dict, slot: int):
    """An upgraded state at a slot, with a seeded registry, then the features of the case."""
    itv, izar = spec.itv, spec.izar
    sizes = [32, 33, 40, 64, 200]
    balances = [rng.choice(sizes) if features["balances"] else 32 for _ in range(VALIDATORS)]
    pre = itv.heze_state(balances, ())
    for index in range(VALIDATORS):
        threshold = rng.choice([0, 64, 1000, 9000]) if features["thresholds"] else 1000
        itv.register(pre, index, threshold=threshold)
    for number in range(3):
        itv.add_builder(pre, number, rng.randrange(20, 120))
    with itv.configured(values):
        state = izar.upgrade_to_izar(pre)
        for builder in range(3):
            state.builders[builder].pubkey = itv.BUILDER_KEYS[builder]
        izar.process_slots(state, izar.Slot(slot))
    epoch = int(izar.get_current_epoch(state))
    state.finalized_checkpoint = izar.Checkpoint(epoch=epoch - 2, root=b"\x0f" * 32)
    return mutate(spec, rng, features, state)


def mutate(spec: Spec, rng: random.Random, features: dict[str, bool], state):
    """Apply the state features of a case to an Izar state."""
    itv, izar = spec.itv, spec.izar
    epoch = int(izar.get_current_epoch(state))
    if features["slashed"]:
        for index in some(rng, VALIDATORS, 0.08):
            state.validators[index].slashed = True
            state.validators[index].withdrawable_epoch = epoch + rng.choice([1, 30, 4000])
    if features["exits"]:
        for index in some(rng, VALIDATORS, 0.08):
            state.validators[index].exit_epoch = epoch + rng.choice([0, 1, 2])
            state.validators[index].withdrawable_epoch = epoch + rng.choice([1, 3, 300])
    if features["pending_deposits"]:
        finalized = int(state.finalized_checkpoint.epoch) * int(izar.SLOTS_PER_EPOCH)
        for _ in range(rng.randrange(1, 6)):
            kind = rng.choice(["top_up", "new", "legacy"])
            if kind == "top_up":
                pubkey = key48(state.validators[rng.randrange(VALIDATORS)].pubkey)
            elif kind == "new":
                pubkey = key48(bytes([rng.randrange(1, 256)]) * 40)
            else:
                pubkey = b"\xab" * 48
            amount = rng.choice([1, 3, 32, 100, 900]) * ETH
            slot = finalized + rng.choice([-1, 0, 1])
            state.pending_deposits.append(itv.izar_deposit(pubkey, amount, slot=max(slot, 0)))
    if features["partial_withdrawals"]:
        for _ in range(rng.randrange(1, 5)):
            state.pending_partial_withdrawals.append(
                izar.PendingPartialWithdrawal(
                    validator_index=rng.randrange(VALIDATORS),
                    amount=rng.choice([1, 5, 50]) * ETH,
                    withdrawable_epoch=epoch + rng.choice([-1, 0, 1]),
                )
            )
    if features["consolidations"]:
        for _ in range(rng.randrange(1, 4)):
            source, target = rng.sample(range(VALIDATORS), 2)
            state.validators[source].withdrawable_epoch = epoch + rng.choice([0, 1, 99])
            state.pending_consolidations.append(
                izar.PendingConsolidation(source_index=source, target_index=target)
            )
    if features["builder_payments"]:
        quorum = int(izar.get_builder_payment_quorum_threshold(state))
        for place in range(len(state.builder_pending_payments)):
            if rng.random() < 0.3:
                weight = quorum + rng.choice([-1, 0, 1])
                amount = rng.choice([0, 1, 5]) * ETH
                payment = itv.pending_payment(izar, rng.randrange(3), amount, weight)
                state.builder_pending_payments[place] = payment
    if features["participation"]:
        for index in range(VALIDATORS):
            state.previous_epoch_participation[index] = rng.randrange(8)
            state.current_epoch_participation[index] = rng.randrange(8)
    if features["inactivity"]:
        for index in range(VALIDATORS):
            state.inactivity_scores[index] = rng.choice([0, 0, 4, 100, 5000])
    if features["full_parent"]:
        state.latest_block_hash = state.latest_execution_payload_bid.block_hash
    else:
        state.latest_block_hash = b"\x99" * 32
    if features["leak"]:
        state = itv.leaking_state(state)
    return state


def run_step(step: Callable[[Any], Any], pre):
    """The state after a step, or None when the specification rejects it."""
    post = pre.copy()
    try:
        step(post)
    except REJECTIONS:
        return None
    return post


# The upgrade from Heze


def fork_swarm(spec: Spec, rng: random.Random, features: dict[str, bool]):
    """A Heze state whose registry mixes the rules of the upgrade that the features turn on."""
    itv, heze = spec.itv, spec.heze
    sizes = [16, 31, 32, 33, 64, 500]
    balances = [rng.choice(sizes) if features["balances"] else 32 for _ in range(VALIDATORS)]
    pre = itv.heze_state(balances, ())
    for index in range(VALIDATORS):
        validator = pre.validators[index]
        if features["credentials"] and rng.random() < 0.1:
            validator.withdrawal_credentials = b"\x00" + b"\x07" * 31
        if features["late_activation"] and rng.random() < 0.1:
            validator.activation_epoch = rng.choice([1, 2, 3, 5])
        if features["exits"] and rng.random() < 0.15:
            validator.exit_epoch = rng.choice([1, 2, 3, 9])
            validator.withdrawable_epoch = rng.choice([1, 2, 3, 300, 20000])
            validator.slashed = features["slashed"] and rng.random() < 0.5
        # Most validators register, so that the upgrade finds proposers.
        if not features["registrations"] or rng.random() < 0.8:
            target = None
            if features["registrations"] and rng.random() < 0.2:
                target = rng.randrange(VALIDATORS)
                target = None if target == index else target
            threshold = 0
            if target is None and features["thresholds"]:
                threshold = rng.choice([0, 20, 32, 64, 1000, 9000])
            slot = rng.choice([0, 8, 9]) if features["registrations"] else 0
            itv.register(pre, index, target, threshold, slot)
        if features["partial_withdrawals"] and rng.random() < 0.1:
            pre.pending_partial_withdrawals.append(
                heze.PendingPartialWithdrawal(
                    validator_index=index, amount=rng.randrange(40 * ETH), withdrawable_epoch=4
                )
            )
        if features["consolidations"] and rng.random() < 0.1:
            itv.consolidate(pre, index, rng.randrange(VALIDATORS))
        if features["pending_deposits"] and rng.random() < 0.1:
            pre.pending_deposits.append(itv.heze_deposit(validator.pubkey, amount=rng.randrange(9)))
    if features["builders"]:
        for number in range(rng.randrange(1, 9)):
            epoch = rng.choice([itv.FAR, itv.FAR, 1, 2, 9])
            balance, registered = rng.randrange(90), rng.random() < 0.6
            itv.add_builder(pre, number, balance, epoch, registered, rng.randrange(16))
    if features["builder_payments"] and len(pre.builders) > 0:
        quorum = int(heze.get_builder_payment_quorum_threshold(pre))
        for slot in range(len(pre.builder_pending_payments)):
            amount = rng.choice([0, 1, 5]) * ETH
            weight = quorum + rng.choice([-1, 0, 1])
            builder = rng.randrange(len(pre.builders))
            pre.builder_pending_payments[slot] = itv.pending_payment(heze, builder, amount, weight)
    return pre


def fork_cases(spec: Spec, seed: int, rng: random.Random) -> list[dict]:
    """The upgrade of the fixed generator's random registry at the seed, and of a swarm registry."""
    cases = []
    fixed_values = {"CORE_SIZE": 14, "ORBIT_SIZE": 6}
    pre = spec.itv.fork_random(seed)
    cases.append(fork_case(spec, "fork_random", pre, fixed_values, {}))
    features = pick(rng, {})
    values = {key: value for key, value in config_values(rng, features).items() if "SIZE" in key}
    cases.append(fork_case(spec, "fork_swarm", fork_swarm(spec, rng, features), values, features))
    return cases


def fork_case(spec: Spec, name: str, pre, values: dict, features: dict) -> dict:
    """A case of the upgrade: its post is the upgraded state, or None when the upgrade fails."""
    with spec.itv.configured(values):
        try:
            post = spec.izar.upgrade_to_izar(pre.copy())
        except REJECTIONS:
            post = None
    return case_record("fork", "fork", name, values, features, pre, {}, post)


def case_record(group, handler, name, values, features, pre, inputs, post, **extra) -> dict:
    """The parts of one case, before it is written."""
    return {
        "group": group,
        "handler": handler,
        "name": name,
        "values": values,
        "features": features,
        "pre": pre,
        "inputs": inputs,
        "post": post,
        **extra,
    }


# Block operations


def operation_input(spec: Spec, handler: str, rng: random.Random, state, features):
    """A random operation of a handler on a state, valid or not, or None for `withdrawals`."""
    itv, izar = spec.itv, spec.izar
    address, other = itv.ADDRESS, itv.OTHER_ADDRESS
    unknown = key48(b"\x77" * 40)
    legacy = b"\xab" * 48
    validator = rng.randrange(VALIDATORS)
    known = key48(state.validators[validator].pubkey)
    if handler == "deposit_request":
        credentials = rng.choice([b"\x01", b"\x02"]) + b"\x00" * 11 + address
        return izar.DepositRequest(
            pubkey=rng.choice([unknown, legacy, known, bytes(7) + b"\x01" + b"\x77" * 40]),
            withdrawal_credentials=credentials,
            amount=rng.choice([1, 32, 2048]) * ETH,
            signature=b"\x09" * 96,
            index=rng.randrange(100),
        )
    if handler == "withdrawal_request":
        return izar.WithdrawalRequest(
            source_address=rng.choice([address, address, other]),
            validator_pubkey=rng.choice([known, known, legacy, unknown]),
            amount=rng.choice([0, 1, ETH, 5 * ETH, 5000 * ETH]),
        )
    if handler == "consolidation_request":
        target = rng.randrange(VALIDATORS)
        target_key = key48(state.validators[target].pubkey)
        return izar.ConsolidationRequest(
            source_address=rng.choice([address, address, other]),
            source_pubkey=rng.choice([known, known, legacy, unknown]),
            target_pubkey=rng.choice([target_key, target_key, known, legacy, unknown]),
        )
    builder = rng.randrange(len(state.builders))
    if handler == "builder_deposit_request":
        prefix = rng.choice([bytes(izar.BUILDER_WITHDRAWAL_PREFIX), b"\x01"])
        return izar.BuilderDepositRequest(
            pubkey=rng.choice([unknown, legacy, key48(state.builders[builder].pubkey)]),
            withdrawal_credentials=prefix + b"\x00" * 11 + address,
            amount=rng.choice([1, 12, 100]) * ETH,
            signature=b"\x09" * 96,
        )
    if handler == "builder_exit_request":
        held = state.builders[builder]
        return izar.BuilderExitRequest(
            source_address=rng.choice([held.execution_address, other]),
            pubkey=rng.choice([key48(held.pubkey), key48(held.pubkey), legacy, unknown]),
        )
    if handler == "attestation":
        slot = izar.Slot(int(state.slot) - rng.choice([1, 1, 2, 5]))
        committee = izar.get_beacon_committee(state, slot, izar.CommitteeIndex(0))
        members = [index for index in committee if rng.random() < 0.7]
        return itv.attestation(state, slot, members)
    if handler == "proposer_slashing":
        return proposer_slashing(spec, rng, state)
    if handler == "attester_slashing":
        first = sorted(rng.sample(range(VALIDATORS), rng.randrange(1, 4)))
        second = first if rng.random() < 0.7 else sorted(rng.sample(range(VALIDATORS), 2))
        return itv.double_vote(state, first, second)
    assert handler == "withdrawals", handler
    return None


def proposer_slashing(spec: Spec, rng: random.Random, state):
    """Two signed headers of one proposer at one slot, with a random flaw or none."""
    izar = spec.izar
    epoch = izar.get_current_epoch(state)
    index = rng.randrange(VALIDATORS)
    signers = (index, index) if rng.random() < 0.8 else (index, rng.randrange(VALIDATORS))
    second = b"\x02" if rng.random() < 0.9 else b"\x01"
    headers = []
    for signer, body in zip(signers, (b"\x01", second), strict=True):
        header = izar.BeaconBlockHeader(slot=state.slot, proposer_index=index, body_root=body * 32)
        signature = spec.base.sign(state, signer, header, izar.DOMAIN_BEACON_PROPOSER, epoch, 5)
        headers.append(izar.SignedBeaconBlockHeader(message=header, signature=signature))
    return izar.ProposerSlashing(signed_header_1=headers[0], signed_header_2=headers[1])


def operation_cases(spec: Spec, rng: random.Random) -> list[dict]:
    """One case of each handler that the swarm turns on, each on its own seeded state."""
    izar = spec.izar
    cases = []
    chosen = [handler for handler in OPERATIONS if rng.random() < 0.5]
    for handler in chosen:
        features = pick(rng, {})
        values = config_values(rng, features)
        state = izar_state(spec, rng, features, values, spec.itv.STATE_SLOT)
        with spec.itv.configured(values):
            operation = operation_input(spec, handler, rng, state, features)
            steps = {
                "attestation": lambda post, op=operation: izar.process_attestation(
                    post, op, post.latest_block_header.slot
                ),
                "withdrawals": izar.process_withdrawals,
            }
            process = getattr(izar, f"process_{handler}")
            step = steps.get(handler, lambda post, op=operation, run=process: run(post, op))
            post = run_step(step, state)
        inputs = {} if operation is None else {handler: operation}
        cases.append(
            case_record("operations", handler, handler, values, features, state, inputs, post)
        )
    return cases


# Epoch steps


def epoch_cases(spec: Spec, rng: random.Random) -> list[dict]:
    """One case of each epoch step that the swarm turns on, at the last slot of an epoch."""
    izar = spec.izar
    cases = []
    last = 5 * int(izar.SLOTS_PER_EPOCH) - 1
    for handler in [handler for handler in EPOCH_STEPS if rng.random() < 0.5]:
        features = pick(rng, {})
        values = config_values(rng, features)
        state = izar_state(spec, rng, features, values, last)
        with spec.itv.configured(values):
            if handler == "ptc_window":
                # The window reads the attesting set that the step before it writes.
                izar.process_attesting_set_update(state)
            post = run_step(getattr(izar, f"process_{handler}"), state)
        record = case_record(
            "epoch_processing", handler, handler, values, features, state, {}, post
        )
        cases.append(record)
    return cases


# Slots and blocks


def slots_case(spec: Spec, rng: random.Random) -> dict:
    """A run of empty slots across one or more epoch ends."""
    izar = spec.izar
    features = pick(rng, {})
    values = config_values(rng, features)
    state = izar_state(spec, rng, features, values, 3 * int(izar.SLOTS_PER_EPOCH) + 5)
    slots = rng.choice([1, 3, 8, 13, 24])
    target = izar.Slot(int(state.slot) + slots)
    with spec.itv.configured(values):
        post = run_step(lambda after: izar.process_slots(after, target), state)
    return case_record("sanity", "slots", "slots", values, features, state, {}, post, slots=slots)


def requests_of(spec: Spec, rng: random.Random, state):
    """Some of the requests of each Izar type that the fixed generator makes, chosen at random."""
    every = spec.itv.every_request(state)
    names = "deposits withdrawals consolidations builder_deposits builder_exits"
    for name in names.split():
        if rng.random() < 0.5:
            held = list(getattr(every, name))
            kept = [request for request in held if rng.random() < 0.7]
            setattr(every, name, type(getattr(every, name))(data=kept))
        else:
            setattr(every, name, type(getattr(every, name))(data=[]))
    return every


def invalidate(spec: Spec, rng: random.Random, signed):
    """Break one check of a signed block."""
    izar = spec.izar
    message = signed.message
    flaw = rng.choice(["reveal", "proposer", "parent", "state_root", "signature"])
    if flaw == "reveal":
        message.body.randao_reveal[1] = b"\x01" * 40
    elif flaw == "proposer":
        message.proposer_index = (message.proposer_index + 1) % VALIDATORS
    elif flaw == "parent":
        message.parent_root = b"\x01" * 32
    elif flaw == "state_root":
        message.state_root = b"\x01" * 32
    else:
        signed.signature = izar.XMSSSignature()
    return flaw


def blocks_case(spec: Spec, rng: random.Random) -> dict:
    """One or two signed blocks, each part of a block turned on by the swarm."""
    itv, izar = spec.itv, spec.izar
    features = pick(rng, {})
    values = config_values(rng, features)
    state = izar_state(spec, rng, features, values, itv.STATE_SLOT)
    first = izar.Slot(int(state.slot) + 1)
    blocks = []
    with itv.configured(values):
        pre = state.copy()
        itv.set_vrf_root(pre, first)
        body: dict[str, Any] = {}
        ahead = pre.copy()
        izar.process_slots(ahead, first)
        if features["attestations"]:
            slot = izar.Slot(first - 1)
            committee = izar.get_beacon_committee(ahead, slot, izar.CommitteeIndex(0))
            members = [index for index in committee if rng.random() < 0.7] or list(committee)
            body["attestations"] = izar.Attestations(data=[itv.attestation(ahead, slot, members)])
        if features["attester_slashing"]:
            members = sorted(rng.sample(range(VALIDATORS), rng.randrange(1, 3)))
            slashing = itv.double_vote(ahead, members, members)
            body["attester_slashings"] = izar.AttesterSlashings(data=[slashing])
        if features["proposer_slashing"]:
            slashing = proposer_slashing(spec, rng, ahead)
            body["proposer_slashings"] = izar.ProposerSlashings(data=[slashing])
        if features["builder_bid"]:
            builder = rng.randrange(3)
            limit = int(ahead.builders[builder].balance) - int(izar.MIN_DEPOSIT_AMOUNT)
            body["bid"] = (builder, max(rng.choice([ETH, limit, limit + 1]), 0))
        full = features["full_parent"]
        if features["requests"]:
            # A parent commits to the requests, and its child carries them.
            second = izar.Slot(first + 1)
            itv.set_vrf_root(pre, second)
            requests = requests_of(spec, rng, pre)
            parent = itv.sign_block(pre, itv.build_block(pre, first, commit=requests, full=False))
            blocks.append(parent)
            held = pre.copy()
            try:
                izar.state_transition(held, parent)
            except REJECTIONS:
                held = None
            if held is not None:
                blocks.append(itv.sign_block(held, itv.build_block(held, second, requests, **body)))
        else:
            blocks.append(itv.sign_block(pre, itv.build_block(pre, first, full=full, **body)))
        flaw = invalidate(spec, rng, blocks[-1]) if features["invalid"] else None
        post, fails = run_blocks(spec, pre, blocks)
    inputs = {f"blocks_{number}": block for number, block in enumerate(blocks)}
    return case_record(
        "sanity", "blocks", "blocks", values, features, pre, inputs, post, fails=fails, flaw=flaw
    )


def run_blocks(spec: Spec, pre, blocks):
    """
    The state after the blocks, or None, and whether a rejected block fails without its checks.

    As in the fixed vectors, a rejected block runs once more without its signature and root checks.
    """
    izar = spec.izar
    state = pre.copy()
    for block in blocks:
        held = state.copy()
        try:
            izar.state_transition(state, block)
        except REJECTIONS:
            try:
                izar.state_transition(held, block, validate_result=False)
            except REJECTIONS:
                return None, True
            return None, False
    return state, None


# Writing


def write_case(spec: Spec, root: Path, seed: int, number: int, case: dict) -> Path:
    """Write one case as plain SSZ, with its configuration, features and expected outcome."""
    izar = spec.izar
    path = root / str(seed) / case["group"] / case["handler"] / f"{number:02d}_{case['name']}"
    path.mkdir(parents=True)
    (path / "pre.ssz").write_bytes(izar.ssz_serialize(case["pre"]))
    for name, value in case["inputs"].items():
        (path / f"{name}.ssz").write_bytes(izar.ssz_serialize(value))
    lines = [f"{key}: {value}\n" for key, value in case["values"].items()]
    (path / "config.yaml").write_text("".join(lines))
    if "slots" in case:
        (path / "slots.txt").write_text(f"{case['slots']}\n")
    if case["post"] is None:
        outcome = {"rejected": True, "processing_fails": case.get("fails")}
    else:
        (path / "post.ssz").write_bytes(izar.ssz_serialize(case["post"]))
        outcome = {"rejected": False}
    meta = {
        "seed": seed,
        "group": case["group"],
        "handler": case["handler"],
        "features": sorted(name for name, on in case["features"].items() if on),
        "flaw": case.get("flaw"),
        **outcome,
    }
    (path / "case.json").write_text(json.dumps(meta, sort_keys=True) + "\n")
    return path


def seed_cases(spec: Spec, seed: int) -> list[dict]:
    """Every case of a seed: the upgrade, the operations, the epoch steps, slots and blocks."""
    rng = random.Random(f"izar-seeded-replay/{seed}")
    cases = fork_cases(spec, seed, rng)
    cases += operation_cases(spec, rng)
    cases += epoch_cases(spec, rng)
    cases.append(slots_case(spec, rng))
    cases.append(blocks_case(spec, rng))
    return cases


def generate(root: Path, first: int, last: int) -> list[str]:
    """Write the cases of the seeds, and return the generation failures, each with its seed."""
    assert first >= LOWEST_SEED, f"seeds below {LOWEST_SEED} are those of the fixed vectors"
    spec = Spec(root)
    failures = []
    for seed in range(first, last + 1):
        try:
            cases = seed_cases(spec, seed)
        except Exception:
            failures.append(f"seed {seed}: {traceback.format_exc()}")
            continue
        for number, case in enumerate(cases):
            write_case(spec, root, seed, number, case)
    return failures


def main() -> int:
    """Write the cases of a range of seeds into a directory that has no cases yet."""
    root, first, last = Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    root.mkdir(parents=True, exist_ok=True)
    assert not any(root.glob("[0-9]*")), f"{root} already holds cases"
    failures = generate(root, first, last)
    for failure in failures:
        print(f"GENERATION FAILED {failure}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
