"""Write seeded Izar cases with the executable specification, for replay through EthLib."""

# `replay.py` runs it with the Python of a fresh build of the specification at its pin:
#
#     python generate.py cases --spec-root SPEC OUT FIRST LAST
#     python generate.py diff --spec-root SPEC CASE
#
# The first writes the cases of the seeds FIRST to LAST and a manifest.
# The second names the first field where EthLib's state after a case differs from the spec's.
# Each expected value is what the specification returned or raised; nothing here imports EthLib.

import argparse
import hashlib
import importlib
import json
import random
import subprocess
import sys
import traceback
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
GENERATOR = ROOT / "tests" / "consensus" / "pq" / "generator"

ETH = 10**9
VALIDATORS = 64

# The fixed vectors use the seeds 0 to 3, so seeded runs start above them.
LOWEST_SEED = 4

# The seeds that test runs generated on the specification's side before the hold of task 591.
# No run may use them again; 1000 to 1004 lie just below the measured range.
GENERATED_BEFORE = frozenset([*range(1000, 1005), 3000, 3001, 3003, 3004])


def seed_problem(first: int, last: int) -> str | None:
    """Why a range of seeds may not be generated, or None when it may."""
    if not LOWEST_SEED <= first <= last:
        return f"give a nonempty ascending range from {LOWEST_SEED}"
    used = sorted(GENERATED_BEFORE & set(range(first, last + 1)))
    if used:
        return f"the seeds {used} were generated before the hold and may not be used again"
    return None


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

# The features of swarm testing that apply to each kind of case.
# A case draws each of its features with probability one half, and records which it applied.
CONFIG_FEATURES = ("orbit", "churn")
STATE_FEATURES = (
    *CONFIG_FEATURES,
    "balances",
    "thresholds",
    "slashed",
    "exits",
    "pending_deposits",
    "partial_withdrawals",
    "consolidations",
    "builder_payments",
    "participation",
    "inactivity",
    "full_parent",
    "leak",
)
FORK_FEATURES = (
    *CONFIG_FEATURES,
    "balances",
    "credentials",
    "late_activation",
    "exits",
    "slashed",
    "registrations",
    "thresholds",
    "partial_withdrawals",
    "consolidations",
    "pending_deposits",
    "builders",
    "builder_payments",
)
BLOCK_FEATURES = (
    *STATE_FEATURES,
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

# The files of a case that the manifest fixes, when the case has them.
CASE_FILES = ("pre.ssz", "post.ssz", "config.yaml", "slots.txt", "case.json")

# A failed assertion or a bad index raised in the specification is a rejection, as in its tests.
REJECTIONS = (AssertionError, IndexError)

# The seed and the case being written, which a generation failure reports.
CONTEXT: dict[str, Any] = {}


class Spec:
    """The specification's modules and the helpers of the fixed generators, loaded once."""

    def __init__(self, spec_root: Path) -> None:
        """Import the fixed generators, and check that the specification is the one at the root."""
        held = sys.argv
        # The fixed generators read an output directory from the arguments; nothing is written.
        sys.argv = [held[0], str(spec_root / "unused")]
        sys.path.insert(0, str(GENERATOR))
        try:
            self.itv: Any = importlib.import_module("izar_transition_vectors")
            self.base: Any = importlib.import_module("izar_vectors")
        finally:
            sys.argv = held
        self.izar: Any = self.itv.izar
        self.heze: Any = self.itv.heze
        root = spec_root.resolve()
        self.files = {Path(module.__file__).resolve() for module in (self.izar, self.heze)}
        for path in self.files:
            if not path.is_relative_to(root):
                raise RuntimeError(f"the specification module {path} is not under {root}")
        # The SSZ package of the specification's build raises its index errors on its behalf.
        self.ssz = Path(importlib.import_module("ssz").__file__).resolve().parent
        if not self.ssz.is_relative_to(root):
            raise RuntimeError(f"the SSZ package {self.ssz} is not under {root}")
        self.modules = {
            str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(self.files)
        }


class Draw:
    """The features of one case: those that its draws turned on, and those that it applied."""

    def __init__(self, rng: random.Random, names: tuple[str, ...]) -> None:
        """Turn each feature on with probability one half."""
        self.on = {name: rng.random() < 0.5 for name in names}
        self.applied: set[str] = set()
        self.notes: dict[str, list[str]] = {}
        CONTEXT["draw"] = self

    def __call__(self, name: str) -> bool:
        """Whether the draw turned a feature on."""
        return self.on[name]

    def apply(self, name: str) -> None:
        """Record that the case applied a feature."""
        self.applied.add(name)

    def record(self) -> dict[str, list[str]]:
        """The features that were drawn on, those that the case applied, and its other choices."""
        drawn = sorted(name for name, on in self.on.items() if on)
        return {"drawn": drawn, "applied": sorted(self.applied), **self.notes}


def attempt(spec: Spec, step: Callable[[], Any]) -> dict | None:
    """
    Run a step of the specification, and say where it rejected, or None when it did not.

    An assertion must be raised in a module of the specification itself.
    An index error must be raised there, or in the SSZ package under a frame of the specification.
    Anything else, or a rejection raised in the setup of a case, is a generation failure.
    """
    try:
        step()
    except REJECTIONS as error:
        kind = type(error).__name__
        frames = traceback.extract_tb(error.__traceback__)
        paths = [Path(frame.filename).resolve() for frame in frames]
        inside = [number for number, path in enumerate(paths) if path in spec.files]
        if not inside:
            raise RuntimeError(f"{kind} raised outside the specification") from error
        for path in paths[inside[0] :]:
            if path == HERE or path.is_relative_to(GENERATOR):
                raise RuntimeError(f"{kind} passed through the generators") from error
        after = paths[inside[-1] + 1 :]
        delegated = isinstance(error, IndexError) and all(
            path.is_relative_to(spec.ssz) for path in after
        )
        if after and not delegated:
            raise RuntimeError(f"{kind} raised at {after[-1]}, not by the specification") from error
        site = frames[inside[-1]]
        # The source line of the raising statement keys the site, whatever its line number.
        source = (site.line or "").strip()
        return {"kind": kind, "function": site.name, "line": site.lineno, "source": source}
    return None


def run_step(spec: Spec, step: Callable[[Any], Any], pre) -> tuple[Any, dict | None]:
    """The state after a step and None, or None and where the specification rejected it."""
    post = pre.copy()
    rejected = attempt(spec, lambda: step(post))
    return (None if rejected else post), rejected


def config_values(rng: random.Random, draw: Draw) -> dict[str, int]:
    """The configuration values of a case, from its features."""
    values: dict[str, int] = {"SHARD_COMMITTEE_PERIOD": 4}
    if draw("orbit"):
        core, orbit = rng.choice([(40, 16), (24, 12), (16, 12), (14, 6)])
        values.update(CORE_SIZE=core, ORBIT_SIZE=orbit)
        draw.apply("orbit")
    if draw("churn"):
        values["CONSOLIDATION_CHURN_LIMIT_QUOTIENT"] = rng.choice([16, 64])
        values["MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA"] = rng.choice([64, 200, 800]) * ETH
        draw.apply("churn")
    assert set(values) <= set(CONFIG_KEYS)
    assert all(0 <= value < 2**64 for value in values.values())
    return values


def key48(pubkey: bytes) -> bytes:
    """The form of an XMSS key in a request: eight zero bytes, then the key."""
    return bytes(8) + bytes(pubkey)


def some(rng: random.Random, count: int, share: float = 0.15) -> list[int]:
    """A random share of the validator indices."""
    return [index for index in range(count) if rng.random() < share]


def izar_state(spec: Spec, rng: random.Random, draw: Draw, values: dict, slot: int):
    """An upgraded state at a slot, with a seeded registry, then the features of the case."""
    itv, izar = spec.itv, spec.izar
    sizes = [32, 33, 40, 64, 200]
    balances = [rng.choice(sizes) if draw("balances") else 32 for _ in range(VALIDATORS)]
    if any(balance != 32 for balance in balances):
        draw.apply("balances")
    pre = itv.heze_state(balances, ())
    for index in range(VALIDATORS):
        threshold = rng.choice([0, 64, 1000, 9000]) if draw("thresholds") else 1000
        if threshold != 1000:
            draw.apply("thresholds")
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
    return mutate(spec, rng, draw, state)


def mutate(spec: Spec, rng: random.Random, draw: Draw, state):
    """Apply the state features of a case to an Izar state, and record those it applied."""
    itv, izar = spec.itv, spec.izar
    epoch = int(izar.get_current_epoch(state))
    if draw("slashed"):
        for index in some(rng, VALIDATORS, 0.08):
            state.validators[index].slashed = True
            state.validators[index].withdrawable_epoch = epoch + rng.choice([1, 30, 4000])
            draw.apply("slashed")
    if draw("exits"):
        for index in some(rng, VALIDATORS, 0.08):
            state.validators[index].exit_epoch = epoch + rng.choice([0, 1, 2])
            state.validators[index].withdrawable_epoch = epoch + rng.choice([1, 3, 300])
            draw.apply("exits")
    if draw("pending_deposits"):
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
            slot = max(finalized + rng.choice([-1, 0, 1]), 0)
            state.pending_deposits.append(itv.izar_deposit(pubkey, amount, slot=slot))
            draw.apply("pending_deposits")
    if draw("partial_withdrawals"):
        for _ in range(rng.randrange(1, 5)):
            state.pending_partial_withdrawals.append(
                izar.PendingPartialWithdrawal(
                    validator_index=rng.randrange(VALIDATORS),
                    amount=rng.choice([1, 5, 50]) * ETH,
                    withdrawable_epoch=epoch + rng.choice([-1, 0, 1]),
                )
            )
            draw.apply("partial_withdrawals")
    if draw("consolidations"):
        for _ in range(rng.randrange(1, 4)):
            source, target = rng.sample(range(VALIDATORS), 2)
            state.validators[source].withdrawable_epoch = epoch + rng.choice([0, 1, 99])
            state.pending_consolidations.append(
                izar.PendingConsolidation(source_index=source, target_index=target)
            )
            draw.apply("consolidations")
    if draw("builder_payments"):
        quorum = int(izar.get_builder_payment_quorum_threshold(state))
        for place in range(len(state.builder_pending_payments)):
            if rng.random() < 0.3:
                weight = quorum + rng.choice([-1, 0, 1])
                amount = rng.choice([0, 1, 5]) * ETH
                payment = itv.pending_payment(izar, rng.randrange(3), amount, weight)
                state.builder_pending_payments[place] = payment
                draw.apply("builder_payments")
    if draw("participation"):
        for index in range(VALIDATORS):
            state.previous_epoch_participation[index] = rng.randrange(8)
            state.current_epoch_participation[index] = rng.randrange(8)
        draw.apply("participation")
    if draw("inactivity"):
        for index in range(VALIDATORS):
            state.inactivity_scores[index] = rng.choice([0, 0, 4, 100, 5000])
        draw.apply("inactivity")
    # The parent of the next block is full when its payload arrived, and empty otherwise.
    if draw("full_parent"):
        state.latest_block_hash = state.latest_execution_payload_bid.block_hash
        draw.apply("full_parent")
    else:
        state.latest_block_hash = b"\x99" * 32
    if draw("leak"):
        # The fixed generator's leak moves the state three epochs later, past finality.
        state = itv.leaking_state(state)
        draw.apply("leak")
    return state


def case_record(group, handler, name, values, draw, pre, inputs, post, rejected, **extra) -> dict:
    """The parts of one case, before it is written."""
    return {
        "group": group,
        "handler": handler,
        "name": name,
        "values": values,
        # The registry of `fork_random` comes from the fixed generator, not from feature draws.
        "features": draw.record() if draw is not None else {"registry": "fork_random(seed)"},
        "pre": pre,
        "inputs": inputs,
        "post": post,
        "rejected_at": rejected,
        **extra,
    }


# The upgrade from Heze


def fork_swarm(spec: Spec, rng: random.Random, draw: Draw):
    """A Heze state whose registry mixes the rules of the upgrade that the features turn on."""
    itv, heze = spec.itv, spec.heze
    sizes = [16, 31, 32, 33, 64, 500]
    balances = [rng.choice(sizes) if draw("balances") else 32 for _ in range(VALIDATORS)]
    if any(balance != 32 for balance in balances):
        draw.apply("balances")
    pre = itv.heze_state(balances, ())
    for index in range(VALIDATORS):
        validator = pre.validators[index]
        if draw("credentials") and rng.random() < 0.1:
            validator.withdrawal_credentials = b"\x00" + b"\x07" * 31
            draw.apply("credentials")
        if draw("late_activation") and rng.random() < 0.1:
            validator.activation_epoch = rng.choice([1, 2, 3, 5])
            draw.apply("late_activation")
        if draw("exits") and rng.random() < 0.1:
            validator.exit_epoch = rng.choice([1, 2, 3, 9])
            validator.withdrawable_epoch = rng.choice([1, 2, 3, 300, 20000])
            draw.apply("exits")
        if draw("slashed") and rng.random() < 0.08:
            # A slashed validator always has an exit, which slashing initiates.
            validator.slashed = True
            validator.exit_epoch = rng.choice([1, 2, 3, 9])
            validator.withdrawable_epoch = rng.choice([3, 300, 20000])
            draw.apply("slashed")
        # Most validators register, so that the upgrade finds proposers.
        if draw("registrations") and rng.random() < 0.2:
            draw.apply("registrations")
            continue
        target = None
        if draw("registrations") and rng.random() < 0.2:
            target = rng.randrange(VALIDATORS)
            target = None if target == index else target
            draw.apply("registrations")
        threshold = 0
        if target is None and draw("thresholds"):
            threshold = rng.choice([0, 20, 32, 64, 1000, 9000])
            draw.apply("thresholds")
        slot = 0
        if draw("registrations"):
            slot = rng.choice([0, 8, 9])
            draw.apply("registrations")
        itv.register(pre, index, target, threshold, slot)
    for index in range(VALIDATORS):
        if draw("partial_withdrawals") and rng.random() < 0.1:
            pre.pending_partial_withdrawals.append(
                heze.PendingPartialWithdrawal(
                    validator_index=index, amount=rng.randrange(40 * ETH), withdrawable_epoch=4
                )
            )
            draw.apply("partial_withdrawals")
        if draw("consolidations") and rng.random() < 0.1:
            itv.consolidate(pre, index, rng.randrange(VALIDATORS))
            draw.apply("consolidations")
        if draw("pending_deposits") and rng.random() < 0.1:
            pubkey = pre.validators[index].pubkey
            pre.pending_deposits.append(itv.heze_deposit(pubkey, amount=rng.randrange(9)))
            draw.apply("pending_deposits")
    if draw("builders"):
        for number in range(rng.randrange(1, 9)):
            epoch = rng.choice([itv.FAR, itv.FAR, 1, 2, 9])
            balance, registered = rng.randrange(90), rng.random() < 0.6
            itv.add_builder(pre, number, balance, epoch, registered, rng.randrange(16))
        draw.apply("builders")
    if draw("builder_payments") and len(pre.builders) > 0:
        quorum = int(heze.get_builder_payment_quorum_threshold(pre))
        for slot in range(len(pre.builder_pending_payments)):
            amount = rng.choice([0, 1, 5]) * ETH
            weight = quorum + rng.choice([-1, 0, 1])
            builder = rng.randrange(len(pre.builders))
            pre.builder_pending_payments[slot] = itv.pending_payment(heze, builder, amount, weight)
        draw.apply("builder_payments")
    return pre


def fork_case(spec: Spec, name: str, pre, values: dict, draw: Draw | None) -> dict:
    """A case of the upgrade: its post is the upgraded state, or None when the upgrade fails."""
    upgraded = []
    copy = pre.copy()
    with spec.itv.configured(values):
        rejected = attempt(spec, lambda: upgraded.append(spec.izar.upgrade_to_izar(copy)))
    post = None if rejected else upgraded[0]
    return case_record("fork", "fork", name, values, draw, pre, {}, post, rejected)


def fork_cases(spec: Spec, seed: int, rng: random.Random) -> Iterator[dict]:
    """The upgrade of the fixed generator's random registry at the seed, and of a swarm registry."""
    CONTEXT.update(case="fork/fork_random", draw=None)
    # `fork_random` draws its own registry from the seed; it is not a case of swarm testing.
    pre = spec.itv.fork_random(seed)
    yield fork_case(spec, "fork_random", pre, {"CORE_SIZE": 14, "ORBIT_SIZE": 6}, None)
    CONTEXT.update(case="fork/fork_swarm")
    draw = Draw(rng, FORK_FEATURES)
    values = config_values(rng, draw)
    yield fork_case(spec, "fork_swarm", fork_swarm(spec, rng, draw), values, draw)


# Block operations


def operation_input(spec: Spec, handler: str, rng: random.Random, state):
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
        target_key = key48(state.validators[rng.randrange(VALIDATORS)].pubkey)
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


def operation_cases(spec: Spec, rng: random.Random) -> Iterator[dict]:
    """One case of each handler that the seed draws, each on its own state."""
    izar = spec.izar
    chosen = [handler for handler in OPERATIONS if rng.random() < 0.5]
    # When the seed draws no handler, it takes one as a fallback, outside swarm testing.
    fallback = not chosen
    for handler in chosen or [rng.choice(OPERATIONS)]:
        CONTEXT.update(case=f"operations/{handler}")
        draw = Draw(rng, STATE_FEATURES)
        values = config_values(rng, draw)
        state = izar_state(spec, rng, draw, values, spec.itv.STATE_SLOT)
        with spec.itv.configured(values):
            operation = operation_input(spec, handler, rng, state)
            if handler == "attestation":
                step = lambda post, op=operation: izar.process_attestation(  # noqa: E731
                    post, op, post.latest_block_header.slot
                )
            elif handler == "withdrawals":
                step = izar.process_withdrawals
            else:
                process = getattr(izar, f"process_{handler}")
                step = lambda post, run=process, op=operation: run(post, op)  # noqa: E731
            post, rejected = run_step(spec, step, state)
        inputs = {} if operation is None else {handler: operation}
        yield case_record(
            "operations",
            handler,
            handler,
            values,
            draw,
            state,
            inputs,
            post,
            rejected,
            fallback=fallback,
        )


# Epoch steps


def epoch_cases(spec: Spec, rng: random.Random) -> Iterator[dict]:
    """One case of each epoch step that the seed draws, at the last slot of an epoch."""
    izar = spec.izar
    last = 5 * int(izar.SLOTS_PER_EPOCH) - 1
    chosen = [handler for handler in EPOCH_STEPS if rng.random() < 0.5]
    # When the seed draws no step, it takes one as a fallback, outside swarm testing.
    fallback = not chosen
    for handler in chosen or [rng.choice(EPOCH_STEPS)]:
        CONTEXT.update(case=f"epoch_processing/{handler}")
        draw = Draw(rng, STATE_FEATURES)
        values = config_values(rng, draw)
        state = izar_state(spec, rng, draw, values, last)
        with spec.itv.configured(values):
            if handler == "ptc_window":
                # The window reads the attesting set that the step before it writes.
                izar.process_attesting_set_update(state)
            post, rejected = run_step(spec, getattr(izar, f"process_{handler}"), state)
        yield case_record(
            "epoch_processing",
            handler,
            handler,
            values,
            draw,
            state,
            {},
            post,
            rejected,
            fallback=fallback,
        )


# Slots and blocks


def slots_case(spec: Spec, rng: random.Random) -> dict:
    """A run of empty slots across one or more epoch ends."""
    izar = spec.izar
    CONTEXT.update(case="sanity/slots")
    draw = Draw(rng, STATE_FEATURES)
    values = config_values(rng, draw)
    state = izar_state(spec, rng, draw, values, 3 * int(izar.SLOTS_PER_EPOCH) + 5)
    slots = rng.choice([1, 3, 8, 13, 24])
    target = izar.Slot(int(state.slot) + slots)
    with spec.itv.configured(values):
        post, rejected = run_step(spec, lambda after: izar.process_slots(after, target), state)
    return case_record(
        "sanity", "slots", "slots", values, draw, state, {}, post, rejected, slots=slots
    )


def requests_of(spec: Spec, rng: random.Random, state) -> tuple[Any, list[str]]:
    """Some of the requests of each Izar type that the fixed generator makes, and the types kept."""
    every = spec.itv.every_request(state)
    kept_types = []
    names = "deposits withdrawals consolidations builder_deposits builder_exits"
    for name in names.split():
        held = list(getattr(every, name)) if rng.random() < 0.5 else []
        kept = [request for request in held if rng.random() < 0.7]
        setattr(every, name, type(getattr(every, name))(data=kept))
        if kept:
            kept_types.append(name)
    return every, kept_types


def invalidate(spec: Spec, rng: random.Random, signed) -> str:
    """Break one check of a signed block, and name it."""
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
        signed.signature = spec.izar.XMSSSignature()
    return flaw


def blocks_case(spec: Spec, rng: random.Random) -> dict:
    """One or two signed blocks, each part of a block turned on by the swarm."""
    itv, izar = spec.itv, spec.izar
    CONTEXT.update(case="sanity/blocks")
    draw = Draw(rng, BLOCK_FEATURES)
    values = config_values(rng, draw)
    state = izar_state(spec, rng, draw, values, itv.STATE_SLOT)
    first = izar.Slot(int(state.slot) + 1)
    blocks = []
    with itv.configured(values):
        pre = state.copy()
        itv.set_vrf_root(pre, first)
        body: dict[str, Any] = {}
        # The parts that the last block carries; they count as applied only when it exists.
        parts = []
        ahead = pre.copy()
        izar.process_slots(ahead, first)
        if draw("attestations"):
            slot = izar.Slot(first - 1)
            committee = izar.get_beacon_committee(ahead, slot, izar.CommitteeIndex(0))
            members = [index for index in committee if rng.random() < 0.7] or list(committee)
            body["attestations"] = izar.Attestations(data=[itv.attestation(ahead, slot, members)])
            parts.append("attestations")
        if draw("attester_slashing"):
            members = sorted(rng.sample(range(VALIDATORS), rng.randrange(1, 3)))
            slashing = itv.double_vote(ahead, members, members)
            body["attester_slashings"] = izar.AttesterSlashings(data=[slashing])
            parts.append("attester_slashing")
        if draw("proposer_slashing"):
            slashing = proposer_slashing(spec, rng, ahead)
            body["proposer_slashings"] = izar.ProposerSlashings(data=[slashing])
            parts.append("proposer_slashing")
        if draw("builder_bid"):
            builder = rng.randrange(3)
            limit = int(ahead.builders[builder].balance) - int(izar.MIN_DEPOSIT_AMOUNT)
            body["bid"] = (builder, max(rng.choice([ETH, limit, limit + 1]), 0))
            parts.append("builder_bid")
        # A block on a full parent builds on its payload; on an empty one, on the state's hash.
        full = draw("full_parent")
        if draw("requests"):
            # The parent commits to the requests on an empty parent, as in the fixed vectors.
            # Its child carries them.
            second = izar.Slot(first + 1)
            itv.set_vrf_root(pre, second)
            requests, kept_types = requests_of(spec, rng, pre)
            draw.notes["requests_committed"] = kept_types
            parent = itv.sign_block(pre, itv.build_block(pre, first, commit=requests, full=False))
            blocks.append(parent)
            held = pre.copy()
            if attempt(spec, lambda: izar.state_transition(held, parent)) is None:
                child = itv.build_block(held, second, requests, full=full, **body)
                blocks.append(itv.sign_block(held, child))
                parts += ["requests", *(f"requests:{name}" for name in kept_types)]
            else:
                # The parent is rejected, so no block carries the requests or the parts.
                parts = []
        else:
            blocks.append(itv.sign_block(pre, itv.build_block(pre, first, full=full, **body)))
        for part in parts:
            draw.apply(part)
        flaw = None
        if draw("invalid"):
            flaw = invalidate(spec, rng, blocks[-1])
            draw.apply("invalid")
        post, rejected, unchecked = run_blocks(spec, pre, blocks)
    inputs = {f"blocks_{number}": block for number, block in enumerate(blocks)}
    return case_record(
        "sanity",
        "blocks",
        "blocks",
        values,
        draw,
        pre,
        inputs,
        post,
        rejected,
        unchecked=unchecked,
        flaw=flaw,
    )


def run_blocks(spec: Spec, pre, blocks) -> tuple[Any, dict | None, dict | None]:
    """
    The state after the blocks, or where a block was rejected and where it fails unchecked.

    As in the fixed vectors, a rejected block runs once more without its signature and root checks.
    The last value is None when the block passes that second run.
    """
    izar = spec.izar
    state = pre.copy()
    for block in blocks:
        held = state.copy()
        rejected = attempt(spec, lambda block=block: izar.state_transition(state, block))
        if rejected is not None:
            unchecked = attempt(
                spec,
                lambda block=block, held=held: izar.state_transition(
                    held, block, validate_result=False
                ),
            )
            return None, rejected, unchecked
    return state, None, None


# Writing


def digests(path: Path) -> dict[str, str]:
    """The SHA-256 of each file of a case that the manifest fixes."""
    names = [*CASE_FILES, *sorted(entry.name for entry in path.glob("blocks_*.ssz"))]
    names += sorted(entry.name for entry in path.glob("*.ssz") if entry.stem in OPERATIONS)
    return {
        name: hashlib.sha256((path / name).read_bytes()).hexdigest()
        for name in names
        if (path / name).exists()
    }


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
        outcome = {"rejected": True, "rejected_at": case["rejected_at"]}
        if case["handler"] == "blocks":
            # Where the rejected block fails without its checks, or None when it passes them.
            outcome["processing_fails"] = case["unchecked"] is not None
            outcome["unchecked_at"] = case["unchecked"]
    else:
        (path / "post.ssz").write_bytes(izar.ssz_serialize(case["post"]))
        outcome = {"rejected": False}
    meta = {
        "seed": seed,
        "group": case["group"],
        "handler": case["handler"],
        "slot": int(case["pre"].slot),
        "config": case["values"],
        "features": case["features"],
        "flaw": case.get("flaw"),
        "fallback": case.get("fallback", False),
        **outcome,
    }
    (path / "case.json").write_text(json.dumps(meta, sort_keys=True) + "\n")
    return path


def seed_cases(spec: Spec, seed: int) -> Iterator[dict]:
    """Every case of a seed in order: the upgrade, operations, epoch steps, slots and blocks."""
    rng = random.Random(f"izar-seeded-replay/{seed}")
    yield from fork_cases(spec, seed, rng)
    yield from operation_cases(spec, rng)
    yield from epoch_cases(spec, rng)
    yield slots_case(spec, rng)
    yield blocks_case(spec, rng)


def generate(spec_root: Path, root: Path, first: int, last: int) -> None:
    """Write each case as soon as it is made, then the manifest; the first failure raises."""
    spec = Spec(spec_root)
    commit = subprocess.run(
        ["git", "-C", str(spec_root), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    ).stdout.strip()
    cases: dict[str, dict[str, str]] = {}
    for seed in range(first, last + 1):
        CONTEXT.clear()
        CONTEXT["seed"] = seed
        for number, case in enumerate(seed_cases(spec, seed)):
            # A failure while writing reports the features of the case being written.
            CONTEXT.update(case=f"{case['group']}/{case['handler']}", draw=None)
            CONTEXT["features"] = case["features"]
            path = write_case(spec, root, seed, number, case)
            cases[str(path.relative_to(root))] = digests(path)
    manifest = {
        "seeds": [first, last],
        "spec": {"commit": commit, "modules": spec.modules},
        "cases": cases,
    }
    (root / "manifest.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")


def first_difference(expected: Any, actual: Any, path: str = "state") -> str | None:
    """The path of the first field where two SSZ values differ, or None when they are equal."""
    if expected == actual:
        return None
    # The SSZ containers of the specification are pydantic models, in the order of their fields.
    fields = getattr(type(expected), "model_fields", None)
    if isinstance(fields, dict) and not isinstance(expected, bytes | int):
        for name in fields:
            found = first_difference(
                getattr(expected, name), getattr(actual, name), f"{path}.{name}"
            )
            if found is not None:
                return found
        return path
    if hasattr(expected, "__len__") and not isinstance(expected, bytes | int):
        if len(expected) != len(actual):
            return f"{path}.length ({len(expected)} != {len(actual)})"
        for index in range(len(expected)):
            found = first_difference(expected[index], actual[index], f"{path}[{index}]")
            if found is not None:
                return found
    return path


def difference(spec_root: Path, case: Path) -> str:
    """The first field where EthLib's state after a case differs from the specification's."""
    spec = Spec(spec_root)
    expected = spec.izar.BeaconState.decode_bytes((case / "post.ssz").read_bytes())
    try:
        actual = spec.izar.BeaconState.decode_bytes((case / "ethlib.ssz").read_bytes())
    except Exception as error:
        return f"state: EthLib's state after the step does not decode ({type(error).__name__})"
    found = first_difference(expected, actual) or "state (bytes differ, values equal)"
    # A list of the specification holds its items in `data`, which the path leaves out.
    return found.replace(".data[", "[").replace(".data.length", ".length")


def main() -> int:
    """Write the cases of a range of seeds into a new directory, or name a first difference."""
    if not __debug__:
        print("FAIL python: run without -O, which removes the specification's assertions")
        return 1
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    cases = commands.add_parser("cases")
    cases.add_argument("--spec-root", required=True, type=Path)
    cases.add_argument("out", type=Path)
    cases.add_argument("first", type=int)
    cases.add_argument("last", type=int)
    diff = commands.add_parser("diff")
    diff.add_argument("--spec-root", required=True, type=Path)
    diff.add_argument("case", type=Path)
    args = parser.parse_args()
    if args.command == "diff":
        print(difference(args.spec_root, args.case))
        return 0
    problem = seed_problem(args.first, args.last)
    if problem is not None:
        print(f"FAIL seeds: {problem}")
        return 1
    if args.out.exists():
        print(f"FAIL output: {args.out} already exists; give a new directory")
        return 1
    args.out.mkdir(parents=True)
    try:
        generate(args.spec_root, args.out, args.first, args.last)
    except Exception:
        draw = CONTEXT.get("draw")
        failure = {
            "seed": CONTEXT.get("seed"),
            "case": CONTEXT.get("case"),
            "features": draw.record() if draw is not None else CONTEXT.get("features"),
            "traceback": traceback.format_exc(),
        }
        # The cases written before the failure stay, and this record names the failing one.
        (args.out / "generation_failure.json").write_text(json.dumps(failure, indent=1) + "\n")
        print(f"FAIL generation: seed {failure['seed']}, case {failure['case']}")
        print(f"  features {json.dumps(failure['features'], sort_keys=True)}")
        print(failure["traceback"])
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
