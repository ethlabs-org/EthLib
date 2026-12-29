"""Exports reject a fork whose rules EthLib does not hold yet."""

import ast
import json
from pathlib import Path

import pytest

from ethlib import consensus
from ethlib.cryptography import _native
from ethlib.errors import EthLibError
from ethlib.execution import blocks, fees, pow as proof_of_work, transactions
from ethlib.execution.network import check_body
from ethlib.networking import enr
from ethlib.networking.gossip import router, rpc
from ethlib.precompiles import price, run
from ethlib.serialization import rlp
from ethlib.state import rewards_root, withdrawals_root
from raising import raises
from rlp_items import as_list

_REPO = Path(__file__).resolve().parents[4]
_FILE = _REPO / "tests" / "execution" / "blocks" / "blockchain_tests.json"
_CASES = json.loads(_FILE.read_text())

# The first Amsterdam block of the fixtures after a genesis block, and its header.
AMSTERDAM_BLOCK = next(
    bytes.fromhex(c["rlp"]) for c in _CASES if c["network"] == "Amsterdam" and c["block"] == 0
)
HEADER = rlp.encode(as_list(rlp.decode(AMSTERDAM_BLOCK))[0])

# The first typed transaction of a Prague block, a form that Amsterdam keeps.
TRANSACTION = next(
    t
    for c in _CASES
    if c["network"] == "Prague"
    for t in as_list(rlp.decode(bytes.fromhex(c["rlp"])), 1)
    if isinstance(t, bytes)
)

# The empty state, as the list of its accounts.
EMPTY_STATE = rlp.encode([])

# The identity precompile.
IDENTITY = 4

# Each export that takes a fork, called at that fork.
EXPORTS = {
    "tx_type": lambda f: transactions.tx_type(f, TRANSACTION),
    "tx_hash": lambda f: transactions.tx_hash(f, TRANSACTION),
    "recover_sender": lambda f: transactions.recover_sender(f, TRANSACTION),
    "intrinsic_gas": lambda f: transactions.intrinsic_gas(f, TRANSACTION),
    "check": lambda f: transactions.check(f, 1, TRANSACTION),
    "network_check": lambda f: transactions.network_check(f, TRANSACTION),
    "header_hash": lambda f: blocks.header_hash(f, HEADER),
    "reencode": lambda f: blocks.reencode(f, AMSTERDAM_BLOCK),
    "transactions_root": lambda f: blocks.transactions_root(f, AMSTERDAM_BLOCK),
    "withdrawals_root": lambda f: blocks.withdrawals_root(f, AMSTERDAM_BLOCK),
    "validate_header": lambda f: blocks.validate_header(f, f, HEADER, HEADER),
    "check_header": lambda f: blocks.check_header(f, f, HEADER, HEADER),
    "validate_size": lambda f: blocks.validate_size(f, AMSTERDAM_BLOCK),
    "receipt_reencode": lambda f: blocks.receipt_reencode(f, b""),
    "receipt_logs_bloom": lambda f: blocks.receipt_logs_bloom(f, b""),
    "state_withdrawals_root": lambda f: withdrawals_root(f, EMPTY_STATE, AMSTERDAM_BLOCK),
    "state_rewards_root": lambda f: rewards_root(f, EMPTY_STATE, AMSTERDAM_BLOCK),
    "base_fee_per_blob_gas": lambda f: fees.get_base_fee_per_blob_gas(f, 0),
    "excess_blob_gas": lambda f: fees.calc_excess_blob_gas(f, 0, 0, 1),
    "block_difficulty": lambda f: proof_of_work.block_difficulty(f, 1, 1, 0, 1, 0),
    "seal_hash": lambda f: proof_of_work.seal_hash(f, HEADER),
    "check_proof_of_work": lambda f: proof_of_work.check_proof_of_work(f, HEADER),
    "validate_ommers": lambda f: proof_of_work.validate_ommers(
        f, [], AMSTERDAM_BLOCK, check_seal=False
    ),
    "precompile_run": lambda f: run(f, IDENTITY, b"", 10**6),
    "precompile_price": lambda f: price(f, IDENTITY, b""),
    "consensus_entries": lambda f: enr.consensus_entries(f, b""),
    "consensus_parameters": lambda f: consensus.parameters("mainnet", f),
    "ssz_static": lambda f: consensus.ssz_static("mainnet", f, "Checkpoint", bytes(40)),
    "api_json": lambda f: consensus.api_json("mainnet", f, "Checkpoint", bytes(40)),
    "api_ssz": lambda f: consensus.api_ssz(
        "mainnet", f, "Checkpoint", {"epoch": "0", "root": "0x" + "00" * 32}
    ),
    "check_body": lambda f: check_body(f, HEADER, rlp.encode([[], [], []])),
}

# The exports whose rules hold at Glamsterdam:
# - the forms of transactions, blocks and receipts
# - the checks of a header and of a transaction
# - the check of a block body
# - the blob schedule
# - proof of work
# - the precompiles
# - the preset parameters of Gloas
# - the containers that Gloas keeps, such as a checkpoint
AT_GLAMSTERDAM = {
    "tx_type",
    "tx_hash",
    "recover_sender",
    "header_hash",
    "reencode",
    "transactions_root",
    "withdrawals_root",
    "validate_header",
    "validate_size",
    "receipt_reencode",
    "receipt_logs_bloom",
    "state_withdrawals_root",
    "base_fee_per_blob_gas",
    "excess_blob_gas",
    "block_difficulty",
    "seal_hash",
    "check_proof_of_work",
    "precompile_run",
    "precompile_price",
    "consensus_parameters",
    "check_header",
    "state_rewards_root",
    "validate_ommers",
    "intrinsic_gas",
    "check",
    "ssz_static",
    "api_json",
    "api_ssz",
    "check_body",
}

# The exports whose rules hold at Hegotá:
# - the preset parameters of Heze
# - the containers that Heze keeps, such as a checkpoint
AT_HEGOTA = {"consensus_parameters", "ssz_static", "api_json", "api_ssz"}


def _rejects(export: str, fork: str) -> None:
    with raises(EthLibError, f"fork {fork} not yet specified") as error:
        EXPORTS[export](fork)
    assert error.value.code == 0


@pytest.mark.parametrize("export", sorted(set(EXPORTS) - AT_HEGOTA))
def test_hegota_is_not_yet_specified(export: str) -> None:
    _rejects(export, "hegota")


@pytest.mark.parametrize("export", sorted(AT_HEGOTA))
def test_hegota_passes_the_fork_check(export: str) -> None:
    # The export reads the fork, then may reject the input for another reason.
    try:
        EXPORTS[export]("hegota")
    except EthLibError as error:
        assert "not yet specified" not in error.message


@pytest.mark.parametrize("export", sorted(set(EXPORTS) - AT_GLAMSTERDAM))
def test_glamsterdam_is_not_yet_specified(export: str) -> None:
    # Glamsterdam changes these rules, and EthLib does not hold the changes yet.
    _rejects(export, "glamsterdam")


@pytest.mark.parametrize("export", sorted(AT_GLAMSTERDAM))
def test_glamsterdam_passes_the_fork_check(export: str) -> None:
    # The export reads the fork, then may reject the input for another reason.
    try:
        EXPORTS[export]("glamsterdam")
    except EthLibError as error:
        assert "not yet specified" not in error.message


def test_glamsterdam_transaction_and_header() -> None:
    # The Amsterdam transaction and header of the fixture decode at Glamsterdam.
    assert transactions.tx_type("glamsterdam", TRANSACTION) == TRANSACTION[0]
    assert len(blocks.header_hash("glamsterdam", HEADER)) == 32
    assert blocks.reencode("glamsterdam", AMSTERDAM_BLOCK) == AMSTERDAM_BLOCK


@pytest.mark.parametrize("fork", ["bpo2", "bpo3", "bpo4", "bpo5"])
@pytest.mark.parametrize("export", sorted(EXPORTS))
def test_bpo_forks_are_specified(export: str, fork: str) -> None:
    # A BPO fork changes only blob values, so every export holds the rules of BPO2 to BPO5.
    try:
        EXPORTS[export](fork)
    except EthLibError as error:
        assert "not yet specified" not in error.message


@pytest.mark.parametrize("fork", ["bpo1", "bpo2", "bpo3", "bpo4", "bpo5"])
def test_bpo_forks_keep_the_parameters_of_fulu(fork: str) -> None:
    # The preset and the configuration of the beacon chain change at no BPO fork.
    assert consensus.parameters("mainnet", fork) == consensus.parameters("mainnet", "fusaka")


def _scheduled_forks() -> list[str]:
    """The forks of EthLib's minimal schedule from Altair, in order, by the names EthLib gives."""
    # Each fork epoch of the configuration starts at its own epoch, 1 for the first.
    keys = [key for key in consensus.config("minimal") if key.endswith("_FORK_EPOCH")]
    schedule = {key: epoch for epoch, key in enumerate(keys, start=1)}
    root = bytes(32)
    forks = []
    for epoch in range(1, len(keys) + 1):
        digest = consensus.compute_fork_digest("minimal", root, epoch, schedule)
        found = consensus.fork_of_digest("minimal", root, digest, schedule)
        assert found is not None and found[0] == epoch
        forks.append(found[1])
    return forks


def test_schedule_ends_with_hegota_then_pq() -> None:
    assert _scheduled_forks()[-3:] == ["glamsterdam", "hegota", "pq"]


# The transition exports, each called with an empty state at a fork.
TRANSITIONS = {
    "process_slots": lambda f: consensus.process_slots("minimal", f, b"", 1),
    "state_transition": lambda f: consensus.state_transition("minimal", f, b"", b""),
}


@pytest.mark.parametrize("export", sorted(TRANSITIONS))
def test_scheduled_forks_before_pq_reach_the_transition(export: str) -> None:
    # Every fork of the schedule before PQ passes the fork check, then the empty state fails.
    forks = _scheduled_forks()
    for fork in forks[: forks.index("pq")]:
        try:
            TRANSITIONS[export](fork)
        except EthLibError as error:
            assert error.message.startswith("input rejected: "), (fork, error.message)
        else:
            raise AssertionError(f"an empty state passed at {fork}")
    with raises(EthLibError, "fork pq not yet specified"):
        TRANSITIONS[export]("pq")


# Every native export, as the stub of the extension lists them.
_STUB = _REPO / "bindings" / "python" / "ethlib" / "cryptography" / "_native.pyi"


def _takes_a_fork_name(argument: ast.arg) -> bool:
    annotation = ast.unparse(argument.annotation) if argument.annotation else ""
    return "fork" in argument.arg and annotation in ("str", "str | None", "list[str]")


def _exports_with_a_fork_name() -> dict[str, list[ast.arg]]:
    """The arguments of each export that takes the name of a fork."""
    exports = {}
    for node in ast.parse(_STUB.read_text()).body:
        if isinstance(node, ast.FunctionDef):
            arguments = [*node.args.posonlyargs, *node.args.args]
            if any(_takes_a_fork_name(argument) for argument in arguments):
                exports[node.name] = arguments
    return exports


def _placeholder(argument: ast.arg) -> object:
    """A value of the argument's type that lets an export reach its fork."""
    annotation = ast.unparse(argument.annotation) if argument.annotation else ""
    if _takes_a_fork_name(argument):
        return ["izar"] if annotation == "list[str]" else "izar"
    if annotation.endswith("| None"):
        return None
    plain = {"str": "mainnet", "bytes": b"", "int": 0, "bool": False}
    if annotation in plain:
        return plain[annotation]
    return {} if annotation.startswith("dict") else []


# The exports that read an argument before the fork refuse an empty one.
# These values pass, by the argument's name: roots and hashes, public keys and addresses.
_ROOTS = ("root", "data_root", "genesis_root", "genesis_validators_root", "trusted", "head")
_HASHES = ("parent_hash", "parent_root", "eth1_block_hash")
_BY_NAME: dict[str, object] = {
    **dict.fromkeys((*_ROOTS, *_HASHES), bytes(32)),
    "pubkey": bytes(48),
    "fee_recipient": bytes(20),
    "type": "update",
}

# The other values that an export reads before its fork, by export and argument.
_CHAIN = {"chainId": 1, "depositContractAddress": bytes(20), "activations": []}
_ROUTER: dict[str, object] = {
    "params": router._params_value(router.parameters(12000, 32)),
    "choices": router._choices_value(
        router.ClientChoices(
            d_score=0,
            d_out=0,
            gossip_factor=(0, 1),
            gossip_round_up=False,
            flood_publish=False,
            prune_backoff_s=1,
            unsubscribe_backoff_s=1,
            max_ihave_messages=0,
            max_ihave_length=0,
            gossip_retransmission=0,
            max_idontwant_messages=0,
        )
    ),
    "state": router._state_value(router.RouterState()),
}
_BEFORE_THE_FORK: dict[str, dict[str, object]] = {
    "consensus_on_invalidated_payload": {"first": bytes(32)},
    "consensus_status_verdict": {
        "local_digest": bytes(4),
        "fork_digest": bytes(4),
        "finalized_root": bytes(32),
        "head_root": bytes(32),
    },
    "engine_new_payload_routes": {"config": _CHAIN},
    "engine_read_get_payload_result": {"method": "engine_getPayloadV6"},
    "eth_receipts_match": {"version": 69},
    "genesis_block": {"params": (bytes(20), 0, 0, 0, b"", bytes(32), bytes(8), 0, 0, 0)},
    "gossip_publish": {**_ROUTER, "message": rpc._message_value(rpc.Message(topic=""))},
    "gossip_receive_rpc": {**_ROUTER, "rpc": rpc._rpc_value(rpc.Rpc())},
    "state_transition": {"config": _CHAIN, "state": b"\xc0"},
}


def test_the_stub_lists_the_exports_with_a_fork_name() -> None:
    # A stub that moved or changed its annotations would leave the next test with no case.
    assert len(_exports_with_a_fork_name()) > 150


@pytest.mark.parametrize("export", sorted(_exports_with_a_fork_name()))
def test_izar_is_not_yet_specified(export: str) -> None:
    # A new export with a fork name is in this list at once, so it cannot accept izar.
    # Every fork argument is izar at once, so this shows only that the first one read is refused.
    # Fork names inside bytes or a config are not set to izar here.
    given = _BEFORE_THE_FORK.get(export, {})
    values = [
        given.get(argument.arg, _BY_NAME.get(argument.arg, _placeholder(argument)))
        for argument in _exports_with_a_fork_name()[export]
    ]
    # The upgrade says which name runs it. The others, except t8n, say only that they have no Izar.
    advice = "this export does not support it yet"
    if export == "consensus_upgrade_state":
        advice = "its upgrade runs as fork pq"
    message = f"fork izar not yet specified: Izar is a draft, and {advice}"
    # t8n reads the network names of the test tools, such as Berlin, and izar is none of them.
    if export == "t8n":
        message = "unsupported fork izar"
    with raises(EthLibError, message) as info:
        getattr(_native, export)(*values)
    assert info.value.code == 0
