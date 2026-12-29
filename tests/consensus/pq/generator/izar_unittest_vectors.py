"""Record, as cases, the calls that the specification's own Izar unit tests make."""

# The unit tests write no vectors, so this pytest plugin writes them while they run.
# The inputs and the expected values are those of the specification's test and of its functions.
# Nothing is restated here.
# It records `compute_block_attestations`, in the layout of `validator/block_attestations/`.
# When the test then applies a block with the result, the case holds that signed block too.
# It records `run_validate_gossip`, in the layout of the reference tests of gossip validation.
# A test that fails writes nothing.

import importlib
import os
import sys
from pathlib import Path

import pytest

import snappy

OUT = Path(os.environ["ETHLIB_VECTORS"])
WATCHED = {
    "compute_block_attestations",
    "get_forkchoice_store",
    "on_block",
    "run_validate_gossip",
    "state_transition_and_sign_block",
}
LIMITS = {
    "max_attestation_signatures_per_block": "MAX_ATTESTATION_SIGNATURES_PER_BLOCK",
    "max_attestations": "MAX_ATTESTATIONS_IZAR",
    "max_orbit_attestation_signatures_per_block": "MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK",
}
# The keyword of `run_validate_gossip` that holds each topic's message, and the topic.
TOPICS = {
    "payload_attestation_message": "payload_attestation_message",
    "signed_proposer_preferences": "proposer_preferences",
}


izar = None


def pytest_configure(config):
    # The limits of the preset of the run, before any test lowers them.
    global izar
    (preset,) = config.getoption("--preset")
    izar = importlib.import_module(f"eth_consensus_specs.izar.{preset}")


def write(path, data):
    path.write_bytes(snappy.compress(data))


class Recorder:
    """The calls of one test."""

    def __init__(self):
        self.collections = []
        self.pending = {}
        self.anchor = None
        self.blocks = []
        self.messages = []

    def __call__(self, frame, event, arg):
        name = frame.f_code.co_name
        if name not in WATCHED or event not in ("call", "return"):
            return
        spec = frame.f_globals
        if event == "call":
            values = dict(frame.f_locals)
            if name == "compute_block_attestations":
                self.pending[frame] = self.collector_inputs(spec, *values.values())
            elif name == "get_forkchoice_store":
                self.anchor = (spec, values["anchor_state"].copy(), values["anchor_block"].copy())
                self.blocks = []
            elif name == "on_block":
                self.pending[frame] = values["signed_block"].copy()
            elif name == "state_transition_and_sign_block":
                self.pending[frame] = values["spec"]
            else:
                self.pending[frame] = values
        elif frame in self.pending:
            given = self.pending.pop(frame)
            # A call that raises returns None, and none of the three returns None otherwise.
            if name == "compute_block_attestations":
                self.collections.append((spec, given, arg))
            elif name == "on_block":
                self.blocks.append((spec, given))
            elif name == "state_transition_and_sign_block":
                self.applied(given, arg)
            else:
                self.gossip(given, arg)

    def collector_inputs(self, spec, state, singles, slashings, *_):
        data = {key: int(spec[field]) for key, field in LIMITS.items()}
        lowered = any(data[key] != int(getattr(izar, field)) for key, field in LIMITS.items())
        data["limits_lowered"] = str(lowered).lower()
        data["xmss_active"] = str(bool(spec["xmss"].xmss_active)).lower()
        files = {
            "pre": spec["ssz_serialize"](state),
            "single_attestations": b"".join(spec["ssz_serialize"](one) for one in singles),
            "attester_slashings": spec["ssz_serialize"](
                spec["AttesterSlashings"](data=list(slashings))
            ),
        }
        return data, files

    def applied(self, spec, signed):
        # A block before the first collector call only builds the state of the test.
        if signed is None or not self.collections:
            return
        _, (data, files), result = self.collections[-1]
        assert "block" not in files, "a second block after one collector call"
        assert list(signed.message.body.attestations) == list(result)
        files["block"] = spec.ssz_serialize(signed)
        data["block_applied"] = "true"

    def gossip(self, values, returned):
        spec, anchor_state, anchor_block = self.anchor
        kwargs = values.get("kwargs", values)
        key = next(key for key in TOPICS if key in kwargs)
        outcome, reason = returned
        # Each case holds one message, so no earlier message may have filled the seen cache.
        assert all(message["expected"] != "valid" for message in self.messages)
        serialize, root = spec["ssz_serialize"], spec["hash_tree_root"]
        files = {"state": serialize(anchor_state)}
        entries = []
        anchor = spec["SignedBeaconBlock"](message=anchor_block)
        for signed in [anchor] + [signed for _, signed in self.blocks]:
            name = f"block_0x{bytes(root(signed.message)).hex()}"
            files[name] = serialize(signed)
            entries.append(name)
        message = kwargs[key]
        message_name = f"{TOPICS[key]}_0x{bytes(root(message)).hex()}"
        files[message_name] = serialize(message)
        self.messages.append(
            {
                "topic": TOPICS[key],
                "files": files,
                "blocks": entries,
                "message": message_name,
                "current_time_ms": int(kwargs["current_time_ms"]),
                "expected": outcome,
                "reason": reason,
                "config": spec["config"],
            }
        )


def scalar(value):
    if isinstance(value, bytes):
        return "0x" + bytes(value).hex()
    if isinstance(value, str):
        return f"'{value}'"
    return str(int(value))


def config_yaml(config):
    lines = []
    for key, value in config._asdict().items():
        if isinstance(value, tuple | list):
            items = [
                "{" + ", ".join(f"{k}: {scalar(v)}" for k, v in item.items()) + "}"
                for item in value
            ]
            lines.append(f"{key}: [{', '.join(items)}]\n")
        else:
            lines.append(f"{key}: {scalar(value)}\n")
    return "".join(lines)


def write_collections(test, records):
    for number, (spec, (data, files), result) in enumerate(records):
        path = OUT / "validator" / "block_attestations" / f"{test}_{number}"
        path.mkdir(parents=True)
        if result is None:
            data["raises"] = "true"
        else:
            files["attestations"] = spec["ssz_serialize"](spec["Attestations"](data=result))
        for name, value in files.items():
            write(path / f"{name}.ssz_snappy", value)
        (path / "data.yaml").write_text("".join(f"{k}: {v}\n" for k, v in data.items()))


def write_messages(test, messages):
    for number, message in enumerate(messages):
        topic = message["topic"]
        path = OUT / "gossip" / f"gossip_{topic}" / "unittests" / f"{test}_{number}"
        path.mkdir(parents=True)
        for name, value in message["files"].items():
            write(path / f"{name}.ssz_snappy", value)
        entry = (
            f"- {{current_time_ms: {message['current_time_ms']}, message: {message['message']}, "
            f"expected: {message['expected']}"
        )
        if message["reason"] is not None:
            entry += f', reason: "{message["reason"]}"'
        blocks = "".join(f"- {{block: {name}}}\n" for name in message["blocks"])
        meta = f"topic: {topic}\nblocks:\n{blocks}messages:\n{entry}}}\n"
        (path / "meta.yaml").write_text(meta)
        (path / "config.yaml").write_text(config_yaml(message["config"]))


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_call(item):
    recorder = Recorder()
    sys.setprofile(recorder)
    try:
        outcome = yield
    finally:
        sys.setprofile(None)
    if outcome.excinfo is None:
        test = item.originalname.removeprefix("test_")
        write_collections(test, recorder.collections)
        write_messages(test, recorder.messages)
