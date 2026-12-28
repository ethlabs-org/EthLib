"""Write the inputs of the specification's own unit tests that `KnownAnswers.UnitTests` copies."""

# The unit tests assert their results and write no vectors.
# This pytest plugin saves what they build in Python: states, blocks, envelopes and attestations.
# It writes two expected values, which a test computes with the specification.
# They are whether `on_attestation` must fail, and the state root of `test_compute_new_state_root`.
# The other expected values are the assertions of the tests, which the Lean module restates.
# A test that fails writes nothing.

import os
import sys
from pathlib import Path

import pytest

import snappy

OUT = Path(os.environ["ETHLIB_VECTORS"])
# The genesis state of most tests, which a case leaves out when it has that one.
GENESIS = snappy.uncompress(Path(os.environ["ETHLIB_GENESIS"]).read_bytes())

# The objects that a test passes to a function of the specification or of its helpers.
CALLS = {
    "compute_new_state_root": {"block": "block"},
    "get_block_signature": {"block": "block"},
    "get_attestation_signature": {"attestation_data": "attestation_data"},
}
# The tests of `test_churn_limits.py` whose state has more validators than the default one.
SCALED = "test_get_consolidation_churn_limit_slower_than_exit"
# The tests of `test_on_tick.py`, whose ticks the Lean module makes itself.
WITHOUT_STEPS = {"test_basic", "test_update_justified_single_not_on_store_finalized_chain"}
SIGNED = {"test_compute_new_state_root", "test_get_block_signature"}
SIGNED |= {"test_get_attestation_signature_phase0"}


class Recorder:
    """The inputs of one test."""

    def __init__(self, test):
        self.test = test
        self.files = {}
        self.steps = []
        self.xmss_active = None
        self.state_root = None

    def __call__(self, frame, event, arg):
        name = frame.f_code.co_name
        if event == "return" and name == "compute_new_state_root":
            self.state_root = arg
        if event != "call":
            return
        values, spec = frame.f_locals, frame.f_globals
        if name == self.test and "state" in values:
            module = values["spec"]
            self.xmss_active = bool(module.xmss.xmss_active)
            if name == SCALED:
                self.files["state"] = module.ssz_serialize(values["state"])
        elif name in CALLS and self.test in SIGNED and "ssz_serialize" in spec:
            for local, file in CALLS[name].items():
                self.files.setdefault(file, spec["ssz_serialize"](values[local]))
        elif name == "get_forkchoice_store":
            self.files["anchor_state"] = spec["ssz_serialize"](values["anchor_state"])
            self.files["anchor_block"] = spec["ssz_serialize"](values["anchor_block"])
        elif name == "on_tick" and "ssz_serialize" in spec:
            # A step of the reference tests counts whole seconds.
            seconds, rest = divmod(int(values["time_ms"]), 1000)
            if rest == 0:
                self.steps.append(f"{{tick: {seconds}}}")
            elif self.test not in WITHOUT_STEPS:
                raise ValueError(f"{self.test} ticks to {values['time_ms']} ms, not a whole second")
        elif name == "on_block" and "ssz_serialize" in spec:
            self.object(spec, "block", values["signed_block"])
        elif name == "on_execution_payload_envelope" and "ssz_serialize" in spec:
            self.object(spec, "execution_payload", values["signed_envelope"])
        elif name == "run_on_attestation":
            valid = str(values["valid"]).lower()
            self.object(vars(values["spec"]), "attestation", values["attestation"], valid)

    def object(self, spec, key, value, valid=None):
        file = f"{key}_{sum(key in step for step in self.steps)}"
        self.files[file] = spec["ssz_serialize"](value)
        suffix = "" if valid is None else f", valid: {valid}"
        self.steps.append(f"{{{key}: {file}{suffix}}}")


# The tests that apply blocks to a state without `on_block`.
TRANSITIONS = {
    "test_update_justified_single_not_on_store_finalized_chain",
    "test_prepare_execution_payload__block_passes_state_transition",
}


class TransitionRecorder(Recorder):
    """The inputs of a test that applies blocks to a state, in their order."""

    def __call__(self, frame, event, arg):
        if event == "return" and frame.f_code.co_name == "state_transition_and_sign_block":
            if arg is not None:
                self.object(vars(frame.f_locals["spec"]), "block", arg)
            return
        super().__call__(frame, event, arg)


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_call(item):
    test = item.originalname
    recorder = (TransitionRecorder if test in TRANSITIONS else Recorder)(test)
    sys.setprofile(recorder)
    try:
        outcome = yield
    finally:
        sys.setprofile(None)
    if outcome.excinfo is not None or not (recorder.files or recorder.steps):
        return
    path = OUT / Path(str(item.fspath)).stem.removeprefix("test_") / test.removeprefix("test_")
    path.mkdir(parents=True)
    for name, data in recorder.files.items():
        if data == GENESIS:
            continue
        (path / f"{name}.ssz_snappy").write_bytes(snappy.compress(data))
    # As in the reference tests, setting 2 marks signatures that nothing checks.
    meta = "" if recorder.xmss_active is None else f"bls_setting: {2 - recorder.xmss_active}\n"
    if recorder.state_root is not None:
        meta += f"state_root: '0x{bytes(recorder.state_root).hex()}'\n"
    (path / "meta.yaml").write_text(meta)
    if recorder.steps:
        (path / "steps.yaml").write_text("".join(f"- {step}\n" for step in recorder.steps))
