"""Record, for each test, which parts of the specification it runs."""

# A pytest plugin for the reference tests, written for `izar_select.py`.
# For each test that writes a case it records the lines and branches of the specification that ran.
# It also records each function that an exception left, with the line and the exception.
# The setup does not count: recording starts when the test yields the first part of its vector.
# It writes one JSON line per test to a file of `$ETHLIB_COVERAGE`, one file per process.

import functools
import json
import os
import sys
from pathlib import Path

import pytest

OUT = Path(os.environ["ETHLIB_COVERAGE"])
# A tool identifier that no profiler, debugger or coverage tool of Python takes.
TOOL = 3
monitoring = sys.monitoring

# The record of the running test.
reached = None


@functools.cache
def fork_of(code):
    """The fork of a code object of the specification, or None for any other code."""
    path = Path(code.co_filename)
    if path.name != "minimal.py" or path.parent.parent.name != "eth_consensus_specs":
        return None
    return path.parent.name


def on_line(code, line):
    fork = fork_of(code)
    if fork is not None and reached is not None:
        reached.add(("line", fork, code.co_qualname, line))
    return monitoring.DISABLE


def on_branch(code, offset, destination):
    fork = fork_of(code)
    if fork is not None and reached is not None:
        reached.add(("branch", fork, code.co_qualname, offset, destination))
    return monitoring.DISABLE


def on_unwind(code, offset, exception):
    fork = fork_of(code)
    if fork is None or reached is None or code.co_name == "<module>":
        return
    line = next((at for start, end, at in code.co_lines() if start <= offset < end), None)
    reached.add(("raise", fork, code.co_qualname, line, type(exception).__name__))


def from_first_part(vector):
    """The parts of a vector, after forgetting what ran before the first of them."""
    for number, part in enumerate(vector):
        if number == 0 and reached is not None:
            reached.clear()
            monitoring.restart_events()
        yield part


def watch_parts():
    """Restart the record when the running test yields the first part of its vector."""
    for name, module in list(sys.modules.items()):
        if not name.endswith("test.utils.yield_generator") or hasattr(module, "ethlib_watched"):
            continue
        original = module._yield_generator_post_processing

        def post_processing(vector, original=original):
            return original(from_first_part(vector))

        module._yield_generator_post_processing = post_processing
        module.ethlib_watched = True


def pytest_configure(config):
    events = monitoring.events
    monitoring.use_tool_id(TOOL, "ethlib")
    monitoring.register_callback(TOOL, events.LINE, on_line)
    monitoring.register_callback(TOOL, events.BRANCH_LEFT, on_branch)
    monitoring.register_callback(TOOL, events.BRANCH_RIGHT, on_branch)
    monitoring.register_callback(TOOL, events.PY_UNWIND, on_unwind)
    monitoring.set_events(
        TOOL, events.LINE | events.BRANCH_LEFT | events.BRANCH_RIGHT | events.PY_UNWIND
    )
    OUT.mkdir(parents=True, exist_ok=True)


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_call(item):
    global reached
    watch_parts()
    reached = set()
    # A location reports once per test: the events that an earlier test disabled come back.
    monitoring.restart_events()
    outcome = yield
    # The reference test plugin of the specification writes the case after this, from these two.
    manifest = getattr(item, "get_manifest", lambda: None)()
    if outcome.excinfo is None and manifest is not None and item.get_result() is not None:
        case = [
            manifest.preset_name,
            manifest.runner_name,
            manifest.handler_name,
            manifest.suite_name,
            manifest.case_name,
        ]
        record = {"case": case, "reached": sorted(reached, key=repr)}
        with (OUT / f"{os.getpid()}.jsonl").open("a") as out:
            out.write(json.dumps(record) + "\n")
    reached = None


def pytest_unconfigure(config):
    # The interpreter unloads modules after this, which the events must not see.
    monitoring.set_events(TOOL, 0)
