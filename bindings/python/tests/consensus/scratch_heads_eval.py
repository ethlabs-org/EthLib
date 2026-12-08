"""Scratch: print the heads answer of the candidate on boundary stores. Not for commit."""

from ethlib import consensus

from .test_beacon_api_debug import ENVELOPE, GLOAS, PRE_GLOAS, _blocks, _case, _hex, _store_case
from .test_fork_choice import _inputs, _load


def show(label, heads):
    print(label)
    for h in heads:
        print("   ", h["root"][:10], h["slot"], h.get("payload_status"), h["execution_optimistic"])


def heads_of(case, config, optimistic=()):
    return consensus.api_chain_heads(*case, optimistic_roots=optimistic, config=config)["data"]


def test_scratch_eval() -> None:
    for fork, path in PRE_GLOAS + GLOAS:
        case, config = _store_case(fork, path)
        heads = heads_of(case, config)
        show(f"{fork} {path}", heads)
        parents = {p for _, p in _blocks(fork, path).values()}
        print("    blocks-parents:", sorted(r[:10] for r in set(_blocks(fork, path)) - parents))
    fork, path = ENVELOPE
    case, config = _store_case(fork, path)
    # Optimistic head root.
    last = [s["checks"]["head"] for s in _load(_case(fork, path) / "steps.yaml")
            if "head" in s.get("checks", {})][-1]
    show("envelope, head optimistic", heads_of(case, config, [_hex(last["root"])]))
    # Blocks before the Gloas fork epoch, in the Gloas store.
    show("envelope, GLOAS_FORK_EPOCH 1", heads_of(case, {**config, "GLOAS_FORK_EPOCH": 1}))
    # Before the envelope step, and the anchor alone.
    raw = _load(_case(fork, path) / "steps.yaml")
    cut = next(i for i, s in enumerate(raw) if "execution_payload" in s)
    before = [st for r in raw[:cut] for st in _inputs(_case(fork, path), r)]
    show("envelope, before the envelope", heads_of((*case[:4], before), config))
    show("envelope, before the envelope, head optimistic",
         heads_of((*case[:4], before), config, [_hex(last["root"])]))
    show("envelope, anchor only", heads_of((*case[:4], []), config))
    pre_case, pre_config = _store_case(*PRE_GLOAS[0])
    show("capella, anchor only", heads_of((*pre_case[:4], []), pre_config))
