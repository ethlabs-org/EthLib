"""Price pq-orbit-swarm task 332's due term, `pinDueCoeff d · min (caps, reach)`."""

# `python3 reach.py > reach.md` writes the committed output.
# It reads the shared split of `../pq-ring-fcr-p-allowance/pin_allowance.py` unchanged.
# Every amount is an exact integer in Gwei, printed in ETH.
# The rows are stress rows and a frozen-queue sensitivity, not reached states.
#
# The reach is `2 · carry + (2d − 3) · (churn cap + reward rise) + landed`.
# Every row here takes carry = 0 and landed = 0.
# The trace queues no deposit and no consolidation, so that is its reach.
# The consolidation queue of slot 15,856,211 was not retained.
# A carry or a landing only adds to the reach.
# So, with carry and landing unknown, the queue's min-form share is a lower bound.
# The min form never charges more than the cap form, whose share is the upper bound.
# At this state both bounds are 15.686%, so the share does not depend on carry or landed.
#
# The queue section needs `validators.json.gz`, the task 322 provenance asset, in this directory.
# Its decompressed SHA-256 is f969023a…ce4b.
# Without it the section is skipped.

import csv
import gzip
import importlib.util
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).parent
QUEUE = HERE.parent / "pq-ring-fcr-pin-allowance-tighten" / "mainnet-15856211"


def shared():
    """Load the shared split, `../pq-ring-fcr-p-allowance/pin_allowance.py`."""
    path = HERE.parent / "pq-ring-fcr-p-allowance" / "pin_allowance.py"
    spec = importlib.util.spec_from_file_location("pin_allowance", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


PA = shared()
# This tool is historical: it prices the former 8,192 ETH cap at sizes 6,144 and 2,048 only.
# Its own constants are at those values, so it rejects other parameters rather than print a hybrid.
if (PA.CAP, PA.CORE, PA.SEATS) != (8192, 6144, 2048):
    sys.exit("reach.py is historical: run it without PIN_CAP, PIN_CORE and PIN_ORBIT")
GWEI, INC, eth, group, N = PA.GWEI, PA.INC, PA.eth, PA.group, PA.N
COEF_DUE = {2: 6, 3: 7, 4: 9}
EXTRA_FALLS = {2: 0, 3: 1, 4: 5}
CHURN = {"mainnet": 256 * GWEI, "minimal": 128 * GWEI}
P80, P90 = Fraction(8, 10), Fraction(9, 10)


def parts(groups, churn, cap=None):
    """The pin-only split's parts, with R keeping the deposit churn and the reward part of R."""
    p = {}
    gain, loss = PA.gain_loss(groups, churn, 8192 * GWEI, pin=True, cap=cap, parts=p)
    return gain, loss, p


def steady(groups, churn, depth, share, cap=None):
    """The free seat's margin under the agreed allowance, in Gwei."""
    g0, l0 = PA.gain_loss(groups, churn, 8192 * GWEI, cap=cap)
    gain, loss, p = parts(groups, churn, cap)
    r = gain - p["joining"] - p["core_joining"]
    shape = (depth - 2) * (2 * gain + 4 * loss) + (depth - 1) * (3 * gain + 2 * loss)
    allow = max(2 * g0 + 3 * l0, shape + EXTRA_FALLS[depth] * p["falls"] + 3 * (depth - 2) * r)
    return (3 * share - 2) * 982_880 * GWEI - allow - (PA.core_charge(depth) + 8192) * GWEI


def reward_rise(groups, churn, cap=None):
    """`rewardRise`: the bands, the proposer credit and the whistleblower term."""
    _, _, p = parts(groups, churn, cap)
    return p["bands"] + p["proposer"] + p["whistleblower"]


def due(depth, caps, churn, reward, carry=0, landed=0):
    """`pinDueCoeff d · min (caps, pinDueReachOf carry churn ends (ends · reward) landed)`."""
    ends = 2 * depth - 3
    return COEF_DUE[depth] * min(caps, 2 * carry + ends * churn + ends * reward + landed)


def trace():
    """The 8-key trace on the light-orbit seat: cap form, min form on both churn caps, no term."""
    groups, churn = PA.free_seat_layout(32, 1)
    reward = reward_rise(groups, churn)
    envelope = 5 * 8 * (1984 * GWEI + INC - 1)
    separator = 6 * 8 * 2048 * GWEI
    caps = 8 * 8192 * GWEI
    out = [
        "## The 8-key partial-due trace on the light-orbit free seat",
        "",
        f"Reward rise per end: {eth(reward)} ETH. carry = 0, landed = 0.",
        "",
        "| d | Share | Cap form | Min form, mainnet (256 ETH) | Min form, minimal cap (128 ETH) |"
        " No due term (task 333) |",
        "|---:|---|---:|---:|---:|---:|",
    ]
    for d in (4, 3, 2):
        for share in (P80, P90):
            base = steady(groups, churn, d, share) - envelope - separator
            cells = [eth(base - COEF_DUE[d] * caps)]
            cells += [eth(base - due(d, caps, CHURN[k], reward)) for k in ("mainnet", "minimal")]
            cells.append(eth(base))
            out.append(f"| {d} | {int(share * 100)}% | " + " | ".join(cells) + " |")
    return out


def queue():
    """Task 322's five-epoch windows at slot 15,856,211, at d4 with the separator, zero reward."""
    archive = HERE / "validators.json.gz"
    if not archive.exists():
        return ["## The measured queue", "", "Skipped: `validators.json.gz` is not present."]
    partials = json.loads((QUEUE / "fresh-partials.json").read_text())["data"]
    wanted = {int(p["validator_index"]) for p in partials}
    record = re.compile(r'\{"index":"(\d+)",.*?"withdrawable_epoch":"\d+"\}\}', re.S)
    keys, tail = {}, ""
    with gzip.open(archive, "rt") as f:
        while chunk := f.read(1 << 24):
            buf, end = tail + chunk, 0
            for m in record.finditer(buf):
                end = m.end()
                if int(m.group(1)) in wanted:
                    keys[int(m.group(1))] = json.loads(m.group(0))
            tail = buf[end:]
    by_epoch = {}
    for w in partials:
        by_epoch.setdefault(int(w["withdrawable_epoch"]), []).append(
            (int(w["validator_index"]), int(w["amount"]))
        )
    seat = [group(6143, 160), group(1, 8192), group(N - 6144, 32)]
    reference = steady(seat, 128 * GWEI, 4, P80, cap=0)
    reward = reward_rise(seat, 128 * GWEI, cap=0)
    rows = list(csv.DictReader(open(QUEUE / "queue-five-epoch-windows.csv")))
    fails = {"no due term": 0, "cap form": 0, "min form": 0}
    for row in rows:
        start, amounts = int(row["first"]), {}
        for e in range(start, start + 5):
            for i, a in by_epoch.get(e, []):
                amounts[i] = amounts.get(i, 0) + a
        caps = exposure = effs = 0
        for i, a in amounts.items():
            v = keys[i]["validator"]
            eff, act = int(v["effective_balance"]), int(keys[i]["balance"])
            stored = int.from_bytes(bytes.fromhex(v["withdrawal_credentials"][2:])[1:3], "little")
            cap = stored * INC if 2048 * GWEI <= stored * INC <= 8192 * GWEI else 2048 * GWEI
            caps, effs = caps + cap, effs + eff
            exposure += a + max(0, eff - act) + INC - 1
        assert 5 * exposure == int(row["bridge_gwei"]), start
        base = 5 * exposure + 6 * effs
        charges = {
            "no due term": base,
            "cap form": base + 9 * caps,
            "min form": base + (due(4, caps, CHURN["mainnet"], reward) if amounts else 0),
        }
        for name, charge in charges.items():
            fails[name] += reference - charge < 0
    out = [
        "## The measured queue at mainnet slot 15,856,211",
        "",
        f"Zero whistleblower reward, reference {eth(reference)} ETH, bridge and separator charged,"
        f" carry = 0, landed = 0. {len(rows)} five-epoch windows.",
        "",
        "| Due term | Windows that fail |",
        "|---|---:|",
    ]
    for name, n in fails.items():
        out.append(f"| {name} | {n} = {100 * n / len(rows):.3f}% |")
    return out


if __name__ == "__main__":
    head = [
        "# The partial-due term by reach (pq-orbit-swarm task 332)",
        "",
        "Output of `reach.py`. ETH, exact to the Gwei.",
        "",
    ]
    print("\n".join(head + trace() + [""] + queue()))
