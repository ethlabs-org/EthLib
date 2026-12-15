"""Price pq-orbit-swarm task 339's drain horizon from task 322's measured mainnet state."""

# Run `python3 drain.py validators.json.gz fin-pending_consolidations.json > drain.md`.
# That writes the committed output, at the former sizes and cap: 6,144, 2,048 and 8,192 ETH.
# With the same arguments, `PIN_CAP=2048 PIN_CORE=7168 PIN_ORBIT=1024` writes `drain_electra.md`.
# Those set `pinCoreTotal`, and so its churns, at the current sizes and the 2,048 ETH cap.
# It reads the validator registry at mainnet slot 15,856,211 (epoch 495,506).
# That registry is the task 322 asset
# https://github.com/skylenet/EthLib/releases/download/task322-provenance-15856211/validators.json.gz
# (decompressed SHA-256 f969023a...ce4b).
# It reads the pending consolidations of the finalized state at slot 15,857,088.
# They tell consolidation sources from exits.
# Every amount is an integer in Gwei.
# The state is a measured, provider-served state, not a PQ run.
# The tails are inferred from exit epochs, not read from the queue epoch fields.
# The churns are rates at the measured total.
# Neither measures an inherited carry.

import gzip
import json
import os
import re
import sys
from collections import Counter

FAR = 2**64 - 1
GWEI = 10**9
EPOCH = 495_506
LOOKAHEAD = 4  # MAX_SEED_LOOKAHEAD, mainnet
INC = GWEI
# `pinCoreTotal` on mainnet: every seat of the core and the orbit at the cap.
# It takes exactly the two input files, and no `PIN_` variable or exactly the capped set.
# It refuses everything else.
PINS = {name: value for name, value in os.environ.items() if name.startswith("PIN_")}
CAPPED = {"PIN_CAP": "2048", "PIN_CORE": "7168", "PIN_ORBIT": "1024"}
if PINS not in ({}, CAPPED) or len(sys.argv) != 3:
    sys.exit(
        "drain.py takes the two input files, and no PIN_ variable"
        " or exactly PIN_CAP=2048 PIN_CORE=7168 PIN_ORBIT=1024"
    )
CORE = int(PINS.get("PIN_CORE", 6144))
SEATS = int(PINS.get("PIN_ORBIT", 2048))
CAP = int(PINS.get("PIN_CAP", 8192))
PIN_CORE_TOTAL = (CORE + SEATS) * CAP * GWEI
MIN_CHURN = 128 * GWEI  # MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
Q_EXIT = 2**15  # CHURN_LIMIT_QUOTIENT_GLOAS
Q_CONS = 2**16  # CONSOLIDATION_CHURN_LIMIT_QUOTIENT
Q_ELECTRA = 2**16  # CHURN_LIMIT_QUOTIENT
CAP_ELECTRA = 256 * GWEI  # MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
RECORD = re.compile(r'\{"index":"(\d+)",.*?"withdrawable_epoch":"\d+"\}\}', re.S)


def rnd(x):
    """Round down to an increment."""
    return x - x % INC


def exit_churn(total):
    """Return the Gloas exit churn, `get_exit_churn_limit` (EIP-8061), with no cap."""
    return rnd(max(MIN_CHURN, total // Q_EXIT))


def cons_churn(total):
    """Return the Gloas consolidation churn, `get_consolidation_churn_limit`, with no cap."""
    return rnd(total // Q_CONS)


def electra_churns(total):
    """Return the Electra activation-exit churn, capped at 256 ETH, and the consolidation rest."""
    balance = rnd(max(MIN_CHURN, total // Q_ELECTRA))
    ae = min(CAP_ELECTRA, balance)
    return ae, balance - ae


def eth(g):
    """Print Gwei as ETH."""
    return f"{g / GWEI:,.3f}"


def read(archive, sources):
    """Return the active total and the queued exits and consolidations by exit epoch."""
    total, exits, cons_exits, tail = 0, Counter(), Counter(), ""
    with gzip.open(archive, "rt") as f:
        while chunk := f.read(1 << 24):
            buf, end = tail + chunk, 0
            for m in RECORD.finditer(buf):
                end = m.end()
                r = json.loads(m.group(0))
                v = r["validator"]
                act, ex = int(v["activation_epoch"]), int(v["exit_epoch"])
                eff = int(v["effective_balance"])
                if act <= EPOCH < ex:
                    total += eff
                if ex != FAR and ex > EPOCH:
                    (cons_exits if int(r["index"]) in sources else exits)[ex] += eff
            tail = buf[end:]
    return total, exits, cons_exits


def main():
    """Print the horizon of each queue and its churns."""
    archive, consolidations = sys.argv[1], sys.argv[2]
    with open(consolidations) as f:
        sources = {int(c["source_index"]) for c in json.load(f)["data"]}
    total, exits, cons_exits = read(archive, sources)
    print(f"epoch {EPOCH:,}; a booking at this epoch opens at {EPOCH + 1 + LOOKAHEAD:,}")
    print(f"total active balance {eth(total)} ETH; pinCoreTotal {eth(PIN_CORE_TOTAL)} ETH")
    queues = (
        ("exit", exits, exit_churn),
        ("consolidation", cons_exits, cons_churn),
    )
    for name, book, churn in queues:
        last = max(book) if book else EPOCH
        queued = sum(book.values())
        print(f"\n{name} queue: last assigned epoch {last:,}, {len(book)} epochs,")
        print(f"  {eth(queued)} ETH queued")
        print(f"  observed assignment tail past this epoch: {max(0, last - EPOCH):,} epochs;")
        print(f"  opens > tail first holds {max(0, last - LOOKAHEAD - EPOCH):,} epochs ahead")
        print(f"  churn at the measured total (Gloas rule): {eth(churn(total))} ETH;")
        print(f"  at pinCoreTotal: {eth(churn(PIN_CORE_TOTAL))} ETH")
    ae, c = electra_churns(total)
    print(f"\nElectra churns at the measured total: activation-exit {eth(ae)} ETH,")
    print(f"  consolidation {eth(c)} ETH")
    # The smallest total whose exit churn exceeds that at `pinCoreTotal`.
    rate = exit_churn(PIN_CORE_TOTAL)
    above = (rate + INC) * Q_EXIT
    limit = f"{rate // GWEI:,}"
    print(f"total at which the Gloas exit churn exceeds {limit} ETH: from {eth(above)} ETH")


if __name__ == "__main__":
    main()
