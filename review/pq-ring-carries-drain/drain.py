"""Price pq-orbit-swarm task 339's drain horizon from task 322's measured mainnet state.

`python3 drain.py validators.json.gz fin-pending_consolidations.json > drain.md` writes the output.

It reads the validator registry at mainnet slot 15,856,211 (epoch 495,506): the task 322 asset
https://github.com/skylenet/EthLib/releases/download/task322-provenance-15856211/validators.json.gz
(decompressed SHA-256 f969023a...ce4b).
It reads the pending consolidations of the finalized state at slot 15,857,088 to tell consolidation
sources from exits.
Integer Gwei throughout. A measured, provider-served state, not a PQ run.
"""
import gzip, json, re, sys
from collections import Counter

FAR = 2**64 - 1
GWEI = 10**9
EPOCH = 495_506
LOOKAHEAD = 4  # MAX_SEED_LOOKAHEAD, mainnet
INC = GWEI
PIN_CORE_TOTAL = (6144 + 2048) * 8192 * GWEI  # pinCoreTotal, mainnet config
MIN_CHURN = 128 * GWEI  # MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
Q_EXIT = 2**15  # CHURN_LIMIT_QUOTIENT_GLOAS
Q_CONS = 2**16  # CONSOLIDATION_CHURN_LIMIT_QUOTIENT
Q_ELECTRA = 2**16  # CHURN_LIMIT_QUOTIENT
CAP_ELECTRA = 256 * GWEI  # MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT


def rnd(x):
    return x - x % INC


def exit_churn(total):
    return rnd(max(MIN_CHURN, total // Q_EXIT))


def cons_churn(total):
    return rnd(total // Q_CONS)


def electra_churns(total):
    balance = rnd(max(MIN_CHURN, total // Q_ELECTRA))
    ae = min(CAP_ELECTRA, balance)
    return ae, balance - ae


def eth(g):
    return f"{g / GWEI:,.3f}"


archive, consolidations = sys.argv[1], sys.argv[2]
sources = {int(c["source_index"]) for c in json.load(open(consolidations))["data"]}
record = re.compile(r'\{"index":"(\d+)",.*?"withdrawable_epoch":"\d+"\}\}', re.S)
total, exits, cons_exits = 0, Counter(), Counter()
tail = ""
with gzip.open(archive, "rt") as f:
    while chunk := f.read(1 << 24):
        buf, end = tail + chunk, 0
        for m in record.finditer(buf):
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

opens = EPOCH + 1 + LOOKAHEAD
print(f"epoch {EPOCH:,}; a booking at this epoch opens at {opens:,}")
print(f"total active balance {eth(total)} ETH; pinCoreTotal {eth(PIN_CORE_TOTAL)} ETH")
for name, book, churn, pin in (
    ("exit", exits, exit_churn, exit_churn(PIN_CORE_TOTAL)),
    ("consolidation", cons_exits, cons_churn, cons_churn(PIN_CORE_TOTAL)),
):
    last = max(book) if book else EPOCH
    queued = sum(book.values())
    print(f"\n{name} queue: last assigned epoch {last:,}, {len(book)} epochs, {eth(queued)} ETH queued")
    print(f"  drain horizon past this epoch: {max(0, last - EPOCH):,} epochs;"
          f" splits from epoch {max(EPOCH, last - LOOKAHEAD):,} on book past it")
    print(f"  churn at the measured total (Gloas rule): {eth(churn(total))} ETH;"
          f" at pinCoreTotal: {eth(pin)} ETH")
ae, c = electra_churns(total)
print(f"\nElectra churns at the measured total: activation-exit {eth(ae)} ETH, consolidation {eth(c)} ETH")
print(f"total at which the Gloas exit churn exceeds 2,048 ETH: above {eth((2048 * GWEI + INC) * Q_EXIT)} ETH")
