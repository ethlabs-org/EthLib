"""Price the payment envelope's bridge change and report the reserve split's branch weights."""

# `python3 matrix.py > matrix.md` writes the committed output.
# On the capped ring of PQ draft c49bb00df, at the sizes of PQ draft fb56b74f1:
# `PIN_CAP=2048 PIN_CORE=7168 PIN_ORBIT=1024 python3 matrix.py > matrix_electra.md`.

import importlib.util
from itertools import product
from pathlib import Path


def baseline():
    """Load the landed PR 77 row inputs and arithmetic."""
    path = Path(__file__).parents[1] / "pq-ring-fcr-p-allowance" / "pin_allowance.py"
    spec = importlib.util.spec_from_file_location("landed", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def gain_loss(model, groups, churn, joining):
    """Split the landed row formula, checked against its unchanged total."""
    total = sum(g["n"] * g["eff"] for g in groups)
    rate = model.per_increment(total)
    crossing = credit_max = falls = proposer = 0
    for g in groups:
        base = g["eff"] // model.INC * rate
        credit = base * g["scale"] * 56 // 64
        credit_max = max(credit_max, credit)
        if g["eff"] < g["cap"]:
            top = g["act"] + credit
            if g["eff"] + model.UPWARD_BAND < top:
                crossing += g["n"] * (top - g["eff"])
        elif model.UPWARD_BAND < credit:
            crossing += g["n"] * credit
        penalty = base * g["scale"] + g["eff"] // 16777216
        low = max(0, min(g["act"], g["eff"]) - penalty)
        if low + model.DOWNWARD_BAND < g["eff"]:
            falls += g["n"] * (g["eff"] - low + low % model.INC)
        proposer += g["n"] * base * g["att"]
    gain = joining + 624 * model.UPWARD_BAND + 576 * credit_max + crossing
    gain += churn + proposer + total // 4096
    loss = falls + 32 * (model.INC + 2 * model.DOWNWARD_BAND)
    loss += min(proposer, 8 * (model.CAP - 32) * model.GWEI)
    assert 2 * gain + 3 * loss == model.quorum_reserve(groups, churn, joining)
    return gain, loss


def check_weights():
    """Enumerate membership bits, without claiming a run-level drift producer."""
    coefficients = []
    for prev, cur, nxt, voter, old_b, cur_b, outside in product((0, 1), repeat=7):
        if voter > cur or outside > max(old_b, cur_b) or voter * outside:
            continue
        turnover = 3 * prev * (1 - cur) + 2 * cur * (1 - nxt) + nxt * (1 - cur)
        coefficients.append((3 * voter - cur - turnover, 3 * outside - 2 * cur_b))
    assert min(a for a, _ in coefficients) == -4
    assert max(a for a, _ in coefficients) == 2
    assert min(b for _, b in coefficients) == -2
    assert max(b for _, b in coefficients) == 3


def main():
    """Write every original row, both depths and shares, with signs in the margins."""
    model = baseline()
    model.require("matrix.py", [{}, model.CAPPED_ENV], [()])
    check_weights()
    bridge_before = 3 * 8 * 1984 * model.GWEI
    bridge_after = 5 * 8 * (1984 * model.GWEI + model.INC - 1)
    assert bridge_after - bridge_before == 31784 * model.GWEI - 40
    print("# Bridge allowance before and after\n")
    print("Baseline: EthLib PR 77 at 617e1012e53fe9b9484e8336f3c5c8a45eed3876.")
    print("Before/after changes only the bridge charge. Production branch weights are unchanged.")
    print(
        "Projected weights report the reserve split's separate "
        "A: 2 gain + 4 loss; B: 3 gain + 2 loss."
    )
    print("At depth 4 the maximum end counts are A=2, B=3; at depth 2 they are A=0, B=1.")
    print("The projected depth-4 total is 13 gain + 14 loss.")
    print("The projected depth-2 total is 3 gain + 2 loss.")
    print(
        "The projection fixes the original inputs, "
        "without the reserve split's orbit/pending changes."
    )
    print("Amounts are ETH, exact to the Gwei. Positive margins mean arithmetic confirmation only.")
    print("No due payments, above-band deficits or cohort members occur in the steady inputs.")
    print("Trace rows add eight 1984 ETH partials and zero deficits, not a priced reached state.")
    print("Rounding costs 39.999999960 ETH, once per key, on top of the coefficient change.")
    print("Reserve cutoff: E. Bridge and separator cutoff: E+1. Trace entries are due at E.")
    print("The separator is unchanged at 98304 ETH. Neither depth-2 charge is removed here.")
    # The committed 8,192 ETH output is at the former sizes, 6,144 and 2,048.
    historical = (model.CAP, model.CORE, model.SEATS) == (8192, 6144, 2048)
    if historical:
        print("The 512-compounding reserve remains a lower bound; all its margins are negative.\n")
    else:
        print("The 512-compounding reserve remains a lower bound.")
        print("So a positive margin on its rows is not a confirmation.\n")
    print(
        "| Row | Depth | Before 80% | After 80% | Before 90% | After 90% |"
        " Projected 80% | Projected 90% |"
    )
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    # The signs of the before/after cells, by row label, for the capped summary.
    signs = {}
    for (name, groups, churn, joining, core, turnover), landed in zip(
        model.ROWS, model.EXPECTED, strict=True
    ):
        gain, loss = gain_loss(model, groups, churn, joining)
        # The landed totals are at the 8,192 ETH cap; `PIN_CAP` reprices them.
        expected = model.quorum_reserve(groups, churn, joining)
        assert not historical or expected == landed
        for trace in (False, True):
            for depth in (4, 2):
                before = model.allowance(expected, depth, trace)
                after = before + (bridge_after - bridge_before if trace else 0)
                end_a, end_b = depth - 2, depth - 1
                projected = end_a * (2 * gain + 4 * loss) + end_b * (3 * gain + 2 * loss)
                own = expected
                if trace:
                    overlay_loss = 8 * (64 if depth == 4 else 2048) * model.GWEI
                    own += 3 * overlay_loss
                    projected += (4 * end_a + 2 * end_b) * overlay_loss
                projected = max(own, projected)
                if trace:
                    projected += bridge_after + 6 * 8 * 2048 * model.GWEI
                fixed = (model.core_charge(depth) + turnover) * model.GWEI
                margins = {p: (3 * p - 20) * core * model.GWEI // 10 - fixed for p in (8, 9)}
                values = [
                    margins[8] - before,
                    margins[8] - after,
                    margins[9] - before,
                    margins[9] - after,
                    margins[8] - projected,
                    margins[9] - projected,
                ]
                label = name + (" + trace" if trace else "")
                print(f"| {label} | {depth} | " + " | ".join(map(model.eth, values)) + " |")
                for share, cell in (
                    (80, values[0]),
                    (80, values[1]),
                    (90, values[2]),
                    (90, values[3]),
                ):
                    signs.setdefault(label, set()).add((depth, share, cell > 0))
    if historical:
        print(
            "\nIn the before/after columns, threshold confirms in all cells; free seat confirms"
            " except"
        )
        print(
            "the trace at 80% at both depths."
            " Quiet, 512 compounding and heavy orbits never confirm."
        )
        print("Signs are unchanged. Non-partial repricing remains OPEN in BridgeFits.")
    else:
        # The summary at another cap is read from the cells above.
        print("\nIn the before/after columns, by row:")
        for label, cells in signs.items():
            passing = sorted({(d, p) for d, p, ok in cells if ok}, key=lambda c: (-c[0], c[1]))
            failing = sorted({(d, p) for d, p, ok in cells if not ok}, key=lambda c: (-c[0], c[1]))
            if not failing:
                verdict = "confirms in every cell"
            elif not passing:
                verdict = "confirms in no cell"
            else:
                verdict = "confirms at " + ", ".join(f"d{d} / {p}%" for d, p in passing)
            if label.startswith("512 compounding") and passing:
                cells = ", ".join(f"d{d} / {p}%" for d, p in passing)
                verdict = f"positive at {cells}; not a confirmation, its reserve is a lower bound"
            print(f"- {label}: {verdict}.")
        print("Non-partial repricing remains OPEN in BridgeFits.")
    print("These five registries do not establish a free-seat claim at mainnet registry size.")
    print("The reserve split's composition/activation analysis qualifies that claim separately.")


if __name__ == "__main__":
    main()
