# Seeded Izar cases replayed through EthLib

These scripts check EthLib's Izar model against the executable specification on cases that no fixed vector holds (pq-orbit-swarm task 591).
`generate.py` writes Izar cases with the specification from random seeds.
`Replay.lean` runs each case through EthLib, as `izarStep` of `scripts/KnownAnswers.lean` runs a fixed vector.
`replay.py` drives both and compares the results byte for byte.

## Pins

A run uses one pair of commits, and prints it on its first line and in its summary.

| EthLib | consensus-specs |
|---|---|
| `work/fradamt/izar-base` at `a0cca356238eb87fac42a815c1c7960aa27d92b3` | `8a27297a9e99b469517fc63fbffb38b3704ee0e1` |
| the base after the PR 6066 port, once confirmed on task 591 | `0df637d5fd58a87d6a21e6c99f728fdc09dc8667` |

`replay.py` refuses a run when the specification is at another commit, when the EthLib checkout differs from its pin in any file outside this directory, or when either has changes to tracked files.

## What a case covers

Each seed gives cases of four groups, all on the minimal preset with Izar at epoch 2, as in the fixed vectors.

- `fork/fork`: the upgrade from Heze.
  One case is `fork_random(seed)` of the fixed generator, and one is a registry that the swarm features build.
- `operations/<handler>`: one block operation on a seeded Izar state at slot 42.
  The handlers are the deposit, withdrawal, consolidation, builder deposit and builder exit requests, attestations, both slashings and withdrawals.
- `epoch_processing/<handler>`: one step of `process_epoch` at the last slot of epoch 4.
- `sanity/slots` and `sanity/blocks`: a run of 1 to 24 empty slots, and one or two signed blocks with every signature checked.

Voluntary exit requests and sweep-threshold requests are left out, since PR 6069 removed them from Izar.
Fast-confirmation reorg cases are left out too.

Each operation and each epoch step enters a seed with probability one half.
Each case then turns on each feature of swarm testing with probability one half:

- the orbit and the churn of the configuration;
- varied balances, sweep thresholds, registrations, credentials and late activations;
- slashed and exiting validators;
- pending deposits, partial withdrawals and consolidations;
- builders and their payments;
- participation, inactivity scores and a leak;
- a full or an empty parent;
- the requests of a block, its attestations, both slashings, a builder's bid and a broken check.

`case.json` records the seed and the features that are on, and a failing line prints them.

A case is rebuilt from its seed alone: the random source of a seed is `random.Random("izar-seeded-replay/<seed>")`.
The fixed vectors use the seeds 0 to 3, and `generate.py` refuses seeds below 4.

## Outcomes

Every expected value is what the specification returned or raised at the pinned commit; nothing in `generate.py` imports EthLib.
The specification rejects a step when it fails an assertion or an index, as in its own tests.
Any other exception of the specification is a generation failure, and the run fails.

`Replay.lean` writes `ethlib.txt` and, after a successful step, `ethlib.ssz`.
A case passes only when both sides accept with the same bytes of the whole state, or both reject.
For a rejected block both sides must also agree on whether its processing fails without the checks of its signature and state root.
A replay that cannot run a case, decode an input or read a configuration key writes `harness`, and the run fails.
So does a missing outcome, a timeout of the replay or its exit with an error.

The run stops at the first case that fails, prints its first differing field, its seed and its features, and keeps its inputs.
The summary counts accepted, accepted but unchanged, and rejected cases for each group and handler, and the share of rejected cases.
It fails when a group has no accepted case.

## Commands

Build the specification at its pin, and the modules that `Replay.lean` imports at the EthLib pin:

```bash
cd "$SPEC" && make build
cd "$ETHLIB" && LAKE_RESTORE_ARTIFACTS=true lake build --wfail \
  EthLib.Consensus.Exports.Transition EthLib.Consensus.Transition.Basic \
  EthLib.Consensus.Transition.Payload EthLib.Consensus.Transition.Requests \
  EthLib.Consensus.Transition.Withdrawals
```

The measured run uses the seeds 1000 to 1099:

```bash
cd "$SPEC" && uv run python "$ETHLIB/scripts/izar_seeded_replay/replay.py" \
  --seeds 1000-1099 --out "$OUT" \
  --expect-ethlib a0cca356238eb87fac42a815c1c7960aa27d92b3 \
  --expect-spec 8a27297a9e99b469517fc63fbffb38b3704ee0e1
```

`$OUT` must hold no cases yet.
`--timeout` bounds the replay in seconds, 4 hours by default.

The two negative controls must each end in `FAIL`.
They use seeds outside 1000 to 1099 and their own output directories, so they never touch the measured cases.

```bash
# One byte of the first state after a step changes, so its genesis_time differs.
uv run python "$ETHLIB/scripts/izar_seeded_replay/replay.py" --control spec-byte \
  --seeds 2000-2001 --out "$OUT_BYTE" --expect-ethlib ... --expect-spec ...
# A scratch copy of Replay.lean gives the core one seat more than the case sets.
uv run python "$ETHLIB/scripts/izar_seeded_replay/replay.py" --control wrong-rule \
  --seeds 2002-2005 --out "$OUT_RULE" --expect-ethlib ... --expect-spec ...
```

## Time

On one core the specification wrote the cases of 3 seeds in 26 seconds, about 15 minutes for 100 seeds.
The time of the replay for 100 seeds is not measured yet.
