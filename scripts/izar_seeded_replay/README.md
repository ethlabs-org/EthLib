# Seeded Izar cases replayed through EthLib

These scripts check EthLib's Izar model against the executable specification on cases that no fixed vector holds (pq-orbit-swarm task 591).
`generate.py` writes Izar cases with the specification from random seeds.
`Replay.lean` runs each case through EthLib, as `izarStep` of `scripts/KnownAnswers.lean` runs a fixed vector.
`replay.py` runs the whole sequence and compares the results byte for byte.

## Pins

A run uses one pair of commits, and prints it on its first line and in its summary.

| EthLib | consensus-specs |
|---|---|
| `work/fradamt/izar-base` at `a0cca356238eb87fac42a815c1c7960aa27d92b3` | `8a27297a9e99b469517fc63fbffb38b3704ee0e1` |
| the base after the PR 6066 port, once confirmed on task 591 | `0df637d5fd58a87d6a21e6c99f728fdc09dc8667` |

The EthLib checkout must be its pin plus the files of this directory, with no other change.
`replay.py` clones the specification into a new directory at its pin and builds it there.
So the generated modules that it imports come from that build, which the generator checks by their paths.
The manifest of the cases records their SHA-256, and the comparison checks it again.

## What a case covers

Each seed gives cases of four groups, all on the minimal preset with Izar at epoch 2, as in the fixed vectors.

- `fork/fork`: the upgrade from Heze.
  One case is `fork_random(seed)` of the fixed generator, and one is a registry that the swarm features build.
- `operations/<handler>`: one block operation on a seeded Izar state at slot 42, or 66 when the case has the leak.
  The handlers are the deposit, withdrawal, consolidation, builder deposit and builder exit requests, attestations, both slashings and withdrawals.
- `epoch_processing/<handler>`: one step of `process_epoch` at slot 39, the last of epoch 4, or slot 63 with the leak.
- `sanity/slots`: a run of 1 to 24 empty slots from slot 29, or 53 with the leak.
- `sanity/blocks`: one or two signed blocks after slot 42, or 66 with the leak, with every signature checked.

The leak of the fixed generator moves a state three epochs later, past its finality.
`case.json` records the slot that each case starts from.

Voluntary exit requests and sweep-threshold requests are left out, since PR 6069 removed them from Izar.
Fast-confirmation reorg cases are left out too.

Each operation and each epoch step enters a seed with probability one half, and every seed has at least one of each.
Each case then draws each feature that applies to it with probability one half:

- the orbit and the churn of the configuration;
- varied balances, sweep thresholds, registrations, credentials and late activations;
- slashed and exiting validators;
- pending deposits, partial withdrawals and consolidations;
- builders and their payments;
- participation, inactivity scores and a leak;
- a full or an empty parent;
- the requests of a block by type, its attestations, both slashings, a builder's bid and a broken check.

`case.json` records the features that were drawn and those that the case applied, which a failing line prints.
The registry of `fork_random` comes from that generator, so its case records no draws.
A case is rebuilt from its seed alone: the random source of a seed is `random.Random("izar-seeded-replay/<seed>")`.
The fixed vectors use the seeds 0 to 3, and `generate.py` refuses seeds below 4.

## Outcomes

Every expected value is what the specification returned or raised at the pinned commit; nothing in `generate.py` imports EthLib.
A rejection is a failed assertion or a bad index raised inside the specification's modules, as in its own tests.
`case.json` records where.
Any other exception, or one raised in the setup of a case, stops the generation and fails the run.

`Replay.lean` writes `ethlib.txt` and, after a successful step, `ethlib.ssz`.
`ethlib.txt` holds one complete record: `post`, `rejected` with its error code, or `harness` with a reason.
A rejected block also records whether its processing fails without the checks of its signature and state root.
An error that is not a rule of the specification counts as `harness`.
Such errors are an argument that does not read, a root with no value, or a missing rule.
So does an unknown group or handler, or a configuration value that is unknown or does not fit 64 bits.

A case passes only when both sides accept with the same bytes of the whole state, or both reject.
For a rejected block both sides must also agree on whether its processing fails without the checks.
A missing, empty, truncated or unknown record fails the case, and so does a `post` record without a state.

## Runs

The run stops at the first failure.
Generation stops at its first failure and prints the seed, the case and its features.
The replay runs one case at a time and compares it before it starts the next.
A failing line names the case and its first differing field, and the run prints the seed, configuration and features and keeps the inputs.

Before the replay `replay.py` checks the cases against the request and the manifest.
They must be those of exactly the requested seeds, each with the upgrade, an operation, an epoch step, a run of slots and blocks.
No other group or handler may appear, and no case may change after generation or have an outcome before the replay.

The summary counts accepted, accepted but unchanged, and rejected cases for each group and handler, and the share of rejected cases.
The measured run fails unless the upgrade, an operation, an epoch step, slots and blocks are each accepted at least once, and every handler appears.

## Command

It needs Python 3.12 or later, and `git`, `make`, `uv` and EthLib's Lean toolchain on the path.
It also needs network access to clone the specification.
It refuses `python -O`, which removes assertions.

```bash
python3 "$ETHLIB/scripts/izar_seeded_replay/replay.py" \
  --out "$WORK/cases" --spec-dir "$WORK/consensus-specs" \
  --expect-ethlib a0cca356238eb87fac42a815c1c7960aa27d92b3 \
  --expect-spec 8a27297a9e99b469517fc63fbffb38b3704ee0e1 \
  --time-limit 21600
```

`--out` and `--spec-dir` must be new directories.
The measured run uses exactly the seeds 1000 to 1099, and `replay.py` refuses any other range for it.
In order it clones the specification and builds it with `make build`, then builds the modules that `Replay.lean` imports with `LAKE_RESTORE_ARTIFACTS=true lake build --wfail`.
It then writes the cases, and replays and compares them through `lake env lean --run`.
`--time-limit` bounds the whole run in seconds, setup included, 6 hours by default.
The run fails when it runs out.

`--control spec-byte` and `--control wrong-rule` run the two negative controls.
Each takes `--seeds` outside 1000 to 1099 and its own new directories, and passes only when the intended case fails with the intended difference.
`spec-byte` changes the first byte of the first state after a step, so that case must fail at `state.genesis_time`.
`wrong-rule` gives the core one seat more than a case sets, in a scratch copy of `Replay.lean`.
Its first failure must be a state difference in a case that sets `CORE_SIZE`.
Their seeds are chosen when the controls are cleared on task 591.

## Time

The specification writes the cases of 100 seeds in about 15 minutes on one core.
The time of the replay is not measured yet; `--time-limit` bounds the run instead.
