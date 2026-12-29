# Seeded Izar cases replayed through EthLib

These scripts check EthLib's Izar model against the executable specification on cases that no fixed vector holds (pq-orbit-swarm task 591).
`generate.py` writes Izar cases with the specification from random seeds.
`Replay.lean` runs each case through EthLib, as `izarStep` of `scripts/KnownAnswers.lean` runs a fixed vector.
`replay.py` runs the whole sequence and compares the results byte for byte.

## Pins

A run uses one pair of commits, and prints it on its first line and in its summary.

**The pins are not set yet.**
The scripts follow the names of `work/fradamt/izar-base` at `72e7bba468deffe2abf644d1159fe837838001d5`.
The pair is set once the next base lands; it follows consensus-specs `6d0669e6a`.
Until then no pair is cleared for a run.
The source lines of `SITES` in `replay.py` and the parts of the generator that read the specification follow `8a27297a9e99b469517fc63fbffb38b3704ee0e1`.
They must be checked again against the specification of the pair once it is set.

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

Each operation and each epoch step is drawn into a seed with probability one half.
When a seed draws no operation, it takes one at random as a fallback, outside swarm testing, and the same holds for epoch steps.
So a handler enters a seed with probability 1/2 + 1/(n * 2^n) for n handlers, and `case.json` marks a fallback case.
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
A part of a block counts as applied only when a block that the replay runs carries it.
For requests, `case.json` also lists the types that the parent committed to.
The registry of `fork_random` comes from that generator, so its case records no draws.
A case is rebuilt from its seed alone: the random source of a seed is `random.Random("izar-seeded-replay/<seed>")`.
The fixed vectors use the seeds 0 to 3, and `generate.py` refuses seeds below 4.

## Outcomes

Every expected value is what the specification returned or raised at the pinned commit; nothing in `generate.py` imports EthLib.
A rejection is a failed assertion or a bad index, as in the specification's own tests.
An assertion must be raised in a module of the specification.
An index error must be raised there, or in its SSZ package under a frame of the specification.
`case.json` records the kind, function, line and source line of the rejection, and for a rejected block those of the run without its checks.
Any other exception, or one raised in the setup of a case, stops the generation and fails the run.

`Replay.lean` writes `ethlib.txt` and, after a successful step, `ethlib.ssz`.
`ethlib.txt` holds one complete record: `post`, `rejected` with the code and message of the error, or `harness` with a reason.
A rejected block also records whether, and why, its processing fails without the checks of its signature and state root.
An error that is not a rule of the specification counts as `harness`.
Such errors are an argument that does not read, a root with no value, or a missing rule.
So does an unknown group or handler, or a configuration value that is unknown or does not fit 64 bits.

A case passes only when both sides accept with the same bytes of the whole state, or both reject for matching reasons.
`SITES` in `replay.py` maps each rejection site of the specification that the generated cases can reach to the EthLib errors that answer it.
A site is the function and the source line of the raising statement in `izar/minimal.py` at the pin.
An error is a constructor of `TransitionError` or `AccessorError`.
For example, two equal proposer headers must give `sameHeaders`, and the empty draw of `compute_balance_weighted_selection` must give `noCandidates`.
An error that the site does not allow fails the case as a difference in the reason of a rejection.
A site or an error that the map does not know is an unclassified rejection pair, reported apart, with both reasons.
For a rejected block both sides must also agree on whether, and for a matching reason, its processing fails without the checks.
A missing, empty, truncated or unknown record fails the case.
So do an error code outside the rules and a `post` record without a state.

## Runs

The run stops at the first failure.
Generation stops at its first failure and prints the seed, the case and its features.
It writes each case as soon as it is made, so the cases before the failure stay, and `generation_failure.json` names the failing one.
The replay runs one case at a time and compares it before it starts the next.
It must acknowledge each case with one complete line, and after the last case it must end its output and exit with 0.
A failing line names the case and its first differing field, and the run prints the seed, configuration and features and keeps the inputs.

Before the replay `replay.py` checks the cases against the request and the manifest.
They must be those of exactly the requested seeds, and each `case.json` must name the seed, group and handler of its path.
Each seed must have exactly one of each upgrade case, and at least one operation and one epoch step.
It must also have exactly one run of slots and one of blocks.
No other group or handler may appear, and no case may change after generation or have an outcome before the replay.

The summary counts accepted, accepted but unchanged, and rejected cases for each group and handler, and the share of rejected cases.
The measured run also needs the upgrade, an operation, an epoch step, slots and blocks each accepted at least once, and every handler generated.
The exit code says which failure stopped the run:

- 0: every case agrees, with the coverage above;
- 1: a difference in state, acceptance or rejection reason, a harness error, a timeout or a setup failure;
- 2: every case agrees, but the coverage is missing, printed as `COVERAGE FAIL`;
- 3: an unclassified rejection pair, printed as `UNCLASSIFIED`, which may be a correct pair that the map lacks.

## Command

It needs Python 3.12 or later, and `git`, `make`, `uv` and EthLib's Lean toolchain on the path.
It also needs network access to clone the specification.
It refuses `python -O`, which removes assertions.

`$ETHLIB_PIN` and `$SPEC_PIN` are the pair of the pins above, once it is set.

```bash
python3 "$ETHLIB/scripts/izar_seeded_replay/replay.py" \
  --out "$WORK/cases" --spec-dir "$WORK/consensus-specs" \
  --expect-ethlib "$ETHLIB_PIN" --expect-spec "$SPEC_PIN" \
  --time-limit 21600
```

`--out` and `--spec-dir` must be new directories.
The measured run uses exactly the seeds 1005 to 1104, and `replay.py` refuses any other range for it.
Seeds 1000 to 1004 were generated on the specification's side before the hold, so they do not count.
Once the run starts the range is fixed, and a failing seed is reported, not replaced.
In order it clones the specification and builds it with `make build`, then builds the modules that `Replay.lean` imports with `LAKE_RESTORE_ARTIFACTS=true lake build --wfail`.
It then writes the cases, and replays and compares them through `lake env lean --run`.
`--time-limit` bounds the whole run in seconds, setup included, 6 hours by default.
`replay.py` runs the sequence as a worker in a process group of its own.
It stops every process of that group at the limit, on TERM, HUP or INT, and when the worker ends.
The worker stops 30 seconds before the limit, so that a timeout still names the case.
A process that leaves that group, such as one that starts its own session, is not covered, nor is a SIGKILL of `replay.py` itself.

For a hard outer limit that covers both, run the command inside a PID namespace under `timeout`:

```bash
timeout --signal=KILL 21660 unshare --user --map-current-user --pid --fork --kill-child -- \
  python3 "$ETHLIB/scripts/izar_seeded_replay/replay.py" ... --time-limit 21600
```

When `timeout` kills the namespace's first process, the kernel stops every process in the namespace.
The outer limit is a minute longer, so that `replay.py` reports its own timeout first.

`--control spec-byte` and `--control wrong-rule` run the two negative controls.
Each takes `--seeds` outside 1005 to 1104 and its own new directories.
It passes only when the run fails first at its known case with its known field.
`spec-byte` changes the first byte of the first state after a step, so that case must fail at `state.genesis_time`.
`wrong-rule` gives the core one seat more than a case sets, in a scratch copy of `Replay.lean`.
Its known case is the first accepted `fork_random` upgrade, which sets `CORE_SIZE`.
It must fail there in the attesting sets or in the PTC window drawn from them.
The proposer lookahead reads every candidate whatever the core, and the upgrade sets the core entry balance to 0.
A harness error, an unclassified pair or a failed difference program never passes a control.
After the known failure the runner must still end its output and exit with 0.
Their seeds are chosen when the controls are cleared on task 591.
No run may use the seeds that were generated before the hold: 1000 to 1004, 3000, 3001, 3003 and 3004.
`generate.py` refuses them too, before it creates any output.

## Time

The specification writes the cases of 100 seeds in about 15 minutes on one core.
The time of the replay is not measured yet; `--time-limit` bounds the run instead.
