# Izar known answers

The Izar specification has no released vectors yet, so its executable form wrote these cases.
`lake exe known-answers` runs them through EthLib's compiled specification, and exits 0 when every case agrees.

See [PQ-FORK](../../../PQ-FORK.md) for the implementation pin.
In the Lean code the fork tag of Izar is `.pq`.

## Izar cases at 8a27297a9

`minimal/izar/` and `mainnet/izar/` come from the merged Izar specification, ethlabs-org/consensus-specs `8a27297a9e99b469517fc63fbffb38b3704ee0e1`.
The exception is `minimal/izar/transition/`, which has its own pin below.
Every fork before Izar is at epoch 0 and Izar is at epoch 2, on the minimal preset.
The states come from `upgrade_to_izar` on 64 validators at slot 16.

### State transition

The cases under `fork/`, `epoch_processing/`, `sanity/` and the `pyspec_tests` of `operations/` have the layout of the reference tests.
Each holds `pre.ssz_snappy`, its input and, when the step succeeds, `post.ssz_snappy`.
`config.yaml` gives the values that replace those of the minimal configuration.
Most cases have a core of 40 and an orbit of 16, so that both leave validators out.
A case agrees when EthLib gives exactly the state after it, or fails where there is none.
The families do not compare the reason of a failure, which the format does not hold.

`fork/`, for the family `izar-fork`, upgrades a Heze state.
The cases cover registrations at and after the finalized slot, sweep thresholds and exits of unregistered validators.
They cover consolidations and each reason to refuse one, pending deposits, and builders with payments at and below the quorum.
They also cover the choice of the core and the orbit, and the churn queues.
Four cases mix all of these at random from a fixed seed.
`invalid_no_registration` has no validator left to propose, and is rejected.

`operations/`, for the family `izar-operations`, holds each request type of Izar: deposits, withdrawals, consolidations, builder deposits and builder exits.
Each has a request that changes the state and one ignored request for each check.
It also holds attestations of the core and of the orbit, proposer slashings and withdrawals.

`epoch_processing/`, for the family `izar-epoch-processing`, holds the steps of the epoch transition.
The cases of `attesting_set_update` include an entry budget at the cost of an entrant, and one below it.

`sanity/`, for the family `izar-slots-and-blocks`, runs whole transitions with every signature checked.
In `slots/core_and_orbit_change` a deposit takes a validator into the core, an exit takes one out of it, and each epoch has another orbit.
In `blocks/every_request_type` one block commits to two requests of each type, one valid and one ignored, and the next block carries them.
A rejected block has a `data.yaml` that says whether its processing fails even without the checks of its signature and state root, and the family compares that too.
Each `invalid_*_not_committed` block leaves out one request of one type, and is rejected.
The other blocks cover a parent before the fork, a builder's bid, the header, the VRF proof and the three limits on signatures.

### Duties and signatures

`signatures/`, for three `izar-*-signature` families, holds a state, a signed message and the verdict of its check.
`signing/`, for the family `izar-signing`, holds the object of each of six duties, the seed and the leaves of the test key, and the signature.
`block/leaf_outside_key` signs at leaf 1,024, which the key does not have.
The specification's test helper takes a leaf modulo the size of the key, so the script asks the library, which refuses that leaf.

`validator/block_attestations/`, for the family `izar-block-attestations`, holds calls of `compute_block_attestations`.
`data.yaml` gives the three limits of the call, whether the case lowered them, and whether signatures were checked.
A call that raises has `raises: true` and no attestations.
The single attestations are normally made on the anchor at slot 16, the first slot of epoch 2.
The proposer collects them on the anchor processed to a later slot.
That is the proposal state of the specification's test helper `get_proposal_state` (PR 6077).
The earlier cases vote at slots 16 to 23 and collect at slot 24, the first slot after all of them.
Slot 24 is in epoch 3, so their targets are its previous epoch and their source its previous justified checkpoint.
The orbit cases edit the attesting set of epoch 2, the epoch of the votes' slots.
Sixteen cases follow the tests of `test/izar/unittests/validator/test_validator.py`, one call each.
They include `attester_not_in_committee`, the outsider alone; the mixed `skip_attester_outside_committee` stays.
`previous_epoch_reads_previous_justified` sets the two justified checkpoints apart and holds one vote for each.

Two known answers start from Izar genesis and collect a vote of slot 0 at slot 1.
Both XMSS signatures verify.
The collector returns one attestation for `genesis_slot` (data index 0) and none for `genesis_slot_index_one` (data index 1).
The block in `sanity/blocks/pyspec_tests/genesis_slot_attestation` carries that same attestation and produces the expected state.

`ssz_static/`, for the family `izar-ssz-static`, holds an attestation, its indexed form and a slashing with their roots.

`mainnet/izar/weak_subjectivity/period/`, for the family `izar-ws-period`, holds states with a full core of 7,168 and a full orbit of 1,024.
`data.yaml` holds the period and the six values that it reads.

### Fork choice, slashings and gossip

These cases start from the anchor that the upgrade gives.

`fork_choice/on_block/izar_block` holds an anchor and one self-built block two epochs later.
The store of the specification takes the block, with `PTC_SIZE_IZAR` = 8 empty votes of each kind.
`data.yaml` gives the root of the block, the head after it, the root of its state and the Izar fork digest.
In `wrong_key` the registry gives the proposer the key of another validator, and in `wrong_message` the proposer signs under the domain of attesters.
The specification rejects both blocks at the signature.
The family `izar-on-block` runs the handlers.

`operations/attester_slashing/` holds five slashings of validator 5, for the family `izar-attester-slashing`.
`last_index` also names index 63, the last of the registry, and is accepted.
`index_past_registry` names index 64 instead, and the lookup of its key raises an `IndexError`.
`invalid_signature_before_index_past_registry` has an empty first signature too, so the attestation is invalid before that lookup.
`wrong_key` gives validator 5 the key of validator 6, and `wrong_message` changes the genesis validators root, so the signing domain differs.

`operations/execution_payload_envelope/` holds the envelope of that block, for the family `izar-envelope`.
`self_build` is accepted, and `wrong_message` is signed under the domain of proposers and rejected.

`gossip/attester_slashing/` tests the Izar topic at 95,499 and 95,500 ms, just before and at epoch 2 after the 500 ms gossip allowance.
On minimal the pause starts in the far future. At both times `izar-slashing-gossip` expects acceptance of the valid slashing and rejection of the one with 65 signatures.
The limit counts both lists of a slashing: 32 and 32 indices pass it, and 33 and 32 or 1 and 64 do not.

`gossip/beacon_block/` holds the block of `on_block`, and two with a slashing of 64 and 65 signatures, for the family `izar-block-gossip`.
Eight more follow the cases of `test_gossip_beacon_block.py` that PR 6076 adds.
A block with one attestation has one signature for each set bit, one fewer or one more.
A block with one slashing names two indices in each attestation.
It has one signature for each index, or one fewer or one more in attestation 1 or in attestation 2.
Seven blocks fail two checks, and each is rejected for the one that comes first.
The limit on signatures comes before a short attestation: a slashing of 65 signatures, or one attestation of 129 set bits and 128 signatures.
A short attestation comes before a short slashing.
Within one slashing, attestation 1 comes before attestation 2.
Across two slashings, attestation 2 of the first comes before attestation 1 of the second.
A short attestation, or a slashing of 65 signatures, comes before an unknown parent.

The family `izar-digest` decodes the block and its envelope under the Izar digest, as gossip and as response chunks, and reads each payload as Izar's type.

The signatures are those of py-lean-pq 0.26.0, the version that the specification pins at this commit.
The families check them with EthLib's XMSS verifier.
Each case also records the calls of `xmss_verify` that the specification made, in `xmss_verify.yaml`.
A line holds the SHA-256 of the public key, the 40-byte message and the signature, in this order, and the verdict.
For a rejected signature the families check with these that EthLib rejected the same call.

### How the cases were produced

Each expected value is what the executable specification returned or raised, and the scripts do not import EthLib.
Each script also asserts what its cases are for, such as whether a request is applied or ignored.
In a checkout of that commit, with `$ETHLIB` the root of an EthLib checkout and `$OUT` an empty directory:

```bash
make build
for script in izar_vectors izar_transition_vectors izar_duty_vectors; do
  uv run python "$ETHLIB/tests/consensus/pq/generator/$script.py" "$OUT"
done
```

Then copy `$OUT/minimal/izar` to `minimal/izar` and `$OUT/mainnet/izar` to `mainnet/izar`; two runs give the same bytes.

## Reference tests at df787fc2e

`pyspec/` holds files that the specification's own tests write, unchanged.
They come from the entry `ethereum/consensus-specs, Izar reference tests` of tests/sources.toml, at `df787fc2e6dd3d4d7ee11612c9204b76f5da542f`.
The layout is that of consensus-specs, `<preset>/<fork>/<runner>/<handler>/<suite>/<case>/`.
`lake exe known-answers` prints one family for each handler, and runs each case through EthLib's definitions.
A case agrees when EthLib gives what the files give, and rejects a step that has no state after it.

### A small set is here, and the full set is an archive

The specification's tests write 7,975 Izar cases on the minimal preset, and the tree holds 553 of them.
`lake exe known-answers` agreed with all 7,975 when it read the full set.

| Runner | Cases written | Cases here |
| --- | --- | --- |
| `epoch_processing` | 173 | 20 |
| `operations` | 406 | 93 |
| `rewards` | 46 | 4 |
| `fork` | 48 | 48 |
| `transition` | 32 | 32 |
| `sanity` | 84 | 13 |
| `finality` | 5 | 1 |
| `random` | 16 | 1 |
| `fork_choice` | 99 | 44 |
| `networking` | 267 | 148 |
| `fast_confirmation` | 196 | 19 |
| `ssz_static` | 6,603 | 130 |

`generator/izar_select.py` chose the cases.
They hold every handler, every outcome and reason of each gossip topic, and every limit of an SSZ list.
They also run each line, branch and raise site of the specification that any Izar case runs after its setup.
Every case of the changes after consensus-specs PR 6080 stays.

`generator/izar_reftests.py` regenerates the full set and packs it into one archive, with the same bytes on every run.
The archive is `izar-reftests-df787fc2e-minimal.tar.gz`, 131,219,425 bytes, with sha256
`ce6409b5cb17966eec4d46bf33562c6bfa5229935946c7b1f5473b9badf5aa76`.
It is not published, so no test fetches it yet.
To run it, unpack it into `$FULL` and run `lake exe known-answers . "$FULL/pyspec"`.

To rebuild the archive and the base of the selected tree, start in a clean consensus-specs checkout at `df787fc2e`.
Use absolute paths for the EthLib checkout (`$ETHLIB`) and two empty directories (`$OUT` and `$COVERAGE`).
The selector checks the files it finds against the archive, so give it a copy with the archive's post-state for the case below.

```bash
set -e
make build
pq="$ETHLIB/tests/consensus/pq"
generator="$pq/generator"
python3 "$generator/izar_reftests.py" . "$OUT" --coverage "$COVERAGE"
casepath=minimal/izar/fork/fork/pyspec_tests/fork_random_large_validator_set
cp -R "$pq/pyspec" "$OUT/selected"
cp "$OUT/tree/pyspec/$casepath/post.ssz_snappy" "$OUT/selected/$casepath/"
python3 "$generator/izar_select.py" "$OUT/tree" "$COVERAGE" "$OUT/selected"
```

### One case has the new minimal sizes

The minimal configuration has a core of 224 and an orbit of 32 since `f01f20046ebee9803b9bdbbdb79b3b323854a358`.
Most cases name their sizes in `config.yaml`, so they still run with 7,168 and 1,024.
The fork cases have no such file and take the sizes of `Config.minimal`.
Of the 48, only `fork_random_large_validator_set` has more candidates than a core holds.
Its `post.ssz_snappy` comes from `f01f20046`, and `pre.ssz_snappy` is the same at both commits.
The archive below `$FULL` still holds the older file, so that case disagrees there.

In the same shell, change to a separate consensus-specs checkout at `f01f20046ebee9803b9bdbbdb79b3b323854a358`.
Set `$NEW` to an empty absolute output directory.
The first run generates 46 fork cases.
The second generates the two Heze-to-Izar deactivation cases outside the Izar test directory.

```bash
uv sync --frozen --all-extras -p 3.14 -q
uv run --frozen python -m pysetup.generate_specs --all-forks
tests=tests/core/pyspec/eth_consensus_specs/test
PYTHONDONTWRITEBYTECODE=1 uv run --frozen pytest -p no:cacheprovider \
  --preset=minimal --fork=izar --reftests --reftests-output="$NEW/izar" \
  -n 8 -k 'fork_random or test_fork' "$tests/izar/fork"
PYTHONDONTWRITEBYTECODE=1 uv run --frozen pytest -p no:cacheprovider \
  --preset=minimal --fork=izar --reftests --reftests-output="$NEW/deactivation" \
  -n 4 -k after_fork_deactivate_validators "$tests/"
```

Check that the pre-state matches and copy only the new post-state into the selected tree.
Compare all 48 generated cases with that tree and check its files against the repository checksums.

```bash
cmp "$NEW/izar/$casepath/pre.ssz_snappy" "$OUT/selected/$casepath/pre.ssz_snappy"
post="$OUT/selected/$casepath/post.ssz_snappy"
cp "$NEW/izar/$casepath/post.ssz_snappy" "$post"
echo "2c59783b0331abee5a6e0085fc959a60b1fb175e2f28c4cd59605671697cddf5  $post" | sha256sum -c -
forkdir=${casepath%/*}
cp -R "$NEW/izar/$forkdir" "$NEW/forks"
cp -R "$NEW/deactivation/$forkdir"/after_fork_deactivate*heze_to_izar "$NEW/forks/"
diff -r "$NEW/forks" "$OUT/selected/$forkdir"
diff -r "$OUT/selected" "$pq/pyspec"
(cd "$pq" && sha256sum -c SHA256SUMS)
```

### What is in the tree besides

`izar/networking/*/unittests/` and `unittests/<preset>/izar/validator/block_attestations/` hold calls of PRs 6086 and 6087.
Those tests write no vectors, so `generator/izar_unittest_vectors.py` records the calls while they run.
Minimal has a case for each of the 21 tests, and mainnet for the 19 that run there.

The cases of `block_attestations` cover the collector `compute_block_attestations`.
`is_valid_single_attestation_for_block` has no function of its own in EthLib, so its verdict is read from the collector's result.
A case shows that the collector takes or leaves out a vote, and not which check left it out.
Nine tests on minimal and seven on mainnet then apply a block with the result, and `block.ssz_snappy` holds that block.
EthLib must accept its signature, apply it to the state of its slot, and reach the state root that the specification computed.
The slots before the block are not run again, since `pre.ssz_snappy` is the state after them.

`fulu/`, `gloas/` and `heze/` hold the EIP-8560 boundary of PRs 6081 and 6090, in gossip and in `on_block`.

`gloas/` and `heze/` also hold one case that EthLib wrote, under `fork_choice/on_attester_slashing/ethlib_tests/`.
`generator/fork_choice/on_attester_slashing.py` runs it through the specification at `df787fc2e`.
The case separates the state after the justified block from the state of the justified checkpoint.
A pending deposit registers validator 64 at the start of epoch 2, the justified epoch, whose first slot has no block.
So only the state of the checkpoint holds validator 64.
Before Izar `on_attester_slashing` reads the state after the block, and its lookup of validator 64 raises an `IndexError`.
Both signatures of that slashing verify in the state of the checkpoint, so a handler that reads it accepts the slashing.
The case then gives a slashing of the same form by validator 5, which both states hold, and the specification accepts it.

### Data column tests that write no file

`test/fulu/unittests/test_networking.py` asserts its results and writes no vectors.
Of its 25 tests, 21 run at Izar, and `scripts/KnownAnswers/FuluNetworking.lean` copies them under their names.
They cover the shape and the KZG proofs of a column sidecar, its subnet, and the custody requirement of a node with validators.
The family `izar-fulu-networking` runs them on both presets, so it counts 42 cases.
The expected values are the assertions of the tests.
The other four tests run only from Fulu up to Gloas: the limit on blobs and the three inclusion proofs.

`data_columns/<preset>/gossip_data_column_sidecar__valid/` holds the inputs, a case of the gossip tests, unchanged.
It has a sidecar of 15 cells, its block and a state.
The tests of the specification build a sidecar of two cells from a random block instead.
Each test here makes the same change to the sidecar, or sets the same balances in the state.
The minimal case is in the archive above.
The mainnet case comes from the same commit, where this command writes it:

```bash
make test reftests=true preset=mainnet k=gossip_data_column_sidecar__valid
```

### Other unit tests that write no file

`scripts/KnownAnswers/UnitTests.lean` copies the other unit tests that run at Izar and check a function of EthLib.
The family `izar-unit-tests` runs them under their names, 58 on minimal and 54 on mainnet.
The expected values are the assertions of the tests, and the constants are written out from the tests or the presets.

| Test file, under `test/` | Minimal | Mainnet |
| --- | --- | --- |
| `phase0/unittests/fork_choice/test_on_attestation.py` | 13 | 13 |
| `phase0/unittests/fork_choice/test_on_tick.py` | 2 | 2 |
| `phase0/unittests/validator/test_validator_unittest.py` | 12 | 12 |
| `phase0/unittests/test_p2p_time_helpers.py` | 2 | 2 |
| `fulu/unittests/das/test_das.py` | 6 | 6 |
| `fulu/unittests/test_custody.py` | 5 | 5 |
| `fulu/validator/test_compute_fork_digest.py` | 1 | 1 |
| `gloas/unittests/test_churn_limits.py` | 7 | 3 |
| `gloas/unittests/validator/test_prepare_execution_payload.py` | 5 | 5 |
| `gloas/unittests/validator/test_validator.py` | 5 | 5 |

`generator/izar_unittest_inputs.py` records the states, blocks and attestations that the tests build.
It also records two answers that the tests take from the specification.
They are whether `on_attestation` must fail, and the state root of `test_compute_new_state_root`.
`unittests/<preset>/izar/` holds them, without the genesis state that most tests start from.
That state is the one of `data_columns/<preset>/`.

Those two answers are independent of EthLib.
Most other tests relate two results of the specification, and their copies relate the same two results of EthLib.
That holds for the committees, the proposers, the matrix, the sidecars, the churn limits and the payload committees.
Such a test finds two answers that disagree, but not an error that both share.
At the scaled churn states, the test takes the period from the active stake and leaves out the entry churn of the core.
EthLib uses the core stake and that churn, so the copy shows only that both give the same number for this state.

These things differ from the tests:

- The tests of `test_das.py` draw random blobs, and one draws the cells it keeps; the copies use fixed ones.
- `check_if_validator_active` adds a validator with zero keys, which its result does not read.
- `compute_new_state_root` leaves its state as it was, which holds for every function here.
- `prepare_execution_payload__extend_payload_does_not_mutate_state` asserts the same, and nothing else.
  Its copy asserts that the payload builds on the block, which the test does not.
- The copies leave out assertions that only check the setup of a test.
- The specification runs the custody tests and four churn tests with every fork in the far future.
  The copies run them with every fork at epoch 0, like the others.

To record them again, in a checkout of `df787fc2e`, with `$PRESET` and an empty directory `$OUT`:

```bash
pq="$ETHLIB/tests/consensus/pq"
ETHLIB_GENESIS="$pq/data_columns/$PRESET/gossip_data_column_sidecar__valid/state.ssz_snappy" \
  ETHLIB_VECTORS="$OUT" PYTHONPATH="$pq/generator" \
  .venv/bin/pytest -p izar_unittest_inputs --preset="$PRESET" --fork=izar \
  tests/core/pyspec/eth_consensus_specs/test/{phase0/unittests/fork_choice,phase0/unittests/validator,gloas/unittests}
```

### What no case covers

- `genesis`, `light_client`, `merkle_proof` and `sync`: the specification writes no Izar case for them.
- The fork choice compliance tests: their generator has no Izar configuration.
- The mainnet preset, except for the unit tests above.
- Fork choice across the upgrade.
  PR 6085's unit tests build a store that holds Heze and Izar blocks, and EthLib's store holds one fork's blocks.

PRs 6070 and 6082 change only the compliance generator.
The `bls`, `kzg` and `shuffling` cases depend on no fork, and other directories of `tests/` hold them.

### Where the runner departs from the vector format

A gossip case can give a `finalized_checkpoint`.
The [format](https://github.com/ethereum/consensus-specs/blob/df787fc2e6dd3d4d7ee11612c9204b76f5da542f/tests/formats/networking/gossip_validation.md#L144-L146) puts it in the store and in every state.
At Izar the runner gives it only to the states of a later epoch than the checkpoint's.
An earlier state cannot hold it: the finality delay of its next epoch transition falls below zero.
Without this, 42 of the 49 `gossip_execution_payload_bid` cases disagree.

The specification's own [test helper](https://github.com/ethereum/consensus-specs/blob/df787fc2e6dd3d4d7ee11612c9204b76f5da542f/tests/core/pyspec/eth_consensus_specs/test/helpers/gloas/bid.py#L26-L45) sets it on the store and the head state, and on no other state.
So the format and the helper that writes the cases do not say the same.

The exports `gossip_validation` and the Beacon API publish export follow the format, at every fork.

### Izar's containers in the exports

The `ssz_static` cases call `containerOf`, which the SSZ and API exports use, at the `pq` fork.
At Izar it gives Izar's layouts of `Validator`, `Builder` and `SingleAttestation`.
Python callers can't ask those exports for Izar's containers yet.
Those exports reject the names `pq` and `izar`, since Izar is still a draft.

## Scenarios that EthLib adds at df787fc2e

`scenarios/` holds cases of rules that the specification's own tests leave out.
The test functions of `generator/scenarios/` run on the specification at `df787fc2e`.
They change no rule of it, and replace only what the specification leaves to the node: the request for data columns and the answer of the execution engine.
Signature verification is on in every case that has a signature, except in `proposer_head`, where `bls_setting: 2` marks placeholders that nothing checks.
Each expected value is an answer of the specification, or a verdict that a test states and the specification must give.
No script imports EthLib.
`scripts/KnownAnswers/Scenarios.lean` runs them in the family `izar-scenarios`.
The `checks` of a step are compared as in a reference test.

### Data columns before a payload

`fork_choice/payload_columns/`, for Gloas, Heze and Izar, tests `is_data_available` in `on_execution_payload_envelope`.
The specification leaves open how a node gets the columns, and by default its Python answers with no column.
The vectors of its own tests keep that default, so none of them reaches the check of a column.

Here the block has two blobs, and the node samples eight columns, which the custody functions select from one node ID.
A step gives the envelope, the indices to sample in `sampled` and the columns that the node holds in `columns`.
The request for the columns raises when one to sample is not held, as the specification asks.

| Case | The columns that the node holds | Verdict |
| --- | --- | --- |
| `every_sampled_column` | the eight that it samples | accepted |
| `one_column_missing` | seven of the eight, and another valid column | rejected |
| `one_wrong_proof` | the fourth has the first cell's proof for its second cell | rejected |
| `one_cell_short` | the fifth lacks the cell and the proof of the second blob | rejected |
| `one_column_of_another_block` | the first is a valid column of another block | rejected |
| `one_column_names_another_block` | the last has the right cells and names another block | accepted |
| `wrong_proof_outside_the_sample` | the eight, and a column outside the sample with a wrong proof | accepted |

A rejected envelope comes again with every column, and is then accepted, so nothing else rejected it.
After each step the head has the status empty or full.
`is_data_available` does not compare the block root of a column with the root that it asked for.
So `one_column_names_another_block` is accepted.
That says nothing of how a node asks its peers for columns, or of the gossip rules for them.

### Envelopes that a node backfills

`networking/backfilled_envelope/` tests the two checks that a node runs on an envelope from before its checkpoint.
No test of the specification calls either one.
`calls.yaml` lists the calls of a case, each with the files that it reads and its verdict in `valid`.

`envelope` holds calls of `verify_backfilled_execution_payload_envelope`.
One envelope agrees with its block and the block's child, and is accepted.
Each of the other eleven calls fails one condition.
These are the parent hash of the child, each of the nine fields that the envelope shares with its block, and the answer of the execution layer.
For the block hash of the bid, the child changes too, so that it still builds on the payload.
`requests_list.yaml` holds the list of requests that the specification gives the execution layer, and EthLib must give the same.

`signature` holds calls of `verify_backfilled_execution_payload_envelope_signature`, with a block and a state of one fork.
A proposer signs for its own payload, and a wrong key or a wrong domain is rejected.
A builder's signature is checked only when its deposit is from an epoch before the block's.
So a wrong signature is rejected for such a builder.
It is accepted for a builder from the epoch of the block, and for an index past the registry.

`signature_across_fork`, for Heze and Izar, has the fork at epoch 2 and a state at the first slot after it.
One block is in the last slot before the fork, and one in the first slot from it.
Heze checks the Gloas envelope under the version of Gloas, the fork of its block, so one signed under Heze's version is rejected.
Izar's state holds no BLS key, so this check passes each Heze envelope, also with a wrong signature.
The other check of a backfilled envelope does not depend on the signature.
Both forks check the envelope of the first slot from the fork.

### The node that a proposer builds on

`fork_choice/proposer_head/`, from Gloas, holds calls of `get_proposer_head`, one in each case.
The specification's own tests of it stop before Gloas, where the parent gets a payload status.

In the baseline the head is late and weak, one slot after a strong parent and one slot before the proposal.
The proposer then builds on the parent.
The other cases depart from it, and the test states which conditions of the function must fail.
A committee has 8 members, so the head stops being weak at two votes, and the parent is strong from 13 votes.
In the two `proposer_*_cutoff` cases the cutoff is 2,000 ms, past the 1,500 ms at which votes are due.

| Cases | Answer |
| --- | --- |
| `empty_parent`, `full_parent` | the parent, with the status that the head builds on |
| `proposal_starts_epoch`, `finalized_two_epochs_ago`, `proposer_at_cutoff` | the parent |
| `head_with_one_vote`, `parent_with_thirteen_votes`, `parent_votes_for_other_status` | the parent |
| `head_on_time`, `full_head_on_time` | the head, with the status that the call gives |
| `finalized_three_epochs_ago`, `proposer_after_cutoff` | the head |
| `empty_slot_before_head`, `empty_slot_after_head`, `head_with_better_justification` | the head |
| `head_with_two_votes`, `parent_with_twelve_votes`, `equivocating_voter` | the head |
| `boosted_head` | none: the call raises while the head has the proposer boost |

When the proposer of the head also proposed another block in its slot, only two conditions count after the boost has worn off.
The head must be weak, and in the slot before the proposal.

| Cases | Answer |
| --- | --- |
| `equivocation_on_time`, `equivocation_and_empty_slot_before_head`, `equivocation_and_weak_parent` | the parent |
| `equivocation_and_late_proposer`, `equivocation_and_old_finality` | the parent |
| `equivocation_with_better_justification` | the parent |
| `equivocation_with_two_votes`, `equivocation_and_empty_slot` | the head |
| `other_proposer_of_slot`, `proposer_of_two_slots` | the head: the two blocks differ in proposer or in slot |

Four more cases run only at Izar, with a core of 40 and an orbit of 16.
A voter of the core that equivocates counts for the head, so the answer is the head.
A voter of the orbit does not count, so the answer is the parent.
There 160% of a slot of the core is 8 votes, so the parent is not strong with 8 votes and is strong with 9.

### Deadlines of a slot

`fork_choice/deadlines/` holds each `get_*_due_ms` function and the cutoff of proposer reorgs, from Fulu to Izar on both presets.
A deadline that the specification does not define at a fork is left out, such as that of an aggregate at Izar.
Several duties share a deadline in the configurations of `configured`.
In `distinct` each constant has its own value, so a function that reads another duty's constant gives another number.
Some of these values round up to a millisecond and others round down.

### Signed proposer preferences

`fork_choice/signed_proposer_preferences/two_branches`, from Gloas, holds calls of `get_signed_proposer_preferences`.
The store has blocks at slots 5, 6 and 9, and a branch from slot 5 with a block at slot 7.
The five calls sign for slots of epochs 1 to 3, on both branches, and their dependent roots name four blocks.
In `versions_of_two_forks` the fork is at epoch 2, so a call for epoch 1 signs under the version of the fork before.
Its states have the layout of the later fork from genesis, which no real chain has.
The signed preferences must be the same, byte for byte, with a BLS key before Izar and an XMSS key from it.

### How the scenarios were produced

In a checkout of `df787fc2e`, with `$ETHLIB` the root of an EthLib checkout and `$OUT` an empty directory:

```bash
make build
tests=tests/core/pyspec/eth_consensus_specs/test
ln -s "$ETHLIB/tests/consensus/pq/generator/scenarios" "$tests/ethlib_scenarios"
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal \
  --reftests --reftests-output="$OUT" "$tests/ethlib_scenarios"
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=mainnet \
  --reftests --reftests-output="$OUT" "$tests/ethlib_scenarios/fork_choice/test_deadlines.py"
```

Then copy `$OUT/minimal` and `$OUT/mainnet` to `scenarios/`; two runs give the same bytes.

## VRF trees at df787fc2e

`general/izar/vrf/` holds answers of `compute_vrf_proof`, `compute_vrf_root` and `is_valid_vrf_proof`.
`generator/izar_vrf_vectors.py` calls them in ethereum/consensus-specs at `df787fc2e6dd3d4d7ee11612c9204b76f5da542f`.

A VRF tree has `2^32` leaves, so neither the specification nor EthLib can compute a whole one in a test.
The script therefore replaces `compute_vrf_node` from height 8 up.
There it returns a label in place of the node: the height and the index in 8 little-endian bytes each, then 24 zero bytes.
So a proof holds the secret and the 8 lowest siblings as the specification computes them.
Its 24 other entries say which node of the tree the specification asks for.

`proof/`, for the family `izar-vrf-proof`, holds a seed, a slot, that proof, the node over the slot at height 8 and the root.
The root is a label too: the node at height 32 and index 0.
The Lean test runner calls `computeVrfSecret` and `computeVrfNode` for the real entries and for the node at height 8.
The runner itself orders the entries, writes the labels for heights 8 to 31 and supplies the root label.
It does not call `computeVrfProof` or `computeVrfRoot`, which hash whole trees.
The theorems `computeVrfProof_zero`, `computeVrfNode_branch` and `computeVrfNode_root` cover their layout.
No case compares a real root, or a real node from height 9 up.

The slots are the first and the last of the tree, and slot `2^32`, past it.
Two more are the last slot of a batch of 1,024 secrets and the first slot of the next batch.
The two seeds are 32 zero bytes, and the bytes 0 to 31.

`verify/`, for the family `izar-vrf-verify`, holds a root, a slot, a proof of 33 entries and the verdict of the specification.
Each proof of `proof/` is valid under the root that it climbs to.
That root is neither the root label nor the real root of the seed's tree.
Slot `2^32` takes the path of slot 0.
The cases `invalid_*_slot_past_tree` present the proof and the root of slot 0 for it, so only the index in the leaf rejects them.

In a checkout of that commit, with `$ETHLIB` the root of an EthLib checkout and `$OUT` an empty directory:

```bash
make build
uv run python "$ETHLIB/tests/consensus/pq/generator/izar_vrf_vectors.py" "$OUT"
```

Then copy `$OUT/general/izar/vrf` to `general/izar/vrf`; two runs give the same bytes.

## XMSS cases of py-lean-pq 0.26.0

`general/izar/xmss/` comes from py-lean-pq 0.26.0, which is built from leanVM `5693a0f899bf77f02e59c567e88c8ac22302555a` (`bindings-v0.26.0`).
A public key is the public parameter and then the root, and the leaf index of a signature is big-endian.
The signed context is `leanXMSS:160-v1` and 3 zero bytes.
py-lean-pq 0.24.0b1 wrote the root first, a little-endian index and the context `leanXMSS:h32w4T160`, so neither version accepts the signatures of the other.

`verify/`, for the family `pq-xmss-verify`, holds a public key, a message, a signature and the verdict of the library.
The key covers the leaves 0 to 1,023.
The rejected cases change one part of the input, such as one bit, the order of the two halves of the key or the byte order of the leaf index.
Two of them have the all-zero public key.
The `reference` cases come from leanVM's `reference.hex`: they reach leaf `2^32 - 1` and have digit sums of 159 and 161.

`sign/`, for the family `pq-xmss-sign`, holds a seed, the leaves of its key, a leaf index, a message and the signature, or `raises: true` for a leaf outside the key.
`specification_known_answer` is the known answer of the leanXMSS specification for a key of four leaves, from leanVM's `spec.hex`.

leanVM distributes those two files under the MIT licence or the Apache licence 2.0.
With `$LEANVM` a checkout of that commit, `$ETHLIB` the root of an EthLib checkout and `$OUT` an empty directory:

```bash
uv run --no-project --with py-lean-pq==0.26.0 python \
  "$ETHLIB/tests/consensus/pq/generator/xmss_vectors.py" "$OUT" \
  "$LEANVM/crates/lean_xmss/tests/lean_xmss"
```

Then copy `$OUT/general/izar` to `general/izar`; two runs give the same bytes.

## Izar transitions at 6490624da

`minimal/izar/transition/core/` holds the outputs of two reference tests of consensus-specs PR 6080.
Upstream published no PR 6080 vectors.
They come from ethlabs-org/consensus-specs (Izar transitions) at `6490624dadf655cbf52ea87a17d33854e78152a8`, the merge of that PR.
These files are local outputs of the pinned upstream generator, not a release archive.
Between `8a27297a9` and `6490624da`, the tests and package version (1.7.2 to 1.7.3) changed.
The specification, presets and configurations did not.
Each case holds a Heze state at slot 0 with 64 registered validators, `blocks_0` to `blocks_9`, `meta.yaml` and the Izar state after them.
`blocks_0` to `blocks_6` are Heze blocks at slots 9 to 15, which carry the votes of slots 8 to 14.
`blocks_7` to `blocks_9` are Izar blocks at slots 16, 17 and 25, after the upgrade at epoch 2.
In `transition_slashing_of_pre_fork_voter` the block at slot 17 slashes validator 2, one of those voters.
In `transition_partial_withdrawal_of_pre_fork_voter` it builds on a full parent and pays validator 2's partial withdrawal.
The family `izar-transition` replays the ten blocks with every signature checked, across the upgrade, and compares the state after them.
The registrations are in the first Heze state, and the cases end at slot 25.
So they say nothing about the timing of registrations on chain, or about the mainnet preset.
The fixture author ran the following command at this pin and copied all 28 output files unchanged, including both manifests.

```bash
make test reftests=true preset=minimal k=pre_fork_voter
```

Then copy `reftests/minimal/izar/transition/core/pyspec_tests` to `minimal/izar/transition/core/pyspec_tests`.

## Heze registrations at 9950691c4

`minimal/heze/operations/` holds the reference tests of the two registration requests of Heze, which the upgrade to Izar reads.
They come from ethlabs-org/consensus-specs (Heze consolidation registrations) at `9950691c45feacf496351dd5f2710cb014d21669`.
The family `heze-operations` runs each request and compares the state after it.
The 55 Heze cases retain their original pin. The Izar replay checks them too.
In a checkout of `9950691c4`, after `make build`, in `tests/core/pyspec/eth_consensus_specs/test`:

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=heze \
  --reftests --reftests-output="$REF" \
  heze/block_processing/test_process_validator_pq_registration_request.py \
  heze/block_processing/test_process_builder_pq_registration_request.py
```

Of the builder tests, `records_slot`, `overwrite_updates_slot` and `resubmission_keeps_slot` are kept.
