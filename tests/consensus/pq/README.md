# PQ known answers

These cases pin rules of the PQ orbit specification (`pq-orbit`) that its released vectors do not cover yet.
`lake exe known-answers` runs them through EthLib's compiled specification, in the families `pq-xmss-verify`, `pq-attesting-set-update`, `pq-withdrawals`, `pq-merge`, `pq-reftests` and the three `pq-*-signature` families.

See [PQ-FORK](../../../PQ-FORK.md) for the implementation pin.
The fixture sources below record the commits used to generate the bytes.

## The cases

`general/pq/xmss/verify/` pins the reserved leaves of `xmss_verify`.
A leaf below `XMSS_RESERVED_LEAVES` = 2^15 = 32,768 signs only the messages of system contracts, so no signature at such a leaf is accepted.

- `verify_leaf_32256` and `verify_leaf_32767` hold valid signatures at reserved leaves, and the output is `false`.
- `verify_leaf_32768` holds a valid signature at the first leaf that is not reserved, and the output is `true`.
- `verify_leaf_32768_wrong_message` holds the same signature over another message, and the output is `false`, so at that leaf the signature still decides.

Each `data.yaml` holds a 36-byte `pubkey`, a 36-byte `message` and a 1894-byte `signature` in hex.
It also holds the boolean `output` of `xmss_verify`.
The leaf of a signature is its first four bytes, little-endian.

`minimal/pq/epoch_processing/attesting_set_update/` pins core entry in `update_core`.
The entry budget gains the effective balance of the core validators that left.
The cost of filling a freed core seat comes out of that budget.
During an inactivity leak it gains at most `MAX_EFFECTIVE_BALANCE_PQ` (56c37e91b).
Each case holds the PQ `BeaconState` of the minimal preset before and after `process_attesting_set_update`, in plain SSZ, as `pre.ssz` and `post.ssz`.
Its `config.yaml` lists the configuration values that differ from the minimal configuration: `CORE_SIZE = 48`, `ORBIT_SIZE = 0`, and `CONSOLIDATION_CHURN_LIMIT_QUOTIENT = 2^40`, so the core entry churn is 0.

- `seat_freed_by_exit_refills_with_equal_balance`: a 32 ETH core validator exits, and a 32 ETH candidate fills its seat, funded by what left.
- `larger_entrant_waits_for_excess_over_freed_seat`: a 32 ETH core validator exits, and the largest candidate holds `MAX_EFFECTIVE_BALANCE_PQ`; it waits, the seat stays empty, and `core_entry_balance` keeps 32 ETH.
- `seat_freed_during_leak_leak`: during an inactivity leak a core validator exits; no one enters, and `core_entry_balance` becomes its effective balance.
- `seat_freed_during_leak_after_leak`: the next update, once finality resumes, fills the seat from that budget, and `core_entry_balance` returns to 0.
- `leak_banks_at_most_max_effective_balance_leak`: during a leak two core validators of `MAX_EFFECTIVE_BALANCE_PQ` exit, and `core_entry_balance` becomes `MAX_EFFECTIVE_BALANCE_PQ`, not twice it.
- `leak_banks_at_most_max_effective_balance_after_leak`: once finality resumes, that budget fills one of the two seats, and `core_entry_balance` returns to 0.
- `leak_banks_at_most_max_effective_balance_later`: a later exit of a core validator of `MAX_EFFECTIVE_BALANCE_PQ` funds the other seat.

`minimal/pq/operations/withdrawals/` pins `process_withdrawals` for an exited builder whose queue is longer than one payload.
Each case `builder_withdrawable_with_long_queue_step_<k>` holds the PQ `BeaconState` of the minimal preset before and after the call `k`, in plain SSZ, as `pre.ssz` and `post.ssz`.
Over the three calls the builder is paid exactly its balance.

`minimal/pq/fork/merge_consolidation_registrations/` pins `merge_consolidation_registrations`, the consolidation merge that `upgrade_to_pq` runs first (spec `3d396fa7aa211340a13948141768e13859c0d17e`, `fork.md` :79–212).
The case `merge_retargets_pending_operations` holds the Heze `BeaconState` of the minimal preset before and after the merge, in plain SSZ, as `pre.ssz` and `post.ssz`.
Its Heze state has compounding credentials at one address, and these registrations:

- validator 1 holds a key and registers two consolidation entries, to 3 and then to 4, so the later entry replaces its target in place: 1 merges into 4, and 3 keeps its balance;
- validator 2 consolidates into 1, which is found as a qualifying target before any balance moves; 1 moves first, so it ends exited with 2's balance and an effective balance from it;
- validators 5 and 6 share a public key, and validator 7 names it, so 7 merges into 6, the last validator with the key;
- the pending consolidations into 1, 2 and 3 and the pending partial withdrawals of 1, 7 and 3 move to 4, 1 and 3, and to 4, 6 and 3.

`minimal/pq/signatures/<kind>/` pins the leanXMSS signature checks of the messages that moved to XMSS at PQ.
Each case holds the PQ `BeaconState` of the minimal preset in `pre.ssz`, the signed object in `signed_<kind>.ssz`, both in plain SSZ, and the verdict of the check as `output` in `data.yaml`.

- `execution_payload_envelope` pins `verify_execution_payload_envelope_signature`.
  A self-build is signed with the XMSS key of the proposer of the latest block, and `builder` with the XMSS key of builder 0.
  The cases signed at reserved leaf 32,767 or with the key of another validator give `false`.
  The envelope cases use spec `5e16bff5669d2a7f5118782ff291d9a867cdb801`, whose request container reserves position 8.

- `payload_attestation_message` pins the leanXMSS check of a PTC message in `on_payload_attestation_message`.
  The message of validator 0 is signed over its data under `DOMAIN_PTC_ATTESTER`, with the XMSS key of the validator.
  The cases signed at the reserved leaf 0, or with the key of validator 1, give `false`.

- `proposer_preferences` pins the leanXMSS check of the `proposer_preferences` gossip topic.
  The preferences of validator 0 are signed under `DOMAIN_PROPOSER_PREFERENCES` at the fork version of the proposal epoch, with the XMSS key of the validator.
  The cases signed at the reserved leaf 0, or with the key of validator 1, give `false`.
  The fork version comes from the schedule of the tests, which puts every fork at epoch 0.

`minimal/pq/<runner>/<handler>/pyspec_tests/` holds reference tests in `ssz_snappy` encoding.
The family `pq-reftests` runs them.
Each case holds `pre.ssz_snappy`, its input and, when the step succeeds, `post.ssz_snappy`; `config.yaml` gives the configuration of the test.

- `operations`: `consolidation_request/switch_from_compounding_is_ignored`.
  The request leaves the state unchanged when the validator already compounds.
- `operations`: `withdrawals/merged_target_swept_to_stored_cap`, `proposer_slashing/slash_proposer_outside_attesting_set` and `invalid_proposer_outside_attesting_set_unsigned_header`.
- `epoch_processing`: `proposer_lookahead/proposers_exclude_slashed`.
- `epoch_processing`: `attesting_set_update/leak_refills_emptied_core` exercises budgeted entry when a leak leaves the core empty.
- `epoch_processing`: `justification_and_finalization/orbit_target_votes_do_not_justify` and `core_justifies_without_orbit` distinguish core from full attesting set stake.
- `fork`: `fork/fork_restarts_exit_queue_carries_consolidation_queue` and `fork_post_upgrade_consolidation_not_swept_while_queued`, which pin the consolidation queue that the upgrade carries.
- `operations`: the empty-registry and reused-slot builder deposit cases pin the immediate exit.
- `operations`: the builder entry cases pin matching and conflicting bindings, name reuse and fresh keys, including the all-zero key.
- `epoch_processing`: `attesting_set_update/exiting_candidate_does_not_enter_core` leaves a free seat empty when the candidate exits.
- `epoch_processing`: `rewards_and_penalties/orbit_flag_deltas_scaled_inactivity_not` distinguishes the scaled flag deltas from the unscaled inactivity penalty.
- `epoch_processing`: `orbit_inactivity_penalty_not_scaled_in_leak` checks that an orbit member pays its inactivity penalty without the 8/3 flag penalty multiplier.
- `fork`: `fork_unregistered_exited_validator_keeps_exit` and `fork_orbits_drawn_per_epoch` pin the preserved exit and separate orbit draws.
- `epoch_processing`: the pending deposit top-up case pins the balance of an existing validator.
- `epoch_processing`: `tie_rotates_by_seed_within_budget` and `tie_without_budget_keeps_core` pin entry at equal balance.
- `fork`: `fork_rank_cut_with_ties` pins both upgrade cores to the seed of the upgrade epoch.
- `fork`: `fork_next_epoch_keeps_core_against_tied_activation` checks that an equal-balance validator activated next epoch cannot win a core seat on rank.
- `fork`: `fork_next_epoch_keeps_core_against_larger_activation` checks the same rule with a 64 ETH entrant and a 32 ETH incumbent.
- `operations`: `attestation/proposer_reward_is_eighth_of_attesters_base_reward` pins the proposer share for all three flags.
- `epoch_processing`: `rewards_and_penalties/full_participation_pays_flag_share_of_base_reward` pins the new flag weights.
- `epoch_processing`: `rewards_and_penalties/flag_rewards_weigh_previous_attesting_set` replaces a heavy orbit member with a light one and checks the previous-epoch denominator.
- `epoch_processing`: `effective_balance_updates/stored_cap_below_effective_balance` keeps an effective balance of 2,048 ETH when the credentials store 64 ETH.

The fork-choice tests of `fork_choice/test_upgrade.py` and the two unit tests of `unittests/test_fork_choice_upgrade.py` cross the upgrade or are unit tests, so they are not kept here.

## How the cases were produced

The tests in `generator/pq_vectors/` run on the executable PQ specification and write the cases.
Each test also asserts the claim of its cases, so a run that writes them has checked them.
The attesting set cases follow `test_seat_freed_by_exit_refills_with_equal_balance`, `test_larger_entrant_waits_for_excess_over_freed_seat`, `test_seat_freed_during_leak_refills_after_it` and `test_leak_banks_at_most_max_effective_balance` in `test/pq/epoch_processing/test_process_attesting_set_update.py`, and assert the same claims.
The first leak test gives two cases, the update during the leak and the one after it, and the second gives three.
The withdrawal cases follow `test_builder_withdrawable_with_queue_longer_than_a_payload_is_not_overpaid` in `test/pq/unittests/test_exited_builder_withdrawals.py`, one case per call.
The merge case is written by `test_merge_retargets_pending_operations` in `generator/pq_vectors/test_pq_merge_vectors.py`, which asserts each value listed above.

- Repository: [`ethlabs-org/consensus-specs`](https://github.com/ethlabs-org/consensus-specs)
- Branch: `pq-orbit`
- Generation commit: `0067c1d0b230c8ff7331807c8918615a0167fd30`
- leanXMSS: `py-lean-pq` `0.23.0b3`, a beta that uses pruned keys in these tests.

Unchanged fixtures keep their original source pins.
The original ring pin is `bc90a2e25df9ef8b4d6070fcd616b9c0fbad5590`.
The deposit reference tests use `06c2a06766dfbeb8e28bc5bbcb201c2906a32e56`.
The rank reference tests use `a8b0e5ed63eca81e03eada2e77130bee3a79f6e1`.
The wire layout fixtures use `a8195ff421d1863dfcca8119d5cde6001b366ace`.
The two `fork_next_epoch_keeps_core` cases and the payload attestation and proposer preferences pre-states use the generation commit above.
The three reward reference cases use `6a1619b433320f25002455f1b5e4faad15f01ecb`.
The stored cap reference case uses `30c8fc45edc4c9e07ed3471fb9f2935dfa9fb8e8`.
The inactivity leak case is the unmodified reference output at `a04235c400846a5032011160afabd641892332a3`.

The consolidation merge case uses `3d396fa7aa211340a13948141768e13859c0d17e`, and runs on the Heze phase: give that test `--fork=heze` in place of `--fork=pq`.

The builder entry, exiting candidate, orbit scaling and two added upgrade cases use `bda788d4083c74cf06d86acf4c46eed105f319e9`.
For orbit scaling, yield `pre` and `post` around the existing reward step without changing the assertions, then place the vector under `rewards_and_penalties`.
The plain SSZ generators run at that pin for the current state and envelope layouts.
Earlier reference states use their original values, re-encoded with an empty builder preregistration list.

In a checkout of that commit, link the generator in as a test package, build the specification and run the tests.
Below, `$ETHLIB` is the root of an EthLib checkout and `$OUT` an empty directory.

```bash
ln -s "$ETHLIB/tests/consensus/pq/generator/pq_vectors" \
  tests/core/pyspec/eth_consensus_specs/test/pq_vectors
make build
PQ_VECTORS_OUT="$OUT" PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider \
  --preset=minimal --fork=pq tests/core/pyspec/eth_consensus_specs/test/pq_vectors
```

Then copy the `general` and `minimal` directories of `$OUT` here; two runs give the same bytes.

The reference tests use the command below, with `make build` done at their recorded commit.
The builder and pending deposit cases are in the Gloas test directory and run with `--fork=pq`.

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" -k "<the case names>" \
  tests/core/pyspec/eth_consensus_specs/test/pq
```

Copy `$REF/minimal/pq/{operations,epoch_processing,fork}` under `minimal/pq/`.
The XMSS signatures come from the specification's own leanXMSS library, with the test key `privkeys[0]`.
The generator does not import EthLib.

## The request handler reference tests

`generator/request_vectors.py` writes the reference tests of the seven request handlers of PQ.
The handlers are `validator_preregistration_request`, `builder_preregistration_request`, `voluntary_exit_request`, `withdrawal_request`, `consolidation_request`, `builder_deposit_request` and `builder_exit_request`.
This directory does not hold the output of the script, and `lake exe known-answers` does not run these cases.

Each case is the output of one test that runs on the executable specification with `--reftests`.
It holds the state before the request in `pre.ssz_snappy`, the request in `<handler>.ssz_snappy` and the state after it in `post.ssz_snappy`.
It also holds the `config.yaml` and the `manifest.yaml` of the test.
A request that a handler refuses leaves the state unchanged, so every case has a post state.

- Repository: [`ethlabs-org/consensus-specs`](https://github.com/ethlabs-org/consensus-specs)
- Branch: `pq-orbit`
- Commit: `3d396fa7aa211340a13948141768e13859c0d17e`
- leanXMSS: `py-lean-pq` `0.23.0b3`

The script stops when the specification is at another commit.

The script runs the modules `test_process_<handler>.py` of every fork directory of the specification, at the PQ fork.
At this commit the specification has no such module for `builder_preregistration_request`.
Its tests of that step are in `test/pq/block_processing/test_process_builder_deposit_request.py`, and they yield no state.
So `generator/pq_request_vectors/block_processing/test_process_builder_preregistration_request.py` holds six tests of the step, which run inside the specification like its own tests.
Each one builds its state with the helpers of those tests, and calls `process_builder_preregistration_request` of the specification once.
It yields the state on both sides of the call.

| Handler | Minimal | Mainnet |
|---|---|---|
| `validator_preregistration_request` | 5 | 1 |
| `builder_preregistration_request` | 6 | 1 |
| `voluntary_exit_request` | 11 | 1 |
| `withdrawal_request` | 9 | 1 |
| `consolidation_request` | 10 | 1 |
| `builder_deposit_request` | 28 | 1 |
| `builder_exit_request` | 7 | 1 |
| Total | 76 | 7 |

The mainnet cases are a slice: for each handler, the first case in name order that has a post state.

Eight of the minimal cases have the path of a case that this directory holds from an earlier commit: `consolidation_request/switch_from_compounding_is_ignored` and seven `builder_deposit_request` cases.
Their bytes differ from the cases held here.

### The tests that give no case

`generator/request_vectors_skipped.txt` lists 55 inherited tests that the script does not run.
They are 28 tests of `electra/block_processing/test_process_consolidation_request.py` and 27 of `electra/block_processing/test_process_withdrawal_request.py`.
They are the entries, in these two modules, of the inherited failing list of the finding `notes/findings/2026-12-11-pq-tests-fail-at-head.md` of `ethlabs-org/pq-orbit-swarm`.
At this commit each one fails under PQ on the minimal preset, and gives no case.
It fails at the assertion of `get_attesting_set` on the epoch of the stored attesting set.
The finding gives the cause.
The test sets the slot of the state directly, so the state never writes the attesting set of the epoch that the test reads.
On the mainnet preset 19 of them fail in the same way, and the specification skips the other 36.
The other tests of the two modules pass.
On the minimal preset they give 9 of the `consolidation_request` cases and 2 of the `withdrawal_request` cases.

Three tests of the builder deposit module pass and yield no state: `test_builder_preregistration_stored`, `test_builder_preregistration_refuses_taken_keys` and `test_builder_preregistration_expires`.
The script writes no case for them.
The run skips 14 tests on the minimal preset and 17 on the mainnet preset, each for a reason that the test states.
The script prints each skipped test with that reason.

### The check before the cases are written

The script runs `generator/check_request_vectors.py` in the environment of the specification before it writes a case.
The check does two things for each case.

- It decodes the state and the request from the files of the case, and runs `process_<handler>` of the specification on them.
  The result must be the post state of the case.
- It calls the test of the case directly, outside the reference-test plugin.
  The SSZ values that the test yields must be those of the files of the case.

One difference stops the script, and it then writes nothing.

### The commands

Below, `$SPECS` is a checkout of the commit above, `$ETHLIB` the root of an EthLib checkout, and `$OUT` an empty directory.
The specification needs uv 0.13.4 or later.

```bash
ln -s "$ETHLIB/tests/consensus/pq/generator/pq_request_vectors" \
  "$SPECS/tests/core/pyspec/eth_consensus_specs/test/pq_request_vectors"
make -C "$SPECS" build
python3 "$ETHLIB/tests/consensus/pq/generator/request_vectors.py" --specs "$SPECS" --out "$OUT"
```

The script writes `$OUT/minimal`, `$OUT/mainnet` and `$OUT/SHA256SUMS`.
`SHA256SUMS` starts with a `# Source:` line and lists the sha256 of each of the 415 files.
Two runs give the same bytes.
The sha256 of `SHA256SUMS` itself is `20591b896f79cc06e6e258059fffddce6d0c4fd1ccead68a2f1db95f25409b93`.
The script also prints the count of cases of each handler, and each test that gives no case.
