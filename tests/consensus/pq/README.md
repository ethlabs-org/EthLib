# PQ known answers

These cases pin rules of the PQ orbit specification (`pq-orbit`) that its released vectors do not cover yet.
`lake exe known-answers` runs them through EthLib's compiled specification, in the families `heze-registrations`, `pq-xmss-verify`, `pq-attesting-set-update`, `pq-withdrawals`, `pq-merge`, `pq-reftests` and the three `pq-*-signature` families.

See [PQ-FORK](../../../PQ-FORK.md) for the implementation pin.
The fixture sources below record the commits used to generate the bytes.

## The cases

`minimal/pq/sanity/blocks/pyspec_tests/` holds three slashing-limit cases generated at `55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495`.
The family `pq-slashing-blocks` runs their signed blocks through the full state transition, with signatures accepted as their `bls_setting: 2` requires.
`attester_slashings_of_one_validator_at_count_limit` carries 32 slashings and 64 signatures and checks the exact post-state.
`invalid_attester_slashing_signatures_over_limit` carries 32 slashings and 66 signatures, below the total limit of 128, and must fail with the 66-over-64 operations error.
`invalid_attester_slashing_signatures_one_over_limit` carries 65 signatures and must fail with `tooManyOperations 65 64`.
The block gossip checks require `too many signatures` for 65 and 66 signatures, and a different outcome or reason for 64.
The tests come from `test/pq/sanity/test_blocks.py`, generated with the reference-test command below and those three case names.
For the one-over case, apply only that test file's diff from `60cdd0746c5dbd74445d844ad7cb7a36bfa29e7e` to the generation pin before running it.
Do not generate at the later commit: its signature-list representation changes block roots.

The same family builds slashing-topic inputs in Lean with index-list lengths 32 + 32, 33 + 32 and 1 + 64.
It calls `validateAttesterSlashing` and compares the reason `too many attester slashing signatures`: absent at 64, present at 65.
These inputs follow the sum bound in `p2p-interface.md` at `55b1cd6c3` and the at-limit and one-over test in `test/pq/unittests/test_attester_slashing_gossip.py` at `60cdd0746`.
The last input checks an uneven split of the same sum; neither list alone exceeds 64.
Signatures retain the template bytes because these tests check only the budget reason, before structure and signature checks, and do not claim acceptance.
The other cases retain their generation pins and bytes: this port changes no state layout or rule that they exercise.

`general/pq/xmss/verify/` pins that `xmss_verify` accepts a valid signature at any leaf.
The check reads no leaf, since the specification has no `XMSS_RESERVED_LEAVES`.

- `verify_leaf_32256`, `verify_leaf_32767` and `verify_leaf_32768` hold valid signatures at those leaves, and the output is `true`.
- `verify_leaf_32768_wrong_message` holds the same signature as `verify_leaf_32768` over another message, and the output is `false`, so the signature still decides.

Each `data.yaml` holds a 36-byte `pubkey`, a 36-byte `message` and a 1894-byte `signature` in hex.
It also holds the boolean `output` of `xmss_verify`.
The leaf of a signature is its first four bytes, little-endian.

`minimal/pq/epoch_processing/attesting_set_update/` pins core entry in `compute_core_indices_and_update_churn`, which stores the core in core rank order.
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

`minimal/pq/fork/process_validator_pq_registrations/` pins `process_validator_pq_registrations`, the registration pass that `upgrade_to_pq` runs after it removes the unfinalized registrations (spec `d6491af02921f2c89d1a1b095c484b43927f93a3`, `fork.md` :206–233).
The case `registrations_consolidate_and_store_caps` holds the Heze `BeaconState` of the minimal preset before and after the pass, in plain SSZ, as `pre.ssz` and `post.ssz`.
Its Heze state gives validators 0 and 5 `0x01` credentials and the others `0x02`, all at one address, and these registrations:

- validators 0, 1, 4 and 5 register for themselves, with sweep thresholds 0, 64, 65,535 and 32;
- validator 2 registers into 1 with 1's PQ data and threshold, so it consolidates: 1 ends with 72.5 ETH, an effective balance of 72 ETH and a stored cap of 72 ETH, and 2 exits with nothing;
- validator 3 registers into 1 with threshold 0, which differs from 1's, so it keeps its validator and its balance;
- validators 0 and 5 become `0x02` and store their balances, 34 and 32 ETH, while their effective balances stay at 32 ETH;
- validator 4's threshold is out of range, so it stores the Electra cap of 2,048 ETH;
- the registrations, the pending consolidation into 2 and the pending partial withdrawal of 2 stay as they were.

`minimal/pq/signatures/<kind>/` pins the leanXMSS signature checks of the messages that moved to XMSS at PQ.
Each case holds the PQ `BeaconState` of the minimal preset in `pre.ssz`, the signed object in `signed_<kind>.ssz`, both in plain SSZ, and the verdict of the check as `output` in `data.yaml`.

- `execution_payload_envelope` pins `verify_execution_payload_envelope_signature`.
  A self-build is signed with the XMSS key of the proposer of the latest block, and `builder` with the XMSS key of builder 0.
  The cases signed at leaf 32,767 (`self_build_high_leaf`) give `true`, and the case signed with the key of another validator gives `false`.

- `payload_attestation_message` pins the leanXMSS check of a PTC message in `on_payload_attestation_message`.
  The message of validator 0 is signed over its data under `DOMAIN_PTC_ATTESTER`, with the XMSS key of the validator.
  The case signed at leaf 32,767 (`high_leaf`) gives `true`, and the case signed with the key of validator 1 gives `false`.

- `proposer_preferences` pins the leanXMSS check of the `proposer_preferences` gossip topic.
  The preferences of validator 0 are signed under `DOMAIN_PROPOSER_PREFERENCES` at the fork version of the proposal epoch, with the XMSS key of the validator.
  The case signed at leaf 32,767 (`high_leaf`) gives `true`, and the case signed with the key of validator 1 gives `false`.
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
- `fork`: `fork/fork_carries_exit_and_consolidation_queues` and `fork_post_upgrade_consolidation_not_swept_while_queued`, which pin the exit and consolidation queues that the upgrade carries.
- `operations`: the empty-registry and reused-slot builder deposit cases pin the immediate exit.
- `operations`: the builder entry cases pin matching and conflicting bindings, name reuse and fresh keys, including the all-zero key.
- `epoch_processing`: `attesting_set_update/exiting_candidate_does_not_enter_core` leaves a free seat empty when the candidate exits.
- `epoch_processing`: `rewards_and_penalties/orbit_flag_deltas_scaled_inactivity_not` distinguishes the scaled flag deltas from the unscaled inactivity penalty.
- `epoch_processing`: `orbit_inactivity_penalty_not_scaled_in_leak` checks that an orbit member pays its inactivity penalty without the 8/3 flag penalty multiplier.
- `fork`: `fork_unregistered_exited_validator_keeps_exit` and `fork_orbits_drawn_per_epoch` pin the preserved exit and separate orbit draws.
- `epoch_processing`: the pending deposit top-up case pins the balance of an existing validator.
- `epoch_processing`: `tie_rotates_by_seed_within_budget` and `tie_without_budget_keeps_core` pin entry at equal balance.
- `epoch_processing`: `attesting_set_update/larger_candidate_replaces_smallest_core_validator` pins the ranked cut: a 40 ETH candidate takes the seat of the last-ranked validator of a full core.
- `epoch_processing`: `attesting_set_update/no_core_entry_during_inactivity_leak` keeps the previous core, in its order, during a leak.
- `fork`: `fork_rank_cut_with_ties` pins both upgrade cores to the seed of the upgrade epoch.
- `fork`: `fork_drops_unfinalized_registrations` keeps a registration written at the finalized slot and drops one written a slot later, whose validator takes its derived key and exits.
- `fork`: `fork_unfinalized_consolidation_not_merged` merges neither a consolidation entry written after the finalized slot nor a finalized entry whose target's registration is not finalized.
- `fork`: `fork_branches_agreeing_on_finality_share_keys` upgrades one branch of two that split after the finalized checkpoint; the test asserts that both give each index the same key or the derived key.
- `fork`: the seven cases of `test/pq/fork/test_pq_fork_consolidation_registrations.py` pin the matching consolidation, the raised threshold, the out-of-range and above-cap thresholds and the filter.
- `fork`: `fork_merges_into_target`, `fork_merge_above_cap`, `fork_merge_to_exactly_electra_cap`, `fork_merge_other_address_and_eth1`, `fork_deposit_to_merged_validator`, `fork_consolidations_dropped` and `fork_applies_sweep_thresholds` pin the registration pass after the filter, with entries written at slot 0 of a state finalized at epoch 0, so the filter keeps them.
- `fork`: `fork_next_epoch_keeps_core_against_tied_activation` checks that an equal-balance validator activated next epoch cannot win a core seat on rank.
- `fork`: `fork_next_epoch_keeps_core_against_larger_activation` checks the same rule with a 64 ETH entrant and a 32 ETH incumbent.
- `operations`: `attestation/proposer_reward_is_eighth_of_attesters_base_reward` pins the proposer share for all three flags.
- `epoch_processing`: `rewards_and_penalties/full_participation_pays_flag_share_of_base_reward` pins the new flag weights.
- `epoch_processing`: `rewards_and_penalties/flag_rewards_weigh_previous_attesting_set` replaces a heavy orbit member with a light one and checks the previous-epoch denominator.
- `epoch_processing`: `effective_balance_updates/stored_cap_below_effective_balance` lowers an effective balance of 2,048 ETH to 64 ETH when the credentials store 64 ETH, since from `d6491af02` a stored cap counts from `MIN_ACTIVATION_BALANCE`.

`minimal/heze/operations/<handler>/pyspec_tests/` holds the Heze reference tests of registration consolidations, in `ssz_snappy` encoding.
The family `heze-registrations` runs them, on the Heze `BeaconState` of the minimal preset with the configuration of the tests, which puts every fork up to Heze at epoch 0.
A case agrees when the operation gives exactly `post.ssz_snappy`, or leaves no state after when the case has no `post.ssz_snappy`.

- `validator_pq_registration_request`: all 44 cases of `test/heze/block_processing/test_process_validator_pq_registration_request.py`, and `process_validator_pq_registration_request__consolidation_matches_stale_consolidation` of `test_heze_consolidation_kills.py`.
  They pin the 190-byte request, the stored target index and sweep threshold, the uniqueness of the first 36 bytes among self-registrations, the matching self-registration that a consolidation needs, the pending-consolidation guard on the source, and overwriting the source's entry.
- `consolidation_request`: the 42 Heze cases of the consolidation request, including the five of `test/heze/block_processing/test_process_consolidation_request.py`; `process_consolidation_request__target_registered_pq_consolidation` pins that a target which registered a consolidation into another validator is ignored.
  It also holds the three consolidation request cases of `test_heze_consolidation_kills.py`.
- `builder_pq_registration_request`: the 9 Heze cases of the builder registration request, whose rule #5987 keeps.

They come from `ethlabs-org/consensus-specs` branch `pq-orbit-consolidations` at commit `d6491af02921f2c89d1a1b095c484b43927f93a3`, the drafts of #5987 and #5989, with:

```text
make test fork=heze preset=minimal reftests=true k="pq_registration_request or test_process_consolidation_request"
```

The reference-test plugin writes the four cases of `test_heze_consolidation_kills.py` under a handler named after that file.
They are placed under the operation that each one runs, `consolidation_request` or `validator_pq_registration_request`, which the family reads.
`d6491af02` changes only tests over the previous pin, and the 95 earlier cases keep their bytes.

The fork-choice tests of `fork_choice/test_upgrade.py` and the two unit tests of `unittests/test_fork_choice_upgrade.py` cross the upgrade or are unit tests, so they are not kept here.

## How the cases were produced

The tests in `generator/pq_vectors/` run on the executable PQ specification and write the cases.
Each test also asserts the claim of its cases, so a run that writes them has checked them.
The attesting set cases follow `test_seat_freed_by_exit_refills_with_equal_balance`, `test_larger_entrant_waits_for_excess_over_freed_seat`, `test_seat_freed_during_leak_refills_after_it` and `test_leak_banks_at_most_max_effective_balance` in `test/pq/epoch_processing/test_process_attesting_set_update.py`, and assert the same claims.
The first leak test gives two cases, the update during the leak and the one after it, and the second gives three.
The withdrawal cases follow `test_builder_withdrawable_with_queue_longer_than_a_payload_is_not_overpaid` in `test/pq/unittests/test_exited_builder_withdrawals.py`, one case per call.
The registration pass case is written by `test_registrations_consolidate_and_store_caps` in `generator/pq_vectors/test_pq_merge_vectors.py`, which asserts each value listed above.

- Repository: [`ethlabs-org/consensus-specs`](https://github.com/ethlabs-org/consensus-specs)
- Branch: `pq-orbit`
- Generation commit: `4f23e3e64ac8de2f2222257263b59bb4205b8315`
- leanXMSS: `py-lean-pq` `0.23.0b3`, a beta that uses pruned keys in these tests.

Every case uses the generation commit, except the cases of `minimal/pq/fork/` and `stored_cap_below_effective_balance`.
That case comes from `d6491af02921f2c89d1a1b095c484b43927f93a3` with the reference-test command below, `-k stored_cap_below_effective_balance` and the test path `test/pq/epoch_processing/test_process_effective_balance_updates.py`: its state before is unchanged, and its state after follows the new cap range.
This covers every case of `minimal/pq/<runner>/<handler>/pyspec_tests/` and every case that the generator writes.
At that pin the PQ state holds no registration lists, and the stored core is in core rank order.
For the seven attesting set cases, `_outside_core` sets the core of every held set to the first `CAP` validators.
The spec test's `outside_core` does the same at that pin.
At that pin two reference cases have new names: `fork_carries_exit_and_consolidation_queues` replaces `fork_restarts_exit_queue_carries_consolidation_queue`, and `new_builder_with_all_zero_key` replaces `new_builder_with_all_zero_key_is_registered`.
For `orbit_flag_deltas_scaled_inactivity_not`, yield `pre` before and `post` after the reward step of the spec test without changing the assertions, then place the case under `rewards_and_penalties`.
The builder deposit and pending deposit cases are in the Gloas test directory, and run with `--fork=pq`.

The original ring pin is `bc90a2e25df9ef8b4d6070fcd616b9c0fbad5590`; the Python binding tests cite it, and no case uses it any more.
Every case of `minimal/pq/fork/` comes from `d6491af02921f2c89d1a1b095c484b43927f93a3`, the pin of the Heze registration cases above.
That commit changes only tests over the previous pin, and the 17 earlier cases keep their bytes.
There the upgrade runs `process_validator_pq_registrations` in place of the earlier merge, and the Heze state gains the registrations' target indices.
So every older fork case changes its `pre.ssz_snappy`, and the cases that register change their `post.ssz_snappy`.
Of the fork cases kept before, `fork_merges_validators_sharing_a_key` and `fork_invalid_consolidation_entries_dropped` no longer exist at that commit; `fork_merges_into_target`, `fork_merge_to_exactly_electra_cap`, `fork_merge_other_address_and_eth1`, `fork_consolidations_dropped` and `fork_applies_sweep_thresholds` are new.
The seven cases of `test_pq_fork_consolidation_registrations.py` are new at `d6491af02`.
The reference cases come from one run over `test/pq/fork` at that commit, keeping the 24 cases named above:

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" tests/core/pyspec/eth_consensus_specs/test/pq/fork
```

The registration pass case comes from the generator at that commit, on the Heze phase: give it `--fork=heze` in place of `--fork=pq`.
Two runs of each give the same bytes.

At the generation commit `xmss_verify` accepts any leaf, and the signature checks read the XMSS key from the validator record.
The test key starts at leaf 32,256, so no case signs below that leaf.
The generator writes every case of `general/pq/xmss/verify`, `epoch_processing/attesting_set_update` and `operations/withdrawals` byte for byte as committed.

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
The reference cases at `4f23e3e64ac8de2f2222257263b59bb4205b8315` came from one run, with `-k` naming every case and the test paths `test/pq`, `test/gloas/epoch_processing/test_process_pending_deposits.py` and `test/gloas/block_processing/test_process_builder_deposit_request.py`.

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" -k "<the case names>" \
  tests/core/pyspec/eth_consensus_specs/test/pq
```

Copy `$REF/minimal/pq/{operations,epoch_processing,fork}` under `minimal/pq/`.
The XMSS signatures come from the specification's own leanXMSS library, with the test key `privkeys[0]`.
The generator does not import EthLib.
