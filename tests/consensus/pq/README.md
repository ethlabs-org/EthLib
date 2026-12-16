# PQ known answers

These cases pin rules of the PQ orbit specification (`pq-orbit`) that its released vectors do not cover yet.
`lake exe known-answers` runs them through EthLib's compiled specification, in the families `heze-registrations`, `pq-xmss-verify`, `pq-withdrawals`, `pq-merge`, `pq-block-attestations`, `pq-slashing-blocks`, `pq-reftests`, `pq-ssz-static`, `pq-xmss-sign`, `pq-signing`, `pq-orbit-cap` and the three `pq-*-signature` families.

See [PQ-FORK](../../../PQ-FORK.md) for the implementation pin.
The fixture sources below record the commits used to generate the bytes.

**Current pin.** Every PQ case whose test exists at `work/pq-orbit-upstream-ready` `3cfe84014b5f785fea3c65697a07b7ad7394751e` was regenerated there (pq-orbit-swarm task 454); the Heze cases come from the same pin.
Where a section below names another commit, such as `60f972c2b`, it is historical: the commit where the case was first or earlier generated.
Three fork cases are historical fixtures and not current coverage: `fork_consolidation_merges_into_matching_target`, `fork_consolidation_needs_matching_pq_data_and_threshold` and `fork_merge_above_cap` keep their bytes from `d6491af02`, since no test writes them at `3cfe84014`, and `pqPending` sets them aside.
They are not the three skips of the generator run with `--fork=pq`: those are the three Heze tests of `test_heze_registration_width_vectors.py`, which run with `--fork=heze` and pass.
The 78 reference cases regenerated at `3cfe84014` are the 75 that `pq-reftests` runs (25 operations, 23 epoch processing and 27 fork cases) and the 3 slashing-limit cases of `sanity/blocks`, which `pq-slashing-blocks` runs.

## The cases

`minimal/pq/sanity/blocks/pyspec_tests/` holds three slashing-limit cases, first generated at `55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495` and now generated at `60f972c2b8e665803bb1b94b4a350044bfcbf7d2`, the sweep threshold field pin.
The family `pq-slashing-blocks` runs their signed blocks through the full state transition, with signatures accepted as their `bls_setting: 2` requires.
`attester_slashings_of_one_validator_at_count_limit` carries 32 slashings and 64 signatures and checks the exact post-state.
`invalid_attester_slashing_signatures_over_limit` carries 32 slashings and 66 signatures, below the total limit of 128, and must fail with the 66-over-64 operations error.
`invalid_attester_slashing_signatures_one_over_limit` carries 65 signatures and must fail with `tooManyOperations 65 64`.
The block gossip checks require `too many signatures` for 65 and 66 signatures, and a different outcome or reason for 64.
The tests come from `test/pq/sanity/test_blocks.py`, generated with the reference-test command below and those three case names.
At `60f972c2b` that file holds all three tests, so no diff is applied.
At the earlier pin `f66bfa8c918d4c07161b2ca9a254647a3e400092` the one-over case needed that test file's diff from `60cdd0746c5dbd74445d844ad7cb7a36bfa29e7e`.
From `f66bfa8c9` the XMSS signatures of an attestation are a list, and from `60f972c2b` each `Validator` holds `sweep_threshold`; both change the roots that these blocks and states hold.

The same family builds slashing-topic inputs in Lean with index-list lengths 32 + 32, 33 + 32 and 1 + 64.
It calls `validateAttesterSlashing` and compares the reason `too many attester slashing signatures`: absent at 64, present at 65.
These inputs follow the sum bound in `p2p-interface.md` at `55b1cd6c3` and the at-limit and one-over test in `test/pq/unittests/test_attester_slashing_gossip.py` at `60cdd0746`.
The last input checks an uneven split of the same sum; neither list alone exceeds 64.
Signatures retain the template bytes because these tests check only the budget reason, before structure and signature checks, and do not claim acceptance.
Every nonpending case whose bytes hold a PQ `Validator` was regenerated at `60f972c2b`; three pending fork cases keep older bytes, as the section on the sweep threshold field below records.

`general/pq/xmss/verify/` pins that `xmss_verify` accepts a valid signature at any leaf.
The check reads no leaf, since the specification has no `XMSS_RESERVED_LEAVES`.

- `verify_leaf_32256`, `verify_leaf_32767` and `verify_leaf_32768` hold valid signatures at those leaves, and the output is `true`.
- `verify_leaf_32768_wrong_message` holds the same signature as `verify_leaf_32768` over another message, and the output is `false`, so the signature still decides.

Each `data.yaml` holds a 36-byte `pubkey`, a 36-byte `message` and a 1894-byte `signature` in hex.
It also holds the boolean `output` of `xmss_verify`.
The leaf of a signature is its first four bytes, little-endian.

`general/pq/xmss/sign/` pins `xmss_sign` at `196f71028467b7ca50673f33ed70dee65070a78a`, with the test key pruned to the leaves 32,256 to 33,279.
These cases hold no state, and the run at `60f972c2b` writes the same bytes.
Each `data.yaml` holds the 32-byte seed `privkey`, the `leaf_index`, the first and last leaf of the key as `key_first_leaf` and `key_last_leaf`, and a 36-byte `message`.
It also holds the 1894-byte `signature` that `xmss_sign` returns, or `raises: true` where it raises.

- `sign_leaf_32256`, `sign_leaf_32768` and `sign_leaf_33279` sign at the first, a middle and the last leaf of the key of `privkeys[0]`.
- `sign_other_key_leaf_32768` signs with the key of `privkeys[1]`.
- `leaf_below_key` and `leaf_above_key` sign at leaves 32,255 and 33,280, outside the key, and `leaf_index_2_pow_32` at leaf `2^32`; all three raise.

`minimal/pq/signing/<duty>/` pins the six PQ duties that call `xmss_sign`, with the same test keys, at `60f972c2b`.
Each case holds the PQ `BeaconState` of the minimal preset in `pre.ssz`, the object that the duty signs in `object.ssz`, both in plain SSZ, and a `data.yaml` as above, without the message.
Each duty has a case at leaf 32,768 and a case at leaf 33,279, the last leaf of the key.

- `block`: `get_block_signature` of the block of the next slot, by its proposer; `leaf_outside_key` signs at leaf 32,255 and raises.
- `attestation`: `get_attestation_signature` of the data of the first committee of the slot, by its first member.
- `payload_attestation_message`: `get_payload_attestation_message_signature` of a message of validator 0.
- `proposer_preferences`: the signature of `get_signed_proposer_preferences` of validator 0 for the next slot; the object is the preferences that the duty returns, with their dependent root.
- `execution_payload_bid`: `get_execution_payload_bid_signature` of a bid of builder 0, with the XMSS key that the builder registered.
- `execution_payload_envelope`: `get_execution_payload_envelope_signature` of a self-build envelope, by the proposer of the latest block.

The domains of the preferences and of the bid read the fork version of an epoch from the schedule of the tests, which puts every fork at epoch 0.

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

`minimal/pq/fork/process_validator_pq_registrations/` pins `process_validator_pq_registrations`, the registration pass that `upgrade_to_pq` runs after it removes the unfinalized registrations (spec `60f972c2b8e665803bb1b94b4a350044bfcbf7d2`, `fork.md` :162–203).
The case `registrations_consolidate_and_raise_thresholds` holds the Heze `BeaconState` of the minimal preset before and after the pass, in plain SSZ, as `pre.ssz` and `post.ssz`.
Its Heze state gives validators 0 and 5 `0x01` credentials and the others `0x02`, all at one address, and these registrations:

- validators 0, 1, 4 and 5 register for themselves, with sweep thresholds 0, 64, 65,535 and 32;
- validators 2 and 3 register into 1, with 1's PQ data and thresholds 64 and 0; 1 holds a self-registration and records a threshold, so both consolidate: 1 ends with 105.5 ETH and an effective balance of 105 ETH, and 2 and 3 exit with nothing;
- validator 0's threshold is out of range, so it falls back to its Heze maximum, 32 ETH; with validator 5's 32 ETH that is `MIN_ACTIVATION_BALANCE`, so both stay `0x01` and unchanged;
- validator 4's threshold is out of range, so it falls back to the Electra cap of 2,048 ETH, and validator 4 stays unchanged;
- the pass returns the thresholds 105 ETH for 1 and 2,048 ETH for 4;
- the registrations, the pending consolidation into 2 and the pending partial withdrawal of 2 stay as they were.

It replaces `registrations_consolidate_and_store_caps` of d6491af02, whose pass stored caps in the credentials and consolidated only on a matching threshold.

Two more cases pin the order of the capped merge, at `60f972c2b8e665803bb1b94b4a350044bfcbf7d2` of `work/pq-orbit-upstream-ready` (`fork.md` :162–203).
Validator 1 has `0x02` credentials, a self-registration with sweep threshold 2,048 and 8,191 ETH; every other validator has `0x01` credentials.
Validators 2 and 3, at 2 ETH and 1 ETH, register into 1.
The merge admits a target balance of at most 8,193 ETH, so only the first of them in registration order applies:

- `consolidations_order_two_then_one`: 2 applies and 1 ends with 8,193 ETH; 3 keeps its validator and its 1 ETH;
- `consolidations_order_one_then_two`: 3 applies and 1 ends with 8,192 ETH; 2 keeps its validator and its 2 ETH.

Each consolidation repeats 1's PQ data and threshold, which `60f972c2b` does not read, so the selection of earlier pins agrees on these states.
Validator 1's credentials hold 8,192 ETH in bytes 1–2, the cap that earlier pins write there.
`60f972c2b` leaves this already-compounding target's credentials unchanged, so both leave them as they are.
Validator 1 ends with an effective balance of 8,192 ETH.

`minimal/pq/validator/block_attestations/` pins `compute_block_attestations`, the honest proposer's collector of single attestations (spec `60f972c2b8e665803bb1b94b4a350044bfcbf7d2`, `validator.md` :349–390 and :422–441).
The collector skips an orbit single once it holds `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` orbit singles, as it does from `f48ccf95a960324edc3b5986b9bd690e4cebeca0`.
Nine cases are the calls that the seven unit tests of `test/pq/unittests/test_block_attestations.py` make, and four are the calls of scenarios that EthLib wrote.
Each case is named after its test and the number of the call.
Each case holds the PQ `BeaconState` of the minimal preset in `pre.ssz_snappy`, the single attestations, one encoding after the other, in `single_attestations.ssz_snappy`, the attester slashings of the block in `attester_slashings.ssz_snappy`, and the returned attestations in `attestations.ssz_snappy`.
A case where `compute_block_attestations` raises holds no attestations, and its `data.yaml` has the line `raises: true`.
Its `data.yaml` gives `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`, `MAX_ATTESTATIONS_PQ` and `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` as the call read them, whether the test lowered them, and whether leanXMSS signatures were checked.

- `leave_room_for_attester_slashing_0`: 1,024 includable single attestations and one attester slashing of one shared index, at the preset's limits. The slashing takes 2 of the 128 signatures, and the attestations hold the other 126.
- `from_single_attestations_0`: single attestations out of order, from two committees, with a repeat; one attestation per data, in the order each data was first seen.
- `stop_at_limits_0`, `_1` and `_2`: the signature limit at 3 and the attestation limit at 1, then both at 2, then no single attestation.
- `skip_attester_outside_committee_0`: a single attestation whose attester is not in its committee, and one whose committee index is out of range, take no room.
- `skip_signature_of_other_key_0`: a single attestation whose leanXMSS signature does not verify takes no room. This case alone checks signatures.
- `slashing_of_three_indices_0`: 1,024 includable single attestations and one attester slashing of three shared indices. The slashing takes 6 signatures, one for each index of each of its attestations, and the attestations hold the other 122.
- `slashings_at_the_limit_0`: one attester slashing of 64 shared indices takes all 128 signatures, so no attestation is returned.
- `slashings_over_the_limit_0`: one attester slashing of 65 and 64 indices carries 129 signatures, one more than the limit, and `compute_block_attestations` raises on the subtraction.
- `stop_at_orbit_limit_0`: the single attestations of committee 0 of a slot, whose first three attesters the test moves from the core to the orbit, at an orbit limit of 2. The third orbit single is skipped, and the core singles after it still fit.
- `invalid_block_over_orbit_limit_0`: the same singles at the preset's limits, so the attestation holds three orbit signatures.
- `slashings_at_the_slashing_limit_0`: two attester slashings of 16 shared indices each carry 64 signatures, `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK` on minimal. The attestations hold the other 64, and the block passes the state transition.

`slashings_at_the_limit_0` and `slashings_over_the_limit_0` carry more than `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK`, so no block can hold their slashings; they pin only the collector's subtraction.

The four unit tests that run without signature checks, and the four scenarios, give their single attestations placeholder signatures, so their cases run with checks that accept every signature.
A case with lowered limits runs at the minimal preset with those values in place of its own.

The family `pq-orbit-cap` runs the attestations of the two orbit cases as the operations of a block one slot later, with a block body that has no other operation, as the tests' blocks do.
`stop_at_orbit_limit_0` passes at an orbit limit of 2, with two orbit signatures.
`invalid_block_over_orbit_limit_0` passes at the preset's limit of 32, with three, and fails with `tooManyOperations 3 2` at a limit of 2, as `test_invalid_block_over_orbit_limit` requires of its block.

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

`minimal/pq/ssz_static/<container>/signature_list/` pins the roots of attestations whose signature is a list of XMSS signatures, from `pq-orbit` `f66bfa8c918d4c07161b2ca9a254647a3e400092`.
That commit makes `XMSSSignatures` a `ProgressiveList[XMSSSignature]` in place of a `ByteList`.
The bytes stay the signatures concatenated, and the roots change.
Each case holds the value in plain SSZ as `serialized.ssz` and its root in `roots.yaml`, as the `ssz_static` format of consensus-specs does.
The case agrees when the bytes decode to a value with that root and encode again to the same bytes.

- `Attestation/signature_list/one_committee_signed` and `IndexedAttestation/signature_list/one_committee_signed`: an attestation of one committee at slot 1, signed by its four members with the test keys, and its indexed form.
- `AttesterSlashing/signature_list/double_vote_signed`: a double vote, with both indexed attestations signed.

The test that writes them also asserts that the bytes are the signatures concatenated, that each indexed attestation is valid, and that the root of the signatures differs from the root of the same bytes as the `ByteList` that `585ec6e07` declares.
They come from `test_pq_signature_list_vectors.py`, with the generator command below run at `f66bfa8c918d4c07161b2ca9a254647a3e400092`, adding `-k signature_list`.
These three cases keep their bytes: the root of a case is a function of its bytes alone, and none of these types changes at `60f972c2b`.
The same test passes at `60f972c2b` and writes other bytes, since its attestations name blocks whose state roots hold the new `Validator`.
Their test passes there, so they meet the fixture rule of pq-orbit-swarm task 395 by the ruling in its issue comment 7722002387, which keeps these bytes.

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
- `operations`: the twelve `builder_preregistration_request` cases pin `process_builder_preregistration_request`: a stored binding and its expiry, a full list and its last place, a key already preregistered, the refused keys of a builder, of a builder deposit and of an exiting builder, a returning builder, and three keys that only builders are checked against: a validator's key, a key preregistered for a validator, and a new key while the validator list is full.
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
- `fork`: the five cases of `test/pq/fork/test_pq_fork_consolidation_registrations.py` kept here pin the raised threshold, the above-cap target, a consolidation into a consolidating validator, the registration thresholds and an unfinalized consolidation.
  `fork_consolidation_merges_into_matching_target` and `fork_consolidation_needs_matching_pq_data_and_threshold` of `d6491af02` have no test at `60f972c2b`; they keep their bytes and are pending.
- `fork`: `fork_merges_into_target`, `fork_merge_to_exactly_electra_cap`, `fork_merge_other_address_and_eth1`, `fork_deposit_to_merged_validator`, `fork_consolidations_dropped` and `fork_applies_sweep_thresholds` pin the registration pass after the filter, with entries written at slot 0 of a state finalized at epoch 0, so the filter keeps them.
  `fork_merge_above_cap` of `d6491af02` has no test at `60f972c2b`; it keeps its bytes and is pending.
- `fork`: `fork_pending_consolidation_into_consolidated_source` and `fork_consolidation_requires_active_source_and_target` come from `ethlabs-org/consensus-specs` `work/pq-orbit-upstream-ready` at `fe6624861dcf071b2584f144a31e49cdf8e15086` (pq-orbit-swarm task 401).
  The first pins a pending consolidation `X → S` whose target `S` is applied as a source at the upgrade (233021b4f); the second pins that an upgrade consolidation applies only when its source and its target are both active (fe6624861).
  Both tests passed there, with the reference-test command below at that commit, `-k "test_fork_pending_consolidation_into_consolidated_source or test_fork_consolidation_requires_active_source_and_target"` and the test path `test/pq/fork/test_pq_fork_consolidation_registrations.py`; two runs gave the same bytes.
- `fork`: `fork_next_epoch_keeps_core_against_tied_activation` checks that an equal-balance validator activated next epoch cannot win a core seat on rank.
- `fork`: `fork_next_epoch_keeps_core_against_larger_activation` checks the same rule with a 64 ETH entrant and a 32 ETH incumbent.
- `fork`: `fork_ptc_redrawn_without_merged_sources` merges every odd validator into the one before it and checks that no merge source holds a seat of the window in the upgrade epoch or the next.
  Cut from the Heze window instead, those seats include merge sources: 65 of the 128.
- `fork`: `fork_ptc_window_matches_smaller_selection` checks that each committee of the epoch before the upgrade is Heze's draw cut to `PTC_SIZE_PQ` members.
- `fork`: `fork_no_registrations` registers only the last `SLOTS_PER_EPOCH` validators, the fewest with which the upgrade can draw every committee of the window, and checks that the others exit.
- `operations`: `attestation/proposer_reward_is_eighth_of_attesters_base_reward` pins the proposer share for all three flags.
- `epoch_processing`: `rewards_and_penalties/full_participation_pays_flag_share_of_base_reward` pins the new flag weights.
- `epoch_processing`: `rewards_and_penalties/flag_rewards_weigh_previous_attesting_set` replaces a heavy orbit member with a light one and checks the previous-epoch denominator.
- `epoch_processing`: `effective_balance_updates/stored_cap_below_effective_balance` lowers an effective balance of 2,048 ETH to 64 ETH when the validator's `sweep_threshold` is 64 ETH, since a stored cap counts from `MIN_ACTIVATION_BALANCE`.

`minimal/heze/operations/<handler>/pyspec_tests/` holds the Heze reference tests of registration consolidations, in `ssz_snappy` encoding.
The family `heze-registrations` runs them, on the Heze `BeaconState` of the minimal preset with the configuration of the tests, which puts every fork up to Heze at epoch 0.
A case agrees when the operation gives exactly `post.ssz_snappy`, or leaves no state after when the case has no `post.ssz_snappy`.

- `validator_pq_registration_request`: all 50 cases of `test/heze/block_processing/test_process_validator_pq_registration_request.py`, and `process_validator_pq_registration_request__consolidation_after_target_update` of `test_heze_consolidation_kills.py`.
  They pin the 198-byte request, the stored target index, sweep threshold and slot, the uniqueness of the first 40 bytes among self-registrations, the zero data and zero threshold and the target self-registration that a consolidation needs, and overwriting the source's entry.
  Three cases of `generator/pq_vectors/test_heze_registration_width_vectors.py` separate the 40-byte key from the earlier 36-byte key and the 80-byte data from the earlier 72 bytes:
  `key_differs_only_in_bytes_36_to_39` registers a second key that shares its first 36 bytes with the first, `same_key_other_vrf_root` ignores a second key whose VRF root differs only in byte 40, and `consolidation_last_byte_nonzero` ignores a consolidation whose data is zero except byte 79.
  `consolidation_pq_data_of_target`, `consolidation_nonzero_first_part` and `consolidation_nonzero_second_part` reject a consolidation whose data is not zeroed, even when it repeats the target's data.
  `consolidation_nonzero_sweep_threshold` and `consolidation_sweep_threshold_of_target` reject a consolidation with zero data and a nonzero threshold.
- `consolidation_request`: the 42 Heze cases of the consolidation request, including the five of `test/heze/block_processing/test_process_consolidation_request.py`; `process_consolidation_request__target_registered_pq_consolidation` pins that a consolidation into a target which registered a consolidation into another validator is applied.
  It also holds the three consolidation request cases of `test_heze_consolidation_kills.py`.
- `builder_pq_registration_request`: the 12 Heze cases of `test/heze/block_processing/test_process_builder_pq_registration_request.py`.
  The three that pin the builder registration `slot` (`records_slot`, `overwrite_updates_slot`, `resubmission_keeps_slot`) were generated at `pq-orbit` 621f48f1c, and their bytes are the same at the pin below.

They come from `ethlabs-org/consensus-specs` branch `work/pq-orbit-upstream-ready` at commit `3cfe84014b5f785fea3c65697a07b7ad7394751e` (pq-orbit-swarm tasks 388 and 454), with:

```text
make test fork=heze preset=minimal reftests=true k="pq_registration_request or test_process_consolidation_request or test_heze_consolidation_kills"
```

All cases here come from that pin; the builder registration cases and `pq_data_registered_by_builder` moved to it once this branch had the builder `slot` (pq-orbit-swarm task 394).
At `3cfe84014` the validator request holds 80 bytes of PQ data, a 40-byte key and a 40-byte VRF root, and the builder request 40 bytes, so the records are 198 and 108 bytes.
The same pin also drops the pending-consolidation guards on Heze registrations and consolidation requests, so three cases that were ignored before are now applied:
`consolidation_request__target_registered_pq_consolidation`, `consolidation_request__target_pq_consolidation_any_preset` and `validator_pq_registration_request__consolidation_pending_consolidation_target`.
EthLib PR 212 (pq-orbit-swarm task 401) ports that change of the handlers; earlier its bytes of these three came from `fe6624861dcf071b2584f144a31e49cdf8e15086`, with 72-byte data.

The reference-test plugin writes the four cases of `test_heze_consolidation_kills.py` under a handler named after that file.
They are placed under the operation that each one runs, `consolidation_request` or `validator_pq_registration_request`, which the family reads.

Three changes of the Heze request reach these cases over the earlier pin `d6491af02`.
First, the request holds the PQ data before the target key, as the predeploy contract writes its 190-byte record:

```text
before:  source_address 20 | source_pubkey 48 | target_pubkey 48 | pq_data 72 | sweep_threshold 2
after:   source_address 20 | source_pubkey 48 | pq_data 72 | target_pubkey 48 | sweep_threshold 2
```

Second, a consolidation request carries zeroed PQ data, and needs only a self-registration of its target.
Third, its sweep threshold must be zero too.
So every request file and every state that holds a consolidation entry changes.
`consolidation_different_first_part`, `consolidation_different_second_part`, `consolidation_different_sweep_threshold` and `consolidation_matches_stale_consolidation` are gone.
`consolidation_pq_data_of_target`, `consolidation_nonzero_first_part`, `consolidation_nonzero_second_part`, `consolidation_nonzero_pq_data_keeps_registration`, `consolidation_nonzero_sweep_threshold`, `consolidation_sweep_threshold_of_target`, `consolidation_after_target_update`, `records_slot`, `overwrite_updates_slot` and `resubmission_updates_slot` are new.
The Python test `test_consolidation_request_needs_zero_threshold` sends the request of `consolidation_nonzero_sweep_threshold` with threshold 1, which must keep the state, and with threshold 0, which must change it.

`minimal/heze/<runner>/<handler>/pyspec_tests/` holds Heze reference tests in the same format, which the family `heze-registrations` runs on a Heze state, as described below.

- `operations`: three `builder_pq_registration_request` cases of `test/heze/block_processing/test_process_builder_pq_registration_request.py` at `621f48f1c7ee707eff97cd5f0300d0cac26a6b57`, where `BuilderPQRegistration` gains `slot` and each write records `state.slot` (upstream consensus-specs PR 5990).
  `process_builder_pq_registration_request__records_slot` moves the state three slots on and appends a registration; `__overwrite_updates_slot` overwrites one, writing the new data and slot; and `__resubmission_keeps_slot` resubmits the registered data, which is refused, so the slot of the first write stays.
  Without the field all three cases disagree, since two start from a state that holds a registration; with the field but a write of slot 0, the first two disagree.

The fork-choice tests of `fork_choice/test_upgrade.py` and the two unit tests of `unittests/test_fork_choice_upgrade.py` cross the upgrade or are unit tests, so they are not kept here.

## How the cases were produced

### The 160-bit consolidation pin (pq-orbit-swarm task 454)

The consolidation line moves its PQ cases to `3cfe84014b5f785fea3c65697a07b7ad7394751e` of `work/pq-orbit-upstream-ready`, which carries pq-orbit e956b70f8 (40-byte keys and VRF roots, 80-byte registration data, 2,264-byte signatures), fb56b74f1 (`CORE_SIZE` 7,168, `ORBIT_SIZE` 1,024) and eda0e51e7 (orbit cap 128 on mainnet, 16 on minimal).
Every case whose test exists at `3cfe84014` was regenerated there from its own test, with `py-lean-pq` `0.24.0b1`: 78 reference cases, `orbit_flag_deltas_scaled_inactivity_not` among them as below, and the 162 files of the generator, the `general/pq/xmss` cases included.
Every test passed: the reference run 78 of 78, and the generator 27 with 3 skipped, the Heze width tests, which pass with `--fork=heze`.
The three historical fork cases still have no test and keep their bytes from `d6491af02`; `scripts/KnownAnswers.lean` sets them aside (`pqPending`).
The commands below ran in a checkout of `3cfe84014`; where they name `a38bf7c07`, read `3cfe84014`.

### The consolidation sync pin

The consolidation line syncs pq-ring and moves its pin to `a38bf7c07e61621b96714f1eed20ebba0928e85c` of `work/pq-orbit-upstream-ready` (pq-orbit-swarm task 405).
Every case whose test exists at `a38bf7c07` was regenerated there from its own test:

- the 76 reference cases that `pq-reftests` and `pq-slashing-blocks` run, which includes the 14 attesting set update cases of the drift-weighted core churn (first generated at `8474b4377e38dbdbff3064bfce86d9ce35723420`) and `fork_drops_unfinalized_builder_registrations` (first generated on `dcf80de991b39b547e913441b86db00fafdf687a` with the change of `ab9d310cc46eaeaf88d643bf84853e96185a856a`), which now has its own test;
- every case of the generator, from its 27 tests: the attesting set, withdrawal, signature, signing, signature list and block attestation cases, and the registration pass cases.

Each test passed at `a38bf7c07`, and two runs of the generator gave the same bytes.
59 reference cases and 42 generator cases changed bytes, since the states they hold change at `a38bf7c07`; the others kept them.
No case was regenerated from the code.
The three pending fork cases have no test at `a38bf7c07` and keep their bytes from `d6491af02`.

At `a38bf7c07` the test `test_orbit_flag_deltas_scaled_inactivity_not` is in `test/pq/unittests/test_attesting_set.py`, and the reference-test run writes no case for a unit test.
So besides the yields around the reward step, `test/pq/epoch_processing/test_process_rewards_and_penalties.py` imports that test, and the run writes its case under `rewards_and_penalties`:

```python
from eth_consensus_specs.test.pq.unittests.test_attesting_set import (  # noqa: F401
    test_orbit_flag_deltas_scaled_inactivity_not,
)
```

The commands below ran in a checkout of `a38bf7c07`.
Where the sections below name an earlier generation commit for a case that has a test at `a38bf7c07`, that commit is where the case was first generated.

The tests in `generator/pq_vectors/` run on the executable PQ specification and write the cases.
Each test also asserts the claim of its cases, so a run that writes them has checked them.
The attesting set cases follow `test_seat_freed_by_exit_refills_with_equal_balance`, `test_larger_entrant_waits_for_excess_over_freed_seat`, `test_seat_freed_during_leak_refills_after_it` and `test_leak_banks_at_most_max_effective_balance` in `test/pq/epoch_processing/test_process_attesting_set_update.py`, and assert the same claims.
The first leak test gives two cases, the update during the leak and the one after it, and the second gives three.
The withdrawal cases follow `test_builder_withdrawable_with_queue_longer_than_a_payload_is_not_overpaid` in `test/pq/unittests/test_exited_builder_withdrawals.py`, one case per call.
The registration pass case is written by `test_registrations_consolidate_and_raise_thresholds` in `generator/pq_vectors/test_pq_merge_vectors.py`, which asserts each value listed above.
It ran at `60f972c2b8e665803bb1b94b4a350044bfcbf7d2` with the generator command below and `-k test_registrations_consolidate_and_raise_thresholds`, and passed; two runs gave the same bytes.
The two order cases are written by `test_consolidations_into_one_target_depend_on_order` in the same file, run with `--fork=heze` in a checkout of `60f972c2b`, and two runs give the same bytes.
The block attestation cases are written by `generator/pq_vectors/test_pq_block_attestation_vectors.py`.
It runs the five unit tests of the specification unchanged and records each call they make to `compute_block_attestations`, so the expected attestations are those that the specification's own tests assert on.
Its four scenarios, `test_block_attestations_slashing_of_three_indices`, `test_block_attestations_slashings_at_the_limit`, `test_block_attestations_slashings_over_the_limit` and `test_block_attestations_slashings_at_the_slashing_limit`, run on the state of the specification's test of slashings, and each asserts the claim listed above.
Every expected result is what the executable specification returned or raised.

- Repository: [`ethlabs-org/consensus-specs`](https://github.com/ethlabs-org/consensus-specs)
- Branch: `work/pq-orbit-upstream-ready`
- Generation commit: `3cfe84014b5f785fea3c65697a07b7ad7394751e` (`a38bf7c07e61621b96714f1eed20ebba0928e85c` before pq-orbit-swarm task 454) for every case whose test exists there; the three pending fork cases keep `d6491af02`, and the Heze cases keep the pins named below.
- leanXMSS: `py-lean-pq` `0.24.0b1` from `3cfe84014` (`0.23.0b3` before), a beta that uses pruned keys in these tests.

### The sweep threshold field

At `60f972c2b` the PQ `Validator` gains a tenth field, `sweep_threshold`, so every PQ state and block root changes (pq-orbit-swarm task 395).
Every nonpending case whose bytes hold a PQ `Validator` was regenerated there:

- the 64 reference cases that `pq-reftests` runs: 24 of the 27 fork cases, 25 operations cases and 15 epoch processing cases;
- the three slashing-limit block cases of `sanity/blocks`, which `pq-slashing-blocks` runs;
- the attesting set, withdrawal, signature and signing cases, and the block attestation cases, from the generator.

Each test that writes them passed at `60f972c2b`, and two runs of the generator gave the same bytes.
No case was regenerated from the code.

The cases that hold no PQ `Validator` keep their bytes and their pins.
They are `general/pq/xmss/verify`, from `4f23e3e64ac8de2f2222257263b59bb4205b8315`, `general/pq/xmss/sign`, from `196f71028467b7ca50673f33ed70dee65070a78a`, the signature list roots, from `f66bfa8c918d4c07161b2ca9a254647a3e400092`, the registration pass cases of `minimal/pq/fork/process_validator_pq_registrations/`, and the Heze cases.
The generator at `60f972c2b` writes the same bytes for the first two and for the registration pass cases.

`fork_consolidation_merges_into_matching_target`, `fork_consolidation_needs_matching_pq_data_and_threshold` and `fork_merge_above_cap` have no test at `60f972c2b`.
They keep their bytes from `d6491af02921f2c89d1a1b095c484b43927f93a3`, and `scripts/KnownAnswers.lean` holds them pending (`pqPending`); every other fork case runs.

The generator's `_set_max_balance` mirrors `set_max_balance` of `test/pq/epoch_processing/test_process_attesting_set_update.py` at `60f972c2b`, lines 536–547.
It zeroes bytes 1–11 of the credentials and sets `sweep_threshold` to `MAX_EFFECTIVE_BALANCE_PQ`.
Before, it wrote the cap into bytes 1–2, which `60f972c2b` does not read, and `test_leak_banks_at_most_max_effective_balance` of the generator failed there.
With the mirror it passes, as the specification's own `test_leak_banks_at_most_max_effective_balance` does.

The only test-file change is the one for `orbit_flag_deltas_scaled_inactivity_not`: yield `pre` before and `post` after the reward step of the spec test without changing the assertions, then place the case, which the run writes under `attesting_set_update`, under `rewards_and_penalties`.
The builder deposit and pending deposit cases are in the Gloas test directory, and run with `--fork=pq`.
Each expected signature of the signing cases is what the specification returned, and each test asserts that it verifies under the key that the state registers for its signer.

### Commands

In a checkout of `a38bf7c07`, link the generator in as a test package, build the specification and run the tests.
Below, `$ETHLIB` is the root of an EthLib checkout and `$OUT` an empty directory.

```bash
ln -s "$ETHLIB/tests/consensus/pq/generator/pq_vectors" \
  tests/core/pyspec/eth_consensus_specs/test/pq_vectors
make build
PQ_VECTORS_OUT="$OUT" PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider \
  --preset=minimal --fork=pq tests/core/pyspec/eth_consensus_specs/test/pq_vectors
```

Then copy the cases named above from the `minimal` directory of `$OUT` here.

The reference cases come from one run of the spec's own tests, on `test/pq` and the two Gloas files that hold the builder deposit and pending deposit cases.
First apply the one test-file change above, the yields around the reward step of `test_orbit_flag_deltas_scaled_inactivity_not`.
The selector names each tracked case directory under `minimal/pq/*/*/pyspec_tests/` with the prefix `test_`; the three pending fork cases match no test and write nothing.

```bash
CASES="$ETHLIB/tests/consensus/pq/minimal/pq"
K=$(for d in "$CASES"/*/*/pyspec_tests/*/; do echo "test_$(basename "$d")"; done | sort -u | paste -sd'|' | sed 's/|/ or /g')
T=tests/core/pyspec/eth_consensus_specs/test
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" -k "$K" \
  "$T/pq" "$T/gloas/epoch_processing/test_process_pending_deposits.py" \
  "$T/gloas/block_processing/test_process_builder_deposit_request.py"
```

Then copy each tracked case from the case of the same name in `$REF`.
This moves `orbit_flag_deltas_scaled_inactivity_not`, which the run writes under `attesting_set_update`, to `rewards_and_penalties`, skips the cases that `-k` also matches by substring, and leaves the three pending fork cases as they are:

```bash
for d in "$CASES"/*/*/pyspec_tests/*/; do
  src=$(find "$REF/minimal/pq" -type d -path "*/pyspec_tests/$(basename "$d")")
  [ -n "$src" ] && rsync -a --delete "$src/" "$d"
done
```

The three Heze `builder_pq_registration_request` cases use `621f48f1c7ee707eff97cd5f0300d0cac26a6b57`.
Run the reference-test command above in a checkout of that commit, after `make build`, with `--fork=heze` in place of `--fork=pq`, `-k "records_slot or overwrite_updates_slot or resubmission_keeps_slot"` and the test path `tests/core/pyspec/eth_consensus_specs/test/heze/block_processing/test_process_builder_pq_registration_request.py`.
Copy `$REF/minimal/heze/operations/builder_pq_registration_request` under `minimal/heze/operations/`.

The signature list roots come from the generator at `f66bfa8c9`, with `-k signature_list`.

### Earlier pins

The original ring pin is `bc90a2e25df9ef8b4d6070fcd616b9c0fbad5590`; the Python binding tests cite it, and no case uses it any more.
Before `60f972c2b`, the reference and generator cases came from `4f23e3e64`, the fork cases and `stored_cap_below_effective_balance` from `d6491af02`, three fork cases of the PTC redraw and the signing cases from `196f71028`, the four `rewards_and_penalties` and twelve `builder_preregistration_request` cases from `0baaf2e949a22695ef5c24e1ed1b9a6ed5d034f3`, and the block attestation cases from `f48ccf95a960324edc3b5986b9bd690e4cebeca0`.
The block attestation cases were first generated at `fcf6be6872e91266d3b3d73228f8ffb652668c17` and `55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495`.
At a commit where `compute_block_attestations` takes no attester slashings, `test_pq_block_attestation_vectors.py` skips itself.

At the generation commit `xmss_verify` accepts any leaf, and the signature checks read the XMSS key from the validator record.
The test key starts at leaf 32,256, so no case signs below that leaf.
The XMSS signatures come from the specification's own leanXMSS library, with the test key `privkeys[0]`.
The generator does not import EthLib.
