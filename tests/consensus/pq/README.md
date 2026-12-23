# PQ known answers

These cases pin rules of the PQ orbit specification (`pq-orbit`) that its released vectors do not cover yet.
`lake exe known-answers` runs them through EthLib's compiled specification, in the families `pq-xmss-verify`, `pq-withdrawals`, `pq-block-attestations`, `pq-slashing-blocks`, `pq-reftests`, `pq-ssz-static`, `pq-xmss-sign`, `pq-signing`, the three `pq-*-signature` families and the five `izar-*` families.

See [PQ-FORK](../../../PQ-FORK.md) for the implementation pin.
The fixture sources below record the commits used to generate the bytes.

## Izar cases at 1880af939

`minimal/izar/` comes from the merged Izar specification, ethlabs-org/consensus-specs `1880af939139059909460d27ee8df15dc38fcb4a`.
Every fork before Izar is at epoch 0 and Izar is at epoch 2, on the minimal preset.
Each case starts from the state that `upgrade_to_izar` gives for 64 registered validators at slot 16.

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

`gossip/attester_slashing/` holds a slashing one millisecond before the topic opens, and when it opens, for the family `izar-slashing-gossip`.
The topic opens at the start of epoch 2, less the 500 ms of `MAXIMUM_GOSSIP_CLOCK_DISPARITY`.
A slashing with 65 signatures, one over the limit, shows that the epoch is checked first.

The family `izar-digest` decodes the block and its envelope under the Izar digest, as gossip and as response chunks, and reads each payload as Izar's type.

The signatures are those of py-lean-pq 0.26.0, the version that the specification pins at this commit.
EthLib's XMSS verifier follows 0.24.0b1, whose signatures 0.26.0 rejects, and it rejects those of 0.26.0.
So each case records the calls of `xmss_verify` that the specification made, in `xmss_verify.yaml`.
A line holds the SHA-256 of the public key, the 40-byte message and the signature, in this order, and the verdict.
The families accept only a recorded call with a true verdict, so another key, message or signature fails.
For a rejected signature they also check that EthLib made the recorded call.
These families do not test EthLib's XMSS verifier.

In a checkout of that commit, with `$ETHLIB` the root of an EthLib checkout and `$OUT` an empty directory:

```bash
make build
uv run python "$ETHLIB/tests/consensus/pq/generator/izar_vectors.py" "$OUT"
```

Then copy `$OUT/minimal/izar` to `minimal/izar`; two runs give the same bytes.

## XMSS verify cases at ca2ef0242

`general/pq/xmss/verify/` comes from pq-orbit `ca2ef0242a08c50e0cca85571d652130858fdae7` (pq-orbit-swarm task 397).
That commit merges pq-orbit PR 30, which adds fifteen cases to `test/pq/xmss/test_verify.py`, cross-checked there by a second reference implementation.
They cover a leaf index read with bit 16 or bit 31 dropped, a digit sum above or below the target, a trailing byte, a flipped randomizer, chain value or path node, another public parameter, the leaf after the signed one, and three valid leaves of a key over a range.
The twelve earlier cases are byte-identical at this commit.
In a checkout of it, after `make build`, in `tests/core/pyspec/eth_consensus_specs/test`:

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=general --fork=pq \
  --reftests --reftests-output="$REF" pq/xmss/test_verify.py
```

23 tests pass; copy the cases of `general/pq/xmss/verify/xmss/` one level up.
The four `verify_leaf_*` cases come from `test_xmss_verify_any_leaf` of the generator below, run with `--preset=minimal --fork=pq`.

These theorems cover the following properties; the vectors also exercise verification end to end.
The cases stay as known answers.

- `digit_sum_above_target` and `digit_sum_below_target`: `SingleTree.verify_eq_false_of_not_codeword`.
- `trailing_byte` and `wrong_length`: `SingleTree.decodeSignature_eq_none_of_size_ne`.
- `leaf_with_bit_16_set`, `leaf_with_bit_31_set` and the valid leaves of a key over a range: `SingleTree.decodeSignature_encodeSignature`; the round trip covers decoding all 32 bits; the vectors exercise their use in verification.
- The valid cases: `SingleTree.verify_sign`, which is completeness only.

## Heze consolidation registrations at 9950691c4

`minimal/heze/operations/validator_pq_registration_request/` comes from ethlabs-org/consensus-specs (Heze consolidation registrations) at `9950691c45feacf496351dd5f2710cb014d21669` (pq-orbit-swarm task 526).
That commit carries consensus-specs PR 5987: the 150-byte request with a sweep threshold, the record's target and threshold, and consolidations encoded as 32 zero bytes and the target's key.
The family `pq-reftests` runs each case's request through EthLib's handler and compares the exact post-state.
In a checkout of it, after `make build`, in `tests/core/pyspec/eth_consensus_specs/test`:

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=heze \
  --reftests --reftests-output="$REF" heze/block_processing/test_process_validator_pq_registration_request.py
```

All 52 tests pass and write their cases.
The three `builder_pq_registration_request` cases are byte-identical at this commit.

The sixteen cases of `minimal/pq/fork/fork/` keep their generation pins, but their Heze `pre.ssz_snappy` held the earlier 96-byte registration record.
The pin's PQ fork runs through Izar, so they cannot be regenerated there.
`generator/convert_heze_registrations.py` re-encodes each 96-byte registration as a 106-byte self-registration with a zero threshold, and changes no other state field value; only the SSZ offsets of the later variable-size fields move.
At `eda0e51e7` every registration is a self-registration, written from a request with no threshold field.
At `9950691c4` a request whose first 32 bytes of PQ data are not all zero is a self-registration, and the handler stores `target_index = validator_index` and the request's `sweep_threshold` (`specs/heze/beacon-chain.md:649-651, 690-707`).
Heze checks no range for a self-registration's threshold; only a consolidation requires 0 (`:672-674`).
So 0 is a valid stored value, and the pin's own `zero_sweep_threshold` case stores exactly that record (`test_process_validator_pq_registration_request.py:390-400`).
Every converted record has PQ data that is not 32 zero bytes, so the same request at the pin is a self-registration too.
Run it in a checkout of `9950691c4` after `make build`, from `tests/core/pyspec`, on the sixteen case directories; each result decodes there.
Every `post.ssz_snappy` is unchanged, as generated at `eda0e51e7`, and every case still agrees.
pq-orbit-swarm task 529 replaces these cases with fixtures from the pin once EthLib's upgrade runs through Izar.

## Regenerated at 160-bit leanXMSS

Every case that pq-orbit-swarm task 452 regenerated here, PQ and Heze, comes from pq-orbit `eda0e51e7ff0411b57e2947a285225c4f5ad059a` with `py-lean-pq` `0.24.0b1`, the version its `pyproject.toml` pins.
That commit carries e956b70f8, which moves leanXMSS to 160 bits: 40-byte keys, messages and VRF values, 2,264-byte signatures and an 8-byte `XMSS_DEPOSIT_PREFIX`; upstream consensus-specs PR 6005 (03107a1c5) merged the same migration.
It also carries fb56b74f1, `CORE_SIZE` 7,168 and `ORBIT_SIZE` 1,024, and eda0e51e7 itself, `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` 128 on mainnet and 16 on minimal.
Every state holds keys, so nearly every case has new bytes; the set of cases is unchanged.
The fifteen XMSS verify cases of the section above came later, at `ca2ef0242`.

The sections below say what each case pins, which test writes it, and the commit where it was first generated.
At `eda0e51e7` every one of those tests passes and writes its case, with the commands below, after `make build`:

- The reference cases of `minimal/pq/`: the reference-test command with every kept case's test name as `-k`, on `test/pq`, `test/gloas/epoch_processing/test_process_pending_deposits.py`, `test/gloas/block_processing/test_process_builder_deposit_request.py` and `test/electra/block_processing/test_process_consolidation_request.py`; 75 tests pass.
- `rewards_and_penalties/orbit_flag_deltas_scaled_inactivity_not`: the instrumented copy of `test/pq/unittests/test_attesting_set.py` that "Regenerated when PQ keeps Electra's cap" describes.
- `minimal/heze/`: the three `builder_pq_registration_request` tests at `--fork=heze`.
- The generator's cases: the generator command, all 25 tests, with no `-k`. Its tests sign 40-byte messages.
- The eight `xmss_verify_*` cases: `pq/xmss/test_verify.py` at `--preset=general`, copied one level up.

## The cases

`minimal/pq/sanity/blocks/pyspec_tests/` holds three slashing-limit cases, first generated at `55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495`, then at `f66bfa8c918d4c07161b2ca9a254647a3e400092`, the signature lists pin, and now at `eda0e51e7` with the rest of this directory ("Regenerated at 160-bit leanXMSS").
The family `pq-slashing-blocks` runs their signed blocks through the full state transition, with signatures accepted as their `bls_setting: 2` requires.
`attester_slashings_of_one_validator_at_count_limit` carries 32 slashings and 64 signatures and checks the exact post-state.
`invalid_attester_slashing_signatures_over_limit` carries 32 slashings and 66 signatures, below the total limit of 128, and must fail with the 66-over-64 operations error.
`invalid_attester_slashing_signatures_one_over_limit` carries 65 signatures and must fail with `tooManyOperations 65 64`.
The block gossip checks require `too many signatures` for 65 and 66 signatures, and a different outcome or reason for 64.
The tests come from `test/pq/sanity/test_blocks.py`, generated with the reference-test command below and those three case names.
At `eda0e51e7` the file holds all three tests, so the current bytes need no patch.

History, the signature-list port at `f66bfa8c9`: for the one-over case, that port applied only that test file's diff from `60cdd0746c5dbd74445d844ad7cb7a36bfa29e7e` to `f66bfa8c9` before running it.
At `f66bfa8c9` the XMSS signatures of an attestation are a list, so the root of a block body that holds attester slashings changes.
The bodies keep their bytes; each block's `state_root` changes, and so does the post-state of `attester_slashings_of_one_validator_at_count_limit`, through its latest block header.
The same command at the parent `585ec6e07`, where the signatures are one byte list, writes the bytes first generated at `55b1cd6c3`.

The same family builds slashing-topic inputs in Lean with index-list lengths 32 + 32, 33 + 32 and 1 + 64.
It calls `validateAttesterSlashing` and compares the reason `too many attester slashing signatures`: absent at 64, present at 65.
These inputs follow the sum bound in `p2p-interface.md` at `55b1cd6c3` and the at-limit and one-over test in `test/pq/unittests/test_attester_slashing_gossip.py` at `60cdd0746`.
The last input checks an uneven split of the same sum; neither list alone exceeds 64.
Signatures retain the template bytes because these tests check only the budget reason, before structure and signature checks, and do not claim acceptance.
In the signature-list port the other cases kept their generation pins and bytes, since that port changed no state layout or rule that they exercise; since `eda0e51e7` every case has new bytes.

`mainnet/pq/weak_subjectivity/period/` pins `compute_weak_subjectivity_period` at the mainnet preset (pq-orbit-swarm task 415).
Each case holds a state with a full core of 7,168 and a full orbit of 1,024 in the current attesting set, as `state.ssz_snappy`.
Its `data.yaml` holds the period and what the period reads: the core and active totals and the exit, activation, consolidation and core entry churn limits.
`capped_ring` holds every member at 2,048 ETH, and the period is 1,116 epochs; `orbit_32_eth` holds the orbit at 32 ETH, and the period is 1,223 epochs.
The family `pq-ws-period` decodes each state and compares EthLib's period and those six reads.
`generator/pq_vectors/test_pq_ws_period_vectors.py` writes them: run the generator command above at `eda0e51e7`, with `--preset=mainnet` and that file as the test path.
Two runs give the same bytes.

The nine `core_*` cases hold the core at 1,024, 512 or 128 ETH a member, and the orbit capped at 2,048 ETH, at the core's balance, or at 32 ETH (pq-orbit-swarm task 489).
Their periods are 965, 1,037 and 1,146; 824, 1,037 and 1,065; and 467, 501 and 504 epochs.
`test_ws_period_core_rows` writes them and asserts each period, and the exit, activation and consolidation churn limits of the capped and uniform rings.
They come from the same file at pq-orbit `ca2ef0242a08c50e0cca85571d652130858fdae7`, the ring pin, where `make build` needs uv 0.13.4 or later.
There the two earlier cases come out byte-identical, and two runs give the same bytes.

`general/pq/xmss/verify/` pins that `xmss_verify` accepts a valid signature at any leaf.
The check reads no leaf, since the specification has no `XMSS_RESERVED_LEAVES`.

- `verify_leaf_32256`, `verify_leaf_32767` and `verify_leaf_32768` hold valid signatures at those leaves, and the output is `true`.
- `verify_leaf_32768_wrong_message` holds the same signature as `verify_leaf_32768` over another message, and the output is `false`, so the signature still decides.

Each `data.yaml` holds a 40-byte `pubkey`, a 40-byte `message` and a 2264-byte `signature` in hex.
It also holds the boolean `output` of `xmss_verify`.
The leaf of a signature is its first four bytes, little-endian.

`general/pq/xmss/sign/` pins `xmss_sign` at `196f71028467b7ca50673f33ed70dee65070a78a`, with the test key pruned to the leaves 32,256 to 33,279.
Each `data.yaml` holds the 32-byte seed `privkey`, the `leaf_index`, the first and last leaf of the key as `key_first_leaf` and `key_last_leaf`, and a 40-byte `message`.
It also holds the 2264-byte `signature` that `xmss_sign` returns, or `raises: true` where it raises.

- `sign_leaf_32256`, `sign_leaf_32768` and `sign_leaf_33279` sign at the first, a middle and the last leaf of the key of `privkeys[0]`.
- `sign_other_key_leaf_32768` signs with the key of `privkeys[1]`.
- `leaf_below_key` and `leaf_above_key` sign at leaves 32,255 and 33,280, outside the key, and `leaf_index_2_pow_32` at leaf `2^32`; all three raise.

`minimal/pq/signing/<duty>/` pins the six PQ duties that call `xmss_sign`, at the same commit and with the same test keys.
Each case holds the PQ `BeaconState` of the minimal preset in `pre.ssz`, the object that the duty signs in `object.ssz`, both in plain SSZ, and a `data.yaml` as above, without the message.
Each duty has a case at leaf 32,768 and a case at leaf 33,279, the last leaf of the key.

- `block`: `get_block_signature` of the block of the next slot, by its proposer; `leaf_outside_key` signs at leaf 32,255 and raises.
- `attestation`: `get_attestation_signature` of the data of the first committee of the slot, by its first member.
- `payload_attestation_message`: `get_payload_attestation_message_signature` of a message of validator 0.
- `proposer_preferences`: the signature of `get_signed_proposer_preferences` of validator 0 for the next slot; the object is the preferences that the duty returns, with their dependent root.
- `execution_payload_bid`: `get_execution_payload_bid_signature` of a bid of builder 0, with the XMSS key that the builder registered.
- `execution_payload_envelope`: `get_execution_payload_envelope_signature` of a self-build envelope, by the proposer of the latest block.

The domains of the preferences and of the bid read the fork version of an epoch from the schedule of the tests, which puts every fork at epoch 0.

`minimal/pq/epoch_processing/attesting_set_update/pyspec_tests/` pins the drift-weighted core churn of `compute_core_indices_and_update_churn` (pq-orbit 5f07d0fe8, under the generation pin below).
A core validator stays while active, a slashed one until its exit epoch, and a departure adds no entry budget.
A free seat costs the entrant's effective balance; a displacement adds twice the displaced validator's.
The budget is the carry plus the exit churn, kept only while an entrant waits, and unchanged during a leak.
The 14 cases are the spec's own reference tests of `test/pq/epoch_processing/test_process_attesting_set_update.py`, and the family `pq-reftests` runs them; "How the cases were produced" gives the commit and the command.
The seven EthLib cases that pinned the rule before that commit (a departure funding its seat, and a leak banking up to `MAX_EFFECTIVE_BALANCE_PQ`) are removed, with their family `pq-attesting-set-update`: the new rule gives other bytes for each.

`minimal/pq/operations/withdrawals/` pins `process_withdrawals` for an exited builder whose queue is longer than one payload.
Each case `builder_withdrawable_with_long_queue_step_<k>` holds the PQ `BeaconState` of the minimal preset before and after the call `k`, in plain SSZ, as `pre.ssz` and `post.ssz`.
Over the three calls the builder is paid exactly its balance.

`minimal/pq/validator/block_attestations/` pins `compute_block_attestations`, the honest proposer's collector of single attestations (spec `f48ccf95a960324edc3b5986b9bd690e4cebeca0`, `validator.md` :348–389 and :421–440).
At that commit the collector skips an orbit single once it holds `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` orbit singles.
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
`invalid_block_over_orbit_limit_0` passes at the preset's limit of 16, with three, and fails with `tooManyOperations 3 2` at a limit of 2, as `test_invalid_block_over_orbit_limit` requires of its block.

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
Apart from the three slashing-limit block cases, no case here changes at that commit.
The generator's cases, the block attestation cases among them, and the 28 reference cases that run there have the same bytes at `f66bfa8c9` and at its parent `585ec6e07`, since none of their states holds the root of an attestation.
The fork cases come from `196f71028`, which already has the list.

`minimal/pq/<runner>/<handler>/pyspec_tests/` holds reference tests in `ssz_snappy` encoding.
The family `pq-reftests` runs them.
Each case holds `pre.ssz_snappy`, its input and, when the step succeeds, `post.ssz_snappy`; `config.yaml` gives the configuration of the test.

- `operations`: `consolidation_request/switch_from_compounding_is_ignored`.
  The request leaves the state unchanged when the validator already compounds.
- `operations`: `consolidation_request/switch_to_compounding_with_excess`.
  A 0x01 validator with 1 ETH above `MIN_ACTIVATION_BALANCE` switches to compounding, and its excess waits as a pending deposit whose signature is 96 zero bytes.
- `operations`: `proposer_slashing/slash_proposer_outside_attesting_set` and `invalid_proposer_outside_attesting_set_unsigned_header`.
- `epoch_processing`: `proposer_lookahead/proposers_exclude_slashed`.
- `epoch_processing`: the 14 `attesting_set_update` cases of pq-orbit `8474b4377e38dbdbff3064bfce86d9ce35723420`, listed above.
- `epoch_processing`: `justification_and_finalization/orbit_target_votes_do_not_justify` and `core_justifies_without_orbit` distinguish core from full attesting set stake.
- `fork`: `fork/fork_carries_exit_and_consolidation_queues` and `fork_post_upgrade_consolidation_not_swept_while_queued`, which pin the exit and consolidation queues that the upgrade carries.
- `operations`: the empty-registry and reused-slot builder deposit cases pin the immediate exit.
- `operations`: the builder entry cases pin matching and conflicting bindings, name reuse and fresh keys, including the all-zero key.
- `operations`: the twelve `builder_preregistration_request` cases pin `process_builder_preregistration_request`: a stored binding and its expiry, a full list and its last place, a key already preregistered, the refused keys of a builder, of a builder deposit and of an exiting builder, a returning builder, and three keys that only builders are checked against: a validator's key, a key preregistered for a validator, and a new key while the validator list is full.
- `epoch_processing`: `rewards_and_penalties/orbit_flag_deltas_scaled_inactivity_not` distinguishes the scaled flag deltas from the unscaled inactivity penalty.
- `epoch_processing`: `orbit_inactivity_penalty_not_scaled_in_leak` checks that an orbit member pays its inactivity penalty without the 8/3 flag penalty multiplier.
- `fork`: `fork_unregistered_exited_validator_keeps_exit` and `fork_orbits_drawn_per_epoch` pin the preserved exit and separate orbit draws.
- `epoch_processing`: the pending deposit top-up case pins the balance of an existing validator.
- `fork`: `fork_rank_cut_with_ties` pins both upgrade cores to the seed of the upgrade epoch.
- `fork`: `fork_drops_unfinalized_registrations` keeps a registration written at the finalized slot and drops one written a slot later, whose validator takes its derived key and exits.
- `fork`: `fork_drops_unfinalized_builder_registrations` does the same for builders: a builder registered at the finalized slot keeps its key, and one registered a slot later takes its derived key and becomes withdrawable at the upgrade epoch.
- `fork`: `fork_branches_agreeing_on_finality_share_keys` upgrades one branch of two that split after the finalized checkpoint; the test asserts that both give each index the same key or the derived key.
- `fork`: `fork_next_epoch_keeps_core_against_tied_activation` checks that an equal-balance validator activated next epoch cannot win a core seat on rank.
- `fork`: `fork_next_epoch_keeps_core_against_larger_activation` checks the same rule with a 64 ETH entrant and a 32 ETH incumbent.
- `fork`: `fork_ptc_window_matches_smaller_selection` checks that each committee of the epoch before the upgrade is Heze's draw cut to `PTC_SIZE_PQ` members.
- `fork`: `fork_no_registrations` registers only the last `SLOTS_PER_EPOCH` validators, the fewest with which the upgrade can draw every committee of the window, and checks that the others exit.
- `operations`: `attestation/proposer_reward_is_eighth_of_attesters_base_reward` pins the proposer share for all three flags.
- `epoch_processing`: `rewards_and_penalties/full_participation_pays_flag_share_of_base_reward` pins the new flag weights.
- `epoch_processing`: `rewards_and_penalties/flag_rewards_weigh_previous_attesting_set` replaces a heavy orbit member with a light one and checks the previous-epoch denominator.

`minimal/heze/<runner>/<handler>/pyspec_tests/` holds Heze reference tests in the same format, which the family `pq-reftests` also runs on a Heze state.

- `operations`: three `builder_pq_registration_request` cases of `test/heze/block_processing/test_process_builder_pq_registration_request.py` at `621f48f1c7ee707eff97cd5f0300d0cac26a6b57`, where `BuilderPQRegistration` gains `slot` and each write records `state.slot` (upstream consensus-specs PR 5990).
  `process_builder_pq_registration_request__records_slot` moves the state three slots on and appends a registration; `__overwrite_updates_slot` overwrites one, writing the new data and slot; and `__resubmission_keeps_slot` resubmits the registered data, which is refused, so the slot of the first write stays.
  Without the field all three cases disagree, since two start from a state that holds a registration; with the field but a write of slot 0, the first two disagree.

## Regenerated when PQ keeps Electra's cap

At `3ae1fd48777b1adaa6f71089de0563cf399a6127` PQ keeps Electra's maximum effective balance, from c49bb00df.
The balance-weighted draws compare against `MAX_EFFECTIVE_BALANCE_ELECTRA`, so the proposer lookahead and the payload timeliness committees of a PQ state can change, and with them its cases; nearly every case changed.
Every case of `minimal/pq/` outside `epoch_processing/attesting_set_update` comes from that commit, each from a test that passes there, except the cases below that name a later pin.
Its specification differs from c49bb00df only in formatting and comments, and from the earlier pins by c49bb00df and the test changes that landed before it.

- The reference cases outside `attesting_set_update`: the command below at that commit, after `make build`, runs the 45 tests that write them; all 45 pass there.
  Copy `$REF/minimal/pq/{operations,epoch_processing,fork,sanity}` under `minimal/pq/`.

  ```bash
  cd tests/core/pyspec/eth_consensus_specs/test
  PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
    --reftests --reftests-output="$REF" \
    'pq/block_processing/test_process_attestation.py::test_proposer_reward_is_eighth_of_attesters_base_reward[minimal]' \
    'pq/block_processing/test_process_builder_deposit_request.py::test_new_builder_gets_the_key_its_deposit_names[minimal]' \
    'pq/block_processing/test_process_builder_deposit_request.py::test_returning_builder_keeps_its_key_after_index_reuse[minimal]' \
    'pq/block_processing/test_process_builder_deposit_request.py::test_new_builder_with_all_zero_key[minimal]' \
    'pq/block_processing/test_process_builder_deposit_request.py::test_builder_deposit_matching_preregistration_consumes_it[minimal]' \
    'pq/block_processing/test_process_builder_deposit_request.py::test_builder_deposit_mismatching_preregistration_discarded[minimal]' \
    'pq/block_processing/test_process_builder_deposit_request.py::test_returning_builder_preregisters_against_front_run[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_stored[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_refuses_builder_key[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_refuses_deposited_key[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_refuses_exited_builder_key[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_expires[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_full[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_takes_last_place[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_validator_preregistrations_full[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_already_preregistered[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_returning_builder[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_validator_key[minimal]' \
    'pq/block_processing/test_process_builder_preregistration_request.py::test_builder_preregistration_validator_preregistered_key[minimal]' \
    'pq/block_processing/test_process_consolidation_request.py::test_switch_from_compounding_is_ignored[minimal]' \
    'pq/block_processing/test_process_proposer_slashing.py::test_slash_proposer_outside_attesting_set[minimal]' \
    'pq/block_processing/test_process_proposer_slashing.py::test_invalid_proposer_outside_attesting_set_unsigned_header[minimal]' \
    'pq/epoch_processing/test_process_justification_and_finalization.py::test_orbit_target_votes_do_not_justify[minimal]' \
    'pq/epoch_processing/test_process_justification_and_finalization.py::test_core_justifies_without_orbit[minimal]' \
    'pq/epoch_processing/test_process_proposer_lookahead.py::test_proposers_exclude_slashed[minimal]' \
    'pq/epoch_processing/test_process_rewards_and_penalties.py::test_full_participation_pays_flag_share_of_base_reward[minimal]' \
    'pq/epoch_processing/test_process_rewards_and_penalties.py::test_flag_rewards_weigh_previous_attesting_set[minimal]' \
    'pq/epoch_processing/test_process_rewards_and_penalties.py::test_orbit_inactivity_penalty_not_scaled_in_leak[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_rank_cut_with_ties[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_carries_exit_and_consolidation_queues[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_post_upgrade_consolidation_not_swept_while_queued[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_next_epoch_keeps_core_against_tied_activation[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_next_epoch_keeps_core_against_larger_activation[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_unregistered_exited_validator_keeps_exit[minimal]' \
    'pq/fork/test_pq_fork_attesting_set.py::test_fork_orbits_drawn_per_epoch[minimal]' \
    'pq/fork/test_pq_fork_basic.py::test_fork_no_registrations[minimal]' \
    'pq/fork/test_pq_fork_basic.py::test_fork_ptc_window_matches_smaller_selection[minimal]' \
    'pq/fork/test_pq_fork_finalized_registrations.py::test_fork_drops_unfinalized_registrations[minimal]' \
    'pq/fork/test_pq_fork_finalized_registrations.py::test_fork_branches_agreeing_on_finality_share_keys[minimal]' \
    'pq/sanity/test_blocks.py::test_attester_slashings_of_one_validator_at_count_limit[minimal]' \
    'pq/sanity/test_blocks.py::test_invalid_attester_slashing_signatures_over_limit[minimal]' \
    'pq/sanity/test_blocks.py::test_invalid_attester_slashing_signatures_one_over_limit[minimal]' \
    'gloas/epoch_processing/test_process_pending_deposits.py::test_process_pending_deposits__existing_validator_valid_non_builder_topup[minimal]' \
    'gloas/block_processing/test_process_builder_deposit_request.py::test_process_builder_deposit_request__new_builder_empty_registry[minimal]' \
    'gloas/block_processing/test_process_builder_deposit_request.py::test_process_builder_deposit_request__reuses_exited_builder_slot[minimal]'
  ```

  The `attesting_set_update` cases come from `8474b4377e38dbdbff3064bfce86d9ce35723420`, which carries both c49bb00df and the drift-weighted core churn, as their own section says.
- `rewards_and_penalties/orbit_flag_deltas_scaled_inactivity_not`, the one instrumented case, is not among the 45: its test is now `test_orbit_flag_deltas_scaled_inactivity_not` in `test/pq/unittests/test_attesting_set.py`. Copy that file to `test/pq/epoch_processing/test_process_rewards_and_penalties_x.py`, yield `pre` and `post` around `process_rewards_and_penalties`, run the same pytest options on that file with `-k test_orbit_flag_deltas_scaled_inactivity_not` in place of the node IDs, and move the case from `rewards_and_penalties_x` to `rewards_and_penalties`.
- The generator's cases: the generator command below at that commit; its 29 tests passed.
- The three Heze `builder_pq_registration_request` cases and the cases of `general/pq/xmss/` regenerate byte for byte at that commit.

`effective_balance_updates/stored_cap_below_effective_balance` is removed with its test.

The fork-choice tests of `fork_choice/test_upgrade.py` and the two unit tests of `unittests/test_fork_choice_upgrade.py` cross the upgrade or are unit tests, so they are not kept here.

## The pq-orbit test batch: consensus-specs PRs 8 and 10 to 29

pq-orbit-swarm task 406 takes the new cases of these pull requests, which merged into pq-orbit with the batch at `3ae1fd48777b1adaa6f71089de0563cf399a6127` (PRs 10 to 29) and in ff59f2288 (PR 8).
Each case below is either kept, because a family reads it, or listed with the reason no family reads it.
Of the bindings' pytest suites only `bindings/python/tests/consensus/test_pq_signing.py` reads this directory, its `minimal/pq/signing` cases; the others read the upstream release archives, so none of them reads a case of this batch.

### Kept, from `3ae1fd48777b1adaa6f71089de0563cf399a6127`

Each case comes from its own test at that commit, after `make build`, with the reference-test command below and its test path as `cd tests/core/pyspec/eth_consensus_specs/test` gives it; every test named passes there.

```bash
cd tests/core/pyspec/eth_consensus_specs/test
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" \
  'pq/block_processing/test_process_attestation.py::test_proposer_reward_scales_previous_epoch_orbit_attester[minimal]' \
  'pq/block_processing/test_process_attestation.py::test_invalid_signatures_one_extra_within_committee[minimal]' \
  'pq/block_processing/test_process_attestation.py::test_invalid_signatures_one_short_within_committee[minimal]' \
  'pq/fork/test_pq_fork_basic.py::test_fork_many_next_epoch[minimal]' \
  'pq/fork/test_pq_fork_basic.py::test_fork_random_large_validator_set[minimal]' \
  'pq/fork/test_pq_fork_basic.py::test_fork_random_low_balances[minimal]' \
  'pq/fork/test_pq_fork_basic.py::test_fork_random_misc_balances[minimal]' \
  'pq/sanity/test_blocks.py::test_attestation_and_slashing_signatures_at_limit[minimal]' \
  'pq/sanity/test_blocks.py::test_invalid_attestation_and_slashing_signatures_over_limit[minimal]'
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=general --fork=pq \
  --reftests --reftests-output="$REF" pq/xmss/test_verify.py
```


- `operations/attestation` (family `pq-reftests`), from `pq/block_processing/test_process_attestation.py`:
  `proposer_reward_scales_previous_epoch_orbit_attester` (PR 12), `invalid_signatures_one_extra_within_committee` and `invalid_signatures_one_short_within_committee` (the batch's 1b13fad50).
- `fork/fork` (family `pq-reftests`), from `pq/fork/test_pq_fork_basic.py` (PR 14): `fork_many_next_epoch`, `fork_random_large_validator_set`, `fork_random_low_balances` and `fork_random_misc_balances`.
- `sanity/blocks` (family `pq-slashing-blocks`), from `pq/sanity/test_blocks.py` (PR 21): `attestation_and_slashing_signatures_at_limit` and `invalid_attestation_and_slashing_signatures_over_limit`.
  The invalid case carries 129 attestation signatures, its slashing signatures included, against the minimal limit of 128.
- `general/pq/xmss/verify` (family `pq-xmss-verify`), from `pq/xmss/test_verify.py` (PR 15): the eight `xmss_verify_*` cases.
  They take no preset: the second command writes them under `general/pq/xmss/verify/xmss/`, and they are copied one level up, beside the earlier verify cases.
  `xmss_verify_invalid_wrong_length` gives a 2,263-byte signature, which does not decode as an `XMSSSignature`, so it does not verify.

The family readers changed for two of these cases, with no change to EthLib:
- `pq-xmss-verify` reads the expected `output` as exactly `true` or `false`. For a signature that is not 2,264 bytes it requires that `decodeSignature` returns none and that the case expects `false`; a 2,264-byte signature still goes to `leanXmssVerify`. Before, it failed every input that was not 1,894 bytes.
- `pq-slashing-blocks` reads the count and the limit of an invalid block from the block's operations and the preset. Before, it expected 65 or 66 signatures against 64.

Both new cases failed with the old readers.

### Kept, from ff59f2288

These cases come from pq-orbit `ff59f22885e060ff0ac2e9e54a54689ec109eb6e`, the merge of PR 8, which also carries the drift-weighted core churn of 5f07d0fe8 that EthLib mirrors.
Each comes from its own test there, after `make build`; all five pass.

```bash
cd tests/core/pyspec/eth_consensus_specs/test
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" \
  'pq/epoch_processing/test_process_preregistration_expiry.py::test_builder_preregistration_expiry[minimal]' \
  'pq/epoch_processing/test_process_preregistration_expiry.py::test_builder_preregistration_expiry_boundary[minimal]' \
  'pq/epoch_processing/test_process_preregistration_expiry.py::test_builder_preregistration_expiry_after_empty_epochs[minimal]' \
  'pq/epoch_processing/test_process_preregistration_expiry.py::test_validator_and_builder_preregistration_expiry[minimal]' \
  'pq/sanity/test_slots.py::test_top_up_at_epoch_end_ranks_candidate_into_core[minimal]'
```

- `epoch_processing/preregistration_expiry` (family `pq-reftests`), the four cases new with PR 8: `builder_preregistration_expiry`, `builder_preregistration_expiry_boundary`, `builder_preregistration_expiry_after_empty_epochs` and `validator_and_builder_preregistration_expiry`.
  The exports have no such epoch step, so the family calls `processPreregistrationExpiry` itself.
  The two validator-only cases of the file predate the batch and are not taken here.
- `sanity/slots/top_up_at_epoch_end_ranks_candidate_into_core` (family `pq-reftests`, PR 12): the family runs the case's slots through `processSlots` with the case's configuration, as the export of `processSlots` does.
  At `3ae1fd487` the case's test configured the core entry churn through the consolidation quotient, before 5f07d0fe8, and that case disagrees with EthLib's core update; the bytes of ff59f2288 agree, and e8d281ddb gives the same bytes.

### Not read by any family

- `random/random`, `randomized_0` to `randomized_15` (PR 13, `pq/random/test_random.py`): each runs a sequence of blocks; `pq-slashing-blocks` runs only a block's first block with signatures accepted.
- `transition/core`, `transition_stake_totals` (PR 28, `pq/transition/test_stake_totals.py`) and `transition_earlier_forks_at_genesis` (`pq/transition`, the batch's 819da3f6a), and the 22 generic Heze-to-PQ transition cases that PR 14 enables in `altair/transition/` and `deneb/transition/` at `--fork=pq`: these need a multi-block dispatch that reaches PQ, and the per-block fork parser of the exports (`Exports/Transition.lean`, `Exports/Parameters.lean`) stops at Hegotá.
- `fork_choice/upgrade/fork_choice_ptc_redrawn_at_f_and_f_plus_1` (PR 22, `pq/fork_choice/test_upgrade.py`), and the `config.yaml` that PR 11 adds to the upgrade cases: the PTC case needs a fork-choice store anchored at Heze, with ticks, blocks from both forks and payload votes, and no family builds one.
- `networking/gossip_beacon_attestation`: all five cases, `committee_from_head_state_not_checkpoint_state` (PR 20), `valid_target_one_epoch_before_head_state` (PR 12), `ignore_target_older_than_head_state_holds`, `valid_two_epochs_after_head_state` and `ignore_two_epochs_back_within_clock_disparity`, each with the prefix `gossip_beacon_attestation__`: no family runs a PQ gossip case.
- `fast_confirmation` (PR 10): 193 tests of `phase0/fast_confirmation/` run at `--fork=pq`; no family runs a fast-confirmation case. Five of them fail from 5f07d0fe8 until e8d281ddb (task 418), and pass on e8d281ddb.
- Mainnet: PR 17 runs seven tests on the mainnet preset and PR 25 fixes five tests at mainnet generation; no stateful PQ family reads mainnet fixtures, since each reads the minimal preset, and the XMSS families take no preset.
- Unit tests, which write no case: `pq/unittests/test_pq_mutation_gaps.py` (PR 16), the unit tests of PR 17, `test_gossip_head_state_signer.py` (PR 19), `test_attesting_set.py` (PR 23), `test_payload_vote_counts.py` (PR 29), and the churn-limit and validator unit tests of PR 25.
- Changes to cases already kept: PR 18 gives the invalid signature-limit blocks their state root, PR 23 removes the empty `attesting_set_update` cases, and PRs 24, 26 and 27 run config-dependent fork and epoch cases under their fork's config. The kept PQ cases already come from `3ae1fd487` or later, so they carry these changes.

## How the cases were produced

The tests in `generator/pq_vectors/` run on the executable PQ specification and write the cases.
Each test also asserts the claim of its cases, so a run that writes them has checked them.
The withdrawal cases follow `test_builder_withdrawable_with_queue_longer_than_a_payload_is_not_overpaid` in `test/pq/unittests/test_exited_builder_withdrawals.py`, one case per call.
The block attestation cases are written by `generator/pq_vectors/test_pq_block_attestation_vectors.py`.
It runs the five unit tests of the specification unchanged and records each call they make to `compute_block_attestations`, so the expected attestations are those that the specification's own tests assert on.
Its four scenarios, `test_block_attestations_slashing_of_three_indices`, `test_block_attestations_slashings_at_the_limit`, `test_block_attestations_slashings_over_the_limit` and `test_block_attestations_slashings_at_the_slashing_limit`, run on the state of the specification's test of slashings, and each asserts the claim listed above.
Every expected result is what the executable specification returned or raised.

- Repository: [`ethlabs-org/consensus-specs`](https://github.com/ethlabs-org/consensus-specs)
- Branch: `pq-orbit`
- Generation commit: `4f23e3e64ac8de2f2222257263b59bb4205b8315` by default; a suite that names another pin below uses that pin.
- leanXMSS: `py-lean-pq` `0.23.0b3`, a beta that uses pruned keys in these tests; every case now comes from `0.24.0b1` ("Regenerated at 160-bit leanXMSS").

Every case uses the generation commit, except the cases of `minimal/pq/fork/` and the suites that name another pin: the `attesting_set_update` cases, the slashing-limit block cases, the block attestation cases, the signature list roots, the four `rewards_and_penalties` cases, the twelve `builder_preregistration_request` cases and the three Heze `builder_pq_registration_request` cases.
This covers every case of `minimal/pq/<runner>/<handler>/pyspec_tests/` and every case that the generator writes.
At that pin the PQ state holds no registration lists, and the stored core is in core rank order.
At that pin two reference cases have new names: `fork_carries_exit_and_consolidation_queues` replaces `fork_restarts_exit_queue_carries_consolidation_queue`, and `new_builder_with_all_zero_key` replaces `new_builder_with_all_zero_key_is_registered`.
For `orbit_flag_deltas_scaled_inactivity_not`, yield `pre` before and `post` after the reward step of the spec test without changing the assertions, then place the case under `rewards_and_penalties`.
The builder deposit and pending deposit cases are in the Gloas test directory, and run with `--fork=pq`.

The cases of `general/pq/xmss/sign` and `minimal/pq/signing` use `196f71028467b7ca50673f33ed70dee65070a78a`.
`generator/pq_vectors/test_pq_signing_vectors.py` writes them: run the generator command above in a checkout of that commit, with that file as the test path.
Each expected signature is what the specification returned, and each test asserts that it verifies under the key that the state registers for its signer.

The original ring pin is `bc90a2e25df9ef8b4d6070fcd616b9c0fbad5590`; the Python binding tests cite it, and no case uses it any more.
From `196f71028467b7ca50673f33ed70dee65070a78a` the upgrade draws the payload timeliness committees of the upgrade epoch and the next from the upgraded state, so every case of `minimal/pq/fork/fork/` comes from that commit, with the same commands.
There, the fourteen earlier fork cases keep their `pre.ssz_snappy`.
Their `post.ssz_snappy` differs only in `ptc_window`, at the positions of the upgrade epoch and the next, 8 to 23 on minimal; the first 8 positions keep their committees.
Two cases named above with the window were new there: `fork_ptc_window_matches_smaller_selection` and `fork_no_registrations`, which `196f71028` changes.

From `dcf80de991b39b547e913441b86db00fafdf687a` the upgrade no longer merges consolidation registrations, so the cases that pinned the merge are removed: the Heze known answer `merge_consolidation_registrations/merge_retargets_pending_operations`, the six fork cases `fork_merge_above_cap`, `fork_merges_validators_sharing_a_key`, `fork_deposit_to_merged_validator`, `fork_invalid_consolidation_entries_dropped`, `fork_unfinalized_consolidation_not_merged` and `fork_ptc_redrawn_without_merged_sources`, and `operations/withdrawals/merged_target_swept_to_stored_cap`.
At that commit the same commands pass and write the cases of `minimal/heze/` byte for byte as committed; the kept fork cases come from `3ae1fd487` and `ab9d310cc` since PQ keeps Electra's cap.
They are `make test reftests=true preset=minimal debug=true`, with `fork=pq` and the eleven kept fork tests as `k`, then with `fork=heze` and the three `builder_pq_registration_request` tests.

`fork_drops_unfinalized_builder_registrations` comes from `ab9d310cc46eaeaf88d643bf84853e96185a856a`, where the upgrade drops unfinalized builder registrations too.
That commit carries c49bb00df and 5f07d0fe8, so its upgrade reads Electra's cap and the drift-weighted core churn, as EthLib does.
In a checkout of it, after `make build`, run the reference-test command above with the test path `tests/core/pyspec/eth_consensus_specs/test/pq/fork`.
Its 37 tests pass; the run writes this case and writes the eleven kept fork cases byte for byte as committed.

`switch_to_compounding_with_excess` comes from `c9ff9d9a8babc466224ff0d508df783d1e932274`.
In a checkout of it, after `make build`, run the reference-test command above with the test node ID `electra/block_processing/test_process_consolidation_request.py::test_switch_to_compounding_with_excess[minimal]`.
The test passes and writes this case. Its `queue_excess_active_balance` is the same at `ab9d310cc`.

The block attestation cases use `f48ccf95a960324edc3b5986b9bd690e4cebeca0`, the pin of the orbit signature cap: run the same command in a checkout of that commit, with `test_pq_block_attestation_vectors.py` as the test path.
The eleven earlier cases were generated at `55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495`, and the run at `f48ccf95a` writes the same bytes; their `data.yaml` gains the orbit limit.
The ten of them other than `slashings_at_the_slashing_limit_0` were first generated at `fcf6be6872e91266d3b3d73228f8ffb652668c17`.
`slashings_at_the_slashing_limit_0` needs `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK`, which `55b1cd6c3` adds, and the two orbit cases need the orbit cap of `f48ccf95a`.
At an earlier commit, where `compute_block_attestations` takes no attester slashings, `test_pq_block_attestation_vectors.py` skips itself.

At the generation commit `xmss_verify` accepts any leaf, and the signature checks read the XMSS key from the validator record.
The test key starts at leaf 32,256, so no case signs below that leaf.
The generator writes every case of `general/pq/xmss/verify` and `operations/withdrawals` byte for byte as committed.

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
At the generation commit, add `-k 'not signature_list'`: `test_pq_signature_list_vectors.py` needs the list type of `f66bfa8c9`.

The reference tests use the command below, with `make build` done at their recorded commit.
The reference cases at `4f23e3e64ac8de2f2222257263b59bb4205b8315` came from one run of it, with `$CASES` the `or` of every kept case's test name, and the test paths `test/pq`, `test/gloas/epoch_processing/test_process_pending_deposits.py` and `test/gloas/block_processing/test_process_builder_deposit_request.py`.

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" -k "$CASES" \
  tests/core/pyspec/eth_consensus_specs/test/pq
```

Copy `$REF/minimal/pq/{operations,epoch_processing,fork}` under `minimal/pq/`.

The three Heze `builder_pq_registration_request` cases use `621f48f1c7ee707eff97cd5f0300d0cac26a6b57`.
Run the reference-test command above in a checkout of that commit, after `make build`, with `--fork=heze` in place of `--fork=pq`, `-k "records_slot or overwrite_updates_slot or resubmission_keeps_slot"` and the test path `tests/core/pyspec/eth_consensus_specs/test/heze/block_processing/test_process_builder_pq_registration_request.py`.
Copy `$REF/minimal/heze/operations/builder_pq_registration_request` under `minimal/heze/operations/`.

The four `rewards_and_penalties` cases and the twelve `builder_preregistration_request` cases use `0baaf2e949a22695ef5c24e1ed1b9a6ed5d034f3`.
That commit weighs the source, target and head flags 15, 26 and 15, and it holds the reference tests of `process_builder_preregistration_request`.
Run the same command in a checkout of that commit, after `make build`, with `-k "test_full_participation_pays_flag_share_of_base_reward or test_flag_rewards_weigh_previous_attesting_set or test_orbit_inactivity_penalty_not_scaled_in_leak or test_orbit_flag_deltas_scaled_inactivity_not"`.
For the last case, yield `pre` and `post` around the reward step as above; the run writes it under `attesting_set_update`.
For the preregistration cases, run it without `-k` on `tests/core/pyspec/eth_consensus_specs/test/pq/block_processing/test_process_builder_preregistration_request.py`, and copy `$REF/minimal/pq/operations/builder_preregistration_request`.
Between the generation commit and that commit, `specs/_features/pq/beacon-chain.md` changes the two weights and no other rule: its other changes are notes and a set lookup in `process_attesting_set_update`.
Three of the cases advance the state through epochs that apply the weights, so their states before the step change too.
The state before the step of `orbit_flag_deltas_scaled_inactivity_not` is unchanged, byte for byte, and only its `post.ssz_snappy` changes.
The XMSS signatures come from the specification's own leanXMSS library, with the test key `privkeys[0]`.
The generator does not import EthLib.

The `attesting_set_update` cases come from pq-orbit `8474b4377e38dbdbff3064bfce86d9ce35723420`, whose core update is that of 5f07d0fe8 unchanged.
In a checkout of that commit, `make test reftests=true preset=minimal fork=pq k=test_process_attesting_set_update` runs the file's 14 tests; all 14 pass there and write the 14 cases under `reftests/minimal/pq/epoch_processing/attesting_set_update/pyspec_tests/`, which are copied unchanged.
None of them is a mainnet test.
