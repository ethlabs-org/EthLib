# PQ known answers

These cases pin rules of the PQ specification that its released vectors do not cover yet.
`lake exe known-answers` runs them through EthLib's compiled specification, in the families `pq-xmss-verify`, `pq-pending-consolidations`, the three `pq-*-signature` families and `pq-reftests`.

## The cases

`general/pq/xmss/verify/` pins the reserved leaves of `xmss_verify`.
A leaf below `XMSS_RESERVED_LEAVES` = 2^15 = 32,768 signs only the messages of system contracts, so no signature at such a leaf is accepted.

- `verify_leaf_0` and `verify_leaf_32767` hold valid signatures at reserved leaves, and the output is `false`.
- `verify_leaf_32768` holds a valid signature at the first leaf that is not reserved, and the output is `true`.
- `verify_leaf_32768_wrong_message` holds the same signature over another message, and the output is `false`, so at that leaf the signature still decides.

Each `data.yaml` has an `input` with a 32-byte `pubkey`, a 32-byte `message` and a 2404-byte `signature`, in hex, and the boolean `output` of `xmss_verify`.
The leaf of a signature is its first four bytes, little-endian.

`minimal/pq/epoch_processing/pending_consolidations/handing_over_target/` pins the gate of `increase_frozen_effective_balance`.
A pending consolidation moves stake into a validator that hands its seat over and still attests.
That validator is not in the reserve, so its effective balance does not rise.
`pre.ssz` is the PQ `BeaconState` of the minimal preset before `process_pending_consolidations`, and `post.ssz` the state after it, both in plain SSZ.

`minimal/pq/signatures/<kind>/` pins the leanXMSS signature checks of the messages that moved to XMSS at PQ.
Each case holds the PQ `BeaconState` of the minimal preset in `pre.ssz`, the signed object in `signed_<kind>.ssz`, both in plain SSZ, and the verdict of the check as `output` in `data.yaml`.

- `execution_payload_envelope` pins `verify_execution_payload_envelope_signature`.
  A self-build is signed with the XMSS key of the proposer of the latest block, and `builder` with the XMSS key of builder 0.
  The cases signed at the reserved leaf 0, or with the key of another validator, give `false`.

- `payload_attestation_message` pins the leanXMSS check of a PTC message in `on_payload_attestation_message`.
  The message of validator 0 is signed over its data under `DOMAIN_PTC_ATTESTER`, with the XMSS key of the validator.
  The cases signed at the reserved leaf 0, or with the key of validator 1, give `false`.

- `proposer_preferences` pins the leanXMSS check of the `proposer_preferences` gossip topic.
  The preferences of validator 0 are signed under `DOMAIN_PROPOSER_PREFERENCES` at the fork version of the proposal epoch, with the XMSS key of the validator.
  The cases signed at the reserved leaf 0, or with the key of validator 1, give `false`.
  The fork version comes from the schedule of the tests, which puts every fork at epoch 0.

`minimal/pq/<runner>/<handler>/pyspec_tests/` holds the specification's own reference tests that 11946ee99 and c3bc14806 add and that EthLib's steps run, in the layout and `ssz_snappy` encoding of consensus-specs.
Each case holds `pre.ssz_snappy`, its input and, when the step succeeds, `post.ssz_snappy`; `config.yaml` gives the configuration of the test.
The family `pq-reftests` runs thirteen cases:

- `operations`: `consolidation_request/switch_from_compounding_raises_cap`, `parent_execution_payload/parent_payload_deposit_before_preregistration`, `proposer_slashing/slash_registered_reserve_proposer` and `invalid_reserve_proposer_unsigned_header`, `validator_pq_registration_request/late_registration_key_in_pending_deposit`, `withdrawals/merged_target_swept_to_stored_cap`.
- `epoch_processing`: `proposer_lookahead/proposers_exclude_slashed_unregistered_and_unfinalized`, `seat_updates/seat_booked_for_balance_above_stored_effective_balance` and `tied_holders_displaced_highest_index_first`.
- `sanity`: `slots/same_epoch_top_up_to_unregistered_new_validator`.
- `fork`: `fork/fork_slashed_validator_not_registered_late_withdrawable`, `fork_restarts_exit_queue_and_carries_consolidation_queue` and `fork_post_upgrade_consolidation_not_swept_while_queued`.

Five of them pin rules that EthLib does not yet translate, so `known-answers` prints their verdict and leaves them out of the count: `late_registration_key_in_pending_deposit`, `proposers_exclude_slashed_unregistered_and_unfinalized`, and the three fork tests, which need the restart of the exit queue.
In the two fork tests of c3bc14806 only the exit queue differs: the consolidation queue that the upgrade carries agrees.
PQ-FORK.md names each rule.

The six fork-choice tests of `fork_choice/test_upgrade.py` cross the upgrade, so they are not kept here; PQ-FORK.md lists them.

## How the cases were produced

The tests in `generator/pq_vectors/` run on the executable PQ specification and write the cases.
Each test also asserts the claim of its cases, so a run that writes them has checked them.
The consolidation case builds the state of `test_consolidation_into_handing_over_target_is_swept` in `test/pq/unittests/test_reserve.py`.

- Repository: [`ethlabs-org/consensus-specs`](https://github.com/ethlabs-org/consensus-specs)
- Branch: `pq-fast/gloas-min`
- Commit: `c3bc148065df6c489758438de8de2c1a50321fed`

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

The reference tests come from the same checkout, with `make build` done:

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=pq \
  --reftests --reftests-output="$REF" -k "<the thirteen case names>" \
  tests/core/pyspec/eth_consensus_specs/test/pq
```

Copy `$REF/minimal/pq/{operations,epoch_processing,sanity,fork}` under `minimal/pq/`.
The XMSS signatures come from the specification's own leanXMSS library, with the test key `privkeys[0]`.
The generator does not import EthLib.
