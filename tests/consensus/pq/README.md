# Izar known answers

The Izar specification has no released vectors yet, so its executable form wrote these cases.
`lake exe known-answers` runs them through EthLib's compiled specification, and exits 0 when every case agrees.

See [PQ-FORK](../../../PQ-FORK.md) for the implementation pin.
In the Lean code the fork tag of Izar is `.pq`.

## Izar cases at 619acc463

`minimal/izar/` and `mainnet/izar/` come from the Izar specification with late registration, ethlabs-org/consensus-specs `619acc463042b1a20b65029ce1685999df11fc15` (branch `izar-late-registration`).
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
They cover consolidations and each reason to refuse one, and builders with payments at and below the quorum.
They also cover the choice of the core and the orbit, and the churn queues, of which the upgrade sets the deposit balance to zero.
Four cases mix all of these at random from a fixed seed.
`invalid_no_registration` has no validator left to propose, and is rejected.

The upgrade applies the deposits still pending, in the three `leftover_*` cases.
`leftover_top_ups` tops up a registered validator, and one that the upgrade exits.
In `leftover_new_keys_exited` a new key creates one exited validator for each of its withdrawal credentials, which a second deposit with the same credentials tops up.
A deposit that names a key in the form of an XMSS key counts as a new key too.
In `leftover_bls_credentials_dropped` a deposit with `0x00` credentials creates no validator, and its amount is gone.
That rule may still change, so `write_leftover_deposits` of `izar_transition_vectors.py` writes those three cases and asserts what they show.
After a change, edit that function and run the script again.

`operations/`, for the family `izar-operations`, holds each request type that Izar processes: withdrawals, consolidations, builder exits and validator PQ registrations.
Each has a request that changes the state and one ignored request for each check.
In `validator_pq_registration_request/late_registration` a validator that the upgrade exited registers a new key.
Its balance moves to a pending deposit for that key, with the requested sweep threshold.
The request is ignored for a registered validator, another address, a slashed validator or a balance below 32 ETH.
It is also ignored from the validator's withdrawable epoch on.
`last_epoch` registers in the epoch before that one and is applied, and `withdrawable` registers in that epoch and is ignored.
Other ignored requests have a sweep threshold below the effective balance, the form of a consolidation, or a key that a validator or a pending deposit already holds.
A balance of exactly 32 ETH and a sweep threshold above the effective balance are accepted.
In `parent_execution_payload/` a full parent carries deposit requests, builder deposit requests or builder PQ registration requests.
Izar processes none of them, so the step only marks the payload available.
`operations/` also holds attestations of the core and of the orbit, proposer slashings and withdrawals.

`epoch_processing/`, for the family `izar-epoch-processing`, holds the steps of the epoch transition.
The cases of `attesting_set_update` include an entry budget at the cost of an entrant, and one below it.
In `pending_deposits/` each deposit creates a validator, once its slot is finalized, and consumes no churn.
`no_churn` applies three deposits of 2,048 ETH in one epoch.
`deposits_at_limit` applies the 32 deposits of `MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR` on minimal, and `deposit_limit` leaves the 33rd in the queue.

`sanity/`, for the family `izar-slots-and-blocks`, runs whole transitions with every signature checked.
In `slots/core_and_orbit_change` a balance rise takes a validator into the core, an exit takes one out of it, and each epoch has another orbit.
In `blocks/every_request_type` one block commits to two requests of each type, and the next block carries them.
One request of each type changes the state and the other is ignored, except the deposits and builder deposits, both of which are ignored.
The validator PQ registration that changes the state is a late registration.
In `blocks/removed_requests_have_no_effect` the parent's requests are only deposits, builder deposits and a builder PQ registration, and the block changes no validator, builder or pending deposit.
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
In a checkout of ethlabs-org/consensus-specs, with `$ETHLIB` the root of an EthLib checkout and `$OUT` an empty directory:

```bash
git checkout --detach 619acc463042b1a20b65029ce1685999df11fc15
make build
for script in izar_vectors izar_transition_vectors izar_duty_vectors; do
  PYTHONPATH=tests/core/pyspec uv run python "$ETHLIB/tests/consensus/pq/generator/$script.py" "$OUT"
done
```

Then copy `$OUT/minimal/izar` to `minimal/izar` and `$OUT/mainnet/izar` to `mainnet/izar`; two runs give the same bytes.

## Reference tests at 619acc463

`pyspec/` holds files that the specification's own tests write, unchanged.
They come from the specification of the Izar cases above, ethlabs-org/consensus-specs `619acc463042b1a20b65029ce1685999df11fc15`.
The layout is that of consensus-specs, `<preset>/<fork>/<runner>/<handler>/<suite>/<case>/`.
`lake exe known-answers` prints one family for each handler, and runs each case through EthLib's definitions.
A case agrees when EthLib gives what the files give, and rejects a step that has no state after it.

### What changed

Before PR 6104 had a deadline for late registration, the full set had 7,884 Izar cases.
At `619acc463` it has 7,892.
Every file that the tree held has the same bytes in it.
The test of a withdrawable validator, whose request was applied, is gone, and the tree did not hold its case.
Nine tests are new, and the tree holds the case of each.

Four are about late registration requests.
`registration_in_last_epoch_before_withdrawable` is applied, and `registration_of_withdrawable_validator_ignored` is ignored.
The two others are a sweep threshold above the maximum and a second request beside another pending deposit, and both are applied.

Five are about the deposits that are pending at the upgrade.
`fork_pending_top_up_deposit_with_bls_credentials` tops up a known validator, although the deposit has `0x00` credentials.
`fork_pending_top_up_deposits_over_epoch_limit` applies one deposit more than an epoch of Heze would.
In `fork_pending_top_up_deposits_after_consolidation` the source of a consolidation keeps its top-up, since the consolidation comes first.
In `fork_pending_new_validator_deposits_with_same_credentials` two new keys with the same credentials give two validators.
In `fork_pending_new_validator_deposit_with_unknown_credentials` credentials that start with `0x03` still give a validator with their address.

### A small set is here, and the full set is an archive

The specification's tests write 7,892 Izar cases on the minimal preset, and the tree holds 555 of them.
`lake exe known-answers` agreed with all 7,892 when it read the full set.

| Runner | Cases written | Cases here |
| --- | --- | --- |
| `epoch_processing` | 132 | 20 |
| `operations` | 371 | 96 |
| `rewards` | 46 | 4 |
| `fork` | 53 | 52 |
| `transition` | 31 | 30 |
| `sanity` | 79 | 12 |
| `finality` | 5 | 1 |
| `random` | 16 | 1 |
| `fork_choice` | 99 | 44 |
| `networking` | 267 | 148 |
| `fast_confirmation` | 190 | 17 |
| `ssz_static` | 6,603 | 130 |

`generator/izar_select.py` keeps the cases that the tree holds, and adds what they do not cover yet.
The nine new cases above were copied into the tree first, and it then added none.
Together the cases hold every handler, every outcome and reason of each gossip topic, and every limit of an SSZ list.
They also run each line, branch and raise site of the specification that any Izar case runs after its setup.
Every case of the changes after consensus-specs PR 6080 stays.

`generator/izar_reftests.py` regenerates the full set and packs it into one archive, with the same bytes on every run.
The archive is `izar-reftests-619acc463-minimal.tar.gz`, 129,761,264 bytes, with sha256
`787df14d39c12ad27278388d25dbd93df1ffd4f4471f6f4a059f703928225f4c`.
It is not published, so no test fetches it yet.
To run it, unpack it into `$FULL` and run `lake exe known-answers . "$FULL/pyspec"`.

To build both again, in a checkout of `619acc463`, with `$ETHLIB` the root of an EthLib checkout:

```bash
make build
generator="$ETHLIB/tests/consensus/pq/generator"
python3 "$generator/izar_reftests.py" . "$OUT" --coverage "$COVERAGE"
python3 "$generator/izar_select.py" "$OUT/tree" "$COVERAGE" "$ETHLIB/tests/consensus/pq/pyspec"
```

`izar_reftests.py` checks that the checkout is a clean one of `619acc463`.
The coverage recorder needs Python 3.14.
`izar_select.py` keeps the cases that the tree holds.
So first remove each case that the full set no longer has, and replace each one that it changed.

### What is in the tree besides

`izar/networking/*/unittests/` and `unittests/minimal/izar/validator/block_attestations/` hold calls of PRs 6086 and 6087.
Those tests write no vectors, so `generator/izar_unittest_vectors.py` records the calls while they run.

`fulu/`, `gloas/` and `heze/` hold the EIP-8560 boundary of PRs 6081 and 6090, in gossip and in `on_block`.

### What no case covers

- `genesis`, `light_client`, `merkle_proof` and `sync`: the specification writes no Izar case for them.
- The fork choice compliance tests: their generator has no Izar configuration.
- The mainnet preset.
- Fork choice across the upgrade.
  PR 6085's unit tests build a store that holds Heze and Izar blocks, and EthLib's store holds one fork's blocks.

PRs 6070 and 6082 change only the compliance generator.
The `bls`, `kzg` and `shuffling` cases depend on no fork, and other directories of `tests/` hold them.

### Where the runner departs from the vector format

A gossip case can give a `finalized_checkpoint`.
The [format](https://github.com/ethlabs-org/consensus-specs/blob/619acc463042b1a20b65029ce1685999df11fc15/tests/formats/networking/gossip_validation.md#L144-L146) puts it in the store and in every state.
At Izar the runner gives it only to the states of a later epoch than the checkpoint's.
An earlier state cannot hold it: the finality delay of its next epoch transition falls below zero.
Without this, 42 of the 49 `gossip_execution_payload_bid` cases disagree.

The specification's own [test helper](https://github.com/ethlabs-org/consensus-specs/blob/619acc463042b1a20b65029ce1685999df11fc15/tests/core/pyspec/eth_consensus_specs/test/helpers/gloas/bid.py#L26-L45) sets it on the store and the head state, and on no other state.
So the format and the helper that writes the cases do not say the same.

The exports `gossip_validation` and the Beacon API publish export follow the format, at every fork.

### Izar's containers in the exports

The `ssz_static` cases call `containerOf`, which the SSZ and API exports use, at the `pq` fork.
At Izar it gives Izar's layouts of `Validator`, `Builder` and `SingleAttestation`.
Python callers can't ask those exports for Izar's containers yet.
Those exports reject the names `pq` and `izar`, since Izar is still a draft.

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
Between the merged Izar specification and `6490624da`, only the tests and the package version (1.7.2 to 1.7.3) changed.
At `619acc463` the regenerated reference tests hold the same two cases with the same bytes, so the pin stays.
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

## Heze registrations at 619acc463

`minimal/heze/operations/` holds the reference tests of the two registration requests of Heze, which the upgrade to Izar reads.
They come from the specification of the Izar cases above, ethlabs-org/consensus-specs `619acc463042b1a20b65029ce1685999df11fc15`.
They came from an earlier commit of the branch `pq-orbit` before, and the Heze rules and tests of the two requests changed since.
So the same command at the new commit wrote other bytes, and these 60 cases replace the 55 of that commit.
The family `heze-operations` runs each request and compares the state after it.
The Izar replay checks them too.
In that checkout, after `make build`, in `tests/core/pyspec/eth_consensus_specs/test`:

```bash
PYTHONDONTWRITEBYTECODE=1 uv run pytest -p no:cacheprovider --preset=minimal --fork=heze \
  --reftests --reftests-output="$REF" \
  heze/block_processing/test_process_validator_pq_registration_request.py \
  heze/block_processing/test_process_builder_pq_registration_request.py
```

All 57 validator tests are kept.
Of the builder tests, `records_slot`, `overwrite_updates_slot` and `resubmission_keeps_slot` are kept.
