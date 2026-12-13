# Minimal PQ fork

**Spec pin:** `pq-orbit` at [a04235c40](https://github.com/ethlabs-org/consensus-specs/tree/a04235c400846a5032011160afabd641892332a3/specs/_features/pq).
The [store crossing](#fork-choice-rules-across-the-upgrade) is separate from the specification of a store of one fork.
Entries about seats, the reserve, the freeze or the handover describe `b002504af`.
The [ring entry](#wip-mirror-of-the-core-and-orbit-ring) lists the ring changes.

`DataColumnSidecarsByRoot` and `DataColumnSidecarsByRange` v1 use the Gloas sidecar bounds for Gloas, Heze and PQ digests.

## The upgrade redraws the PTC of the upgrade epoch and the next (pq-orbit 196f71028)

**Status: same-family (Claude) reading done at `185f75fdd`, its two should-fix items taken; cross-family review pending.**
At `pq-orbit` [196f71028](https://github.com/ethlabs-org/consensus-specs/commit/196f71028467b7ca50673f33ed70dee65070a78a), `upgrade_to_pq` ends by drawing the payload timeliness committees of the upgrade epoch `F` and of `F + 1` again, from the upgraded state, after the proposer lookahead (`fork.md`).
The committees of `F - 1` stay Heze's, cut to `PTC_SIZE_PQ` members.
Heze's draw gave seats to merge sources and to validators without a registered key, which exit at the upgrade and cannot sign.
The stated precondition of the upgrade becomes `SLOTS_PER_EPOCH` active, unslashed validators with finalized registrations, in `F` and in `F + 1`, in place of one registered validator.

### What the library mirrors

- `upgradeToPqMergedLookahead` (`Transition/UpgradePq.lean`, new) is the former body of `upgradeToPqMerged`: the upgrade of the merged state up to the proposer lookahead.
- `redrawUpgradePtcWindow` (new) keeps positions `q < P` of the window, for `P = SLOTS_PER_EPOCH`, and takes every later position from `initializePtcWindow` of the state.
  Position `q >= P` of that window is the committee that `computePtc` draws for slot `F · P + q - P` (`initializePtcWindow_eq`), the slot of the specification's loop.
  The draws of an epoch share its seeds, shuffle and count of committees, as at the Gloas upgrade.
- `upgradeToPqMerged` runs `upgradeToPqMergedLookahead`, then writes the window of `redrawUpgradePtcWindow` on its result.

`upgradeToPqMerged_redraw` (`Proofs/UpgradeAttestingSets.lean`, new) splits a successful upgrade into these two steps.
Every proof that unfolded `upgradeToPqMerged` now unfolds `upgradeToPqMergedLookahead` after it, and the window that the redraw writes is read by none of them.

### Statements that change

The precondition and the totality obligations change, and each change is proved; the build checks it.

```text
PqUpgradeReady (Proofs/Transition/Totality/UpgradeNext.lean), a definition:
  old: ∀ offset ≤ MIN_SEED_LOOKAHEAD, ∃ i v, registered, unslashed and active at F + offset
  new: ∀ offset ≤ MIN_SEED_LOOKAHEAD, PqUpgradeLiveAt pre (F + offset)
PqUpgradeLiveAt (new): ∃ indices, indices.Nodup ∧ SLOTS_PER_EPOCH ≤ indices.length ∧
  each index is registered, unslashed and active at the epoch, as the upgrade leaves it

upgradeToPqMerged_exists_ok (Totality/UpgradeNext.lean):
  new premises: (slots : SLOTS_PER_EPOCH ≠ 0)
    (ptcDrawable : ∀ post, upgradeToPqMergedLookahead config pre = .ok post →
      ∀ offset ≤ MIN_SEED_LOOKAHEAD, PtcDrawable post (F + offset))

upgradeToPq_exists_ok, upgradeToPq_exists_ok_of_lookahead (Totality/UpgradeNext.lean),
PqUpgradeTotal (Totality/UpgradeNext.lean), PqUpgradeObligations (Totality/RunStep.lean):
  old: (merged : ∀ m, merge = .ok m → named ∧ quorum ∧ proposers drawable)
  new: (merged : ∀ m, merge = .ok m → named ∧ quorum ∧ proposers drawable ∧
         ∀ post, upgradeToPqMergedLookahead config m = .ok post →
           ∀ offset ≤ MIN_SEED_LOOKAHEAD, PtcDrawable post (F + offset))
  PqUpgradeObligations also takes `config`, and so do the readers
  PqUpgradeTotal.obligations and upgradeToPq_exists_ok_of_run.

PqUpgradeDrawsEnd (Totality/UpgradePqRun.lean), a definition, now with `config`:
  old: PqUpgradeReady m ∧ (one registered witness at F + offset → caps → size →
         ProposersDrawEnd post (F + offset))
  new: PqUpgradeReady m ∧ (PqUpgradeLiveAt m (F + offset) → caps → size →
         ProposersDrawEnd post (F + offset)) ∧
       ∀ offset ≤ MIN_SEED_LOOKAHEAD,
         ∀ post, upgradeToPqMergedLookahead config m = .ok post → caps → size →
           PtcDrawsEndOfMembers post (F + offset)
  readers with `PqUpgradeDrawsEnd config pre`: mergedDraws, PqUpgradeObligations.of_run,
  upgradeToPq_exists_ok_of_run_draws, upgradeToPq_exists_ok_of_context, PqUpgradesDrawEnd.

PqUpgradePreset (Totality/UpgradePqRun.lean), a structure:
  new field: orbit : SLOTS_PER_EPOCH ≤ ORBIT_SIZE (proved for mainnet and minimal)
PqUpgradeObligations.of_run, upgradeToPq_exists_ok_of_run_draws (Totality/UpgradePqRun.lean):
  new premise: (orbit : SLOTS_PER_EPOCH ≤ ORBIT_SIZE)

UpgradeDrawsEnd, the case of Heze (Totality/RunHypotheses.lean), a definition:
  old: PqUpgradeReady pre (one witness per epoch) ∧
       (one registered witness at F + offset → caps → size → ProposersDrawEnd)
  new: PqUpgradeReady pre (SLOTS_PER_EPOCH witnesses per epoch) ∧
       (PqUpgradeLiveAt pre (F + offset) → caps → size → ProposersDrawEnd)

UpgradeDraws, the case of Heze (Totality/RunHypotheses.lean), a definition:
  old: PqUpgradeReady pre (one witness per epoch) ∧ … → ProposersDrawEnd
  new: PqUpgradeReady pre (SLOTS_PER_EPOCH witnesses per epoch) ∧ … → ProposersDrawEnd
  It changes only through PqUpgradeReady, and it is stronger.

PqUpgradeReady.of_keyOnly (Totality/UpgradePqRun.lean):
  old: (witness : ∀ offset ≤ MIN_SEED_LOOKAHEAD, ∃ i v, key-only, unslashed, active)
  new: (witness : ∀ offset ≤ MIN_SEED_LOOKAHEAD, ∃ indices, indices.Nodup ∧
         SLOTS_PER_EPOCH ≤ indices.length ∧ ∀ i ∈ indices, ∃ v, key-only, unslashed, active)
```

The case of Heze of `UpgradeReady` and `UpgradeDrawsEnd` states no PTC draw: `upgradeNext_exists_ok` reads the success of the upgrade to PQ from `PqUpgradeTotal`, and the run from `PqUpgradeDrawsEnd`, which carry it.

### New statements about the window and the precondition

```text
upgradeToPqMerged_ptcWindow (Proofs/Transition/UpgradePq.lean): on a successful merged upgrade,
  for each position q of the window,
  q < P → (post window)[q].toList = (pre window)[q].toList.take PTC_SIZE_PQ
  P ≤ q → ∃ slot, ptcWindowSlot F (q - P) = .ok slot ∧
            computePtc post slot = .ok (post window)[q]
redrawUpgradePtcWindow_getElem: the same, for the redraw on any state
upgradeToPqMergedLookahead_ptcWindow: the state before the redraw holds the cut Heze window

computePtc_ne_ok_of_lt_slots (Totality/PtcWindow.lean): at the first slot of an epoch with
  fewer attesting validators than slots, computePtc fails
slots_le_active_of_upgradeToPqMerged (Totality/UpgradeNext.lean): a successful merged upgrade
  has at least SLOTS_PER_EPOCH attesting validators at F + offset, for offset ≤ MIN_SEED_LOOKAHEAD
mergedPtcDrawable (Totality/UpgradePqRun.lean): on a run, PtcDrawable at F and F + 1 on the
  state after the proposers, from PqUpgradeDrawsEnd and SLOTS_PER_EPOCH ≤ ORBIT_SIZE

slots_le_active_of_upgradeToPqMergedLookahead (Totality/UpgradePqRun.lean): with
  ATTESTING_SET_EPOCHS = 3 and SLOTS_PER_EPOCH ≤ ORBIT_SIZE, PqUpgradeLiveAt m (F + offset)
  for offset ≤ 1 gives SLOTS_PER_EPOCH ≤ (getActiveValidatorIndices post (F + offset)).length
size_slotCommitteeMembers_pos (Totality/PtcWindow.lean): with SLOTS_PER_EPOCH ≤ attesters of the
  epoch, every slot's beacon committees have a member
computeAttestingSet_members_length, getAttestingSet_upgradeAttestingSets,
mem_toNat_getAttestingCandidates (Totality/UpgradePqRun.lean): their steps
```

### Sufficiency of the precondition

`PtcDrawable` holds five facts besides the end of the draws.
`mergedPtcDrawable` proves them from the run: the sets are well formed (`upgradeToPqMergedLookahead_attestingSetsWellFormed`), the ring holds the sets of `F` and `F + 1` (`RingHolds.of_upgradeToPqMergedLookahead`, with `RingWindow`), and the registry fits its bounds.
The end of the draws is carried as `PtcDrawsEndOfMembers`, the form of the run's own PTC premise (`CandidateDraws.lean`): the draw of a slot ends once that slot's beacon committees have a member.
That is an assumption about the hash only, and it excludes no case with an empty committee.

The precondition proves that every slot has a member, so the empty case of `compute_balance_weighted_selection` is excluded by a proof, not by the premise.
The `SLOTS_PER_EPOCH` live validators of `PqUpgradeLiveAt` are distinct candidates of the upgraded state, active and unslashed at `F + offset`.
Each upgrade set is the core and an orbit of `min(ORBIT_SIZE, |pool|)` members, where the pool holds the candidates outside the core, so the set has at least `min(ORBIT_SIZE, |candidates|)` members (`computeAttestingSet_members_length`).
With `SLOTS_PER_EPOCH ≤ ORBIT_SIZE` that is at least `SLOTS_PER_EPOCH` (`slots_le_active_of_upgradeToPqMergedLookahead`).
With `n ≥ P` attesters, slot `k` of the epoch has `floor(n (k + 1) / P) - floor(n k / P) ≥ floor(n / P) ≥ 1` members (`size_slotCommitteeMembers_pos`).
`slots_le_active_of_upgradeToPqMerged` is a partial converse: a successful upgrade has at least `SLOTS_PER_EPOCH` attesters in each epoch of the upgraded state that it draws for. It does not prove `PqUpgradeLiveAt` on the merged input: the attesters it counts are read on the post-state, not as registered, unslashed, active validators of the merged input.

**The orbit bound is needed, and the specification's sentence omits it.**
The core is the top `CORE_SIZE` of the candidates of `F` whose exit epoch is `FAR_FUTURE_EPOCH`, so it can be short of `CORE_SIZE` while the epoch has many candidates.
Take `ORBIT_SIZE = 0`, a configuration value that the vendored attesting-set cases use, and eight registered validators of minimal whose exits are already scheduled past `F + 1`.
They meet the precondition as `fork.md` states it, but the core is empty and so is the orbit, so `compute_ptc` raises at the first slot of `F`.
On mainnet and minimal `ORBIT_SIZE = 2048`, so the precondition suffices there (`PqUpgradePreset.orbit`).
This is a wording gap of the precondition under a non-default configuration, not a new way to stop the upgrade: the same owners can already stop it by not registering.

### Fail-without checks

- With the pre-redraw library (pq-ring `70b61e065`), `lake exe known-answers` reports all 17 fork cases regenerated at 196f71028 as disagreeing, and 0 with the window of this change.
  The fourteen earlier cases differ from their previous `post.ssz_snappy` only in `ptc_window`, at positions 8 to 23 on minimal.
- The Heze-cut reading of `fork_ptc_redrawn_without_merged_sources` gives 65 of the 128 seats of `F` and `F + 1` to merge sources; the redraw gives them none (pyspec at 196f71028).
- The old precondition: with one registered validator the upgrade at 196f71028 raises in `compute_ptc`, at the assertion of `compute_balance_weighted_selection`, and with seven of the eight slots of minimal it raises too; with eight it succeeds (pyspec, a scratch test).
  In Lean, `slots_le_active_of_upgradeToPqMerged` excludes success with fewer than `SLOTS_PER_EPOCH` attesting validators, which one registered validator gives.
- The orbit bound (pyspec at 196f71028, a scratch test on minimal): with the last eight validators registered and their exits set to `F + 5`, the upgrade raises in `compute_ptc` with `ORBIT_SIZE = 0` and succeeds with 2048.
  With the same eight not exiting, it succeeds with `ORBIT_SIZE = 0`, since they fill the core.

### Mirror gap

The ring model's `upgradeToPqRing` (`review/pq-ring/PqRing/Model.lean`) carries the window of `upgradeToPqMerged`, which now draws `F` and `F + 1` from EthLib's attesting sets, not from the sets that the model writes afterwards.

## EthLib signs with leanXMSS from PQ (pq-orbit-swarm task 336)

**Status: Claude Opus 5.5 author; cross-family (non-Claude) review pending.**

Every PQ function that signs with `xmss_sign` is translated at `pq-orbit` [196f71028](https://github.com/ethlabs-org/consensus-specs/tree/196f71028467b7ca50673f33ed70dee65070a78a/specs/_features/pq), and the export `getValidatorSignatureOf` returns the leanXMSS signatures of the four validator duties from PQ.
The two builder functions are Lean-only, with no export.

### What the library mirrors

- `xmss_sign` (beacon-chain.md:996–1010) returns `xmss.Sign(privkey, leaf_index, message)` of the pinned library, py-lean-pq 0.23.0b3.
  `Cryptography/Xmss/SingleTreeSign.lean` translates the library's key derivation and signing, from its crate `lean_xmss`.
  SHAKE256 of the seed gives the public parameter, the randomizer secret, every chain start and every surrogate node.
  The randomizer is the least admissible trial counted up from a first randomizer, so signing is deterministic.
- A key covers a range of leaves, `KeyLeaves`.
  The specification's key covers every leaf, `KeyLeaves.all`: "`privkey`, is a 32-byte seed from which its leanXMSS key is derived" (validator.md:195–196).
  The consensus tests prune their keys to the leaves 32,256 to 33,279 (`utils/xmss.py`), so their public keys are not those of the full keys.
  In a pruned key, a node with no leaf of the range below it is a surrogate.
- `xmssSign` (`Consensus/Xmss.lean`) fails where the library raises.
  It fails on a leaf index at or above `2^32`, which it does not wrap, and on a leaf outside the key's range.
  It also fails when no randomizer trial below `2^32` is admissible, which has negligible probability.
- `SingleTree.verify_sign` (`Proofs/Xmss/SingleTreeSigner.lean`) proves that every signature the signer makes verifies under `publicKey` of its seed and range.
  It replaces the proofs-side model of the full key, so `SingleTree.SecretKey`, `keyMaterial`, `publicParam`, `chainStarts`, `leafAt`, `keyGen`, `randomizerBase`, `trialRandomizer`, the model's `sign` and `honestSignerBlockSignature` are removed.

| Spec function at 196f71028 | Before | Lean site now |
| --- | --- | --- |
| `xmss_sign` (beacon-chain.md:996–1010) | absent: EthLib verified, but signed nowhere | `xmssSign` (`Consensus/Xmss.lean`), over `SingleTree.sign` (`Cryptography/Xmss/SingleTreeSign.lean`) |
| `get_signed_proposer_preferences` (validator.md:269–300) | `getSignedProposerPreferences` raised `noXmssSigner` | `getSignedProposerPreferencesXmss`, with `getProposerPreferencesXmssSignature` (`Consensus/HonestValidator.lean`) |
| `get_block_signature` (validator.md:630–641) | `getBlockSignature` raised `noXmssSigner` | `getBlockXmssSignature` |
| `get_attestation_signature` (validator.md:656–667) | `getAttestationSignature` raised `noXmssSigner` | `getAttestationXmssSignature` |
| `get_payload_attestation_message_signature` (validator.md:714–725) | `getPayloadAttestationMessageSignature` raised `noXmssSigner` | `getPayloadAttestationMessageXmssSignature` |
| `get_execution_payload_bid_signature` (builder.md:75–90) | `getExecutionPayloadBidSignature` raised `BuilderSigningError.noXmssSigner` | `getExecutionPayloadBidXmssSignature` (`Consensus/HonestBuilder.lean`) |
| `get_execution_payload_envelope_signature` (builder.md:98–109) | `getExecutionPayloadEnvelopeSignature` raised `BuilderSigningError.noXmssSigner` | `getExecutionPayloadEnvelopeXmssSignature` |

The BLS functions keep their statements and still raise `noXmssSigner` from PQ, since a BLS key makes no PQ signature.
Each PQ function takes `.pq ≤ fork`, except the signature of preferences, whose domain reads only the root of the genesis validators.
`ValidatorDutyError.xmss`, code 16, and `BuilderSigningError.xmss` carry the signer's error.

### The export

`getValidatorSignatureOf` (`Consensus/Exports/HonestValidator.lean`) accepts the forks up to PQ, through `consensusForkUpTo .pq` (`Consensus/Exports/Parameters.lean`).
It takes two more arguments, `leaf_index` and `key_leaves`, which are `None` before PQ; any other value has code 0 there.
From PQ, `secret_key` is the 32-byte seed and `leaf_index` is required.
`key_leaves` is `None` for the specification's key, or the first and the last leaf of a pruned key.
Signing with the specification's key hashes all `2^32` one-time keys, while a test key signs in about a second.
The signer records no leaf, so both docstrings state the caller's duty to reserve each leaf before releasing a signature.
From PQ the duties `block`, `attestation`, `payload_attestation_message` and `proposer_preferences` sign with leanXMSS.
Every other duty has code 0 there: PQ removes aggregation and sync committees, and its RANDAO reveal is a VRF proof.

Callers before PQ: `ethlib.consensus.get_validator_signature` gains the keyword arguments `leaf_index` and `key_leaves`, both `None` by default, so its calls keep their results.
The native `consensus_get_validator_signature` takes 9 arguments in place of 7, so a direct caller of it passes `None, None` before PQ.
The builder's signatures have no export, before or from PQ.

### Statements that change

| Public statement | Old → new |
| --- | --- |
| `SingleTree.verify_sign`, `SingleTree.sign_leafIndex` (`Proofs/Xmss/SingleTreeSigner.lean`) | the model's `sign seed e msg` of the full key, verified under `keyGen seed` → the specification's `sign seed leaves e msg` of a key over any range, verified under `publicKey seed leaves` |
| `honestXmssBlockSignature_of_honestSigner` → `honestXmssBlockSignature_of_getBlockXmssSignature` (`Proofs/HonestXmssSigner.lean`) | a block signature that the model `honestSignerBlockSignature` finds → one that `getBlockXmssSignature` returns, under the same premises on the registered key and the epoch |
| `xmssSigns` of `exists_honestBlock_gathersVotesPq` and of the private `exists_signed_of_processBlock` (`Proofs/LivenessBlock.lean`) | `∃` a model key and a 32-bit leaf, the key registered and the model signing → `∃` key leaves, a seed and a `UInt64` leaf index, `publicKey seed leaves` registered and `getBlockXmssSignature` returning |

`leanXmssVerify_xmssSign` (new) states that a signature of `xmssSign` verifies under the encoding of `publicKey`.
`forkOf` keeps its statement, and its three theorems unfold `consensusForkUpTo`.

### Known answers

The families `pq-xmss-sign` and `pq-signing` of `lake exe known-answers` read cases that pyspec wrote at 196f71028 (`tests/consensus/pq/README.md`).
`pq-xmss-sign` has 7 cases: three leaves of a test key, a second key, two leaves outside the key and the index `2^32`.
`pq-signing` has 13 cases: two leaves for each of the six duties, and a block at a leaf outside the key.
`bindings/python/tests/consensus/test_pq_signing.py` runs the nine cases of the four validator duties through the export: two valid leaves for each duty, and the rejected block.

## The key premise of the draws failed at sync-period ends after the upgrade (pq-orbit-swarm task 317)

**Status: integrator ruling on pq-orbit-swarm task 317, (a) and (b) taken; Claude Opus reading and GPT a5f9 cross-family review done, wording changes taken.**

**Finding: from PQ, the `keys` arm of the draw premises failed at a reached sync-period end whose ready stages succeed and whose registry holds a validator with a key that the upgrade or a PQ deposit wrote, so the results that read it held only vacuously there.**
An empty registry, or ready stages that fail, make the arm hold vacuously, and an arbitrary PQ state built by hand need not hold such keys.
It is a premise that no such state can meet, not a consensus risk: the PQ epoch transition never reads these keys, so no actor gains anything.
The finding is traced through the definitions and kernel-checked below; it is not reached on a run from genesis.

From Altair, the `keys` arm of `EpochDrawsEnd`, `EpochDraws` (`Transition/Totality/RunHypotheses.lean`) and `EpochDrawsEndOfCandidates` (`Transition/Totality/CandidateDraws.lean`) asked that every validator's 48-byte key pass BLS `KeyValidate` at each sync-period end.
A sync period is 256 epochs on mainnet, about 27 hours, and 8 epochs on minimal.
From PQ the keys that the fork writes never pass that check:
- the upgrade writes `requestPubkey key`, 12 zero bytes followed by the XMSS key, into every key field (`upgradePqKeys`, `Transition/UpgradePq.lean`);
- a PQ deposit writes the same form (`depositRecordPubkey`, through `applyPendingDeposit`);
- a first byte of `0x00` has no compression bit, so `G1.uncompress` rejects it (BLS signature draft, Appendix C.2, step 2).

Only the upgrade and the creation of a validator write a key field, and the registry only grows.
So on a run through the upgrade from a registry that is not empty, every validator holds such a key, and the arm fails at every sync-period end whose ready stages succeed.
Its only readers are the branches of `processEpoch_exists_ok_of_run` before PQ (`Transition/Totality/RunStep.lean`), and PQ draws no sync committee (`processSyncCommitteeUpdates` takes `fork < .pq`).

These results took the arm and held only vacuously there:
- at a PQ state whose next epoch starts a sync period, whose ready stages succeed and whose registry holds such a key: `processEpoch_exists_ok_of_run` and `PqRunInputs.epochInputs` (`Totality/RunStep.lean`), which take `EpochDrawsEnd` of that state, and `ChainHolds.advanceSlotAcross_exists_ok` (`Totality/ChainHolds.lean`), which takes it at an epoch end;
- on runs through the upgrade that reach such an end: `ChainHolds.processSlotsAcross_exists_ok`, `processSlotsAcross_exists_ok_of_chain` and `processSlotsAcross_exists_ok_of_chain_pqMainnet` (`Totality/ChainRun.lean`), which take `DrawsEnd`;
- through `DrawsEnd.of_candidates`, `HeldHeadAdvanceInputs.advance` and the PQ fast-confirmation headlines that take `heldAdvance`, for horizons with such an end after a held state.

`advanceSlotsAcross_exists_ok_of_run`, `processSlotsAcross_exists_ok_of_run`, `processSlotsAcross_exists_ok_mainnet` (`Totality/Run.lean`) and `processSlotsAcross_exists_ok_of_chain_mainnet` (`Totality/ChainRun.lean`) also take `DrawsEnd`.
Their premise `EpochsBeforePq` keeps every epoch end of the run before PQ, so the arm never bound them.

Kernel-checked against `work/fradamt/pq-ring` `687f94420`, in a scratch file outside the tree, with only `propext`, `Classical.choice` and `Quot.sound`:
- `G1.keyValidatePoint (requestPubkey key).bytes = .error .invalidG1Point` for every `key`;
- no key that `upgradePqKeys data v` or `depositRecordPubkey .pq pubkey` writes passes `G1.keyValidatePoint`;
- a ready state that holds such a validator refutes the conclusion of the arm;
- `drawAccepts Preset.mainnet .pq (Vector.replicate 32 1) 0 0 = .ok false` and `drawAccepts Preset.mainnet .pq (Vector.replicate 32 0) 0 0 = .ok true`, by `decide`: at one balance and one list of candidates, a draw accepts or rejects by its hash word.

### (a) The `keys` arm holds only before PQ

The arm now asks `.altair ≤ fork ∧ fork < .pq`, the guard of the `sync` arm beside it.
It is a weaker premise, so each reader proves the same conclusion from less.

```text
EpochDrawsEnd.keys (Totality/RunHypotheses.lean):
  old: .altair ≤ fork → (sync-period end) → ∀ ready, … → every key passes KeyValidate
  new: .altair ≤ fork ∧ fork < .pq → (sync-period end) → ∀ ready, … → every key passes KeyValidate
EpochDraws.keys (Totality/RunHypotheses.lean):
  old: .altair ≤ fork → …, the same conclusion
  new: .altair ≤ fork ∧ fork < .pq → …, the same conclusion
EpochDrawsEndOfCandidates.keys (Totality/CandidateDraws.lean):
  old: .altair ≤ fork → …, the same conclusion
  new: .altair ≤ fork ∧ fork < .pq → …, the same conclusion
```

The statements of the readers do not change.
The two branches of `processEpoch_exists_ok_of_run` (`RunStep.lean`) pass the guard they already hold, `fork < .pq`.
`EpochDraws.drawsEnd` and `EpochDrawsEnd.of_candidates` copy the arm.
The Phase 0 producer `runHypotheses_of_quiet` refutes the new guard by its first half.
The upgrade arm of `DrawsEnd` and `UpgradeDrawsEnd` (pq-orbit-swarm task 308) do not change.

### (b) The held-head advance assumes only the proposer and payload draws

The `draws` field of `HeldHeadAdvanceInputs` cannot be derived from `floor`.
The floor gives `CandidatesFillAtEnds`, and `DrawsEnd.of_candidates` needs the remainder as well (see [the split of the draw premise](#a-held-head-advances-through-an-epoch-that-no-block-ran-given-a-candidate-floor)).
From PQ the remainder's live arms are the proposer and payload timeliness draws.
Each search stops only at a counter of `2^64`, and a draw accepts a candidate of effective balance `b` when `MAX_EFFECTIVE_BALANCE_PQ · r ≤ b · 65535` for a 16-bit hash word `r` (`drawAccepts`).
So whether a search ends is a fact about the hash of the draws, which the floor does not mention; the `drawAccepts` checks above show it.
The field stays an assumption, narrowed to those two arms.

`PqDrawsEndOfCandidates` (`FastConfirmation/HeldDrawsEnd.lean`, new) holds the two arms, `proposers` and `ptc`, with the same statements as in `EpochDrawsEndOfCandidates`.
`PqDrawsEndAtEnds` asks them at each epoch end of a run of slots, where `DrawsEndOfCandidates` asks all of `EpochDrawsEndOfCandidates`.

```text
HeldHeadAdvanceInputs.draws (FastConfirmation/HeldHeadAdvance.lean):
  old: ∀ state, HeldHonestState limit state → ∀ count, (within the horizon) →
         DrawsEndOfCandidates config .bls ⟨fork, state⟩ count
  new: ∀ state, HeldHonestState limit state → ∀ count, (within the horizon) →
         PqDrawsEndAtEnds config .bls ⟨fork, state⟩ count
```

The new field asks less: it drops the arm before PQ, the key arm and the upgrade arm.
`HeldHeadAdvanceInputs.advance` derives them, so its statement does not change.
`EpochDrawsEndOfCandidates.of_pq` (new) refutes the arm before PQ and the key arm from `.pq ≤ fork`.
No upgrade is due before the next fork, which the horizon precedes, so the upgrade arm says nothing.
The readers of the structure (`shufflingSourcesAdvance`, `receiverCommitteeWindowsRead`, `nearWindowCounts` and the `heldAdvance` headlines) do not change.

The other sites that assume the end of these draws ask more, so the field does not reuse them.
`ProposersDrawEnd` (`Totality/ProposerLookahead.lean`) and `EpochDraws.proposersPq` and `ptcPq` ask it for any list, the empty one included, and without the bounds of the draw.
The field keeps the predicates `ProposersDrawEndOfCandidates` and `PtcDrawsEndOfMembers` that `EpochDrawsEndOfCandidates` already reads.

## OPEN: the PQ fast-confirmation headline may confirm nothing in steady mainnet rows

**This is a coverage gap, not a result.**
From PQ, the headline's balance premise `BridgeFits` fails under the conditions below, which cover the steady mainnet rows computed so far.
Where a premise is false the theorem says nothing, so the headline confirms nothing there until the allowance is restated.
The exact rows and conditions are pinned by pq-orbit-swarm task 320, which is being corrected.
This section is narrowed to match once that lands.

Two findings make `BridgeFits` false:
- **The bridge has no room** (pq-orbit-swarm task 320).
  The branches' epoch-end sums fill `pinCallAllowance = (2d−3)·quorumReserve` exactly (superseded: [the restated allowance](#from-pq-the-pins-allowance-reads-a-full-epoch-and-the-partials-due-at-the-finalized-state) adds terms for the bridge, the uplift and the separator).
  So the slack is −bridge − 6·uplift.
  At depth 4 that is −15,872 to −47,616 ETH when the bridge admits, before offsets.
  At depth 2 it is −6·uplift with a nonempty cohort.
  These are maximum-count figures; the row with the 8,192 ETH orbits is being corrected.
- **The slot mismatch** (pq-orbit-swarm task 319).
  `pinEndReserve` reads `quorumReserve` at each epoch's last state, where nP is 32.
  `pinCallAllowance` reads it at the call's slot.
  At slot 0 that leaves a shortfall of (2d−3)·Δ, with Δ about 1,535 to 1,551 ETH: about 7,678 ETH at depth 4 and about 1,536 ETH at depth 2 in the threshold row.
  The partials term pulls the same way, because the ends read `fin`'s queue and the call reads `anc`'s.

The ruled fix is the next statement step (pq-orbit-swarm tasks 319 and 324).
From PQ, `pinCallAllowance` becomes:
- `quorumReserve` read at a full epoch (nP = `SLOTS_PER_EPOCH`), times (2d−3);
- plus an explicit, proved bridge bound;
- plus six times a proved uplift bound;
- plus the separator epoch end's fall, at least 49,152 ETH per branch.

The actual bounds at each end reserve must be computed before that restatement is coded (superseded: [the restated allowance](#from-pq-the-pins-allowance-reads-a-full-epoch-and-the-partials-due-at-the-finalized-state) gives the table).
This is a conditional sizing warning, not a reached counterexample.
In the free-seat row, with no offsets and an exact 47,616 ETH bridge allowance, the two separator falls (98,304 ETH) exceed the allowance (94,273.852398360 ETH) by 4,030.147601640 ETH (a sizing warning only; superseded by [the terms read at `fin`](#from-pq-the-pins-allowance-reads-a-full-epoch-and-the-partials-due-at-the-finalized-state)).

Each mainnet row is reported against the vote margin before that change lands.
Shrinking the bridge through the falls read at `fin` stays open as a tightening (task 322).
Before PQ, nothing in this section applies.

## An attestation's XMSS signatures are a list (pq-orbit f66bfa8c9)

**Status: same-family (Claude) reading done at `593cc3cff`, changes taken; cross-family review pending.**
`XMSSSignatures` (`Consensus/Containers/Attestation.lean`) was `SszList UInt8 (V·C·1894)`, the signatures concatenated, where V·C is `MAX_VALIDATORS_PER_COMMITTEE · MAX_COMMITTEES_PER_SLOT`.
It is now `LimitedProgressiveList XMSSSignature (V·C)`, as `pq-orbit` [f66bfa8c9](https://github.com/ethlabs-org/consensus-specs/commit/f66bfa8c918d4c07161b2ca9a254647a3e400092) declares `ProgressiveList[XMSSSignature]` with that limit (`beacon-chain.md`, `XMSSSignatures`).
The bytes are the same, so a block or a slashing of the previous form encodes the same.
A length that is not a whole number of signatures no longer decodes.
The roots of `Attestation`, `IndexedAttestation` and `AttesterSlashing` change, and so do the roots of the block body and the block.
The vendored `ssz_static` cases at f66bfa8c9 (`tests/consensus/pq`, family `pq-ssz-static`) agree; with the previous type all three disagree.
The three slashing-limit block cases of `minimal/pq/sanity/blocks` (family `pq-slashing-blocks`) were first generated at `55b1cd6c3`, with the previous type, and are now generated at f66bfa8c9.
Their bodies keep their bytes, and each block's `state_root` changes.
At f66bfa8c9, `attester_slashings_of_one_validator_at_count_limit` agrees, and EthLib with the previous type (ring `fba25e683`) disagrees on its post-state.
The two invalid cases fail on the slashing-signature count before the state root is read, so they agree with either type.
The generator's cases, among them the block attestation cases, have the same bytes at f66bfa8c9 and at its parent `585ec6e07`.

`XMSS_SIGNATURE_SIZE` (`Consensus/Containers/Misc.lean`) is 1,894, and a signature is that many bytes, as `pq-orbit` declares at f66bfa8c9 and at `21ca930a0`.
The test signatures come from `py-lean-pq` 0.23.0b3, the version that both commits lock.

The spec sites read the list:

- `isValidIndexedAttestation` (`Consensus/Transition/Block.lean`) asks for as many signatures as indices and checks signature `i` against index `i`, as `is_valid_indexed_attestation` zips them.
  `xmssSignatureByte_lt`, the bound of the byte slices, is removed.
- `indexedAttestationStructure` (`Consensus/Gossip/Operations.lean`) rejects a signature count other than the index count, with the reason "has the wrong number of signatures" (`p2p-interface.md`, `validate_attester_slashing_gossip`).
- `computeBlockAttestations` (`Consensus/HonestProposer.lean`) lists the signatures of a group in the order of their attesters, as `compute_attestation_from_group` (`validator.md`) does, within V·C signatures.

Each statement below states the same fact at the new type, and each is re-proved.
No premise is added.

| Declaration | Old → new |
| --- | --- |
| `AttestationCheck.xmssVerified`, `xmssVoteCalls` (`Proofs/DirectSafety/Signatures.lean`) | byte `i·1894 + j` of the signature is byte `j` of the checked signature → element `i` is the checked signature |
| `SignsAttestationAt` (`Proofs/Transition/AttesterSlashingAccepted.lean`) | 1894 bytes that verify → a list of one signature that verifies |
| `isValidIndexedAttestation_xmss_size` (`Proofs/Transition/Block.lean`) | byte size `n·1894` → `n` signatures |
| `structure_of_valid`, `indexedAttestationStructure_eq_accept_iff` (`Proofs/Gossip/Operations.lean`) | the same |
| `indexedAttestationStructure_empty`, `indexedAttestationStructure_unsorted`, `indexedAttestationStructure_length` (`Proofs/Gossip/AttesterSlashingFailures.lean`) | `_empty`: premise byte size `≠ 0` → signature count `≠ 0`; `_unsorted`, `_length`: premise byte size `≠ n·1894` → signature count `≠ n`; `_length` names the new reason |
| `CollectedGroup`, `emitGroup_ok` (`Proofs/HonestBlockAttestations.lean`) | the signatures of the sorted members, flattened to bytes → listed |
| `emitGroup` (`Proofs/HonestBlockAttestations.lean`) | follows `computeBlockAttestations` |
| `singleXmssSignature` (`Proofs/DirectSafety/Includable.lean`) | one signature's bytes → a list of that one signature; its type does not change |
| private `singleXmssSignature_read` (`Proofs/DirectSafety/Includable.lean`) | `∃` the read-back data has size 1894 and its vector is the signature → the read-back data is `#[signature]` |

`foldl_signatures`, `size_foldl_signatures`, `getElem_flatMap_signatures` and `length_flatMap_signatures` (`Proofs/HonestBlockAttestations.lean`) described the byte layout and had no other reader; they are removed.
The spec pin of this file does not move.
f66bfa8c9 also holds `55b1cd6c3` and `585ec6e07`, which the ring ports in their own entries.
The later commits of `pq-orbit` up to `21ca930a0` change only the tags and comments of these sites.

## Separate limits for attester slashings

The port of [pq-orbit-swarm#207](https://github.com/ethlabs-org/pq-orbit-swarm/issues/207) follows consensus-specs `55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495`.
At PQ, the attester-slashing list limit changes from 1 to 64 on mainnet and 32 on minimal.
`parameters.MAX_ATTESTER_SLASHINGS` supplies that limit to `AttesterSlashings`, including its SSZ decoder; earlier forks keep their limits.
The new preset field `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK` limits the sum of both indexed attestations of every slashing to 128 on mainnet and 64 on minimal.
The total signature limit still includes those signatures and the set aggregation bits, at 1,024 on mainnet and 128 on minimal.

`getAttesterSlashingSignatureCount` extracts the slashing part of `getAttestationSignatureCount`, without changing the total.
`hasValidSignatureCounts` checks both limits, and both `processOperationsGloas` and block gossip use it.
Block gossip's rejection reason changes from `too many attestation signatures` to `too many signatures`.
`attesterSlashingSignaturesFit` now uses the slashing limit instead of the total limit.

| Public statement | Old → new | Proof or check |
| --- | --- | --- |
| `OperationsGloasRun.attesterSlashingsBounded` | Electra's limit at every Gloas-or-later fork → the fork's limit from `parameters` | `processOperationsGloas_steps` reads the list's bound; `processOperationsGloas_eq_result` replays the run |
| `OperationsGloasRun.signaturesBounded` | total signature count within its limit → `hasValidSignatureCounts body = true` | The same two run theorems read and discharge the shared check |
| `validateGloasBeaconBlock_eq` | one signature-count check and its old rejection reason → both limits and `too many signatures` | Unfolds the validation with its computed inputs |
| `validateGloasBeaconBlock_eq_accept` | PQ total count within its limit → both counts within their limits | Re-proved from the validation equation |
| `attestationSignatureCount_le_of_onBlock` → `hasValidSignatureCounts_of_onBlock` | accepted new block has a bounded total → accepted new block passes both limits | Reads the operations run of the accepted block; its reader `validateGloasBeaconBlock_reject_of_onBlock` uses the stronger result |

The honest-block readers keep their statements: their attester-slashing lists are empty, so the additional count is zero.
The slashing-gossip proofs keep their statements through `attesterSlashingSignaturesFit`, whose bound changes as above.
The new known answers compare a block with 32 one-validator slashings to the pyspec post-state and reject blocks with 65 and 66 slashing signatures below the total limit of 128.
Block gossip checks the budget rejection reason at 64 and 65 signatures; slashing-topic checks cover sums of 32 + 32, 33 + 32 and 1 + 64.
The cap, the 896-signature floor and the two-slot fit proofs belong to #132 and are not added here.

## The upgrade applies only finalized registrations

At `pq-orbit` [895561cf3](https://github.com/ethlabs-org/consensus-specs/commit/895561cf369882efc5597d4683b96e71878a2b69), which holds `585ec6e07` and `cf754297d`, a Heze `ValidatorPQRegistration` records the slot of its last write, and `upgrade_to_pq` first removes every registration written after the finalized slot (`remove_unfinalized_registrations`).
The finalized slot is `compute_start_slot_at_epoch` of the finalized epoch, the rule that pending deposits wait for.
A validator whose latest registration is not finalized is unregistered at the upgrade: it takes its derived key and exits, even if an earlier version was finalized.
Consolidation entries pass the same filter before the merge reads them.

### What the library mirrors

- `ValidatorPQRegistration` (`Containers/Requests.lean`) gains the field `slot`, the third SSZ field, so the Heze state root changes.
  `processValidatorPqRegistrationRequest` writes `state.slot` there, for a new entry and for a rewrite.
- `removeUnfinalizedRegistrations` (`Transition/UpgradeMerge.lean`) keeps the registrations with `slot ≤ e · SLOTS_PER_EPOCH`, for the finalized epoch `e`.
  It compares in `Nat`, so it cannot fail.
  It is an `abbrev`: a field read of the filtered state other than the registrations reduces to the read of `pre`, and proofs pass from one to the other by `rfl`.
- `upgradeToPq` (`Transition/UpgradePq.lean`) merges `removeUnfinalizedRegistrations pre` in place of `pre`.
  Its first check now also computes the finalized slot with `computeStartSlotAtEpoch`, so the upgrade fails where the specification raises on a 64-bit overflow of that product.
  The check sits in the same bind as the epoch of the upgrade, so the shape of the upgrade, and every proof that unfolds it, keeps its steps.

### Statements that change

Each change replaces the merge of `pre` by the merge of `removeUnfinalizedRegistrations pre`, the state that the upgrade now merges, or adds the open premise `PqFinalizedNotAhead`.
The filter forces each one: without it the statement no longer describes `upgradeToPq`.
Each is proved; the build checks it.

```text
upgradeToPq_merged (Proofs/Transition/UpgradePq.lean):
  old: ∃ merged mid, mergeConsolidationRegistrations pre = .ok merged ∧ …
  new: ∃ merged mid, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged ∧ …

upgradeToPq_validators, upgradeToPq_balances, upgradeToPq_builderFields,
upgradeToPq_validator_bounds (Proofs/Transition/UpgradePq.lean),
effectiveBalanceSum_merged_le, mergedDraws
(Proofs/Transition/Totality/UpgradePqRun.lean):
  old: (merge : mergeConsolidationRegistrations pre = .ok merged)
  new: (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)

upgradeToPq_ne_ok_of_no_candidate (Proofs/Transition/Totality/UpgradePqRun.lean):
  old: (none : ∀ m, mergeConsolidationRegistrations pre = .ok m → …)
  new: (none : ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …)

upgradeNext_validators_of_pq (Proofs/Transition/ActiveKept.lean):
  old: ∃ state merged, … ∧ mergeConsolidationRegistrations state = .ok merged ∧ …
  new: ∃ state merged, … ∧ mergeConsolidationRegistrations (removeUnfinalizedRegistrations state) = .ok merged ∧ …

MergeKeepsAt (Proofs/Transition/UpgradeMergeFacts.lean), a definition:
  old: ∀ merged, mergeConsolidationRegistrations pre = .ok merged → …
  new: ∀ merged, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged → …

upgradeToPq_exists_ok, upgradeToPq_exists_ok_of_lookahead (Proofs/Transition/Totality/UpgradeNext.lean):
  old: (merged : ∀ m, mergeConsolidationRegistrations pre = .ok m → …)
  new: (merged : ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …)
       (finalized : PqFinalizedNotAhead pre)

PqUpgradeTotal (Totality/UpgradeNext.lean), PqUpgradeObligations (Totality/RunStep.lean), definitions:
  old: … ∧ (∀ m, mergeConsolidationRegistrations pre = .ok m → …)
  new: … ∧ (∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …) ∧
       PqFinalizedNotAhead pre

PqUpgradeDrawsEnd (Totality/UpgradePqRun.lean), a definition:
  old: ∀ m, mergeConsolidationRegistrations pre = .ok m → …
  new: PqFinalizedNotAhead pre ∧
       ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …
```

### OPEN: `PqFinalizedNotAhead` is a premise of the upgrade's success

`PqFinalizedNotAhead pre` (`Totality/UpgradeNext.lean`) says that the finalized epoch of the Heze state that the upgrade reads is at most its current epoch.
It rules out the 64-bit overflow of `compute_start_slot_at_epoch(finalized epoch)`, which the specification's upgrade now raises on: `PqFinalizedNotAhead.finalizedSlot_lt` gives `finalized epoch · SLOTS_PER_EPOCH ≤ slot < 2^64`.
The overflow needs a finalized epoch of at least `2^59` on mainnet, and `2^61` on minimal.
`upgradeToPq_exists_ok` and `upgradeToPq_exists_ok_of_lookahead` take it last, and `PqUpgradeTotal` carries it.
On a run it was first a conjunct of `PqUpgradeDrawsEnd`, the run's open premise; [the next subsection](#the-context-of-the-due-upgrade-derives-the-bound) moves it into the context of the due upgrade, which derives it.

The fact itself follows from `Invariant` (`Transition/Invariants.lean`), whose `ordered` and `settled` fields give finalized ≤ previous justified ≤ current justified ≤ previous epoch.
`Run.invariant` (`Transition/ChainRoots.lean`) carries `Invariant` from genesis and along runs, `ChainHolds` and `RunHolds` carry it, and `EpochElectra` already derives the same 64-bit bound from it.
By the maintainers' ruling the premise stayed open in the change that added it.
[pq-orbit-swarm#233](https://github.com/ethlabs-org/pq-orbit-swarm/issues/233) proves the bound on reached states ([below](#the-finalized-epoch-stays-at-most-the-current-epoch-on-runs)), and [pq-orbit-swarm#308](https://github.com/ethlabs-org/pq-orbit-swarm/issues/308) supplies it to the readers of the premise.

#### The context of the due upgrade derives the bound

[pq-orbit-swarm#308](https://github.com/ethlabs-org/pq-orbit-swarm/issues/308) splits `PqFinalizedNotAhead` out of `PqUpgradeDrawsEnd` and puts it in `PqUpgradeContext`, the facts that a run has at the due Heze state.
`mergedDraws`, the only reader of the draws, read only the second part of the old premise, so the split changes no proof of the draws.
`ChainHolds.advanceSlotAcross_exists_ok` is the only place that builds a `PqUpgradeContext`, and it derives the new part in three steps.
`ChainHolds.invariant` holds at the state that the slot reaches, and `UpgradesPass.invariant` keeps it through the upgrades of the slot.
`Invariant.finalized_le_currentEpoch` then reads the bound off it at the due Heze state.
So the readers that receive the context stop taking the bound, and the readers on arbitrary states keep it as an argument of its own.
This is the route the maintainers preferred over a run-aware wrapper.
The context is built at one place, where the chain's invariant is already in hand, so no caller has to supply anything new.

Each change is proved; the build checks it.

```text
PqUpgradeDrawsEnd (Totality/UpgradePqRun.lean), a definition:
  old: PqFinalizedNotAhead pre ∧
       ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …
  new: ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …

PqUpgradesDrawEnd (Totality/ChainHolds.lean), a definition; its text is unchanged:
  old: … → PqUpgradeDrawsEnd pre, with the finalized conjunct
  new: … → PqUpgradeDrawsEnd pre, the draws alone

PqUpgradeContext (Totality/UpgradePqRun.lean), a definition:
  old: ∃ start budget epochs lastEpoch elapsed, … ∧ MergeRatio ⟨.hegota, pre⟩
  new: ∃ start budget epochs lastEpoch elapsed, … ∧ MergeRatio ⟨.hegota, pre⟩ ∧
       PqFinalizedNotAhead pre

PqUpgradeOkAt, PqUpgradesOk (Totality/ChainHolds.lean), definitions; their text is unchanged:
  old: … → PqUpgradeContext config pre → ∃ post, upgradeToPq config pre = .ok post
  new: the same, with the larger context, so each is a weaker property and easier to meet

mergedDraws (Totality/UpgradePqRun.lean); its text is unchanged:
  old: (draws : PqUpgradeDrawsEnd pre), the bound and the draws → … ProposersDrawable post …
  new: (draws : PqUpgradeDrawsEnd pre), the draws alone → … ProposersDrawable post …, the same conclusion

PqUpgradeObligations (Totality/RunStep.lean), a definition:
  old: (∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …) ∧
       PqFinalizedNotAhead pre
  new: ∀ m, mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok m → …

PqUpgradeTotal.obligations (Totality/RunStep.lean); its text is unchanged:
  old: (total : PqUpgradeTotal config pre) : PqUpgradeObligations pre, the obligations with the bound
  new: the same input, a total that still contains the bound, unused here;
       it returns the obligations without the bound

PqUpgradeObligations.of_run (Totality/UpgradePqRun.lean); its text is unchanged:
  old: (draws : PqUpgradeDrawsEnd pre), with the bound → PqUpgradeObligations pre, with the bound
  new: (draws : PqUpgradeDrawsEnd pre), the draws alone → PqUpgradeObligations pre, without the bound;
       it takes less and returns less

upgradeToPq_exists_ok_of_run (Totality/RunStep.lean):
  old: (obligations : PqUpgradeObligations pre), with the bound
  new: (obligations : PqUpgradeObligations pre) (finalized : PqFinalizedNotAhead pre),
       a new explicit argument; the hypotheses together are equivalent to the old ones

upgradeToPq_exists_ok_of_run_draws (Totality/UpgradePqRun.lean):
  old: (draws : PqUpgradeDrawsEnd pre), with the bound
  new: (draws : PqUpgradeDrawsEnd pre) (finalized : PqFinalizedNotAhead pre),
       a new explicit argument; the hypotheses together are equivalent to the old ones

upgradeToPq_exists_ok_of_context (Totality/UpgradePqRun.lean); its text is unchanged:
  old: (context : PqUpgradeContext config pre) … (draws : PqUpgradeDrawsEnd pre), the bound in the draws
  new: the same; the context gives the bound and the draws no longer carry it: the premise is removed

PqUpgradesOk.of_draws (Totality/ChainHolds.lean); its text is unchanged:
  old: (draws : PqUpgradesDrawEnd config checks forked count), the bound at each due upgrade
  new: the same, the draws alone; the context of `PqUpgradesOk` gives the bound: the premise is removed
```

`upgradeToPq_exists_ok_of_run` and `upgradeToPq_exists_ok_of_run_draws` keep the total of their premises: the bound leaves the obligations or the draws and becomes an argument of its own.
This is a change to the public proof API, in `Totality/RunStep.lean` (`PqUpgradeObligations`, `PqUpgradeTotal.obligations`, `upgradeToPq_exists_ok_of_run`) and in `Totality/UpgradePqRun.lean`, not to what the success theorems assume.

**Downstream readers of `PqUpgradeOkAt` and `PqUpgradesOk` change in meaning, not in text.**
The larger context makes both properties weaker, so a producer returns less and a reader assumes less.
Line numbers are at this change's head.

- Producers that now return the weaker property: `PqUpgradesTotal.toOk` (`Totality/ChainHolds.lean:2017–2018`) and `PqUpgradesOk.mainnet` (`Totality/ChainHolds.lean:2026–2028`); `PqUpgradesOk.of_draws` (`:2065–2068`) also takes less, as above.
- Readers that now take a weaker premise:
  - `ChainHolds.advanceSlotAcross_exists_ok` (`Totality/ChainHolds.lean:2118`) and `RunHolds.advanceSlotAcross_exists_ok` (`Totality/Run.lean:196`), through `PqUpgradeOkAt`;
  - `advanceSlotsAcross_exists_ok_of_run` (`Totality/Run.lean:376`) and `processSlotsAcross_exists_ok_of_run` (`Totality/Run.lean:419`);
  - `ChainHolds.processSlotsAcross_exists_ok` (`Totality/ChainRun.lean:220`) and `processSlotsAcross_exists_ok_of_chain` (`Totality/ChainRun.lean:278`).

Apart from the term in `ChainHolds.advanceSlotAcross_exists_ok` that builds the context, no proof of these theorems changes.
Their callers that pass `PqUpgradesOk.mainnet` (`Totality/Run.lean:469`, `Totality/ChainRun.lean:603,1240`) or build `PqUpgradesOk` with no upgrade due (`FastConfirmation/HeldHeadAdvance.lean:370`) compile unchanged.

**The bound stays a premise of the readers on arbitrary states.**
These readers have no run and no invariant, only facts of one state, and nothing there bounds the finalized epoch: once it times `SLOTS_PER_EPOCH` reaches `2^64`, `compute_start_slot_at_epoch` overflows and the upgrade fails.

- `upgradeToPq_exists_ok` and `upgradeToPq_exists_ok_of_lookahead`, which read a bare Heze state;
- `upgradeNext_exists_ok`, through `PqUpgradeTotal`, which reads `UpgradeReady` of a bare state;
- `upgradeToPq_exists_ok_of_run` and `upgradeToPq_exists_ok_of_run_draws`, whose `RunBounded` bounds sizes, balances and epochs but does not order the checkpoints.

A caller with a run gets the bound from `Run.finalized_le_currentEpoch` or `finalized_le_currentEpoch_of_upgradesPass` when the run starts at genesis or at a state with the transition invariant (`Invariant`).
A run that starts at an arbitrary state, such as `Run.nil` on it, does not give the bound.
A caller with a `PqUpgradeContext` reads it from the context.
No statement of `upgradeToPq_exists_ok`, `upgradeToPq_exists_ok_of_lookahead`, `PqUpgradeTotal` or `upgradeNext_exists_ok` changes.

### Lemmas and edits

**New lemmas.**
`RegisteredValidatorsEligible.Eligible.removeUnfinalizedRegistrations` and `PqKeysDistinct.removeUnfinalizedRegistrations` carry the two registration invariants to the filtered state, since it keeps a sublist of the registrations.

**Proof-only edits outside the statements above** pass the filtered state to the merge lemmas, in `ForkBoundary`, `Upgrade`, `ValidatorKeysPq`, `RegistryLifecycle`, `ReachedExitKept`, `PendingConsolidations`, `ValidatorStep`, `ForkVersions`, `PotentialUpgrades`, `RunUpgrades`, `DepartureQueue/Seats`, `IntervalFunding`, `FundingSlot`, `Apriori/Ownership`, `ExitReserveBound` and `Totality/ChainHolds`.
Their public statements are unchanged.
The private `funding_upgradeMerged` in `FundingSlot` takes the merge of `removeUnfinalizedRegistrations pre` in place of the merge of `pre`.

### The key model

`LegacyKeyCollision` is unchanged: `Run.legacyKeys` lists every BLS key of the state that reaches PQ, whatever its registrations, and the filter changes only which validators take a derived key.
The filter bears on the shared-prefix premise `PqInSharedPrefix` of the six direct accountable-safety theorems; widening that premise is a separate task, and no statement here changes for it.

**The review control `HezeKeyControl` is removed, since its conclusion is false under the filter.**
`heze_keys_split` took a minimal Heze state at slot 80 (epoch 10, `PQ_FORK_EPOCH = 10`) finalized at epoch 5, so the finalized slot is 40.
Validator 1 registered key A on one branch and key B on the other, each at slot 80.
Under the filter both entries have `80 > 40`, so both upgrades drop them: validator 1 takes its derived key on both branches, which no one can sign with, and exits at the upgrade.
Its conclusions `keyOf postA 1 = some keyA` and `keyOf postB 1 = some keyB` are therefore false.
This is a reading of the removed proof's data against `removeUnfinalizedRegistrations`, not a kernel check.
The statement that does hold under the filter, that branches agreeing on finality give each index the same key or the derived key on one of them, is the first step of the `PqInSharedPrefix` follow-up task.

**Correction.** Heze also removes a validator's registration when its exit starts and when it becomes a consolidation source (`remove_validator_pq_registration`).
On one branch such a removal gives that index the derived key at the upgrade, which no one can sign with, so it gives no second usable key.

**Mirror gap.** The ring model's `upgradeToPqRing` (`review/pq-ring/PqRing/Model.lean`) merges the unfiltered state; it does not apply the filter.

### Known answers

The fork cases and the consolidation merge case of `tests/consensus/pq` come from pyspec at `895561cf3`.
The seven older fork cases change only in `pre.ssz_snappy`, through the new field; their `post.ssz_snappy` keeps its bytes.
Three new fork cases pin the filter: `fork_drops_unfinalized_registrations`, `fork_unfinalized_consolidation_not_merged` and `fork_branches_agreeing_on_finality_share_keys`.
With the filter call removed from `upgradeToPq`, `lake exe known-answers` reports those three as disagreeing, and `upgradeToPq_merged` no longer builds.
Four more fork cases pin the merge after the filter: `fork_merge_above_cap`, `fork_deposit_to_merged_validator`, `fork_merges_validators_sharing_a_key` and `fork_invalid_consolidation_entries_dropped`.
A filter that also drops every consolidation entry makes exactly those four disagree.
No vendored case pins the slot that a Heze registration request writes: the fixture runner reads only PQ cases, so a Heze operations case is a follow-up.

## The shared next core at a split

Before this there was no two-branch law; now two successful reads of the split state's next epoch on its branches return the same attesting set (`Run.sharedNextCore_eq`).
Its corollary `Run.sharedNextCore_difference` gives zero stake in the difference of their cores, for any weights.
The split state already holds that set, and `Run.getAttestingSet_next` preserves it until the ring overwrites it.
The proof uses `Run.ringHolds` to derive the retention window from each read.
Use the historical read on each branch, even if a later endpoint no longer holds the set.

The [L8(ii) control](https://github.com/ethlabs-org/pq-orbit-swarm/issues/191) drops 640 members of 8,192 ETH each from the common next core.
That omission costs 0 ETH on both branches together at depths 4 and 5, or 0% of the 4,920,000 ETH margin for a 12.3M ETH core at 80% participation.
The law compares only the already fixed core; later updates, including branch-specific slashings, remain separate obligations of the pin.

## The finalized epoch stays at most the current epoch on runs

Before this, EthLib had the bound only inside proofs (`PinDrift.Internal.finalized_le_current` for the FCR pin setting, and inline derivations); now it holds for each state that a run reaches (`Run.finalized_le_currentEpoch`, [pq-orbit-swarm#233](https://github.com/ethlabs-org/pq-orbit-swarm/issues/233)).
The proof needs no new run induction: the transition invariant already orders the finalized, previous justified and current justified epochs, and keeps the current justified epoch at most the previous epoch.
`Run.invariant` carries that invariant along every step of a run, and the upgrade frame carries it through each upgrade, the upgrade to PQ included.

| Declaration | Old → new | Proof |
| --- | --- | --- |
| `Invariant.finalized_le_currentEpoch` | none → the bound under the invariant | Finalized ≤ previous justified ≤ current justified ≤ previous epoch ≤ current epoch. |
| `Invariant.finalizedSlot_lt` | none → finalized epoch × `SLOTS_PER_EPOCH` < 2^64 | The first slot of the current epoch is at most the slot, which is a `UInt64`. |
| `Run.finalized_le_currentEpoch` | none → the bound at the end of a run whose first state holds the invariant | `Run.invariant`. |
| `reachable_finalized_le_currentEpoch` | none → the bound at each state reached from genesis | `Genesis.invariant`. |
| `UpgradesPass.invariant` | none → the upgrades of a slot keep the invariant | `upgradeNext_invariant` at each upgrade. |
| `finalized_le_currentEpoch_of_upgradesPass` | none → both bounds at each state that an upgrade of a run's slot reads | The three lemmas above. |

A run that starts from an arbitrary state needs the invariant there, as the other run invariants do.
`UpgradesPass.invariant` inducts only over the upgrades of one slot.

The last lemma reads the state that the upgrade to PQ reads with the quantifier of `PqUpgradesDrawEnd`, and its first conjunct is `PqFinalizedNotAhead` of that state.
Readers that carry an invariant can use it: the chain readers through `ChainHolds.invariant`, and the slot-run readers `advanceSlotsAcross_exists_ok_of_run` and `processSlotsAcross_exists_ok_of_run` through `RunHolds.invariant`.
`Invariant.finalizedSlot_lt` repeats only the arithmetic of `PqFinalizedNotAhead.finalizedSlot_lt`, which takes the weaker input.

#### OPEN: readers that still take `PqFinalizedNotAhead` from their caller

This change did not discharge the premise of [pq-orbit-swarm#210](https://github.com/ethlabs-org/pq-orbit-swarm/issues/210): `PqUpgradeDrawsEnd` still carried it, and no reader was rewired.
[pq-orbit-swarm#308](https://github.com/ethlabs-org/pq-orbit-swarm/issues/308) has since split it out of `PqUpgradeDrawsEnd` and derives it in `PqUpgradeContext` ([above](#the-context-of-the-due-upgrade-derives-the-bound)).
`PqUpgradeObligations.of_run`, `upgradeToPq_exists_ok_of_context` and the standalone `PqUpgradesOk.of_draws` no longer take it, and `PqUpgradeTotal.obligations` no longer gives it.
These readers have neither a run nor an invariant, so each still takes the bound from its caller:

- `upgradeToPq_exists_ok` and `upgradeToPq_exists_ok_of_lookahead`;
- `upgradeNext_exists_ok`, through `PqUpgradeTotal`;
- `upgradeToPq_exists_ok_of_run` and `upgradeToPq_exists_ok_of_run_draws`, as an argument of its own.

## Effective-balance hysteresis at every fork

**Status: non-GPT Lean review CLEAN; maintainer gating pending.**
The [integrator's review report](https://github.com/ethlabs-org/pq-orbit-swarm/issues/146#issuecomment-7622741068) records the Claude review of `c023ce642` and requests the historical-documentation corrections below.
This entry addresses [pq-orbit-swarm#146](https://github.com/ethlabs-org/pq-orbit-swarm/issues/146) and supersedes the six pre-PQ restrictions recorded under effective-balance statements.
The ring's update cap is the withdrawal cap at every fork; it does not freeze at an exit epoch.
The epoch transition establishes the bands, and the later stages and slot increment keep the validators and balances.
No transition rule changes.

Each declaration below is in `Consensus/Proofs/Transition/EffectiveKept.lean`.
The remaining hypotheses and conclusions are unchanged unless stated otherwise.

| Declaration | Old premise → new premise | Proof |
| --- | --- | --- |
| `updateHysteresisAt_of_advanceSlot` | `fork < .pq` → none | `updateHysteresisAt_of_epochTransition` establishes the bands at every fork; `updateHysteresisAt_of_validators` carries them through the slot increment. |
| `hysteresis_of_advanceSlot` | `fork < .pq` → none | `hysteresis_of_updateHysteresisAt` converts the all-fork update bands to full hysteresis. |
| `updateHysteresisAt_of_processSlots` | `fork < .pq` → none | Induction on the positive slot count applies the all-fork one-slot result to the last step. |
| `hysteresis_of_processSlots` | `fork < .pq` → none | `hysteresis_of_updateHysteresisAt` converts the all-fork last-slot result. |
| `hysteresis_of_crossing_slot` | `m.fork < .pq` → none | The retained `stable` premise makes `processUpgrades_eq_of_window` identify the result with the slot update, whose bands hold at every fork. |
| `hysteresis_of_run_slot` | `middle.fork < .pq` and `unraised : .pq ≤ last.fork → ...` → only `unraised : middle.fork < .pq → .pq ≤ last.fork → ...` | Split on the starting fork. Before PQ, `hysteresisUnraised_of_run_slot` and the guarded premise give full hysteresis. From PQ, `processUpgrades_eq_of_pq` removes the upgrade and the one-slot theorem gives full hysteresis. |

A PQ start therefore needs no evidence that caps stayed unraised: the antecedent `middle.fork < .pq` is false.
A step that starts before PQ and ends at PQ still needs the unraised-cap condition, because the upgrade can raise a stored cap above `MAX_EFFECTIVE_BALANCE_ELECTRA`.
The `stable` premise of the crossing theorem is retained; the theorem does not assert that an arbitrary upgrade keeps the bands.
The direct callers remove only the discarded arguments or add the unused antecedent of the guarded condition.

## The PQ quorum reserve reads the PQ cap, the next core and the orbit scale

**Status: statement step of leaf L11; cross-family review pending.**
`quorumReserve` (`Consensus/Proofs/ForkChoice/FastConfirmation/QuorumReserve.lean`) changes from PQ in five terms, by the integrator's rulings on L11.
Before PQ every term is unchanged, so `quorumDrift_le_quorumReserve`, the pin proofs and the theorem before Gloas keep their statements.
`QuorumDriftWithin` has [a producer from PQ](#quorumdriftwithin-has-a-producer-from-pq), which also reads the reserve's base reward at the base reward curve's total.

```text
old: capMax := if .pectra ≤ fork then MAX_EFFECTIVE_BALANCE_ELECTRA else MAX_EFFECTIVE_BALANCE
new: capMax := if .pq ≤ fork then MAX_EFFECTIVE_BALANCE_PQ
               else if .pectra ≤ fork then MAX_EFFECTIVE_BALANCE_ELECTRA else MAX_EFFECTIVE_BALANCE

old: gain := joining + min headroom (crossing + …)
new: gain := joining + (coreJoining state + min headroom (crossing + …))

old: flagWeight := (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
     credit i := (if .altair ≤ fork then base i * flagWeight * num / (WEIGHT_DENOMINATOR * den) else …) + …
new: flagWeight := if .pq ≤ fork then Σ over the flags of (participationFlagWeight fork flag).toNat
                   else (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
     credit i := (if .altair ≤ fork then
                    (if .pq ≤ fork then base i * orbitScaleAt state i * flagWeight / WEIGHT_DENOMINATOR
                     else base i * flagWeight * num / (WEIGHT_DENOMINATOR * den))
                  else …) + …

old: penalty i := (if .altair ≤ fork then base i else 3 * base i) + …
new: penalty i := (if .altair ≤ fork then base i * orbitScaleAt state i else 3 * base i) + …

old: proposerCredit := (∑ i ∈ positions with recent i, base i) + syncProposer
new: proposerCredit := (∑ i ∈ positions with recent i, base i * attesterScaleAt state i) + syncProposer

old: maskBudget := min (proposerCredit + whistleblowerP) (MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP * (capMax - MIN_ACTIVATION_BALANCE))
new: the same expression, which reads the new proposerCredit and, from PQ, the PQ capMax

old: base i := getBaseReward state (getTotalActiveBalance state) i             (read as 0 on error)
new: base i := getBaseReward state (getBaseRewardTotal config state) i         (leaf L11)
```

The base reward reads the total that the epoch's rewards and a block's attester rewards read, `getBaseRewardTotal`.
Before PQ that is the total active balance (`getBaseRewardTotal_of_lt_pq`), so no term changes there.
From PQ it is all active stake, where the old read took the attesting set's total.
A larger total gives a smaller reward per increment, so the change lowers every base-reward term of the reserve from PQ.
The lower base is sound only because, from PQ, the rewards the reserve bounds read the same total.
The epoch's flag rewards read it in `getFlagIndexDeltas` (`baseTotal`, `Transition/EpochRewards.lean`).
A block's proposer reward reads it for `getAttesterBaseReward` (`Transition/Operations.lean`).
Leaf L11(a)'s `effectiveRise_le_pq` and leaf L11(b)'s `effectiveFall_le_of_scales` bound the rise and the fall at that base.
So the producer compares terms of one base, which closes the bridge that leaf L11(a) left open.
From PQ within depth 4 `PinBalanceDriftWithin` reads the call's allowance, one `quorumReserve` per epoch end ([entry](#from-pq-the-pins-allowance-is-one-quorum-reserve-per-epoch-end-and-bridgefits-names-the-bridges-fit)), so the lower base also lowers that allowance.
Keeping the old read would have needed that the attesting set's base read succeeds wherever the curve's does, which a preset can break by overflow, so the restatement is the smaller change.

- **The cap.** A retained PQ validator can have an 8,192 ETH cap, and the old headroom was zero at an effective balance of 2,048 ETH.
  On mainnet, an actual balance of 2,049.25 ETH and one Gwei raises such an effective balance by 1 ETH.
  If all 6,144 seats take this step with voter stake fixed, the drift inequality needs 12,288 ETH of reserve.
  At the old cap the reserve of that state is 166 ETH; at the PQ cap it is 23,770 ETH.
- **`coreJoining`.** The epoch transition fixes each core two epochs ahead (`processAttestingSetUpdate`), so the call's state at epoch E already holds core(E+1).
  A counting state at E+1 sums core(E+1), and the call sums core(E).
  An active validator that `updateCore` admits raises the counting total by its effective balance, and `joiningStake` counts only activations.
  `coreJoining` is the core(E+1) balance less the core(E) balance, both read at the call's state, and `0` before PQ.
  Threshold: 6,143 core seats of 160 ETH with a banked `coreEntryBalance` of 8,192 ETH leave the reserve at 2,471 ETH without it.
  If an 8,192 ETH validator takes the free seat, the inequality needs 16,384 ETH; with `coreJoining` the reserve is 18,855 ETH.
- **The flag credit.** From PQ the three flags weigh 15, 26 and 15, so 56 of 64, where Altair's weigh 54 (`participationFlagWeight`).
  A flag pays `floor(b * w * P / (N * 64))`, and from PQ `N` is the balance of the previous attesting set (`flagRewardBalance`), which holds every participant.
  So `P / N` is at most one on a successful read, and the credit is `base i * scale * flagWeight / 64`.
  The old credit fell short: with 6,144 × 2,048 ETH, full participation and scale 1, the base reward is 1,167,360 Gwei, the flags pay 1,021,440 Gwei and the old credit was 984,960 Gwei.
- **`orbitScaleAt`.** The reserve sums `credit` over every validator active in the next epoch and `penalty` over every validator active now, orbit members included.
  At the E→E+1 transition `scaleOrbitDeltas` scales the flag rewards and penalties of orbit(E−1) by `C / K`, rounded down.
  The quorum reads only core(E), the voters, and core(E+1), the next total.
  The pool of orbit(E−1) is the candidates outside core(E−1), and core(E) admits its entrants from the same candidates.
  So an orbit(E−1) member can sit in core(E) or core(E+1).
  `orbitScaleAt state i` is `max 1 ⌈C / K⌉` for a member of orbit(E−1) in core(E) or core(E+1), read at the call's state, and `1` for every other validator and before PQ.
- **`attesterScaleAt`.** From PQ a block's proposer reward reads `getAttesterBaseReward`, which scales an orbit attester's base reward by `C / K` of the attestation's target epoch.
  Any validator, a core(E+1) member included, can collect it as proposer.
  `attesterScaleAt state i` is the larger of `max 1 ⌈C_e / K_e⌉` over the epochs `e` of E−1 and E whose orbit holds `i`, read at the call's state, and `1` otherwise and before PQ.
  The target epoch E+1 cannot enter.
  A block accepts an attestation only for the previous or the current epoch of its state (`processAttestationAltair`), so the blocks of epoch E carry targets E−1 and E only.
  A block of E+1 runs after the E→E+1 transition, and an effective balance stays fixed from that transition to the counting state, which is in E+1 at the latest (`Run.effectiveKept_of_same_epoch`).
  So the rewards for E+1 targets reach no effective balance that the counting state reads.

These are threshold calculations on the definition, not reachable-chain witnesses.
Inputs, every row: mainnet preset, the call's state at the last slot of its epoch, a full epoch of blocks, no queued deposits or consolidations, no carry of deposit balance, inactivity scores 0, no slashed validator, every validator active in E−1, E and E+1.
Actual equals effective balance except in the threshold row.
The deposit churn reads the current attesting balance: 256 ETH in the threshold and 8,192 ETH orbit rows, 128 ETH in the others.
In the three rows of 1,062,500 validators the orbit factor is `⌈1,056,356 / 2,048⌉ = 516`.
In the free-seat row the orbit is the entrant alone, so its factor is 1.
The base reward reads all active stake, `getBaseRewardTotal`.
The reserves are exact, in ETH to the Gwei, and each stays below the vote margin `(3p − 2) · C0`:

| State | Base total, Gwei per increment | Reserve | Margin at 80% | Margin at 90% |
|---|---|---:|---:|---:|
| Threshold: 6,144 core seats at 2,048 ETH effective, 2,049.25 ETH + 1 Gwei actual, cap 8,192 ETH, no other validators (C0 12,582,912 ETH) | 12,582,912 ETH, 570 | 23,769.589465088 ETH (unchanged: the registry is the attesting set) | 5,033,164.8 ETH | 8,808,038.4 ETH |
| Quiet: 1,062,500 validators at 32 ETH, cap 32 ETH; a core of 6,144 and two disjoint orbits of 2,048 for E−1 and E (C0 196,608 ETH) | 34,000,000 ETH, 347 | 18,737.679801632 ETH | 78,643.2 ETH | 137,625.6 ETH |
| The same, with 512 orbit(E−1) members compounding (cap 2,048 ETH) and in core(E) or core(E+1) | 34,000,000 ETH, 347 | 18,743.444110112 ETH | 78,643.2 ETH | 137,625.6 ETH |
| The quiet row, with both orbits made of 8,192 ETH validators, none of them in core(E) or core(E+1), `coreJoining` 0 | 67,423,360 ETH, 246 | 56,477.579537056 ETH | 78,643.2 ETH | 137,625.6 ETH |
| One free seat: 6,143 core seats of 160 ETH, an 8,192 ETH entrant in core(E+1) and orbit(E), `coreJoining` 8,192 ETH, no other validators (C0 982,880 ETH) | 991,072 ETH, 2,032 | 18,854.770479672 ETH (unchanged: the registry is the attesting set) | 393,152 ETH | 688,016 ETH |

Under the attesting set's total the five reserves were 23,770, 20,567, 20,633, 77,731 and 18,855 ETH, at 570, 3,952, 3,952, 491 and 2,032 Gwei per increment.
In the threshold and free-seat rows every validator is in core(E) or orbit(E), so all active stake equals the attesting set's total and the base does not move.

**The tightest row, both orbits of 8,192 ETH validators at 80% participation, has 56,477.580 ETH of reserve against 78,643.2 ETH of margin, a slack of 22,165.6 ETH.**
Under the attesting set's total its slack was 912 ETH.
At 90% the slack is 81,148.0 ETH.
The row also takes both orbits to be drawn only from the 4,096 validators of 8,192 ETH.
`computeOrbitIndices` draws each orbit uniformly from the 1,056,356 candidates outside the core, so that draw is a worst case, not a likely one.
The bound is sound; the integrator ruled not to tighten it unless a reviewer finds a term that is loose.
The scaled proposer credit adds 117 ETH to the quiet row and 21,255 ETH to the 8,192 ETH orbit row: it enters the gain twice and `maskBudget` three times.

The reserve, `QuorumDriftWithin` and `CallObligations` (through `pinReserve`) read the new terms from PQ only.

**Historical illustration (r1056).**
Ruling r1056 adopts none of the illustrative caller caps as premises or hypotheses.
Worst-case laws cannot discharge `QuorumDriftWithin` for more than a few epochs.
At a budget of `2^57` Gwei they price `n` epochs at `R(n) = 40,960 + 5,080,214.667584768 * n` ETH.
The largest charge is 32 blocks at 76,029 ETH each per epoch, using a supply-overflow allowance as an assumed credit cap.
The table gives the largest whole `n` affordable from the vote margin `(3*p - 2) * C0`, where `p` is participation and `C0` is opening core stake.

| Opening core (6,144 seats) | `C0` (ETH) | 80% | 90% |
| --- | ---: | ---: | ---: |
| A: 2,048 ETH per seat | 12,582,912 | 0 | 1 |
| B: uniform 32 ETH, 34 million ETH active | 196,608 | 0 | 0 |
| Ceiling only: all 34 million active ETH in the core | 34,000,000 | 2 | 4 |

Case B holds about 0.578% of active stake.
The entry churn limit bounds a flow, so it does not determine the opening core stake.
The table neither proves a confirmation window nor extends the target-epoch condition.

**Reward-law scenario (r1056a).**
The reward-law calculation charges newly set participation flags and newly slashed stake once per block.
Under the illustrative assumptions, the conditional bound is 41,415.145297657 ETH per block.
The reserve for `n` epochs is `R(n) = 40,960 + 2,864,927.966634816 * n` ETH.
At 80% and 90% participation, case A then affords 1 and 3 whole epochs respectively; case B affords 0 at either level.
Even with zero block credits, the remaining charges are 214,358.667584768 ETH per epoch before the opening charge, above case B's 90% margin of 137,625.6 ETH.
These scenario calculations are not a Lean mainnet corollary; `QuorumDriftWithin` remains an open caller hypothesis.

## Fast confirmation safety has a PQ headline, and each open premise has a name

**Status: cross-family review pending.**
`Execution.confirmedWalk_end_on_honest_heads_pq` (`Consensus/Proofs/ForkChoice/FastConfirmationSafety.lean`) states fast confirmation safety from PQ, where fork choice counts the core only.
The root that an honest call stores is an ancestor of every up-to-date honest head, from the start of the following slot through the limit.
Otherwise one of the alternatives holds.
It is a skeleton.
The proof below it is the fork-generic chain of the theorem before Gloas.
Every premise that no theorem derives from PQ is a named premise, so that each can be discharged on its own.
The plan and the leaves `L1` to `L11` are in ethlabs-org/pq-orbit-swarm, `notes/analysis/2026-12-11-fcr-core-proof-plan.md` (task #134 there).
`Execution.confirmedWalk_end_on_honest_heads`, the theorem before Gloas, keeps its statement word for word.
No headline covers Gloas and Heze, which lie between the two.

### The call invariant no longer stops before PQ

`Execution.callInvariant_of_run` and `Execution.confirmedRoot_covers` (`FastConfirmation/ConfirmedCallStep.lean`) took `early : fork < .pq`, marked temporary, so they said nothing at PQ.
Both drop it, with the private `callInvariant_step` between them.

```text
old: (early : fork < .pq)
     … : CallInvariant … ∨ Bad (e := e) pre limit                          (callInvariant_of_run)
     … : HonestHeadsCover … ∨ HonestCollision … ∨ (four kinds of evidence)  (confirmedRoot_covers)

new: (pqDrift : .pq ≤ fork → QuorumDriftWithin (e := e) horizon limit)
     (pqFits : .pq ≤ fork →
       4 * preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat < 2 ^ 64)
     … : (CallInvariant … ∨ Bad (e := e) pre limit) ∨ LegacyKeyCollision pre.legacyKeys
     … : (HonestHeadsCover … ∨ HonestCollision … ∨ (four kinds of evidence)) ∨
           LegacyKeyCollision pre.legacyKeys
```

`early` did four things, and each is replaced on its own:

- It made the field `pqFits` of `StepCtx` vacuous.
  `pqFits` is now a premise from PQ: four attesting sets at the PQ cap fit a Gwei value.
  `windowVoterStakeFits_mainnet` and `windowVoterStakeFits_minimal` (`FastConfirmation/ReceiverExits.lean`) prove it on both presets.
- It fed `Execution.quorumDriftWithin`, which still takes `fork < .pq`.
  That producer now runs from Altair up to PQ.
  From PQ the bound is the premise `pqDrift`, which the PQ headline discharges by [`Execution.quorumDriftWithin_of_pq`](#quorumdriftwithin-has-a-producer-from-pq).
  `beforeAltair` is unchanged.
- It made the ring window of `walk_inputs` vacuous.
  `walk_inputs` now reads the premise `ringWindow`, which both theorems already took.
- It proved `NoLegacyKeyCollision pre` through `NoLegacyKeyCollision.of_lt_pq`, for `Execution.justifiedHonestlySigned` and for the `keys` of `callInvariant_step`.
  From PQ that has no proof, so both theorems end in the alternative `LegacyKeyCollision pre.legacyKeys`, after a case split on it.

**The new alternative.**
`LegacyKeyCollision pre.legacyKeys` says that two different BLS keys of the run to the anchor derive one XMSS key at the upgrade to PQ.
It is reachable only through a collision of the hash that derives the legacy keys, SHAKE256.
A run that ends before PQ derives no key, so before PQ the alternative is empty (`NoLegacyKeyCollision.of_lt_pq`).
The shape is that of [the 23 lemmas below these theorems](#checkpoint-ancestry-and-fast-confirmation-end-in-the-collision-alternative) and of [the accountability theorems of cut 4](#direct-accountable-safety-when-the-upgrade-lies-in-the-shared-prefix).
The old conclusion is one parenthesized alternative, and no public theorem states a safety result under `keys`.

**No reader before PQ gains an alternative or a premise.**
Before PQ both new premises are vacuous, and `NoLegacyKeyCollision.of_lt_pq` removes the alternative.
The build checks this at both readers:
- `Execution.confirmedWalk_end_on_honest_heads` reads `callInvariant_of_run` this way, and its statement is unchanged.
- `Execution.confirmedRoot_covers_of_lt_pq` (new) has the old statement of `confirmedRoot_covers`, with `early` and the old conclusion.
  A caller of `confirmedRoot_covers` before PQ renames its call.
  The library has no such caller.

Removing `early` changes nothing in `FastConfirmation/ConfirmedCalls.lean`: `StepCtx.pqFits` and the ring window of `walk_inputs` already had their PQ forms.
`SOUNDNESS.md` describes the new premises and the new alternative of both theorems where it described the old ones ("Fast confirmation rule", the paragraphs on `Execution.confirmedRoot_covers` and `Execution.callInvariant_of_run`).

### Two premises of the call invariant are weakened

The cross-family review of this entry found two premises stronger than the proof needs.
Both changes weaken a premise of `Execution.callInvariant_of_run` and `Execution.confirmedRoot_covers`, and of the fields of `StepCtx` (`FastConfirmation/ConfirmedCalls.lean`) that carry them.

```text
windowsRead
old: .glamsterdam ≤ fork → ∀ parentRoot parent n,
       ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit
new: .glamsterdam ≤ fork → ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
       ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit

counts
old: .pq ≤ fork → ∀ parentRoot parent n callerHead,
       NearWindowCounts (e := e) parentRoot parent u n callerHead limit
new: .pq ≤ fork → ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
       NearWindowCounts (e := e) parentRoot parent u n callerHead limit

stale
old: StaleHeadVotersInWindow (e := e) limit
new: fork < .pq → StaleHeadVotersInWindow (e := e) limit
```

- **`windowsRead` and `counts` are asked only for a parent at or after the slot of the anchor block.**
  Both definitions take the window from `parent.slot + 1` and bind `parentRoot` and `parent` independently.
  So the old premises also spoke of parents before the anchor.
  Take a PQ anchor at an epoch boundary and a `parent` at slot `anchorBlock.slot - 2`: the old premise demands a committee at slot `anchorBlock.slot - 1`, before the history of the anchor.
  That is a premise stronger than the proof needs, not a reachable failure.
  The one reader, `segmentMembers_cover`, applies both to a parent that the caller's store holds, and a held block is at or after the anchor block (`Store.Reachable.anchorSlot_le`).
  The premises still leave `parentRoot` and `parent` unrelated, as the two definitions do.
- **`stale` is asked only before PQ.**
  Its one reader, `Execution.honestTargetVotes_of_byzantineStakeAtMost`, takes `fork < .pq → StaleHeadVotersInWindow …`, and `walk_inputs` passed it `fun _ => ctx.stale`.
  From PQ the premise was asked and never read.

The PQ headline and its two corollaries take `windowsRead` and `counts` in the new form, without the fork gate, and take no `stale`.
[L3 later replaced `windowsRead` there](#the-receivers-committee-window-read-is-proved-from-the-held-head-advance).
Before PQ no statement changes: `Execution.confirmedWalk_end_on_honest_heads` and `Execution.confirmedRoot_covers_of_lt_pq` keep theirs, and pass their unrestricted premises to the weaker ones.

### The premises of the PQ headline

The headline takes `pq : .pq ≤ fork` in place of `before : fork < .glamsterdam`.
Its other premises are those of the theorem before Gloas, with these changes.
The premises that were gated on a fork are stated without the gate.

| Premise | What it says | From PQ | Leaf |
|---|---|---|---|
| ~~`drift : QuorumDriftWithin (e := e) horizon limit`~~ | the stake of each call's voters drifts by at most the call's reserve | no longer a premise: [proved](#quorumdriftwithin-has-a-producer-from-pq) by `Execution.quorumDriftWithin_of_pq` | L11 |
| `upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState` | the anchor's epoch is after the PQ fork epoch | new, [why strict](#quorumdriftwithin-has-a-producer-from-pq) | L11 |
| `delays : config.UpgradeDelayFits` | the withdrawability delays fit the upgrade to PQ | new; `Config.upgradeDelayFits_mainnet` and `…_minimal` discharge it | L11 |
| ~~`ledger : PinCoreLedgerLaw (fork := fork) config .bls g`~~ | each branch's core updates since the split admit and displace at most the bank, the churn and the departure credits, at the prices of each update's input | no longer a premise: [restated and proved](#pincoreledgerlaw-holds-at-update-input-prices-and-the-balance-premise-carries-the-ledger-bridge) by `pinCoreLedgerLaw_of_genesis` | L8(i′) |
| ~~`exits : PinExitEnvelopeLaw (fork := fork) config .bls g`~~ | each branch's unslashed core departures since the split are within the exit envelope and the near-exit cohort | [proved](#the-split-cores-scheduled-exits) by `pinExitEnvelopeLaw_of_run` | L8(iii) |
| ~~`balance : PinBalanceDriftWithin (e := e) g limit`~~ | the pin's sets keep their stake from the split state to the pulled-up and counted states, and the ledger bridge `pinLedgerBridge` is paid, within the call's allowance `pinCallAllowance` | no longer a premise: [derived from the run and `BridgeFits`](#from-pq-within-depth-4-the-run-gives-pinbranchdriftwithin-and-the-headlines-take-bridgefits) | P-balance 4c (task 324) |
| `bridge : BridgeFits (e := e) g limit` | the bridge from each branch's core ledger to the pin's prices fits in the call's allowance | open; [new](#from-pq-within-depth-4-the-run-gives-pinbranchdriftwithin-and-the-headlines-take-bridgefits) | P-balance 4a (tasks 319, 322) |
| `deepBalance : PinDeepBalanceDriftWithin (e := e) g limit` | the same past depth 4 up to `pinDeepLimit` (5 on both presets), with credits and absence of slashing supported along the run, the deep bridge `pinDeepLedgerBridge` and the deep allowance `pinDeepAllowance` | open; owned by the task 324 family ([entry](#past-depth-4-the-pq-pin-covers-depth-5-under-the-open-deep-balance-premise)) | L8(v) (task 198) |
| ~~`callerWindows : CallerEpochWindowsRead (e := e) limit`~~ | each caller's window of an epoch reads and covers the epoch's active validators | no longer a premise: [proved](#callerepochwindowsread-is-proved-for-windows-that-the-heads-chain-reaches) by `Execution.callerEpochWindowsRead_of_run` | L2 |
| `heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon limit` | held honest states advance through the epochs up to the horizon; in the `heldAdvance` headlines it replaces `windowsRead`, which [follows from it](#the-receivers-committee-window-read-is-proved-from-the-held-head-advance), and `counts`, which also [follows from it](#the-callers-near-window-counts-are-proved-from-the-held-head-advance); the `_of_windowsRead` forms keep `windowsRead` and `counts` | [open fields](#a-held-head-advances-through-an-epoch-that-no-block-ran-given-a-candidate-floor) | L3, L4, L12, L13 |
| ~~`voterTotals : CheckpointVoterTotalsRead (e := e) limit`~~ | each honest store reads the fork-choice voters of its justified state, and their total | no longer a premise, in the `heldAdvance` headlines and the `_of_windowsRead` forms: [proved](#checkpointvotertotalsread-is-proved-from-the-run) by `Execution.checkpointVoterTotalsRead` | L5 |
| ~~`supply : CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit`~~ | honest justified states bound each weight of the weak-head test | no longer a premise: [follows from `ceiling`](#checkpointheadweightceiling-follows-from-the-stake-ceiling-from-pq) by `CheckpointHeadWeightCeiling.of_stakeCeiling` | L6 |
| `stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17` | the attesting sets at the PQ cap hold at most `2 * 10 ^ 17` Gwei; it replaces `ceiling` ([entry](#checkpointstakeceiling-follows-from-the-run-from-pq)) | proved on both (`checkpointStakeFits_mainnet`, `_minimal`) | L7 |
| `pqFits` | four attesting sets at the PQ cap fit a Gwei value | proved on both presets (`windowVoterStakeFits_mainnet`, `_minimal`) | L1 |
| `ringWindow : RingWindow preset` | the ring window of the preset | proved on both presets (`RingWindow.mainnet`, `RingWindow.minimal`) | |
| `weights : config.HeadWeightsFit preset (2 * 10 ^ 17)` | the head weights of the configuration fit | proved on both (`Config.headWeightsFit_mainnet`, `_minimal`) | |
| `room : AnchorRegistryRoom preset anchorState horizon` | the anchor's registry leaves room up to the horizon | an assumption on the anchor, as from Gloas | |

`ledger`, `exits` and `balance` replace the two premises `pinned` and `pinOrGuard` of the theorem before Gloas, whose guard route (`justifiedPinned_of_setting`) holds from Electra up to Gloas only.
The headline derives the pin from them with `justifiedPinned_of_pq_setting`.
`ceiling` was a premise already; from PQ it [follows from the run](#checkpointstakeceiling-follows-from-the-run-from-pq).
The headline took `voterTotals : CheckpointVoterTotalsRead (e := e) limit` until leaf L5, which proves it ([entry](#checkpointvotertotalsread-is-proved-from-the-run)).

The run premises that the theorem before Gloas also takes stay premises:
- `ByzantineCountedStake`, the safety assumption itself, whose total is the balance of the core from PQ;
- `TargetIncluded`, `HeldRunStakeFloor` and `HeldTerminalStakeFloor`;
- each call's `CallObligations`.

`StaleHeadVotersInWindow` is not among them: [it is read only before PQ](#two-premises-of-the-call-invariant-are-weakened).
The conclusion is `(the conclusion before Gloas) ∨ PinCoreSlashed (e := e) g limit ∨ PinDeepCoreSlashed (e := e) g limit ∨ LegacyKeyCollision pre.legacyKeys`.
The collision alternative is there for the reason above, and [the slashed-core alternative](#the-slashed-core-alternative) is the pin's.

`Execution.confirmedWalk_end_on_honest_heads_pq_mainnet` and `…_pq_minimal` fix the preset and the configuration and drop `ringWindow`, `pqFits`, `weights` and `stakeFits`.
Their other preset and configuration facts stay premises, as in the theorem before Gloas.

### `CallerEpochWindowsRead` is proved for windows that the head's chain reaches

`Execution.callerEpochWindowsRead_of_run` (`FastConfirmation/CallerWindows.lean`) proves the premise from PQ, so the PQ headline and its two corollaries no longer take `callerWindows`.
Their conclusions are unchanged.
The premise is narrowed first, because its form with the anchor guard can fail on a constructed state.

- **Statement change:** after `.pq ≤ fork`, `CallerEpochWindowsRead` also takes a block of the caller's store in the window's epoch that the head descends from.
  - Old: `… → anchorBlock.slot ≤ first → .pq ≤ fork → ∃ participants, getCommitteesBetweenSlots config hd.root first last = .ok participants ∧ ∀ v ∈ getActiveValidatorIndices headState epoch, v ∈ participants`.
  - New: `… → anchorBlock.slot ≤ first → .pq ≤ fork → ∀ origin originBlock, blocks[origin]? = some originBlock → computeEpochAtSlot preset originBlock.slot = epoch → isAncestor hd ⟨origin, .pending⟩ = .ok true → ∃ participants, …`, with the same conclusion.
  - Why: the restriction rules out windows whose epoch transition runs from a held state that no block ran past the epoch's start.
    Every reader already supplies `origin`.
    `duty_of_active` is the only reader that applies the premise: its window is the epoch of a known origin block, and the head descends from that block.
    Every other reader passes the premise on, and `CallerEpochWindowsRead.mono` and `callerEpochWindowsRead_of_lt` keep their proofs.
  - The general case, an epoch transition from a held head state that no block ran, belongs to a separate totality leaf (pq-orbit-swarm #160).
- **The old form fails on a constructed state, with the anchor guard.** This is a conditional separator: it shows that the old statement can fail, not that a run from genesis reaches the state. It follows the code at this pin, and it is not kernel-checked.
  - Take the minimal preset, where `MIN_SEED_LOOKAHEAD` is 1, and an anchor state at the start slot of an epoch `A ≥ 1`.
    Every validator of the anchor state is unslashed, has an activation epoch at most `A`, and has `exit_epoch = A + 2`.
    So registry updates activate no validator, since activation needs an activation epoch of `FAR_FUTURE_EPOCH` (`isEligibleForActivation`).
    No deposit or consolidation is pending.
    A run from genesis does not give this state directly: on minimal, `MAX_SEED_LOOKAHEAD` is 4, so an exit started in epoch `A` takes effect at `A + 5` at the earliest. A reachable trace would book every exit by `A - 3` with no queue delay, and would also show that the head read succeeds. Neither is shown here.
  - Every honest store stays the anchor store, ticked to the start of `A + 2`, and holds no other block.
    Take an event where the caller's head read succeeds; this is a condition of the separator.
    The head is the anchor, the head state is the anchor state, `boundary` is the start of `A + 2`, `epoch` is `A + 1`, `first` is the start of `A + 1`, and `last` is `boundary - 1`.
    The guard holds: `anchorBlock.slot`, the start of `A`, is at most `first`.
  - For each slot of `A + 1` the shuffling source is the anchor state, at epoch `A`, behind `A + 1`.
    So `getSlotCommittee` runs `processSlots config .bls anchorState first`, which crosses the end of `A`.
    `processEpoch` calls `processProposerLookahead`, which draws the proposers of `A + 2` (`getBeaconProposerIndices`) with `MIN_SEED_LOOKAHEAD`.
    No validator is active at `A + 2`, so `pqProposerCandidates` is empty, and `computeBalanceWeightedSelection` throws `.noCandidates`.
    If an earlier step of `processEpoch` fails first, the read fails all the same.
  - So `getCommitteesBetweenSlots config hd.root first last` errors, and the old premise has no `participants`.
    The new form excludes this window: the head is the anchor, in epoch `A`, so it descends from no block of `A + 1`.
- **The proof.** Take a slot `s` of the window and the head's ancestor `a` at `s`.
  When `a`'s state is behind the epoch, the walk from the head passed a block `c` above `s` whose parent is `a`: the head is at or after the origin, so at or after `first`.
  The transition of `c` ran `processSlots` from `a`'s state to the slot of `c`, after `first`, with `.bls` checks, so `processSlots_split` gives the run to `first`.
  The anchor's room keeps that state's registry within the limit (`registryWithinLimit_of_anchorRoom`).
  That is `ShufflingSourcesAdvance`, so `Store.Reachable.getCommitteesBetweenSlots_exists_of_pq` reads the window, and `Store.ForwardReachableWith.mem_getCommitteesBetweenSlots_of_active_of_pq` covers the epoch.
  - The theorem reads `RingWindow`, `CommitteeWindowsFit`, the ring of mixes, `0 < SLOT_DURATION_MS`, the run from genesis, the anchor store and slot, the honest starts, `AnchorParentAbsent`, `HonestStoreEpochsBounded` and `AnchorRegistryRoom`, all premises that the headline already takes.

### `CheckpointStakeCeiling` follows from the run from PQ

`CheckpointStakeCeiling.of_run_of_pq` (`FastConfirmation/StakeCeilingPq.lean`) proves the premise `ceiling` of the PQ headline from the run (leaf L7).
The headline and its two corollaries no longer take `ceiling`, and their conclusions are unchanged.

```text
old: (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
new: (stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
       preset.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17)
```

`_pq_mainnet` and `_pq_minimal` take neither: `checkpointStakeFits_mainnet` and `checkpointStakeFits_minimal` prove `stakeFits`.

The proof has three steps:
- Each honest checkpoint state follows from genesis by a run (`Execution.run_to_checkpointState`).
- From PQ `getActiveValidatorIndices` lists the selected validators of a state at an epoch: the members of its attesting set, core and orbit together.
  Registry-active validators outside the selected set still count in `getTotalActiveStake`, but not in `ActiveStakeAtMost`.
  A run from before PQ keeps each set within `CORE_SIZE` and `ORBIT_SIZE` (`Run.attestingSetsSized_of_lt`).
  So the checkpoint ceiling counts at most `CORE_SIZE + ORBIT_SIZE` selected validators, the current core plus the orbit, which is 8,192 on mainnet and minimal (`card_getActiveValidatorIndices_le_of_sized`).
- `ActiveStakeAtMost` sums `balanceAt`, the effective balance.
  A run from genesis keeps each effective balance at most `capMaxAt`, which is `MAX_EFFECTIVE_BALANCE_PQ` from PQ (`Run.effectiveBalance_capped`).
  It reads `caps : CapOrder preset`, which the headline already takes.

On mainnet and minimal the bound is `(6,144 + 2,048) · 8,192` ETH, that is `6.7108864 · 10^16` Gwei, below `2 * 10^17`.
The SSZ limit of a set does not give the ceiling: two lists of `ATTESTING_SET_LIMIT` = `2^14` members at 8,192 ETH hold about `2.68 · 10^17` Gwei.

`stakeFits` is a fact of the preset and the configuration, not an assumption on the run.
When `(CORE_SIZE + ORBIT_SIZE) * MAX_EFFECTIVE_BALANCE_PQ` exceeds `2 * 10^17` Gwei, the set sizes give no ceiling of `2 * 10^17`.
So the theorem at every preset keeps `stakeFits` as a premise.
Before PQ nothing changes: `CheckpointStakeCeiling.of_depositBudget` still gives the ceiling, and `Execution.confirmedWalk_end_on_honest_heads` keeps `ceiling`.

### `CheckpointHeadWeightCeiling` follows from the stake ceiling from PQ

From PQ, the equivocator arm of `HeadWeightAtMost` requires core membership: the validator must be a voter of fork choice of the state, as PQ `is_head_weak` requires.
The predicate is a conservative cap, not the exact list that the test counts: a known equivocator in the orbit but outside the core still satisfies the unchanged active arm.
Then `CheckpointHeadWeightCeiling.of_stakeCeiling` (`FastConfirmation/HonestHeads.lean`) derives the premise from `ceiling`, so the PQ headline and its two corollaries no longer take `supply`.
Their conclusions are unchanged. The headline proof builds `ceiling` from the run with `CheckpointStakeCeiling.of_run_of_pq` (leaf L7, [entry](#checkpointstakeceiling-follows-from-the-run-from-pq)) and passes it to `of_stakeCeiling`.

- **Statement change:** `Store.HeadWeightAtMost` (`ForkChoice/HeadTotality.lean`).
  - Old: `∀ T, (∀ v ∈ T, v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ∨ v ∈ store.equivocatingIndices) → stake (balanceAt state) T ≤ cap`.
  - New: the equivocator arm is `v ∈ store.equivocatingIndices ∧ ∀ pq : .pq ≤ fork, ∃ voters, getForkChoiceIndices state pq = .ok voters ∧ v ∈ voters`; the active arm and the conclusion are unchanged.
  - Before PQ the new conjunct is vacuous, so the predicate is equivalent to the old one.
  - Why: PQ `is_head_weak` at f7dcb5cba (pq/fork-choice.md:401–409) adds an equivocator's effective balance only `if index in store.equivocating_indices and index in voters`, with `voters = get_fork_choice_indices(justified_state)`.
    The old arm bounded a sum that the spec never computes, and no premise bounds it from PQ.
    From PQ, slashing validation does not require the signers to be current core voters: `onAttesterSlashing` requires slashable data and two valid indexed attestations, with indices nonempty and strictly increasing, one `XMSS_SIGNATURE_SIZE`-byte signature per index, each verifying under that index's registered XMSS key.
    So it can make any registered validator a known equivocator.
    On mainnet, 24,415 validators at `MAX_EFFECTIVE_BALANCE_PQ` (8,192 ETH) weigh about 2.00008·10^17 Gwei, above the cap of `2 * 10 ^ 17`; only the supply of ether, which the model does not bound, rules that out.
    That is a counterexample in principle, not a checked one.
- **Readers whose statement changes:** each reader takes the predicate or `CheckpointHeadWeightCeiling` as a premise, with the same text and, from PQ, a weaker meaning.
  They are `CheckpointHeadWeightCeiling`, `Store.getWeight_exists_of_gloas`, `Store.getHead_exists_of_gloas`, `forkChoiceResponse_exists_ok_of_gloas`, `Execution.honestHeadsExist_or_evidence_of_gloas`, and the readers of `supply` in HonestHeads, HistoricalCoverage, ConfirmedCalls and ConfirmedCallStep.
  `Store.headWeightAtMost_of_effectiveBalanceSum_le` keeps its proof.
  `Execution.confirmedWalk_end_on_honest_heads_pq`, `…_pq_mainnet` and `…_pq_minimal` drop `supply`.
  The theorem before Gloas, `Execution.confirmedWalk_end_on_honest_heads`, keeps its statement.
- **The executable already applies the filter.** From PQ, `Store.isHeadWeak` (`ForkChoice/Head.lean`) adds an equivocator only when `voters.all (·.contains validator)`, with `voters` read by `getForkChoiceIndices`.
  So no executable change is needed.
  The private `isHeadWeak_exists` proves the narrowed arm from that filter.
- **The proof.** From PQ, `getForkChoiceIndices` returns the current core, a part of the current attesting set, so each voter is in `getActiveValidatorIndices state (getCurrentEpoch state)`.
  So both arms of a set that the predicate admits are active.
  `Store.headWeightAtMost_of_activeStake_le` gives the predicate from the active stake by `stake_mono`, and `CheckpointStakeCeiling` bounds that stake at the justified checkpoint.

### `QuorumDriftWithin` has a producer from PQ

**Status: leaf L11, the assembly (pq-orbit-swarm task 165); cross-family review pending.**
**The PQ support rule is the current one: `pq-orbit` c9f305954's, the same at `21ca930a0`, ported by pq-orbit-swarm task 311 in `work/fradamt/pq-ring` d185be9db.**
The drift producer reads no support computation; the headline's other readers do, and read the ported rule.
The merge of d185be9db builds with no statement change in this entry's files, so the PQ headline covers the current `pq-orbit` support rule.

`Execution.quorumDriftWithin_of_pq` (`FastConfirmation/QuorumDrift.lean`) gives `QuorumDriftWithin` from PQ, and the PQ headline no longer takes `drift`:

```text
old: theorem Execution.confirmedWalk_end_on_honest_heads_pq … (pq : .pq ≤ fork)
       (drift : QuorumDriftWithin (e := e) horizon limit) (pre …) …
new: theorem Execution.confirmedWalk_end_on_honest_heads_pq … (pq : .pq ≤ fork)
       (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
       (delays : config.UpgradeDelayFits) (pre …) …
     the same in …_pq_mainnet and …_pq_minimal, which take `upgraded` and discharge `delays`
```

The `_of_windowsRead` forms of the three headlines, which keep `windowsRead` and `counts` (leaves L3 and L4), change the same way.

The mainnet and minimal configurations set `PQ_FORK_EPOCH` to `FAR_FUTURE_EPOCH` (`Config.lean`), so no anchor satisfies `upgraded` and `…_pq_mainnet` and `…_pq_minimal` are vacuous there, as they were before.

`quorumDrift_le_quorumReserve_of_pq` (`FastConfirmation/QuorumDriftBound.lean`) is the per-call bound, with the core's balance as the total.
In the call's epoch the counting state reads the call's core and its effective balances, so the totals and stakes agree.
In the next epoch it reads these pieces:
- the core-entry step, `Run.coreTotal_le_coreJoining_add_rises` (leaf L11(d)), for the rise of the total to the next core;
- `effectiveRise_le_pq` with `keys` the next core and the reserve's own factors `orbitScaleAt` and `attesterScaleAt`, whose crossings, credits and transfers are then the reserve's terms;
- `effectiveFall_le_of_scales` with the factor `⌈C / K⌉` for the previous orbit's members and `0` for every other validator, which for a voter of the current core is at most `orbitScaleAt`;
- the facts of a run from PQ: no merge gain or loss, every effective balance within its own cap, and the ledger's attester rewards within `base i * attesterScaleAt state i`.

**The anchor premise is strict, where the ruled default was non-strict.**

```text
old (ruled default): (upgraded : config.PQ_FORK_EPOCH ≤ getCurrentEpoch anchorState)
new:                 (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
```

A call reads its store's current target, and the anchor store's target is the anchor's own epoch, so targets reach the anchor's epoch.
So the non-strict premise leaves calls whose target is `PQ_FORK_EPOCH`, whose boundary is the upgrade slot.
There the upgrade's merge can raise a stored cap, and the hysteresis band fails.
Take a mainnet validator at 2,048 ETH effective, with 2,049.25 ETH and one Gwei of balance.
If its cap rises from 2,048 ETH to 8,192 ETH, its balance is above the upward band.
Its effective balance rises by 1 ETH, to 2,049 ETH; at the old cap it stays at 2,048 ETH.
The control `review/pq-b002-upgrade-band/UpgradeCapBandControl.lean` checks both updates, with the cap passed in by hand, not on a reached upgrade.
The state-level control `CapCrossingControl.lean` beside it elaborates on this tree after its port in this PR, and `raised_hysteresis_fails` still holds: on a constructed minimal Heze state, not a run from genesis, a cap raised from 2048 to 8192 ETH at the upgrade breaks `Hysteresis`.
**The strict premise is needed by this proof route, which reads the band; the non-strict premise is not shown false.**
The control breaks `Hysteresis` at the upgrade slot, not `QuorumDriftWithin`: the reserve's `crossing` reads the actual balance and charges such a seat at least 1.25 ETH and one Gwei.
Caps do not fall from PQ, and no other witness against the non-strict form is known.
Lifting it to the non-strict form is open.
The strict premise gives every target an epoch after the PQ fork epoch (`anchorEpoch_le_target`), which the run builders of leaf L11(c) need.
It excludes anchors in `PQ_FORK_EPOCH` itself, the coverage restriction already ruled acceptable.
`delays` is the premise of `Run.pendingConsolidation_invariant` from PQ, which both effective-balance bounds read.

Before the producer, the gap read as follows.
The PQ headline took `QuorumDriftWithin (e := e) horizon limit` as a premise, and so do `callInvariant_of_run` and `confirmedRoot_covers` from PQ (`pqDrift`).
Its pre-PQ producer, `Execution.quorumDriftWithin` (`FastConfirmation/QuorumDrift.lean`), takes `fork < .pq`.
[The reserve now reads the PQ cap, `coreJoining` and the orbit scale](#the-pq-quorum-reserve-reads-the-pq-cap-the-next-core-and-the-orbit-scale), and its mainnet values stay below the vote margin.
A producer from PQ (the rest of leaf L11) needed these:
- a PQ form of `effectiveRise_le` (`Proofs/Transition/EffectiveRise.lean`): **proved as `effectiveRise_le_pq` (leaf L11a)**, described below;
- a per-validator orbit scale in `effectiveFall_le`: **proved as `effectiveFall_le_of_scales` (leaf L11b)**, described below;
- PQ forms of the next-epoch activity and registry reads (`activeKept_of_chainSteps_of_beforePq`, `Run.registryLifecycle`), now proved (leaf L11(c), [pq-orbit-swarm#302](https://github.com/ethlabs-org/pq-orbit-swarm/issues/302), `Proofs/Transition/ActiveKeptPq.lean`).
  `activeKept_of_chainSteps` drops `beforePq`.
  On a chain satisfying Heze-window eligibility at its start (automatic for a reached start), activity up to the start's fixed epoch is kept, or ended by an exit at `PQ_FORK_EPOCH`, and no validator becomes active there.
  Exact activity fails across the upgrade, since it can lower an unregistered exit later than `PQ_FORK_EPOCH` to `PQ_FORK_EPOCH` (`upgradePqValidator_lowers_exit`).
  `Run.registryLifecycle_of_genesis` keeps each assigned epoch, or lowers it to `PQ_FORK_EPOCH` only on a run that crosses the upgrade.
  Both take the Heze-window `RegisteredValidatorsEligible` from `Run.registeredEligible` (`Run.activeKeptTo_of_genesis`).
  Inside one fork, `activeKept_of_chainSteps_of_fork_eq` and `Run.registryLifecycle_of_fork_eq` need no fork guard; these are the forms the drift bound's single-fork runs can use, though `QuorumDriftBound.lean` still calls the pre-PQ lemmas;
- a core-entry step: from PQ the counting total at the next epoch is at most the call's total, plus `coreJoining`, plus the rises over core(E+1): proved as `Run.coreTotal_le_coreJoining_add_rises` (leaf L11(d)).

**L11a: `effectiveRise_le_pq` bounds the rise at every fork from Altair.**
It is `effectiveRise_le` without `early : R.fork < .pq`.
`effectiveRise_le` keeps its statement, as the corollary with every position in `keys`, both factors 1 and Electra's cap.
The new premises are `lookahead` and `delays`, read only from PQ.
The premises `orbit` and `attesters` bound the factors on the successful reads of `getAttestingSet` at the call's state.
The run from genesis gives every other fact.
From PQ the statement changes in these places, and before PQ each reads as before:
- The sum runs over `keys`.
  On a successful read, `C ≤ scale i * K` for each key in the previous epoch's orbit, so L11d can pass `orbitScaleAt` and the cores.
- The flag credit is `base i * max 1 (scale i) * 56 / 64`.
  The factor is that of the epoch of the flags, the previous epoch, whose orbit `scaleOrbitDeltas` scales.
  The weights are the fork's, and the credit has no `P / N` term: the flag denominator is the previous set's balance, which holds every participant.
- The proposer credit reads `base i * max 1 (attesterScale i)`.
  `attesterScale` bounds the factor of every orbit attester of the previous and current epochs, as `getAttesterBaseReward` scales it at the target epoch.
- The base reward reads `getBaseRewardTotal`, the total that the epoch's rewards read: from PQ all active stake.
  The reserve's base reads the same total, so the producer compares terms of one base.
- The cap is the fork's own, `capMaxAt` (`MAX_EFFECTIVE_BALANCE_PQ` from PQ), as in the reserve.
  A per-validator cap read at the call's state, `capBoundAt`, does not bound the rise.
  A validator with execution credentials can switch to compounding on the other branch.
  Its cap then reads 2,048 ETH against a bound of 32 ETH before the switch, and a pending top-up can lift it above 32 ETH.

The mainnet per-validator flag credit per epoch, at 34,000,000 ETH of active stake, is below; the proposer credit and the other transfers of the gain come on top.
The base reward per increment is then 347 Gwei.
The orbit factor is a scenario input, not a consequence of the stake: 1,062,500 eligible 32 ETH validators less a full core of 6,144 leave `C = 1,056,356` candidates, and `K = 2,048` gives ⌈C / K⌉ = 516.
The orbit column holds for a validator drawn into the orbit, not for a candidate's expected reward.

| Effective balance | Core member (factor 1) | Orbit member (factor 516) |
|---|---:|---:|
| 2,048 ETH | 621,824 Gwei | 320,861,184 Gwei (0.32 ETH) |
| 8,192 ETH | 2,487,296 Gwei | 1,283,444,736 Gwei (1.28 ETH) |

The fall side has its per-validator orbit scale (leaf L11(b)).
`effectiveFall_le_of_scales` (`Proofs/Transition/EffectiveFall.lean`) takes `scale : ValidatorIndex → ℕ` in place of one factor, and from PQ charges voter `i` the base penalty `base i * max 1 (scale i)`.
Its orbit premise reads, for each member `i` of the previous epoch's orbit at the call's state, `C ≤ max 1 (scale i) * K`, with `C` the orbit's candidate count and `K` its size.
It takes no other new premise.
`effectiveFall_le` keeps its statement and is the constant case, `scale := fun _ => scale`.
A caller may pass `⌈C / K⌉` for that orbit's members and 0 for everyone else, so a voter outside the orbit is charged its unscaled base penalty, not the orbit's factor.
`orbitScaleAt` is 1 for orbit members outside both cores, so the assembly does not pass it as `scale`.
`quorumDrift_le_quorumReserve_of_pq` (`QuorumDriftBound.lean`) passes `⌈C / K⌉` on the previous orbit's members and 0 elsewhere.
For each voter `i` of core(E) it shows `max 1 (scale i) ≤ orbitScaleAt pulled i`, from the reads of the previous, current and next sets at the call's state.
A larger factor only enlarges the fall (`fall_mono`, private), so the inequality suffices; the raw `scale i` is 0 off the orbit, where `orbitScaleAt` is 1.

**L11(d): the core-entry step is proved** ([pq-orbit-swarm#303](https://github.com/ethlabs-org/pq-orbit-swarm/issues/303)).
`Run.coreTotal_le_coreJoining_add_rises` (`Consensus/Proofs/CoreEntryStep.lean`) takes the call's state `pulled` and a counting state of the next epoch, both reached by runs from one state of the call's epoch, which genesis reaches.
It gives `total ≤ pulledTotal + coreJoining pulled + ∑ v ∈ coreSetAt pulled pq (E + 1), (balanceAt state v - balanceAt pulled v)`.
Both states read the next core that the shared state holds (`Run.sharedNextCore_eq`).
With effective balances within the PQ cap and `ATTESTING_SET_LIMIT · MAX_EFFECTIVE_BALANCE_PQ < 2^64`, the call's state reads the next core's total, which `coreJoining` reads.
`coreJoining` is the positive net change of the two core totals at the call's prices, not the gross stake admitted: an entrant of 64 ETH in place of a 32 ETH member adds 32 ETH to it, not 64 ETH.
The bound needs only that net change, so it reads no entry budget (`updateCore_budget`, `admitEntrants_budget`) and no carry over a window.
The leak and the opening carry decide which core the update stores; the bound reads the core already stored at the call's state.
`sum_nextCore_le_upcoming` bounds the rises of the next core by the rises of the positions active in the next epoch.
That sum is the target of L11(a)'s PQ form, `effectiveRise_le_pq`, above, with every position in `keys`; `effectiveRise_le` itself still requires `R.fork < .pq`.
This step proves neither the base-reward bridge nor the orbit-scale bridge; the producer's assembly closes both, as the paragraphs above say.
The statements are new, and no earlier statement changes.

The run builders in `QuorumDrift.lean` hold from PQ (leaf L11c) when the target's epoch is after the PQ fork epoch.
An upgrade is due only at the epoch of the next fork, so a slot step into PQ ends at the first slot of `PQ_FORK_EPOCH`.
Past that epoch no boundary step crosses into PQ, and `hysteresis_of_run_slot` needs no unraised caps.
**The builders' guard is per target: `config.PQ_FORK_EPOCH < target.epoch`, strict.**
At target epoch `PQ_FORK_EPOCH` the boundary is the upgrade slot.
The upgrade's merge can raise a stored cap above `MAX_EFFECTIVE_BALANCE_ELECTRA` (`capRaised`).
So `hysteresis_of_run_slot` needs unraised caps there, and the bands that the drift bound reads can fail.
The assembly discharges the per-target guard with the strict premise below, since targets reach the anchor's epoch.
The two proposals were:
- `config.PQ_FORK_EPOCH ≤ getCurrentEpoch anchorState`, non-strict, if every target the producer reads is at or after the first call's epoch.
  The headline's `anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot firstSlot` then gives `PQ_FORK_EPOCH ≤ anchor epoch < target.epoch`, so anchors in the upgrade epoch stay covered.
  The leaf checks that chain of inequalities.
- `config.PQ_FORK_EPOCH < getCurrentEpoch anchorState`, strict, only if the targets can reach back to the anchor's own epoch.
  That is a coverage restriction of one epoch of anchors, those in `PQ_FORK_EPOCH` itself (ruled acceptable).

What would lift either premise: an unraised-cap fact for the upgrade slot, derived from the merge rule (`mergeConsolidationRegistrations`), or a proof that a raised cap never matters to the quorum's drift.

The law keeps its two-branch shape: the call's state and the counting state follow one state at the start of the target's epoch, by different slot and block paths.
Branches that part earlier are outside `quorumReserve`; `pinReserve` charges them from Electra to before Gloas, and from PQ within depth 4 under [named premises](#the-pq-pin-has-a-core-term-and-an-assembly-from-three-named-premises).

### The PQ pin has a core term and an assembly from three named premises

**Status: stage 1 of leaf L8, depth 4 or less; cross-family review pending.**
The leaf is [pq-orbit-swarm#181](https://github.com/ethlabs-org/pq-orbit-swarm/issues/181), L8(iv) of the plan.

From PQ only the core votes, and each branch rewrites the core at every epoch boundary.
Before this change `pinReserve` had no term for that.
One `update_core` on the counted branch can admit 8,192 + 512 ETH of entrants outside the call's voters, and no term charged them.
Now the reserve has a core term from PQ, and `justifiedPinned_of_pq_setting` (`FastConfirmation/PinJustifiedPq.lean`) derives the pin from three named premises.
The PQ headline and its two corollaries take the ledger and balance premises and prove the exit premise.

#### Statement changes

```text
pinReserve config state ancestor finalizedState
old: (pinTerms config state ancestor finalizedState).total
new: (pinTerms config state ancestor finalizedState).total + pinCoreReserve config state finalizedState

Execution.confirmedWalk_end_on_honest_heads_pq (and _mainnet, _minimal)
old: (pinned : JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit)
     … : (conclusion before Gloas) ∨ LegacyKeyCollision pre.legacyKeys
new: (ledger : PinCoreLedgerLaw (fork := fork) config .bls g)
     (balance : PinBalanceDriftWithin (e := e) g limit)
     … : (conclusion before Gloas) ∨ PinCoreSlashed (e := e) g limit ∨ LegacyKeyCollision pre.legacyKeys

pin_finRead (FastConfirmation/PinJustified.lean)
old: private
new: public, same statement
```

- **Before PQ nothing changes.**
  `pinCoreReserve` is `0` before PQ (`pinCoreReserve_of_lt_pq`), so `pinReserve` is the old sum there (`pinReserve_of_lt_pq`).
  `PinDrift.le_pinReserve`, `quorumReserve_le_pinReserve` and the private `voterStake_le_deepReserve` keep their statements; only their proofs read the new lemmas.
  The theorem before Gloas keeps its statement word for word.
- **Why the conclusion gains `PinCoreSlashed`.**
  The ledger's departures include slashed core members, whose stake refills the entry budget on both branches.
  Slashed core stake is accountable evidence, not honest drift, so it is an alternative of the conclusion and not a reserve term.
- **`JustifiedPinned` itself is unchanged.**
  The alternative sits beside it: `justifiedPinned_of_pq_setting` concludes `(JustifiedPinned … ∨ PinCoreSlashed …) ∨ LegacyKeyCollision …`.
  This keeps the 21 statements that consume `JustifiedPinned` in the call invariant, so the pre-PQ proofs need no `.inl`.
  `PinCoreSlashed` is one existential over all calls and receivers by the limit.
  So the theorem is weaker than one with the alternative inside each instance of `JustifiedPinned`: a slashing anywhere near an honest store's state voids every call's guarantee.
  Moving the alternative into `JustifiedPinned` would restore the per-call form and change those 21 statements.

#### The core term

`pinCoreReserve` reads the call's pulled-up head state `P` and the state `fin` of its target's finalized checkpoint.
The depth is `d = epoch(P) + 2 - epoch(fin)`, the depth that `pinTerms` already reads.

```text
d ≤ 4:                 pinCoreCharge(d, cohort) + pinTurnover(P)
                       pinCoreCharge(d, cohort) = 5 * (o + d * c) + 7 * (envelope(d) + cohort)
4 < d ≤ pinDeepLimit:  pinDeepCoreCharge(d, cohort) + pinTurnover(P)
else:                  3 * stake(P's current core)
```

- `o` is `MAX_EFFECTIVE_BALANCE_PQ`, the cap on the opening bank (`runCoreOpeningWithin_of_run`).
- `c` is `pinCoreChurn`, equal to L9's `coreEntryChurnCap` (`pinCoreChurn_eq_coreEntryChurnCap`).
- `envelope(d)` is `pinExitEnvelope`, equal from PQ to `exitReserveBoundWithin` at the largest PQ total `(CORE_SIZE + ORBIT_SIZE) * MAX_EFFECTIVE_BALANCE_PQ` (`pinExitEnvelope_eq_exitReserveBoundWithin`).
- `cohort` is `pinCohort`: the caps of the validators of `P` whose exit lies in `(epoch(fin), epoch(P) + 1]`.
  It is a read of the state with no bound on the number of members: an ejection books at 16 ETH and a consolidation source at any weight.
  It covers every validator exiting in that window, not only core members of the split, because `P` cannot read the other branch's cores.
- `pinTurnover` is `3 * |previous \ current| + 2 * |current \ next| + |next \ current|` of `P`'s cores, at `P`'s effective balances.
- Past depth 4 and up to `pinDeepLimit` (5 on mainnet and minimal), the [deep charge](#past-depth-4-the-pq-pin-covers-depth-5-under-the-open-deep-balance-premise) applies.
  Past that the reserve is three times the call's core, which holds every voter set, so no call meets its count ([coverage gap](#open-the-pq-pin-confirms-nothing-past-depth-5)).

#### Two deviations from the ruled term

**Status: revised after the GPT cross-family review of `d4477ec16` (rulings r181b on #181).**
The ruled term was `6 * (o + d * c) + 3 * envelope(d) + 3 * cohort`.
It does not follow from the premise shapes that the rulings give, for two reasons.

**Seven times the departures suffices after charging turnover.**
Per index, the pin's drift at one weight `ω` is

```text
Ψ = ω(cur_C \ cur_P) + 2 * ω(cur_P \ cur_C) + 3 * ω((prev_C \ cur_C) \ cur_P)
```

where `cur_P` is the call's core, and `cur_C` and `prev_C` are the counted state's current and previous cores (`PinPq.quorum_le_turnover`).
Write `K` for the split's next core, `b = o + d * c`, and `U_X` for branch `X`'s departures.
Within depth 4 the call is two epochs after the split at most.
When it is two epochs after, its previous core is `K`, so `pinTurnover` already pays `3 * ω(K \ cur_P)`.
The three regions of `Ψ` then charge disjointly (`pinMembership`):

```text
cur_C \ cur_P             → K \ cur_P (turnover), or admitted on B
cur_P \ cur_C             → admitted on A, or removed on B
prev_C \ cur_C \ cur_P    → K \ cur_P (turnover), or admitted and removed on B
```

So `Ψ ≤ turnover + ω(adm_B) + 2 * ω(adm_A) + 2 * ω(rem_B)` (`PinPq.turnover_le_ledgers`), with no term for the call's removals.
The premises bound `adm_X` and `disp_X` each by `b + U_X`, and `rem_B ≤ disp_B + U_B ≤ b + 2 * U_B`.
So `Ψ ≤ turnover + 5 * b + 2 * U_A + 5 * U_B ≤ turnover + 5 * b + 7 * (envelope + cohort)`.
It also covers the case where only the counted branch moves.
This is a bound, not a claim that 5 or 7 is the least coefficient.

Sets that meet every premise reach `6 * (o + d * c) + 9 * U` for raw `Ψ` *before* the turnover term, under the relaxed set ledger that charges the call's removals too.
It is an arithmetic separation, not a reachable run:

| Set | Stake | Cost each | Cost |
|---|---:|---:|---:|
| A admits voters that B lacks | `β_A` | 2 | `2 * β_A` |
| A displaces members that B keeps | `β_A` | 1 | `β_A` |
| B admits members that A lacks | `β_B` | 1 | `β_B` |
| B displaces the call's voters | `β_B` | 2 | `2 * β_B` |
| Both lose departures still in `prev_C` | `U` | 3 | `3 * U` |

Here `β_X = o + d * c + U` on each branch, since the departures fund both branches' admissions.
It refutes the ruled three times on raw `Ψ`, but it says nothing about the coefficient once the turnover pays for `K \ cur_P`.
Whether three times suffices after charging turnover is open.

**The call's own turnover was not charged, and entry churn cannot bound it.**
A receiver counts the previous core's unslashed voters (`quorumVoters`), and the core of an epoch up to `epoch(split) + 1` was written before the split.
Take the receiver counting in the call's own state.
The members of the previous core that the current core lacks then cost three times their stake.
`pinTurnover` reads them exactly at `P`: `3 * |previous \ current| + 2 * |current \ next| + |next \ current|` of `P`'s cores.
No law bounds it through the core update's entry churn.
`updateCore` removes every member that is no longer a candidate, and adds its whole input balance to the opening bank and to the entry churn (`Consensus/AttestingSets.lean`, lines 193 to 209).
So even with the split at `P`, at no distance, the previous and current cores can differ by any departures.
Two labelled scenarios, not a typical value:
- unchanged cores read 0;
- one swap of equal weight, 512 ETH leaving from the previous core to the current one with the next core equal to the current, reads `3 * 512 = 1,536` ETH, 0.0312% of the 4.92M ETH margin.

#### Mainnet numbers

An ETH is `10 ^ 9` Gwei.
The margin is `(3p - 2) * C0`, where `C0` is the core's stake and `p` the voters' share.
At `p = 0.8` and today's 12.3M ETH of credentials it is 4,920,000 ETH.

| Depth 4, before `pinTurnover` | This term | % of margin | Ruled term | % of margin |
|---|---:|---:|---:|---:|
| empty cohort | 251,904 ETH | 5.12% | 147,456 ETH | 3.00% |
| 32 × 2,048 ETH cohort | 710,656 ETH | 14.44% | 344,064 ETH | 6.99% |
| 32 × 8,192 ETH cohort | 2,086,912 ETH | 42.42% | 933,888 ETH | 18.98% |

`pinCoreChurn_mainnet` (512 ETH), `pinExitEnvelope_mainnet_four` (28,672 ETH), `pinCoreCharge_mainnet_four` and `pinCoreCharge_mainnet_control` check the first two rows of this term by `decide`.
`pinCoreCharge_mainnet_control_lt_margin` checks that the control row is below the 4.92M ETH margin.
The cohort rows are illustrations, not maxima: an adversarial cohort can make the charge exceed any margin.
No live PQ core exists, so no mainnet cohort or turnover was read; today's near-exit validators are few.

**The reserve keeps the envelope.**
`pinExitEnvelopeLaw_of_run` shows the cohort alone covers `PinDeparted` at depth at most four.
It adds the nonnegative queue envelope to recover the stated law without changing the reserve or the figures above.

**Where the theorem confirms nothing.**
Below the depth guard a call meets its count only if `C0 > charge / 0.4` at 80% participation.
At depth 4 that is 629,760 ETH with an empty cohort, 1,776,640 ETH with the 32 × 2,048 cohort and 5,217,280 ETH with the 32 × 8,192 cohort, plus `pinTurnover / 0.4`.
The depth-0 part is `5 * 8,192 + 7 * 16,384 = 155,648` ETH, the opening and the two overshoots, and it does not shrink with a smaller core.
So for the stress core of 6,144 × 32 ETH, a margin of 78,643.2 ETH, the theorem confirms nothing at any depth (`pinCoreCharge_mainnet_stress`).
That is sound: such a call never meets its count.

#### The assembly

`justifiedPinned_of_pq_setting` takes the split state `S` that `setting_runs_of_call` gives, with runs `S → P` and `S → C` for each counted state `C`.
Past depth 4 it closes by the deep reserve.
Within depth 4 the call is at most two epochs after `S` and the receiver at most three, so six cases of epochs remain (`pinMembership`).
A core of an epoch up to `epoch(S) + 1` is read only at states of epoch at most `epoch(S) + 2`, before the ring overwrites its slot.
There it is `S`'s own read, by `Run.getAttestingSet_kept`, the lemma under `Run.sharedNextCore_eq`.
`sharedNextCore_eq` needs both reads to succeed; the kept lemma does not.
A later core is a branch's, and its ledger accounts for it.
Each set is priced at `pinPrice`: the effective balance at `S`, or at least the cap at `P` for a member of the cohort.
So a consolidation that raises an exiting member after the split costs nothing more.

#### The ledger and balance premises remain open

- **`PinCoreLedgerLaw` (L8(i), [#190](https://github.com/ethlabs-org/pq-orbit-swarm/issues/190)).**
  Restated at the prices of each update's input and proved from the run ([entry](#pincoreledgerlaw-holds-at-update-input-prices-and-the-balance-premise-carries-the-ledger-bridge)).
  The PQ headline no longer takes it.
- **`PinExitEnvelopeLaw` (L8(iii), [#192](https://github.com/ethlabs-org/pq-orbit-swarm/issues/192)).**
  A branch's unslashed departures are within `envelope(d) + pinCohort`.
  `pinExitEnvelopeLaw_of_run` proves the law using activity fixed at the split, with no inherited-queue premise.
- **`PinBalanceDriftWithin` (the balance side).**
  Since [#270](https://github.com/ethlabs-org/pq-orbit-swarm/issues/270) it also pays the ledger bridge `pinLedgerBridge` ([entry](#pincoreledgerlaw-holds-at-update-input-prices-and-the-balance-premise-carries-the-ledger-bridge)).
  Moving the pin's sets from `S`'s prices to the effective balances of `P` and `C` costs at most the call's allowance `pinCallAllowance` ([entry](#from-pq-the-pins-allowance-is-one-quorum-reserve-per-epoch-end-and-bridgefits-names-the-bridges-fit)).
  It also moves the call's turnover from `S`'s prices to `P`'s.
  It covers every pair of branches, including those that part before the target's epoch.
  To discharge it, a proof needs reserves charged over every epoch between the parting point and the target's epoch.
  `PinDriftBound` proves the analogue only from Electra to before Gloas.
  `QuorumDriftWithin` does not discharge it, even for pairs that share the start of the target's epoch, and halving it does not help.
  It gives `3 * (ω_P(V) - ω_C(V)) ≤ 2 * (T_P - T_C) + quorumReserve`, and the pin needs `(T_C - T_P) + 3 * (ω_P(V) - ω_C(V))` bounded.
  Substituting leaves `(T_P - T_C) + quorumReserve`: a fall of the core's total between `P` and `C`, which it does not bound.
  Halved, it bounds the voters' fall at weight 3/2, half the weight the pin needs.
  Its prices are also the call's, not the split's.
  So the premise stays OPEN, and the producer route is L11 ([#165](https://github.com/ethlabs-org/pq-orbit-swarm/issues/165)): its PQ balance laws, extended to branches that part before the target's epoch and to a fall bound of the core's total.

#### The slashed-core alternative

`PinCoreSlashed (e := e) g limit` says: from PQ, a state that an honest store reads by the limit has a slashed member of its cores or of the cores of a split state within three epochs before it.
The state is a call's pulled-up head state or a state that a store counts in.
It covers core stake slashed after the split on either branch.
It also covers members of `S`'s cores slashed between their core's write and `S`, the ruled fallback for slashing before the split.
The ledger needs that fallback: such a member departs at the first update after `S` on both branches, and its stake funds both branches' admissions.
Honest validators are not slashed in counted states (`HonestCountedStatesUnslashed`), so the slashed validator is not one of the call's voters there.

### Past depth 4, the PQ pin covers depth 5 under the open deep balance premise

**Status: statement changes and new proofs (pq-orbit-swarm task 198, stage 1); cross-family review pending.**
The d ≤ 4 path keeps every statement: `PinCoreLedgerLaw`, `PinExitEnvelopeLaw`, `PinBalanceDriftWithin`, `PinCoreSlashed`, `pinCallAllowance` and `pinCoreCharge`.
From depth 5 up to `pinDeepLimit` the pin has its own laws, charge and allowance.
`pinDeepLimit` is `min pinDeepGuard (MAX_SEED_LOOKAHEAD + 1)`; `pinDeepGuard` is 5, and the limit is 5 on mainnet and minimal.
Raising the depth is more than one line: stage 2 also drops the seed bound of `pinDeepLimit`, replaces the zero-envelope step in the assembly (`pinPostEnvelope d = 0`, false from depth 6, where the envelope is one epoch and two overshoots, 19,456 ETH on mainnet) with the post-split queue bound, and decides the coefficients at each new depth.

**Two finite separators show why the d ≤ 4 laws stop at 4.**
Both are kernel-checked by `decide` in `FastConfirmation/PinDeepCoefficients.lean`; they separate the set laws, and neither is a run from genesis.
- **Membership** (`separator1_landed_fails`, `separator1_deep_holds`): split in epoch `c` with next core `K = {0, 2}`.
  The call's branch A writes `{1, 2}` from `c + 2` on; the counted branch B keeps `{0, 2}`; both states are at `c + 3`.
  Then `0` is in B's current core and not A's, and the landed first conclusion of `pinMembership` has no set for it: B admitted nothing, and A's previous, current and next cores are equal.
  At depth 4 A's previous core was `K` itself, and the call's turnover paid for `0`.
- **Credit support** (`separator2_landed_fails`, `separator2_deep_holds`): `3` is in no core of the split and none of the counted state at `c + 4`.
  B admitted it to the core of `c + 2`, and it was slashed before the update at the end of `c + 1`, which credits it.
  `PinCreditsClassified` puts a credit in `departed`, which needs it unslashed, or in `slashedOut`, which needs it in a core of one of the branch's two ends, so it has no place for `3`.

**The deep laws handle both.**
- The call's branch also pays its removals once: `pinMembership_deep` (call three or more epochs after the split) and `PinPq.turnover_le_ledgers_deep`.
  The charge per validator is `admB + 2·admA + 2·remB + remA` and the call's turnover; `PinDeep.regions_deep` checks it on every membership, and `member5_all` and `memberSame5_all` check exactly the three conclusions of `pinMembership_deep` on every core pattern of one validator at depth 5, with the counted state one epoch after the call or in its epoch.
- Credits take their support from the states of the run: `PinRunHeld`, `PinRunDeparted`, `PinRunCreditsClassified` and `PinRunBranchLedger` (new).
  Each update's read core is the next core of the run's state at that update.
- `PinRunLedgerLaw` (new) holds at every depth with no depth premise: `pinRunLedgerLaw_of_genesis` (`PinCoreLedger.lean`).
- `PinRunExitLaw` (new) bounds run-supported departures by `pinPostEnvelope d + pinCohort`: `pinRunExitLaw_of_run` (`CoreExitEnvelope.lean`).
  Up to `pinDeepLimit`, an exit by the counted state is at most `MAX_SEED_LOOKAHEAD` epochs after the split, so the split fixes it and it persists on the call's branch, in the cohort.
  `pinPostEnvelope d` is 0 up to depth 5.

**Statement changes.**

```text
pinCoreReserve, from PQ:
  old: d ≤ 4 → pinCoreCharge d cohort + pinTurnover;  else 3 * stake(P's current core)
  new: d ≤ 4 → (unchanged);  4 < d ≤ pinDeepLimit → pinDeepCoreCharge d cohort + pinTurnover;
       else 3 * stake(P's current core)
  pinDeepCoreCharge d cohort = 6 * (o + d * c) + 9 * cohort + 5 * pinPostEnvelope d
pinReserve, from PQ:
  old: d ≤ 4 → pinCallAllowance;  else pinTerms.total
  new: d ≤ 4 → (unchanged);  4 < d ≤ pinDeepLimit → pinDeepAllowance;  else pinTerms.total
justifiedPinned_of_pq_setting and the six PQ headlines of FastConfirmationSafety.lean:
  new premise  deepBalance : PinDeepBalanceDriftWithin g limit   (OPEN)
  new laws     PinRunLedgerLaw, PinRunExitLaw                      (proved; the headlines pass them)
  conclusion   … ∨ PinCoreSlashed g limit ∨ LegacyKeyCollision
           →   … ∨ PinCoreSlashed g limit ∨ PinDeepCoreSlashed g limit ∨ LegacyKeyCollision
```

The deep charge comes from `6·b + 4·U_A + 5·U_B`, with `U_A ≤ cohort` and `U_B ≤ cohort + pinPostEnvelope d`.
It does not carry the d ≤ 4 charge's `7 · envelope`, which [L8(iii)](https://github.com/ethlabs-org/pq-orbit-swarm/issues/192) found slack.
`PinDeepCoreSlashed` is `PinCoreSlashed` with run support and a window of `pinDeepLimit - 1` epochs from the split.
A slashed member of an intermediate core signed two conflicting messages, like one of an endpoint core, so the new alternative adds a proof obligation, not a consensus risk.
The alternative is not gated by depth, so it weakens the conclusion at every depth, as the integrator's ruling (2) on task 198 accepted.
Its window reads `pinDeepLimit`.
On the old reserve every voter set failed its count at depth 5, so the headlines were vacuous there; they now confirm under the new premise.

**`PinDeepBalanceDriftWithin` is OPEN, owned by the task 324 family.**
It is `PinBalanceDriftWithin` for `4 < d ≤ pinDeepLimit`, with run-supported credits and absence of slashing, the deep bridge `pinDeepLedgerBridge` (admit, displace and credit at `2, 1, 3` on the call's branch, `1, 2, 3` on the counted one), and `pinDeepAllowance`.

**The allowance at depth 5.**
`pinDeepAllowance` is the call's quorum reserve, at least, or `pinDeepEnds d` end reserves, plus `pinDeepBridgeBound` (8 times the envelope's exposure), `11 * pinCohort` and `pinSeparatorTerm`.
The coefficients are decided over admissible memberships at depth 5 (`endsA_depth5`, `endsB_depth5`, `ends_depth5_tight`, `extras_of_ends_depth5`, `bridge_depth5`, `cohort_depth5`, `cohort_depth5_tight`), for both readings of the counted state (`coefficients_same5`: B's ends `[−5, 6]`, `[−3, 6]`, `[−2, 3]` and every uplift at most 11 in the call's epoch, inside the later reading's bounds):
- per end, task 324's shape (a) weights plus 12 falls (`pinDeepFalls 5`) and 10 rises, the enumerated values;
- `pinDeepEnds 5 = 14`, since `28·gain + 32·loss ≤ 14·(2·gain + 3·loss)` (`extras_depth5`);
- one key's events in the bridge weigh at most 3 on A and 5 on B;
- a cohort key's uplift weighs at most 11.

**OPEN: the interim allowance misses pending and previous-orbit risers, and `12 · pinDueCaps`.**
This is the interim form: each end reserve is `quorumReserve` at the call's epoch end, which counts the next epoch's risers at `orbitScaleAt`, as pq-ring's own `pinCallAllowance` does at d ≤ 4.
It misses pending risers and previous-orbit keys outside the call's cores, which task 324's `pinEndGainLoss` counts.
The gap closes when task 324 lands: `pinDeepAllowance` then reads `ReserveParts` through `pinCallParts`, `(d − 2)·(2G + 4L) + (d − 1)·(3G + 2L) + pinDeepFalls d · F + (4d − 10) · keptRise`, and adds `12 · pinDueCaps` (form agreed on task 324).

**Pricing on mainnet, depth 5.** These are steady rows of the shared `pin_allowance.py`, with cohort, due keys, bridge and separator at 0; they are stress rows, not reached states.
The 80% margin is `0.4 · C0`.

| Row | Interim form (ETH) | Margin used | With task 324's parts (ETH) | Margin used |
|---|---:|---:|---:|---:|
| Threshold, 6,144 × 2,048 ETH | 397,286.252511232 | 7.89% | 396,072.462794752 | 7.87% |
| Free seat, light orbit (32 ETH) | 337,126.132969232 | 85.75% | 254,101.193941776 | 64.63% |

The old reserve at depth 5 is three times the call's core: 37,748,736 ETH on the threshold row, 750% of its margin.
**The free seat stops confirming from depth 6:** priced with task 324's parts and the stage-2 charge, its slack at 80% is −13,149 ETH at d = 6.

### OPEN: the PQ pin confirms nothing past depth 5

Past `pinDeepLimit` the reserve is three times the call's core, so the theorem guarantees nothing there at PQ.
Healthy finality is depth 4, and depth 5 is covered under `PinDeepBalanceDriftWithin`.

**Stage 2 of pq-orbit-swarm task 198 raises `pinDeepGuard`; it needs two arguments that stage 1 does not have.**
- **Bookings after the split.** Past `MAX_SEED_LOOKAHEAD + 1`, exits booked at or after the split land by the counted state.
  `PinRunExitLaw` then needs the post-split queue law, `pinPostEnvelope d = pinExitEnvelope (d − 5)` at booked prices, with the repricing to the split in the deep bridge; `pinDeepLimit` drops its seed bound with it.
- **The departed-key rise.** Task 324's `pinEndRise_le_keptRise` needs `windowEnd ≤ activityFixedEpoch start`, that is `MAX_SEED_LOOKAHEAD ≥ d − 1`.
  That holds, with no slack, only at d = 5 on both presets; past it the rise of a departed key after the fixed epoch must be proved another way.

The falls extra past depth 5 is the enumerated value, which grows quadratically (22, 35, 51 at depths 6 to 8); the linear `6d − 9` needs its own per-key lemma.
With task 324's parts, the threshold row's term stays below its 80% margin through depth 41 (98.89%) and passes it at 42 (101.37%), before those arguments; the figure is repriced at that head before the guard is raised.

### The core chain from a split state bounds admissions and displacements at every depth

**Status: new statements, cross-family review pending. No existing statement changes.**

`Run.coreLedger` (`FastConfirmation/CoreChain.lean`) is new: leaf L8(i′) and the displacement law.
For a run from PQ that crosses `d` epochs from a source `S`, it gives a list `updates` with a `Run.CoreLedger` for that run.
The ledger ties the list to the run: the `i`-th update runs at epoch `epoch(S) + i`, so there is one per epoch boundary, in increasing order.
It is the input of the attesting-set update of the run's own slot step from its state at that boundary (`Run.UpdateAt`, through `Run.Contains`), and a run from `S` reaches that state.
`Run.UpdateAt` also states that the step's next slot starts an epoch (`slotRun.next % SLOTS_PER_EPOCH = 0`), so the step ran `processEpoch`; the output state alone does not show which branch `epochIfLast` took.
The first update reads `S`'s own next core, each later one reads the core the update before it wrote (`chainRead`), and the last state's next core is the last core written.
Over the list, the stake admitted and the stake displaced, each plus the bank left, are at most `S`'s `core_entry_balance`, `d` times the churn bound, and the slashed and unslashed core stake that left the cores read (`coreDepartedSlashedSum`, `coreDepartedUnslashedSum`).
The two are bounded separately, not jointly.
The bank is charged once over the run, not once per update, because each update keeps only what its budget did not spend.
Each member that an update displaces while still a candidate weighs at most an entrant that the same update admits and keeps; the entry loop replaces only a lowest-ranked member, and rank orders by effective balance first.
Every member of a core that the last state holds (previous, current or next epoch) was in a core that `S` holds, or one of the updates admitted it.
All four sums price an index at the effective balance of its own update's input, which comes after that epoch's effective-balance update.
That is neither the split state nor the counted state.
`Run.coreLedger_of_genesis` fixes the bank at `MAX_EFFECTIVE_BALANCE_PQ` and the churn at `coreEntryChurnCap` for a source reached from genesis: on mainnet, 8,192 ETH + 512 ETH per epoch, so 10,752 ETH plus departures at `d = 5`, for each of the two sums.
The law holds at every depth with no balance premise.
`UpdateInputOn` is `UpdateInputWithin` without the near window's epoch bound; the churn premise reads it.

The contract of the export changed during review, before it landed.
The first form gave independent `UpdateInputOn` witnesses, each reachable by some run from `S`, so a list could be permuted, repeated or taken off the branch.
The landed form is an exact boundary list bound to the supplied run, with the same separate sums at update-input prices.

```text
old: ∃ updates, epoch S + |updates| = epoch state ∧ (∀ u ∈ updates, UpdateInputOn S u ∧ cut u) ∧
       admitted ∧ displaced ∧ covered
new: ∃ updates, Run.CoreLedger pq run state churn updates
       -- length, epochAt, onRun (Run.UpdateAt run mid updates[i], with lastSlot), readAt,
       -- lastNext, cut, admitted, displaced, covered
```

#### Endpoint support and repricing of the core ledger

The ledger does not discharge the old `PinCoreLedgerLaw` (`FastConfirmation/PinJustifiedPq.lean`) by itself, and no theorem converts its sums to the pin's prices.
[#270](https://github.com/ethlabs-org/pq-orbit-swarm/issues/270) settles both steps ([entry](#pincoreledgerlaw-holds-at-update-input-prices-and-the-balance-premise-carries-the-ledger-bridge)).
- **Endpoint support** is proved: the ledger stops before the update that writes the last state's next core, and its departure credits are classified at the last state.
- **Repricing** moves to the balance side: the law keeps the ledger's prices, and `PinBalanceDriftWithin` pays the signed bridge to `pinPrice`.

### `PinCoreLedgerLaw` holds at update-input prices, and the balance premise carries the ledger bridge

**Status: statement changes and a new proof, leaf L8(i′) ([#270](https://github.com/ethlabs-org/pq-orbit-swarm/issues/270)); cross-family review pending.
The PQ headline no longer takes `ledger`, and the balance premise that it takes is stronger.**

`PinCoreLedgerLaw` priced admissions and displacements at `pinPrice`, which is at least `EB_S`, the effective balance at the split state `S`.
`Run.CoreLedger` charges each of them at the effective balance of its own update's input.
A partial withdrawal can lower that effective balance far below `EB_S` within the window, and the old law had no term for the fall.
So the law now keeps the ledger's prices, and the balance premise pays the move to `pinPrice` (route 1 of the integrator's ruling on #270).

#### Statement changes

```text
PinBranchLedger (FastConfirmation/PinJustifiedPq.lean)
old: PinBranchLedger pq split last price budget :=
       ∃ admitted displaced departed slashedOut,
         (∀ t ≥ c + 2, cores of last ⊆ S.next ∪ admitted) ∧
         (∀ t ≥ c + 2, removed members of S.next ∈ displaced ∪ departed ∪ slashedOut) ∧
         (∀ t ≥ c + 3, removed members of core (t - 1) ∈ displaced ∪ departed ∪ slashedOut) ∧
         departed are PinDeparted ∧ slashedOut are slashed core members at last ∧
         stake price admitted ≤ budget + stake price departed + stake price slashedOut ∧
         stake price displaced ≤ budget + stake price departed + stake price slashedOut
new: PinBranchLedger config pq split last updates budget :=
       ∃ departed slashedOut,
         (∀ t, c + 2 ≤ t ≤ epoch last → cores of last ⊆ S.next ∪ coreAdmittedSet updates) ∧
         (∀ t, c + 2 ≤ t ≤ epoch last → removed members of S.next ∈
           coreDisplacedSet updates ∪ departed ∪ slashedOut) ∧
         (∀ t, c + 3 ≤ t ≤ epoch last → removed members of core (t - 1) ∈
           coreDisplacedSet updates ∪ departed ∪ slashedOut) ∧
         PinCreditsClassified pq split last updates departed slashedOut ∧
         coreAdmittedSum config pq updates ≤ budget + coreDepartedSum pq updates ∧
         coreDisplacedSum config pq updates ≤ budget + coreDepartedSum pq updates

PinCoreLedgerLaw config checks g
old: … → PinBranchLedger pq split last (pinPrice split pulled fin) (o + d * c)
new: … → ∃ updates, PinBranchUpdates config checks pq split last updates ∧
           PinBranchLedger config pq split last updates (o + d * c)

PinBalanceDriftWithin (e := e) g last
old: … → driftLeft ≤ driftRight
new: … → ∀ updatesA updatesB departedA slashedA departedB slashedB,
           PinBranchUpdates config checks pq split pulled updatesA →
           PinBranchUpdates config checks pq split counted updatesB →
           PinCreditsClassified pq split pulled updatesA departedA slashedA →
           PinCreditsClassified pq split counted updatesB departedB slashedB →
           (driftLeft : ℤ) + pinLedgerBridge config pq (pinPrice split pulled fin)
             updatesA updatesB (departedA ∪ slashedA) (departedB ∪ slashedB) ≤ (driftRight : ℤ)

pinMembership, quorum_outside_lt_of_pin
old: coverA, coverB, removedB, stepB for every t from c + 2 (stepB: c + 3)
new: the same, for t at most the epoch of the branch's state; quorum_outside_lt_of_pin takes
     drift in the new form of PinBalanceDriftWithin

Execution.confirmedWalk_end_on_honest_heads_pq (and _mainnet, _minimal)
old: (ledger : PinCoreLedgerLaw (fork := fork) config .bls g) (balance : …)
new: (balance : …)
```

`driftLeft` and `driftRight` are the two sides of the old inequality, word for word; `c` is the split's epoch, `o` is `MAX_EFFECTIVE_BALANCE_PQ` and `d` is `pinDepth`.
`PinBranchUpdates` ties `updates` to the branch: they form `Run.CoreLedger` of the run from `S` to a state `mid` that the run passes, at epoch `max(c, epoch(last) - 1)`.
So the last of them writes the last state's current core, and none writes its next core.
`coreAdmittedSet` and `coreDisplacedSet` collect each update's written core outside its read core, and the members it displaced.
`PinCreditsClassified` puts each member that left the candidates at an update in `departed`, which are `PinDeparted` at the last state, or in `slashedOut`, which are slashed core members there.
`coreDepartedSum` is the ledger's departure credit, slashed and unslashed.

#### The interface restriction, (a)

The three membership clauses read only epochs up to the branch's last state, and the ledger stops before the update that writes its next core.
`pinMembership` reads only the current and previous cores of the call's and the counted states, so its six cases keep their proofs.
The old clauses also read the last state's next core.
At `last = c + 1` the first update writes `c + 2`.
A member of `S`'s next core with exit epoch `c + 2` can leave that written core unslashed without being `PinDeparted` at `last`, which needs the exit by `epoch(last)`.
That is a mismatch of the natural witnesses, not a reachable counterexample to the old law.
The restriction weakens a premise of `justifiedPinned_of_pq_setting`, so the theorem gets stronger.

#### The proof

`Run.pinBranchLedger_of_genesis` (`FastConfirmation/PinCoreLedger.lean`) proves the new `PinBranchLedger` for a branch from a split that a run from genesis reaches, at most three epochs long.
Its premises are those of `Run.coreLedger_of_genesis` (`CapOrder`, the ring window) and two slots per epoch.
- **Endpoint reads.** The core of each epoch `t` from `c + 2` to `epoch(last)` at the last state is the core that update `t - c - 2` wrote (`Run.getAttestingSet_kept`): the next update reads it, or the state `mid` holds it as its next core.
- **Membership.** A member of a written core was read or admitted by its update; the first update reads `S`'s next core.
  A read member that the written core lacks was displaced, or left the candidates.
- **Classification at the last state.** A member of the read core of `E + 1` is active at `E + 1` (`AttestingSetsWellFormed` at the state the update's slot starts from).
  If it left the candidates at `E + 2` and is not slashed at the last state, it was not slashed at the update either (`Run.slashedPersistence`).
  So it was inactive at `E + 2`, and activity up to the fixed epoch carries to the last state (`activeKept_of_chainSteps_of_pq`).
  Its exit is then after `E + 1 ≥ c + 1` and by `E + 2 ≤ epoch(last)`: it is `PinDeparted`.
- **Sums.** They are those of `Run.coreLedger_of_genesis`, with `updates.length ≤ d`.

`pinCoreLedgerLaw_of_genesis` applies it on each branch: at depth 4 a branch ends at most three epochs after the split, and by `c + pinDepth`.
The headline passes `pinCoreLedgerLaw_of_genesis caps ringWindow _ genesis` to `justifiedPinned_of_pq_setting`.

#### The ledger bridge and the reserve

```text
pinLedgerBridge = (adm_B + 2·adm_A + 2·disp_B at pinPrice) − (the same at update inputs)
                + (2·credits_A + 3·credits_B at update inputs) − (2·removed_A + 3·removed_B at pinPrice)
```

Branch `A` ends at the call's state and `B` at the counted state; `removed` is `departed ∪ slashedOut`.
The bridge is signed, and one definition holds it.
The ledgers give `adm_B + 2·adm_A + 2·disp_B ≤ 5·(o + d·c) + 2·credits_A + 3·credits_B` at update inputs.
The bridge turns the credits into `2·departed_A + 3·departed_B` at `pinPrice`, and the removals of `B` add `2·departed_B`.
So `quorum_outside_lt_of_pin` closes with `pinCoreCharge` unchanged, `5·(o + d·c) + 7·(envelope + cohort)`.

**This change adds no allowance term, by the integrator's ruling on [pq-orbit-swarm task 270](https://github.com/ethlabs-org/pq-orbit-swarm/issues/270) (form 1), and the balance premise now carries more.**
The reserve's `quorum` term changes from PQ with the L11 assembly ([pq-orbit-swarm task 165](https://github.com/ethlabs-org/pq-orbit-swarm/issues/165)), which reads the quorum reserve's base reward at the curve's total:

```text
PinTerms.total (pinTerms config state ancestor finalizedState), from PQ
old: quorum := quorumReserve config state ancestor, with base i := getBaseReward state (getTotalActiveBalance state) i
new: quorum := quorumReserve config state ancestor, with base i := getBaseReward state (getBaseRewardTotal config state) i
     every other term of the total is unchanged; before PQ nothing changes
```

From PQ the curve's total is all active stake, at least the attesting set's, so the new `quorum` is at most the old one.
The budget of `PinBalanceDriftWithin` fell by exactly that difference, and the bridge does not change, since it reads effective balances only.
Since pq-orbit-swarm task 319 the PQ pin within depth 4 reads the call's allowance `pinCallAllowance` instead of `PinTerms.total` ([entry](#from-pq-the-pins-allowance-is-one-quorum-reserve-per-epoch-end-and-bridgefits-names-the-bridges-fit)); the figures below are those of `PinTerms.total`.
On mainnet, at the inputs of [the reserve table](#the-pq-quorum-reserve-reads-the-pq-cap-the-next-core-and-the-orbit-scale), the pin budget falls by 0 ETH in the threshold and free-seat rows, by 1,829.691274880 ETH in the quiet row, by 1,889.576958080 ETH in the 512-compounding row and by 21,253.269000320 ETH in the row of 8,192 ETH orbits.
At the separator's call state `L` below, read as the quiet registry with `X1…X8` at 64 ETH in eight free seats of the core (1,062,492 validators, 34,000,000 ETH of stake), the `quorum` term falls from 20,566.483402400 ETH (3,950 Gwei per increment, at the attesting set's 262,400 ETH) to 18,737.690994464 ETH (347 Gwei per increment), by 1,828.792407936 ETH.
**Whether the bridge fits was not established before this change and is not established after it.**
The bridge's admission contributions below do not depend on the base and stay 15,872, 31,744 and 47,616 ETH, while the budget they must fit in falls by the amounts above.
No term of the signed inequality was shown to cover them before; the OPEN components below still decide it.
`PinBalanceDriftWithin` holds only when its budget also absorbs the signed bridge, together with the endpoint repricing that the premise already carried.
From PQ within depth 4 that budget is the call's allowance `pinCallAllowance` in place of `pinTerms … .total`, and `BridgeFits` names the fit ([entry](#from-pq-the-pins-allowance-is-one-quorum-reserve-per-epoch-end-and-bridgefits-names-the-bridges-fit)).
L11 must bound that combined signed inequality; no single term of it is a required budget.

On mainnet at `d = 4` the conditional separator below gives the bridge an admission contribution before offsets of 15,872 ETH on the counted branch `B` (16,384 ETH at `pinPrice`, 512 ETH at update inputs).
On the call's branch `A`, at weight 2, its admission contribution before offsets is 31,744 ETH.
If one continuation supplies both lists, as the separator's `pulled = last = L` does, the two add to 47,616 ETH before other terms.
Neither figure nor their sum is a minimum allowance, and neither shows that the combined signed premise fails.
Other bridge terms and the endpoint drift can offset them.
These figures narrow what can discharge the open premise; they do not change the reserve, whose only change is the `quorum` term above.

**Discharge route, for L11 ([pq-orbit-swarm task 165](https://github.com/ethlabs-org/pq-orbit-swarm/issues/165)).**
The bridge has several components, and each needs its own bound.
- **Partial payments.** A request made after `S` cannot mature by `d = 4` (route 2 below), so in the window the payments come from the queue that `S` inherits.
  A state read at `fin` bounds this component: the sum, over the relevant indices, of the pending partial-withdrawal amounts that fall due in the window.
  It plays the role that the cohort charge, read at `P`, plays for departures.
- **OPEN: cohort cap uplift.** `pinPrice` is `max(cap_P, EB_S)` on the cohort, so an admitted or displaced cohort member is priced above its effective balance at `S`.
- **OPEN: other effective-balance changes** between `S` and each update: rewards, penalties, slashings, deposits, consolidations and rounding.
- **OPEN: repricing of the native credits.** The credits are at update-input prices and the removals at `pinPrice`; their difference has no bound yet.

If these bounds cannot be folded into the existing budget, the fallback is an allowance term equal to them, in both the balance budget and the reserve, with its mainnet number.
That needs a later ruling; `pinLedgerBridge` is the one place to subtract it.

#### The conditional separator of the old law

Given a continuation from `S` at epoch `c`, the trace on #270 refutes the old law at the local origin `fin = split = S` and `pulled = last = L` at epoch `c + 2`, on mainnet.
- At `S`, eight validators `X1…X8` with compounding credentials have `EB = 2,048 ETH`, are active, unslashed and not exiting, and are outside the cores of `c - 1`, `c` and `c + 1`.
  Each has a pending partial withdrawal of 1,984 ETH, withdrawable in epoch `c`, and the bank is below 2,048 ETH, so the update that ended epoch `c - 1` kept it for `X1`.
- A block of epoch `c` after `S` pays the eight withdrawals, the effective-balance update at the end of `c` sets each `EB` to 64 ETH, and the update at that boundary funds all eight for 512 ETH.
- At `t = c + 2 = epoch(L)` the eight are in every admitted witness of the old law, and no eligible departure or slashing pays for them.
  So the old law asks `16,384 ≤ 10,240` ETH, a gap of 6,144 ETH; the new ledger charges 512 ETH.

The continuation needs all of the following, which the listed properties of `S` alone do not force:
the requests are not legacy and are eligible; the eight sit in the payable prefix of a full-parent block with payload room (the mainnet limit is 8); after any rewards or debits their balances fall in the 64 ETH rounding bucket; there is no leak; the eight are in the funded rank prefix; the remaining transitions succeed.
Maturity in epoch `c` does not mean that all eight were allocated the same churn epoch, since older due entries can backlog.
**Not established: reachability from genesis.**
The law fixes a genesis `g` and needs `g → S`, and no prefix to `S` or full signed `S → L` run was shown.
So this is a conditional separator for the old law, not vacuity of the headline.
It separates admissions only; displacements are not separated on their own.

#### Why not a fall term in the law (route 2)

A request made after `S` cannot mature by depth 4: on mainnet its earliest payment is `requestEpoch + 1 + 4 + 256`, while `last ≤ epoch(S) + 3` (`requestPartialWithdrawal`, `computeExitEpochAndUpdateChurn`).
So new requests contribute nothing, but four epochs of current churn do not cap the inherited mature backlog: in the trace it is 8 × 1,984 = 15,872 ETH.
The queued amount alone also does not bound how far an effective balance falls.
Route 1 keeps every balance fall, partial withdrawals included, in one place, the balance side that L11 owns, rather than in two.

#### OPEN

- `PinBalanceDriftWithin` with the bridge has a producer only given `BridgeFits`. From PQ it is [restated against the call's allowance](#from-pq-the-pins-allowance-is-one-quorum-reserve-per-epoch-end-and-bridgefits-names-the-bridges-fit), and derived from `BridgeFits` and `PinBranchDriftWithin`, which [the run gives](#from-pq-within-depth-4-the-run-gives-pinbranchdriftwithin-and-the-headlines-take-bridgefits) (pq-orbit-swarm task 324); whether the bridge fits is open.
  Only the partial-payment component of the bridge has a proposed bound (the read at `fin`); the cohort cap uplift, the other effective-balance changes and the repricing of the native credits have none.
- `PinExitEnvelopeLaw` is unchanged, and `pinExitEnvelopeLaw_of_run` proves it; in the trace every `Xi` keeps exit epoch `FAR_FUTURE`, so none is `PinDeparted`.

### From PQ the pin's allowance is one quorum reserve per epoch end, and `BridgeFits` names the bridge's fit

**Superseded in part: [the allowance is restated](#from-pq-the-pins-allowance-reads-a-full-epoch-and-the-partials-due-at-the-finalized-state) with a full epoch and the bridge, uplift and separator terms.**

**Status: statement step of pq-orbit-swarm task 319 (P-balance 4a), route (b) of the integrator's ruling on that task, accepted as a conditional statement only (GPT cross-family review, then the integrator's ruling on EthLib PR 72).**
**Whether the allowance suffices is open.** `PinBranchDriftWithin` and `BridgeFits` are definitions, named premises; proving `PinBranchDriftWithin` from run facts is pq-orbit-swarm task 324, and tightening the allowance is pq-orbit-swarm task 322.

**Finding: from PQ, `pinTerms`' per-key terms do not bound a validator's balance gain.**
They read Electra's cap (`capMax := MAX_EFFECTIVE_BALANCE_ELECTRA`), so `rise i = capFor i - effective i` is 0 for a 2,048 ETH validator whose stored cap is 8,192 ETH.
They read the 54/64 flag weights with no orbit or attester scale, and a rate at a quarter of `getTotalActiveBalance`, which from PQ is the attesting set's total.
In the mainnet quiet state (1,062,500 × 32 ETH active, an attesting set of 262,144 ETH, `C = 1,056,356`, `K = 2,048`), `pinTerms` charges a 2,048 ETH validator 13,659,840 Gwei for one epoch (7,905 Gwei per increment at 65,536 ETH, times 54/64).
An orbit(E−1) member earns 320,736,088 Gwei of flag rewards (347 Gwei per increment at 34,000,000 ETH, each flag scaled by `C / K` and floored), about 23 times as much.
These are gaps of single terms, not a reached counterexample to the summed inequality.
So `pinTerms`' PQ arm was not a valid bound, and from PQ `PinBalanceDriftWithin` could be unsatisfiable, which would make the PQ headline vacuous in those states.

```text
pinCallAllowance config state ancestor finalizedState      (new, QuorumReserve.lean)
  := max 1 (2 * pinDepth state finalizedState - 3) * quorumReserve config state ancestor

pinReserve config state ancestor finalizedState
old: (pinTerms …).total + pinCoreReserve …
new: (if .pq ≤ fork ∧ pinDepth state finalizedState ≤ 4 then pinCallAllowance …
      else (pinTerms …).total) + pinCoreReserve …
     before PQ, and from PQ past depth 4, unchanged (pinReserve_of_lt_pq, pinReserve_of_pq)

PinBalanceDriftWithin (e := e) g last                      (PinJustifiedPq.lean, from PQ only)
old: … → voters → updates … → driftLeft + bridge ≤ … + pinTurnover pulled pq + (pinTerms …).total
new: … → voters → cleanA → cleanB → updates … →
       driftLeft + bridge ≤ … + pinTurnover pulled pq + pinCallAllowance config pulled anc fin
     cleanA, cleanB: no member of a core of the split or of the branch's state is slashed there,
     the premises that quorum_outside_lt_of_pin already has

quorum_outside_lt_of_pin (PinJustifiedPq.lean), its premise drift
old: … ≤ … + pinTurnover pulled pq + (pinTerms config pulled anc fin).total
new: … ≤ … + pinTurnover pulled pq + pinCallAllowance config pulled anc fin

pinTerms_total_le_pinReserve → pinTerms_total_le_pinReserve_of_lt_pq (takes early : fork < .pq)
quorumReserve_le_pinReserve: statement unchanged, since max 1 (2 * d - 3) ≥ 1
```

`2·d − 3` counts the epoch ends that the two branches cross from the split at depth `d = pinDepth`.
The split is at or after the finalized state, so branch A, to the call's state, crosses at most `d − 2`, and branch B, to the counted state one epoch later at most, crosses at most `d − 1`.
That is 5 epoch ends at depth 4 and 1 at depth 2.
These are maxima, reached when the split is at the finalized state's epoch and the counted state is one epoch after the call's; the actual counts are `epoch(pulled) − epoch(split)` and `epoch(counted) − epoch(split)`.
`quorum_outside_lt_of_pin` reads the new allowance in its premise `drift` (old → new above) and through `pinReserve_of_pq`; the headline keeps its statement text, and its meaning changes through `pinReserve` and `PinBalanceDriftWithin`.

**Whether one quorum reserve per epoch end suffices is open, pinned to pq-orbit-swarm task 324.**
Per key, the drift less the call's turnover is `A·(EB_pulled − price) + B·(EB_counted − price)`; the prices cancel, apart from the cohort's uplift.
With `T = 3·[prev ∖ cur] + 2·[cur ∖ next] + [next ∖ cur]` over the call's cores, `V` the voter bit, `O` the bit of `quorumVoters counted ∖ voters` and `C` the counted current core bit, `A = 3·V − [cur] − T` and `B = 3·O − 2·C`.
Over every admissible membership `A` lies in `[−4, 2]` and `B` in `[−2, 3]` (kernel-checked by enumeration).
Two separators break the per-key argument that one quorum reserve, `2·gain + 3·loss`, covers both branches:
- **On branch A, a fall can cost 4.** A key of the call's previous and next cores but not its current core has `V = 0` and `T = 4`, so `A = −4`.
- **On branch B, a rise can cost 3.** `quorumVoters counted` covers the counted previous and current cores, so a key outside the voters in the counted previous core only has `O = 1` and `C = 0`, so `B = 3`.

They are not a reached counterexample to the summed inequality.
Task 324 must show that these keys are paid elsewhere, by a cancellation or a run invariant, or else add a compensating term, which changes `PinBranchDriftWithin` or `BridgeFits` and needs a ruling.
The positive price coefficient `[cur] + T + 2·C` is at most 6, so six times the uplift is a valid bound.
`PinTerms` and `pinTerms` are unchanged and keep their role before PQ, with `PinDrift.le_pinReserve`.

**`BridgeFits` (new, `FastConfirmation/PinBalanceDrift.lean`).**
The call cannot read the other branch's states, so its allowance is read at its own state.
Each branch's drift is bounded at its own epoch ends: `Run.pinEndReserve config fin run` sums `quorumReserve config before fin` over the run's slot steps that end an epoch, where `before` is the last state of the epoch.
It reads the queued partial withdrawals at `fin`: on mainnet, within depth 4, every partial that falls due was queued by then, since the withdrawal delay is 256 epochs; task 324 needs that as a law of the configuration.
`pinUplift split pulled fin` is the cohort's `pinPrice` above its effective balance at the split; the drift reads it at most six times, the largest positive price coefficient above.

```text
BridgeFits (e := e) g last :=
  ∀ pq, (the binders of PinBalanceDriftWithin, with clean cores,
         over runs toPulled : split → pulled and toCounted : split → counted),
    pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB … +
      (toPulled.pinEndReserve config fin + toCounted.pinEndReserve config fin +
        6 * pinUplift split pulled fin)
    ≤ pinCallAllowance config pulled anc fin
```

`PinBranchDriftWithin` (new, same file) is the drift without the bridge, at most the call's turnover, the two branches' `pinEndReserve` and six times the uplift.
`pinBalanceDriftWithin_of_bridgeFits` proves the new `PinBalanceDriftWithin` from `PinBranchDriftWithin` and `BridgeFits`.
Both are definitions, named premises; neither is proved here.
pq-orbit-swarm task 324 is to prove `PinBranchDriftWithin` from run facts, or stop on the separators above.
Effective balances stay fixed inside an epoch, and at each epoch end L11's `effectiveRise_le_pq` and `effectiveFall_le_of_scales` bound the rises and the falls.
If it closes, the headline's premise `balance` becomes `bridgeFits`.
`HeldHeadAdvanceInputs` has no balance field, so none of its fields changes.

**For pq-orbit-swarm task 320:** compute against `BridgeFits` as coded; whether the allowance suffices is open, and the definition may change after task 324.
`BridgeFits` also moves the per-end reserves from the branches' states to the call's.
**Finding: `BridgeFits` fails in every steady-state row at every depth from 2 to 4 for a call before its epoch's last slot, even with a zero bridge and zero uplift.**
`quorumReserve` grows with `nP`, the call's slot in its epoch plus one, through `debited` (`18·nP`) and `creditedP`.
`Run.pinEndReserve` reads it at each epoch's last state (`nP = 32`), while `pinCallAllowance` reads it at the call's state; a call at an epoch's first slot has `nP = 1`.
Per epoch end, `q(32) − q(1)` is 1,535.640 ETH (threshold), 1,534.511 (quiet), 1,540.095 (512 compounding), 1,536.468 (8,192 ETH orbits) and 1,550.755 (free seat).
For a call at slot 0 the branches' ends exceed the allowance by `(2d − 3)` times that: in the quiet row 1,534.511, 4,603.533 and 7,672.554 ETH at depths 2, 3 and 4, and in the free-seat row 7,753.775 ETH at depth 4.
In a steady state the two sides are equal only for a call at its epoch's last slot, the best case; there `BridgeFits` leaves the bridge and six times the uplift no room.
The partials term pulls the same way when partials are queued, since the ends read `fin`'s queue and the call reads `anc`'s.
Task 320 should vary the call's slot.
Reading the call's allowance at a full epoch (`nP = SLOTS_PER_EPOCH`) would close this gap; that is a change of definition, left to a ruling (option posted on task 319), and it also bears on tasks 320 and 324.
If the bridge does not fit, the fallback ruled on task 270 applies: an allowance term, by a later ruling.

#### Mainnet: the slack of the new pin reserve

The reserve at depth `d ≤ 4` is the call's allowance, plus the core charge at an empty cohort, plus the call's turnover.
The core charge is `5·(8,192 + 512·d) + 7·(16,384 + 3,072·d)` ETH: 251,904 at depth 4 (`pinCoreCharge_mainnet_four`) and 203,776 at depth 2.
The margin is `(3p − 2)·C0`, with `C0` the core's stake and `p` the voters' share.
Each row is a steady state: every epoch end has the row's quorum reserve, from [the reserve table](#the-pq-quorum-reserve-reads-the-pq-cap-the-next-core-and-the-orbit-scale), and its inputs.
The turnover is 8,192 ETH in the free-seat row (its entrant in core(E+1)).
In the 512-compounding row the 512 orbit(E−1) members entered core(E), which equals core(E+1), and displaced 512 members of core(E−1) at 32 ETH: a well-formed orbit(E−1) is disjoint from core(E−1), so that row cannot have zero turnover.
Its turnover is `3 · 512 · 32` = 49,152 ETH.
The other rows hold the same core at E−1, E and E+1, with zero turnover.
An integer model of `quorumReserve`, written apart from the code, gives these figures, in ETH.

| Depth 4 | Threshold | Quiet | 512 compounding | Both orbits 8,192 ETH | Free seat |
|---|---:|---:|---:|---:|---:|
| `C0` | 12,582,912 | 196,608 | 196,608 | 196,608 | 982,880 |
| Quorum reserve per epoch end | 23,769.589 | 18,737.680 | 18,743.444 | 56,477.580 | 18,854.770 |
| **New allowance, 5 epoch ends** | **118,847.947** | **93,688.399** | **93,717.221** | **282,387.898** | **94,273.852** |
| Core charge + turnover | 251,904 | 251,904 | 301,056 | 251,904 | 260,096 |
| Pin reserve | 370,751.947 | 345,592.399 | 394,773.221 | 534,291.898 | 354,369.852 |
| Slack at 80% | 4,662,412.853 | −266,949.199 | −316,130.021 | −455,648.698 | 38,782.148 |
| Slack at 90% | 8,437,286.453 | −207,966.799 | −257,147.621 | −396,666.298 | 333,646.148 |

| Depth 2 | Threshold | Quiet | 512 compounding | Both orbits 8,192 ETH | Free seat |
|---|---:|---:|---:|---:|---:|
| **New allowance, 1 epoch end** | **23,769.589** | **18,737.680** | **18,743.444** | **56,477.580** | **18,854.770** |
| Core charge + turnover | 203,776 | 203,776 | 252,928 | 203,776 | 211,968 |
| Pin reserve | 227,545.589 | 222,513.680 | 271,671.444 | 260,253.580 | 230,822.770 |
| Slack at 80% | 4,805,619.211 | −143,870.480 | −193,028.244 | −181,610.380 | 162,329.230 |
| Slack at 90% | 8,580,492.811 | −84,888.080 | −134,045.844 | −122,627.980 | 457,193.230 |

**The three rows of a 6,144 × 32 ETH core are non-confirming because of the core charge.**
The core charge alone exceeds their margins, 78,643.2 ETH at 80% and 137,625.6 ETH at 90%, at every depth (`pinCoreCharge_mainnet_stress`).
So route (b) costs no row that confirmed before in the slack of `pinReserve` against the margin; the threshold and free-seat rows keep slack at both depths and both shares.
That is not coverage: with `BridgeFits` as the premise, a call before its epoch's last slot fails it in every row (the finding above).
**Route (b) adds a second obstruction.**
In the quiet row at depth 4 the new allowance alone, 93,688.399008160 ETH, exceeds the 80% margin of 78,643.2 ETH by 15,045.199008160 ETH, so a tighter core charge would not confirm that row at 80% until the allowance tightens too.
In the row of 8,192 ETH orbits the allowance alone is 282,388 ETH at depth 4 and 56,478 ETH at depth 2.
pq-orbit-swarm task 322 tightens it, against the coefficients above, not the per-key weights `2·gain + 3·loss`; whether the allowance suffices at all is task 324's.
Route (a), restating `pinTerms` from PQ, stays the fallback.

### From PQ the pin's allowance reads a full epoch and the partials due at the finalized state

**Status: the restatement ruled on pq-orbit-swarm tasks 319 and 320 (route (i), the slot finding, and the 16:03 ruling on task 319 that withdrew the constant bounds); cross-family review pending.**
Its three-times-due `pinBridgeBound` is superseded by pq-orbit-swarm task 322; see [the envelope definition](#the-task-322-envelope-definition).
It is the ruled fix of [the coverage gap](#open-the-pq-fast-confirmation-headline-may-confirm-nothing-in-steady-mainnet-rows): `BridgeFits` no longer fails by construction from the slot mismatch, and the bridge's partial payments get their own term.
Whether the allowance suffices is still open (pq-orbit-swarm task 324), and the figures below are maximum-count.

```text
pinCallAllowance config state anc fin            (QuorumReserve.lean; read from PQ within depth 4)
old: max 1 (2 * d - 3) * quorumReserve config state anc
new: max (quorumReserve config state anc)
         (max 1 (2 * d - 3) * quorumReserve config (atEpochEnd state) fin)
       + pinBridgeBound state fin + 6 * pinCohort state fin + pinSeparatorTerm state fin
     where d := pinDepth state fin

new: atEpochEnd state := { state with slot := epoch * SLOTS_PER_EPOCH + (SLOTS_PER_EPOCH - 1) }
new: pinPartialsDue state fin := fin's pending partial withdrawals with
       withdrawableEpoch ≤ epoch(state) + 1                                   -- [] before Electra
earlier: pinBridgeBound state fin := 3 * Σ (pinPartialsDue state fin), amount
         -- superseded by pq-orbit-swarm task 322: five times the envelope exposure below
new: pinSeparatorTerm state fin :=
       6 * Σ v ∈ (pinPartialsDue state fin).map validatorIndex, balanceAt fin v
```

`pinReserve`, `PinBalanceDriftWithin`, `BridgeFits`, `PinBranchDriftWithin` and the headline keep their statement text; their meaning changes through `pinCallAllowance`.
Before PQ, and from PQ past depth 4, nothing changes.
`quorumReserve_le_pinReserve` keeps its statement through the outer `max`.
The two arms read different queues, `anc`'s and `fin`'s, so `nP` alone does not decide which arm is larger; in the steady rows below nothing is queued and the full-epoch arm is the larger.
The earlier `pinBridgeTerms_of_none` is superseded by pq-orbit-swarm task 322's `pinBridgeTerms_of_no_exposure`, which also requires an empty envelope.

- **The slot.** `atEpochEnd` moves the call's state to its epoch's last slot, so `nP = SLOTS_PER_EPOCH` in `debited` and `creditedP` at every slot, on presets whose `SLOTS_PER_EPOCH` is a power of two, which covers mainnet and minimal.
  Elsewhere the slot arithmetic in `UInt64` can wrap: with `SLOTS_PER_EPOCH = 3` at slot `2^64 − 1` the last slot wraps to slot 1 of epoch 0, so `nP = 2`.
  The Lean keeps `atEpochEnd`; a generic preset that needs a full `nP` would parameterize the reserve's block count instead.
  Its partials are read at `fin`, as `Run.pinEndReserve` reads them, so both sides read one queue.
- **The bridge.** The earlier `pinBridgeBound` charged three times the amounts due in the window from `fin`'s queue, once for branch B and twice for branch A.
  It is superseded by pq-orbit-swarm task 322; see [the envelope definition](#the-task-322-envelope-definition).
  The other repricing sources that task 270 lists stay OPEN inside `BridgeFits`: the other effective-balance changes and the repricing of native credits.
  A term is added for each once it is bounded (task 322).
  The cohort's cap uplift has its own term.
- **The separator's falls.** A validator with a partial due can fall at a branch's first epoch end by its effective balance, weighed three times on each branch.
  `pinSeparatorTerm` charges six times its whole effective balance at `fin`.
  It is 0 when nothing is due.
- **The uplift.** `6 · pinCohort` charges the cohort's caps, which bound each member's `(cap − EB_split)⁺`.
- **No depth guard.** At depth 2 neither ledger has an update, so the bridge itself is 0 there; the two terms only add allowance.
  In the trace below that is 47,616 + 98,304 = 145,920 ETH the bridge cannot use, which is sound but costly: it turns the overlay free seat at depth 2 and 80% negative.
  OPEN for the integrator: whether the terms apply only from depth 3. No guard is added without a ruling.

**Neither term is proved yet.** The proof leaf (task 324, or a follow-up of task 319) must show `bridge ≤ pinBridgeBound` for the partial-payment source and the separator falls `≤ pinSeparatorTerm`, or stop and report a separator.
A constant would not do: eight partials are paid per payload, so up to 256 per epoch, and from PQ a validator can fall from 8,192 ETH to 32 ETH.
Under the same per-validator accounting, 256 such validators give a first-end excess of the order of `2 · 3 · 256 · 8,160` ≈ 12.5M ETH, an estimate, not a reached witness; the terms read at `fin` grow with the queue.
**A case the separator obligation must exclude or charge: a rise after `fin`.**
`pinSeparatorTerm` reads the balance at `fin`, but a validator with a partial due can rise before it is paid.
For example, it has effective balance 64 ETH at `fin` and an old 1,984 ETH partial due; a deposit or a consolidation onto it then lifts it toward 8,192 ETH before the payment, so its fall at the first end exceeds `6 · 64`.
Whether this is reachable is not checked; task 324 must rule it out or add a term for it.

**The origin-deficit sample for pq-orbit-swarm task 322.**
Measured set: validators active and unslashed at epoch 495,500 (mainnet slot 15,856,016, from a public beacon API, not recomputed from SSZ), 722,237 keys, 0 above the downward margin.
It is a superset of the keys of the event set that were active at that epoch.
It does not measure keys that activate later, nor any future PQ event set.
The request to `https://ethereum-beacon-api.publicnode.com` used state root `0x65db2f64702a4d2fcf8532da044ba20ae2ac4fef6b60d81796f6fc172a213f93`.
The response was non-optimistic and not finalized when retrieved.
The measured keys above the 250,000,000 Gwei downward margin have total deficit 0 Gwei and add 0 ETH at coefficient 5, including an increment per selected key.
The proposed deficit term remains restricted to keys of charged admissions and displacements, active and unslashed at the epoch the update writes; partials and deficits are read at `fin`.
This sample does not prove that term's bound or discharge the other repricing sources.

#### The task 322 envelope definition

The ruled envelope selects registry entries at `fin` that are unslashed, have `exitEpoch > epoch(fin)`, and have a partial due or a deficit above the downward margin.
Its charge is five times the sum of each selected key's due amount, origin deficit and `INCREMENT − 1` Gwei.
The branch-local sum still uses only charged admission and displacement keys.
`PinBridge.restricted_sum_le` proves that this sum is covered by the envelope for actual pin-branch updates, using queue validity, permanent slashing and preservation of assigned exits.
The covering and native-credit lemmas assume `MIN_SEED_LOOKAHEAD = 1`; the [preset controls](review/pq-ring-fcr-pin-allowance-tighten/NonPartialControl.lean) discharge it for mainnet and minimal with `decide`.
Activity and slashing are read at the epoch that the update writes, two epochs after its input's epoch; partials and deficits stay read at `fin`.
`PinBridge.effective_le_origin_max` proves the origin maximum under the isolated no-increase condition, and `effective_loss_le_of_payment_floor` proves the joint price bound on a PQ run with a payment floor.
Cap monotonicity discharges the cap alternative, including the intermediate state before fork upgrades.
`Run.pinPartialPaid_net_of_pq` bounds actual partial payments plus the remaining due queue by the origin's due queue, preserving multiplicities; `effective_loss_le_due_of_payment_floor` uses this amount in the isolated price bound.
`PinBridge.partialDueAmount_eq_dueAmount` equates `pinPartialDueAmount call fin v.toNat` with `PinPartialQueue.dueAmount` on `fin`'s queue at cutoff `epoch(call) + 1`, including entries exactly at the cutoff.
`PinBridge.spend_le_native_add_five` proves the coefficient 5 for admission and displacement spend given the per-event price bounds: unions charge each key once, whereas repeated native events only increase the subtracted sums.
To connect its free `exposure` to the restricted sum, exposure must be zero off `chargedKeys`; uncharged keys therefore need `price ≤ effective` with no allowance, which remains an OPEN repricing premise.
`PinBridge.native_credits_le_removed` proves that native departures charge a key at most once within three epochs, with at most two updates and the per-event price comparison still an input.
These close the envelope, queue, coefficient and credit-multiplicity obligations of pq-orbit-swarm task 322, as scoped by the integrator.
They do not establish an unrestricted price bound or discharge `BridgeFits`.

**OPEN: non-partial repricing remains inside `BridgeFits`.**
Rewards, penalties and other balance debits or credits between `fin` and an event are not charged to the envelope.
For example, a non-cohort key at effective = actual = 8,192 ETH at `fin`, with nothing due, reprices to 8,191 ETH after a debit of 250,000,001 Gwei.
At exactly the 250,000,000 Gwei downward margin it keeps 8,192 ETH; the first-update amount 665,900,413 Gwei used in the EthLib PR 73 review also gives 8,191 ETH.
Conditional on first-update admissions on both branches and zero other price differences, the bridge contribution is `2 · 1 + 1 · 1 = 3 ETH`, while the envelope charge is zero.
The [kernel controls](review/pq-ring-fcr-pin-allowance-tighten/NonPartialControl.lean) evaluate the actual scalar update and arithmetic; they do not construct reached memberships, an entire epoch's penalties or a counterexample to the complete signed `BridgeFits` inequality.
No no-penalty premise is added, and no other budget is spent on this contribution.
Joint allocation with the reserve's loss and gain terms is a separate follow-up; the unrestricted payment floor, native-credit price comparison and joint cohort budget remain OPEN.
The joint allocation, the cohort budget and the native-credit comparison are priced and their coefficients proved in [the task 331 entry](#from-pq-the-pin-charges-the-bridges-non-partial-repricing-jointly-with-the-reserves-gain-and-loss).
`effective_kept_of_constant_balance` carries a constant-actual-balance premise along the balance path, together with its origin maximum, within-band deficit, alignment, activation, invariant and cap premises.
It does not discharge the OPEN uncharged-key price comparison for arbitrary runs.
The cohort uplift split at `effective_split` stays OPEN and joins the follow-up on joint allocation with the reserve's loss and gain terms.

**Depth two: no ledger updates, but the separator guard is still OPEN.**
`PinBridge.bridge_nonpositive_of_depth_two` proves that both actual branch-update lists are empty, so their signed bridge is nonpositive regardless of prices.
This says nothing about the counted branch's epoch-end balance fall, which may read earlier due payments.
Dropping both conditional terms needs the separate timing argument for those reads, so neither term is dropped here.

| Statement | Before | After | Reason and proof |
| --- | --- | --- | --- |
| `pinBridgeBound` | Three times the finalized queue's due amounts | Five times the envelope's per-key payment, origin deficit and rounding allowance | The coefficient, rounding and origin-deficit separators on pq-orbit-swarm task 322 invalidate the old partial-only allocation; the envelope comparison is proved, while the complete price bound remains unfinished. |
| The zero-conditional-terms lemma | `pinBridgeTerms_of_none`, requiring no due entries | `pinBridgeTerms_of_no_exposure`, also requiring an empty envelope | An earlier paid withdrawal may leave a stale effective balance after its queue entry is removed; the new lemma unfolds both terms to zero. |
| `pinBridgeEnvelope` | Absent | Fin registry keys, unslashed and not exited, with a due partial or above-band deficit | The call-readable superset in `restricted_sum_le`. |
| `pinBridgeExposure` | Absent | Per-key due amount + positive origin deficit + increment minus one Gwei | Separates the payment, deficit and rounding charges. |
| `pinOriginDeficit` | Absent | Positive effective-minus-actual balance at `fin` | Keeps an inherited deficit after its queue entry is removed. |
| `pinPartialDueAmount` | Absent | Sum of one key's partial amounts due by `epoch(call) + 1` | Retains repeated queue entries. |
| `PinBridge.chargedKeys` | Absent | Exposed keys among admissions on A/B and displacements on B | Restricts the event sum covered by the envelope. |
| `Run.partialsDue_subset_of_pq` | Absent | Due entries on a PQ run are inherited from the origin queue | Requires a cutoff before the origin epoch plus the withdrawal delay. |
| `Run.pinPartialPaid_le_due_of_pq` | Absent | Actual partial payments are bounded by the origin due amount | Requires the short cutoff and the endpoint epoch at most that cutoff. |
| `PinBridge.cap_le_on_balance_path` | Absent | The origin withdrawal cap bounds every balance-path cap from below | Assumes `CapOrder` and an origin registry entry; includes pre-upgrade slot states. |
| `PinBridge.updates_nil_of_next_epoch` | Absent | A PQ pin branch ending by the next epoch has no updates | The branch ledger's length proves the result. |
| `PinBridge.effective_kept_of_constant_balance` | Absent | Effective balance cannot fall under the stated constant-balance and origin/cap premises | Its constant-balance premise remains OPEN for unrestricted runs, as explained above. |
| `PinBridge.partialDueAmount_eq_dueAmount` | Absent | The envelope and queue ledger amounts agree at cutoff `epoch(call) + 1` | Unfolds both sums from Electra onward. |

The [complete before/after matrix](review/pq-ring-fcr-pin-allowance-tighten/matrix.md) reports every PR 69 steady and trace row at depths 4 and 2 and participation 80% and 90%.
It is regenerated by `matrix.py`, using the landed PR 77 inputs and checking their reserves to the Gwei.
Steady margins do not change; the eight-key trace's charge rises from 47,616 to 79,399.999999960 ETH at both depths.
The increment is 31,744 ETH from coefficient 5 and 39.999999960 ETH from eight rounding allowances.
Threshold confirms in all these arithmetic cells; free seat confirms in the steady cells and in trace cells at 90%, but not at 80% with the trace.
Its trace margins at 80% move from −114,817.852398360 to −146,601.852398320 ETH at depth 4 and from −32,742.770479672 to −64,526.770479632 ETH at depth 2.
The three small-core rows remain non-confirming because of the core charge; the 512-compounding reserve is still only a lower bound.

The same report gives the ruled branch weights separately: `A = 3V − current − T` lies in `[−4, 2]`, and `B = 3O − 2C` lies in `[−2, 3]`.
Thus branch A needs `2·gain + 4·loss` and branch B `3·gain + 2·loss`, with maximum end counts `(2, 3)` at depth 4 and `(0, 1)` at depth 2.
Their totals are `13·gain + 14·loss` and `3·gain + 2·loss`.
The projected columns hold the original registries fixed; they do not include task 324's separate orbit-scale and pending-activation changes.
Task 324 owns the producer and weighted reserves; this contribution neither duplicates those lemmas nor changes the production branch weights.
The original free-seat registry is not a mainnet-size registry: task 324's composition and activation qualifications still apply.

At mainnet slot 15,856,211, epoch 495,506, offset 19, the measured envelope has 0 keys, total exposure 0 Gwei and charge 0 ETH.
The unfiltered response contains 2,422,433 validators, including 722,111 active unslashed validators and 92 pending validators; no unslashed, not-yet-exited validator has a deficit above 250,000,000 Gwei.
The pending-partial queue contains 1,595 entries over 1,532 distinct indices, totalling 97,401,039,607,783 Gwei, with the first due at epoch 495,511.
No entry is due by 495,509, the latest bridge cutoff for a depth-4 call with this state as `fin`, or by the depth-2 cutoff 495,507.
The comparison count of currently active, unslashed validators above the downward margin is also 0.

This is a measured set at that state, served by `https://ethereum-beacon-api.publicnode.com`, not recomputed from SSZ.
The validators were fetched on 2026-12-12 from 18:03:01 to 18:03:31 UTC, and the queue from 18:03:01 to 18:03:02 UTC, using state root `0xcf7040b4b8b4f807dcb99a1a24ba8536c97c2bfe0e6076afc31d42412ba5f578`.
The responses were non-optimistic and not finalized at retrieval.
The canonical header returned by `https://lodestar-mainnet.chainsafe.io` matches the first provider's header, including the state root.
The [measurement provenance](review/pq-ring-fcr-pin-allowance-tighten/mainnet-15856211/README.md) links the external validator archive and retains its hash, the small responses and the queue CSVs.
The served state was not finalized, so the archive is provenance only and is not part of the library's Git history.
These measurements do not identify a future PQ event set or establish that any row confirms under the remaining proof obligations.

The retained queue spans 6,054 withdrawable epochs, from 495,511 through 501,564, with entries in only 250 epochs.
Across all 6,050 complete five-epoch windows, including intervening zero epochs, the maximum scheduled amount is 2,828.269156026 ETH at 501,101–501,105, the median is 0, and the mean is 80.496708920 ETH.
There are 5,101 empty windows.
Holding the registry and origin deficits fixed at the measured state, the maximum window selects two keys with zero deficit and costs 14,151.345780120 ETH at coefficient 5.
It leaves −408.345780120 ETH against the supplied +13,743 ETH zero-whistleblower, nothing-scheduled reference; the median window costs 0.
The four-epoch maximum is 2,600 ETH, with charge 13,014.999999985 ETH and residual +728.000000015 ETH.
These are scheduled-payment sensitivities, not future finalized states: they exclude new requests, unpaid backlog and future deficits, and prove no depth guard or reached-run failure.
The saved per-epoch and rolling-window reports reproduce the figures, independently checked by SQL aggregation.

**Before the envelope change: the eight-validator trace of task 270**, eight 2,048 ETH validators each with 1,984 ETH due at `fin`, labelled as a trace, not an allowance.
Under EthLib PR 77's definition, `pinBridgeBound` was `3 · 8 · 1,984` = 47,616 ETH, the trace's admission contributions before offsets, and `pinSeparatorTerm` was `6 · 8 · 2,048` = 98,304 ETH.
At depth 4 the branch side of `BridgeFits` rises by 150,528 ETH: the bridge 47,616, two first-end falls of 49,152 and three later ends of 1,536.
The allowance rises by 153,600 ETH: 47,616 + 98,304 + the call's five full-epoch reserves of `3 · 8 · 64` = 1,536 each.
`pinSeparatorTerm` charges the whole balance at `fin`, as the integrator ruled on task 319: it is 3,072 ETH above the trace's need, because it also counts the 64 ETH that the call's reserves already read.
Counting it twice is sound; subtracting it, `6 · Σ (balanceAt fin − effective at the call)`, needs a proof that each first end's `quorumReserve` counts those validators, the per-key decomposition of task 324, and may follow it with a PQ-FORK row.
That tightening differs from a literal reading of the ruling's "effective at `fin`": at `fin` the balance and the effective balance agree on the part that falls, so that difference would be 0 and charge nothing; the reserves count the validators at the call, so the call is the state to subtract.
The call's five full-epoch reserves are not a separate term: `quorumReserve` is read at the call's own state, which holds the eight at 64 ETH.
At depth 2 the call, in the split's epoch, reads the eight at 2,048 ETH, so its one reserve holds 49,152 ETH, and both terms add to that.

#### Mainnet baseline before the task 322 envelope

The following table preserves the PR 77 baseline; the current before/after matrix is linked above.
`review/pq-ring-fcr-p-allowance/pin_allowance.py` computes it with an integer model of `quorumReserve` written apart from the code, and reproduces EthLib PR 69's reserves to the Gwei.
The pin reserve is the allowance, the core charge at an empty cohort and the call's turnover; the slack is the margin `(3p − 2)·C0` less it.
Every overlay term enters the reserve side; the margin is fixed.
Nothing is queued in the steady rows, so both new terms are 0 there; the steady rows are computed.
**The overlay columns are the steady state plus the trace's additive terms, not a reachable state priced end to end.**
They queue the eight-validator trace, due in the call's epoch E, and add its reserve fall as ruled (`3 · 8 · 64` ETH at depth 4, `3 · 8 · 2,048` ETH at depth 2) without building the overlay state; a penalty or the rounding of the remaining balance can make the reserve's actual fall smaller.
The windows match the Lean: `quorumReserve` reads partials due by E, and `pinPartialsDue`, so the bridge and separator terms, reads those due by E + 1.
A partial due at E + 1 enters both new terms and not that reserve's fall.
The 512-compounding row's turnover is 49,152 ETH: its 512 orbit(E−1) members entered core(E), which equals core(E+1), and displaced 512 members of core(E−1) at 32 ETH, weighted three times.
A well-formed orbit(E−1) is disjoint from core(E−1), so that row cannot have zero turnover; EthLib PR 73's table at `fd7b39b18` agrees.

| Row | Depth | Quorum reserve, full epoch | Allowance | Core charge + turnover | Slack 80% | Slack 90% | Overlay slack 80% | Overlay slack 90% |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Threshold | 4 | 23,769.589465088 | 118,847.947325440 | 251,904.000000000 | 4,662,412.852674560 | 8,437,286.452674560 | 4,508,812.852674560 | 8,283,686.452674560 |
| Threshold | 2 | 23,769.589465088 | 23,769.589465088 | 203,776.000000000 | 4,805,619.210534912 | 8,580,492.810534912 | 4,610,547.210534912 | 8,385,420.810534912 |
| Quiet | 4 | 18,737.679801632 | 93,688.399008160 | 251,904.000000000 | −266,949.199008160 | −207,966.799008160 | −420,549.199008160 | −361,566.799008160 |
| Quiet | 2 | 18,737.679801632 | 18,737.679801632 | 203,776.000000000 | −143,870.479801632 | −84,888.079801632 | −338,942.479801632 | −279,960.079801632 |
| 512 compounding | 4 | 18,743.444110112 | 93,717.220550560 | 301,056.000000000 | −316,130.020550560 | −257,147.620550560 | −469,730.020550560 | −410,747.620550560 |
| 512 compounding | 2 | 18,743.444110112 | 18,743.444110112 | 252,928.000000000 | −193,028.244110112 | −134,045.844110112 | −388,100.244110112 | −329,117.844110112 |
| Both orbits of 8,192 ETH | 4 | 56,477.579537056 | 282,387.897685280 | 251,904.000000000 | −455,648.697685280 | −396,666.297685280 | −609,248.697685280 | −550,266.297685280 |
| Both orbits of 8,192 ETH | 2 | 56,477.579537056 | 56,477.579537056 | 203,776.000000000 | −181,610.379537056 | −122,627.979537056 | −376,682.379537056 | −317,699.979537056 |
| Free seat | 4 | 18,854.770479672 | 94,273.852398360 | 260,096.000000000 | 38,782.147601640 | 333,646.147601640 | −114,817.852398360 | 180,046.147601640 |
| Free seat | 2 | 18,854.770479672 | 18,854.770479672 | 211,968.000000000 | 162,329.229520328 | 457,193.229520328 | −32,742.770479672 | 262,121.229520328 |

- **Confirming, steady:** the threshold row at both depths and shares; the free-seat row at both depths and shares (at depth 4 and 80%, +38,782.148 ETH).
- **With the trace queued:** the threshold row still confirms; the free-seat row confirms only at 90%.
- **Not confirming:** the three rows of a 6,144 × 32 ETH core everywhere, because of the core charge (`pinCoreCharge_mainnet_stress`).
- The overlay is a stress overlay, not a reachable witness.
- No run is known in which the partials due in the depth-4 window exceed the trace's; the 12.5M ETH order of magnitude stays an estimate.

### From PQ the pin charges the bridge's non-partial repricing jointly with the reserve's gain and loss

**Status: pq-orbit-swarm task 331, the joint allocation; integrator rulings on task 331 (r1600 and the cohort and due-class rulings), the shared definition agreed on task 324; cross-family review pending.
The per-key coefficients are proved; the definition that charges them, `pinCallAllowance`, and the branch side of `BridgeFits` are task 324's change, which reads them.
`price ≤ effective` for uncharged keys stays OPEN by name.**

The bridge reprices a key at the input of a core update, after that epoch end's effective-balance update.
Shape (a)'s end reserves already weigh the same key's change at that end through its drift weight.
So the two coefficients add, key by key and end by end, and shape (a)'s per-end weights (A `2·gain + 4·loss`, B `3·gain + 2·loss`) would be spent twice.
`PinJoint.ends_depth4` and `PinJoint.ends_depth3` (`FastConfirmation/PinJointCoefficients.lean`) bound the sum over every admissible membership by `decide`; `*_tight` gives a witness for each extra weight.

| End (maximum count of ends) | Falls: need | Shape (a) | Rises: need | Shape (a) | Witness |
|---|---:|---:|---:|---:|---|
| d4, A, end S | 5 | 4 | 2 | 2 | Admitted on A, not a voter, outside the call's next core |
| d4, B, end S | 5 | 2 | 6 | 3 | Falls: displaced, then admitted again; rises: see below |
| d4, B, end S+1 | 3 | 2 | 6 | 3 | Falls: admitted at the second update; rises: credited at it while a counted quorum voter outside the call's voters |
| d3, B, end S | 3 | 2 | 6 | 3 | The same patterns at B's one update |
| d2 | — | — | — | — | No update on either branch |

The extra weights, as ruled: on falls, `+1` at A's first end and `+3 / +1` at B's first two ends at d4, `+1` at B's first end at d3, charged on the falls part of `loss` (F).
On rises, `+3` at each B end before an update, charged on R, the rises of keys that already exist: `gain − joining − coreJoining`.
R keeps `depositCredit` until a PR proves that no branch event charges the rise of a key that is not yet active.
In the allowance the extras total `5·F + 6·R` at d4, `F + 3·R` at d3 and 0 at d2; the weights bind per key and per end, with no pooling across ends or branches.

**The uplift: two classes, each with its own proved coefficient.**
A key priced above its split balance by `u` adds `u` times `−A − B` to the drift, plus the bridge's admission and displacement weights, once per set, less its credit weights.
`PinJoint.cohort_coefficients` gives 8, 6 and 3 at depths 4, 3 and 2 for the near-exit cohort, whose keys exit by the epoch after the call's, so A writes no core of that epoch with them.
Those values take the counted state one epoch after the call; `BridgeFits` also allows it in the call's epoch, where B's counted core is B's own core of that epoch: the call's current core at d2 and d3, and a core B wrote itself at d4.
`PinJoint.coefficients_same` covers that reading: both classes stay within 8 at d4 and within 5 at d3 and d2, so **the cohort's coefficient at d2 is 5**, not 3.
The witness is a cohort key in the call's current core, outside its next core, not a voter: `−A − B = 3 + 2`.
The split is in `fin`'s epoch in these enumerations; a later split shortens both branches to a smaller depth's structure, whose bounds are no larger.
`PinJoint.due_coefficients` gives 9, 7 and 6 for the keys outside the cohort with a partial due at `fin`, where no membership is excluded.
The uplift is `cap − effective_split`, the rise above the split's balance; task 322's envelope pays the gap below it, so neither is charged twice.
The two classes are disjoint by definition, in task 324's PR: the due class is the keys outside the cohort, so a cohort key with a partial due is charged the cohort's coefficient, which holds for every cohort member.

```text
uplift term in pinCallAllowance and on the branch side of BridgeFits (task 324's change)
old: 6 · pinCohort                                   (branch side: 6 · pinUplift, and the bridge's cohort prices)
new: coef_cohort(d) · Σ_cohort cap + coef_due(d) · Σ_due cap
     coef_cohort 2, 3, 4 = 5, 6, 8;  coef_due 2, 3, 4 = 6, 7, 9;  the bridge prices every key at its split balance
extra per-end weights (task 331)
old: none
new: d4  A end S: +F;  B end S: +3·F + 3·R;  B end S+1: +F + 3·R      d3  B end S: +F + 3·R
```

**The separator for the old cohort charge.** A 32 ETH cohort key with an 8,192 ETH cap has `u` = 8,160 ETH; at d4 it needs `8 · 8,160 = 65,280` ETH against the old `6 · 8,192 = 49,152` ETH.
A 2,048 ETH member with the same cap needs `8 · 6,144 = 49,152` ETH, exactly the old charge; the new charge is `8 · 8,192 = 65,536` ETH.

**The timing guard.** `PinBridge.short_of_depth` proves `epoch(last) ≤ epoch(split) + 3` from `pinDepth pulled fin ≤ 4`, `epoch(last) ≤ epoch(pulled) + 1` and the run from `fin` to the split, all hypotheses of `BridgeFits`.
That is the premise `short` of `native_credits_le_removed`: at most two updates.
Native credits need no extra term: the departure coefficients are inside the rise maxima above, so `6 · R` pays them once the departed-rise lemma holds.

**Mainnet, free seat at d4, steady rows (`review/pq-ring-fcr-p-joint/joint.py`).**
F is 0 on every named row: no key's penalty crosses the downward band at the rows' balances.

| Row | 80%, shape (a) | 80%, + 5·F + 6·R | 90%, + 5·F + 6·R |
|---|---:|---:|---:|
| Light orbit (32 ETH) | +10,564.816 | **+3,506.951** | +298,370.951 |
| 34.8M ETH active | −96,688.290 | **−153,184.847** | +141,679.153 |
| 34.8M ETH, whistleblower reward 0 | +13,743.358 | +8,215.254 | +303,079.254 |
| 34.8M ETH, reward 0, 128 ETH/epoch activations | +12,079.358 | +6,551.254 | +301,415.254 |
| 34.8M ETH, reward 0, one 8,192 ETH key at E+1 | −92,752.642 | −98,280.746 | +196,583.254 |

The light-orbit seat at d4 / 80% still confirms, thinly; no row changes status.
If the departed-rise lemma fails, R becomes `gain`, and the light-orbit seat goes to −45,645.049 ETH at d4 / 80%.

**The 8-key partial-due trace**, eight 2,048 ETH keys with an 8,192 ETH cap and 1,984 ETH due at `fin`, on the light-orbit seat, is the accepted three-term overlay: steady state plus the envelope, separator and due terms, with the call's full-epoch loss and F held steady, not a fully repriced trace.
At d4 the due term adds `9 · 65,536 = 589,824` ETH to task 322's envelope (79,400 ETH) and the separator term (98,304 ETH): −764,021.049 ETH at 80% and −469,157.049 ETH at 90%.
At d2 it adds `6 · 65,536 = 393,216` ETH: −417,941.382 and −123,077.382 ETH.
It costs 0 on the named rows, which hold no due partial and no cohort.
**The integrator accepts this as the result for the cap form.** The light-orbit free seat at d4 / 80% goes from +3,507 to −764,021 ETH, and with these eight keys it fails at both tested depths (4 and 2) and both shares; d3 was not priced.
Tightening the due class to its reachable rise, through the deposit and consolidation churn, is pq-orbit-swarm task 332.

**The producer's obligations.** The enumerations assume four membership facts, which task 324's producer owes for reached runs: a voter is in the call's current core; a counted quorum voter outside the call's voters is in B's counted current or previous core; a key that left the candidates at an update is in that update's read core and in no later written core; a cohort key is outside the core that A writes for the epoch after the call's.

**One cohort member under the new charge**, on the light-orbit seat, other inputs fixed. A real member also enters `pinCoreReserve`'s `7 · pinCohort`, so its total charge is the uplift coefficient times its cap plus `7 · cap`.
A member with an 8,192 ETH cap, whether its split balance is 32 or 2,048 ETH, costs `65,536 + 57,344` ETH at d4: the seat goes to **−119,373.049 ETH** at 80% and +175,490.951 ETH at 90%. The uplift alone, with the core charge's cohort held at zero, gives −62,029.049 and +232,834.951 ETH.
At d2 it costs `40,960 + 57,344` ETH: +54,674.618 ETH at 80% and +349,538.618 ETH at 90%.
A 32 ETH member with a 32 ETH cap costs `256 + 224` ETH at d4: +3,026.951 ETH at 80%.

**The per-key fall lemma is pending.** The falls extras pay a charged key's non-partial fall only if that fall at an end is within the key's own `fall i` share of F, the per-key form of the L11(b) bound, which is task 324's.
If it fails, the falls extras charge the whole `loss` in place of F: `5 · loss` at d4, which moves the light-orbit seat at 80% from +3,506.951 to +3,255.828 ETH and changes no row's status (`joint.py`).
Task 322's separator checks an arithmetic debit of 250,000,001 Gwei past the downward margin, not the debit's cause on a run.
`BridgeFits`' clean-core hypotheses keep every held core member unslashed at both branch ends, which excludes a slashing debit, and the key has nothing due, which excludes a partial payment.
If the debit is an epoch penalty, `fall i` bounds it through `penalty i` (base reward times scale, inactivity and sync), so it lands in F, not in `loss`'s per-slot term.
A bound for every debit is the pending per-key fall lemma, so this allocation to F is conditional on it.

**The departed-rise lemma is pending.** It needs task 324's pin-only riser set: a departed key may activate only at the core it then leaves, so at an earlier end it is a pending key, not an `upcoming` one.
Until it is proved, the rise extras charge R as ruled, and if it fails they fall back to `gain`.

### `BridgeFits` against the ruled allowance on the steady mainnet rows

**Status: a computation of pq-orbit-swarm task 320 (P-balance 4b), with no statement change; GPT cross-family review taken on 3acbb8dfc, and the integrator's accounting ruling on task 319 applied.
Against PR 72's coded allowance, `BridgeFits` leaves the bridge and the cohort uplift no room at the maximum count of epoch ends, so it fails wherever either is positive. Against the allowance that the integrator ruled, as EthLib PR 77 codes it ([entry](#from-pq-the-pins-allowance-reads-a-full-epoch-and-the-partials-due-at-the-finalized-state); landed at 6e3917bd3, merged in d6a988ca4), it holds in every steady row and in every row with the eight-validator trace queued, at depths 4 and 2. These are maximum-count figures on steady states and a conditional trace, not reached runs, and neither new term is proved (pq-orbit-swarm task 324). The steady rows assume zero net ledger repricing, and the trace rows add the trace's falls instead of deriving them from the payment of a partial.**

`BridgeFits` is EthLib PR 72's, landed at 928210b00, whose Lean equals 43143d2d4 apart from comments.
It asks that `pinLedgerBridge`, plus `Run.pinEndReserve` on each branch (one quorum reserve per epoch end the branch crosses, read against `fin`), plus `6 · pinUplift`, is at most `pinCallAllowance`.
PR 72 codes the allowance as `max 1 (2·d − 3)` quorum reserves of the call's state, read against `anc`.
The earlier ruled allowance read that reserve at a full epoch against `fin`, and added `pinBridgeBound` (three times the partials due at `fin`), `pinSeparatorTerm` (six times the whole balance at `fin` of each validator with a partial due) and `6 · pinCohort`.
That bridge definition is superseded by pq-orbit-swarm task 322; see [the envelope definition](#the-task-322-envelope-definition).
`review/pq-ring-fcr-p-balance-fit/bridge_fit.py` computes every figure below, exact in Gwei; `bridge_fit.md` beside it is its output and gives every count of ends.

**What the table models.**
Each row of [the reserve table](#the-pq-quorum-reserve-reads-the-pq-cap-the-next-core-and-the-orbit-scale) is a steady state: every reserve, read against `fin` with nothing queued, equals the row's reserve.
At depth `d` branch A crosses `a ≤ d − 2` epoch ends and branch B `a` or `a + 1`; the maximum count, `2·d − 3`, equals the allowance's factor.
A branch's ledger has one update fewer than its ends (`PinBranchUpdates`, `PinJustifiedPq.lean`; one update per epoch crossed, `CoreChain.lean`).
With the call at its epoch's last slot and nothing queued, the coded and the ruled allowance are equal; at an earlier slot the coded one is smaller ([the slot finding](#from-pq-the-pins-allowance-is-one-quorum-reserve-per-epoch-end-and-bridgefits-names-the-bridges-fit)).
Participation is not an input of `BridgeFits`; it enters only the vote margin below.

**The rows as stated.**
Nothing is queued, exits or departs, so the cohort is empty, the bridge is 0 and both conditional terms are 0.
That the bridge is 0 is an assumption of these rows: an empty queue and no departures do not remove the price differences of admissions and displacements, so the rows assume zero net ledger repricing (pq-orbit-swarm task 322).
The slack is the spare reserves, `(2·d − 3 − a − b) · reserve`: 0 at the maximum count and positive below it, in every row at depths 4 and 2.
Under PR 72's coded allowance one cohort member makes it negative wherever its cap exceeds its split balance: by 36,864 ETH in the threshold row and 12,096 ETH in the 512-compounding row.
Under the ruled allowance `6 · pinCohort` charges each member's cap, at least its uplift, so a cohort fits.

**The trace, conditional.**
Like PR 77's overlay, the trace adds its terms to the steady state; it is not a state priced end to end, and penalties and rounding of the eight are not modelled.
The trace is the eight-validator separator of [the ledger-bridge entry](#the-conditional-separator-of-the-old-law), queued at `fin` on each row, with the split at its epoch `c`; no row is shown to reach it.
Every reserve reads the eight at its own state, with their 1,984 ETH partials due in `fin`'s queue, so `fall` charges each one's whole effective balance three times: 3 · 8 · 2,048 = 49,152 ETH in epoch `c` and 3 · 8 · 64 = 1,536 ETH after its end.
The overlay adds these falls as stress terms; it does not derive them from the payment of a partial.
That holds for the call's full-epoch reserve and for each branch's end reserves alike, so each branch's first end carries 49,152 ETH and each later end 1,536 ETH, inside that end's reserve.
The bridge is an admission at the update that ends `c`, a branch's first update, so it needs two ends on that branch: 31,744 ETH on A and 15,872 ETH on B, 47,616 ETH at the maximum count of depth 4, 0 at depth 2.
The earlier `pinBridgeBound` was 3 · 8 · 1,984 = 47,616 ETH and `pinSeparatorTerm` was 6 · 8 · 2,048 = 98,304 ETH, the whole-balance form the integrator ruled until task 324 proves the per-key decomposition.
That bridge definition is superseded by pq-orbit-swarm task 322; see [the envelope definition](#the-task-322-envelope-definition).
At depth 4 and the maximum count the allowance rises by 5 · 1,536 + 47,616 + 98,304 = 153,600 ETH and the branch side by 47,616 + 2 · 49,152 + 3 · 1,536 = 150,528 ETH, a slack of 3,072 ETH: the 64 ETH that the call's reserves already read, counted twice, which is sound.

| Row | Reserve per end | Depth 4, max (2, 3): steady | Depth 4, max: trace | Depth 4, least trace slack below max | Depth 2, max (0, 1): steady | Depth 2, max: trace |
|---|---:|---:|---:|---:|---:|---:|
| Threshold | 23,769.589 | 0 | 3,072 | 28,377.589 at (2, 2) | 0 | 145,920 |
| Quiet | 18,737.680 | 0 | 3,072 | 23,345.680 at (2, 2) | 0 | 145,920 |
| 512 compounding | 18,743.444 | 0 | 3,072 | 23,351.444 at (2, 2) | 0 | 145,920 |
| Both orbits of 8,192 ETH | 56,477.580 | 0 | 3,072 | 61,085.580 at (2, 2) | 0 | 145,920 |
| Free seat | 18,854.770 | 0 | 3,072 | 23,462.770 at (2, 2) | 0 | 145,920 |

The figures are the slack of `BridgeFits`, in ETH; no count of ends goes negative.
At depth 2 the trace's allowance carries `pinBridgeBound` and `pinSeparatorTerm` while neither branch's ledger has an update, so the bridge is 0 and the zero-slack steady rows rise to 145,920 ETH.
Under PR 72's coded allowance, read against `anc`, the same trace leaves no room for the bridge or the falls; the earlier figures of this entry were against that form.

**A hypothetical input, not a row as stated.**
An 8,192 ETH orbit member that misses its source and target flags loses 0.665900413 ETH per scaled penalty and falls to 8,191 ETH effective; a second penalty, at the 8,191 ETH base, gives 8,190 ETH.
Branch A's one update sees the first penalty only, and the row's disjoint adjacent orbits give no member two scaled penalties.
Its admission contribution is at most 4 ETH before offsets (A at update 1, B at update 2), or 3 ETH if both admit at update 1; neither is an established continuation.

#### The vote margin under the ruled allowance

The margin is `(3p − 2)·C0`, less `pinCoreCharge` at an empty cohort, `pinTurnover` and the ruled allowance at the maximum count.
The 512-compounding row's turnover is 49,152 ETH.
These figures equal EthLib PR 77's landed `pin_allowance.md` in every row, depth and share, steady and with the trace, as the integrator's ruling on task 319 asked.
"One member" adds a steady cohort member at the row's cap: 7 × cap to the core charge and 6 × cap through `6 · pinCohort`; the free-seat row states no cap.

| Row | Depth | Steady: left 80% | Steady: left 90% | Trace: left 80% | Trace: left 90% | One member: 80% | One member: 90% |
|---|---:|---:|---:|---:|---:|---:|---:|
| Threshold | 4 | 4,662,412.853 | 8,437,286.453 | 4,508,812.853 | 8,283,686.453 | 4,555,916.853 | 8,330,790.453 |
| Threshold | 2 | 4,805,619.211 | 8,580,492.811 | 4,610,547.211 | 8,385,420.811 | 4,699,123.211 | 8,473,996.811 |
| Quiet | 4 | −266,949.199 | −207,966.799 | −420,549.199 | −361,566.799 | −267,365.199 | −208,382.799 |
| Quiet | 2 | −143,870.480 | −84,888.080 | −338,942.480 | −279,960.080 | −144,286.480 | −85,304.080 |
| 512 compounding | 4 | −316,130.021 | −257,147.621 | −469,730.021 | −410,747.621 | −342,754.021 | −283,771.621 |
| 512 compounding | 2 | −193,028.244 | −134,045.844 | −388,100.244 | −329,117.844 | −219,652.244 | −160,669.844 |
| Both orbits of 8,192 ETH | 4 | −455,648.698 | −396,666.298 | −609,248.698 | −550,266.298 | −562,144.698 | −503,162.298 |
| Both orbits of 8,192 ETH | 2 | −181,610.380 | −122,627.980 | −376,682.380 | −317,699.980 | −288,106.380 | −229,123.980 |
| Free seat | 4 | 38,782.148 | 333,646.148 | **−114,817.852** | 180,046.148 | n/a | n/a |
| Free seat | 2 | 162,329.230 | 457,193.230 | **−32,742.770** | 262,121.230 | n/a | n/a |

**Non-confirming rows:** quiet, 512 compounding and both orbits of 8,192 ETH at every depth and share, because of the core charge (`pinCoreCharge_mainnet_stress`); and the free-seat row at 80% with the trace queued, at both depths.
**Steady rows confirm:** the threshold row at both depths and shares, with and without the trace, and the free-seat row at both depths and shares as stated and at 90% with the trace.
So this computation does not show that no steady row confirms.

### A pin riser's rise at a branch end stays within the end's kept rise

**Status: proved for pq-orbit-swarm task 324 (the departed-key rise lemma); the `creditMax` change is accepted by the integrator; cross-family review pending.**
With it, the extra rise weights read `6 · R`, not `6 · gain`.

```text
pinEndRise_le_keptRise                         (PinBranchDrift.lean; from PQ)
  Σ i with pinUpcomingAt z windowEnd i ∧ i ∈ keys, (effectiveAt y i − balanceAt z i)
    ≤ (pinEndGainLoss config z anc windowEnd).keptRise
  hypotheses: those of effectiveRise_le_pq; the blocks up to z fit the slots so far;
              windowEnd ≤ activityFixedEpoch start

effectiveRise_le_pq_risers                     (EffectiveRise.lean; an addition)
  effectiveRise_le_pq's bound over any risers active at P at some epoch in
  [epoch(P), activityFixedEpoch R]; effectiveRise_le_pq is its instance, statement unchanged

effectiveRise_le_pq_risers_inside              (EffectiveRise.lean; an addition)
  the same bound with the registry limit read at each state of the epoch that runs on to y;
  effectiveRise_le_pq_risers is its instance

reserveGainLoss creditMax                      (QuorumReserve.lean)
old: sup over the keys active at epoch + 1 of credit i
new: sup over the risers of credit i          -- quorumReserve unchanged: its risers are those keys

reserveGainLoss config state anc scale riser faller
old: falls := Σ i active at epoch, fall i
new: falls := Σ i with faller i, fall i       -- quorumReserve passes the keys active at epoch;
                                              -- pinEndGainLoss passes its risers

pinUpcomingAt state windowEnd i
old: active at some epoch in [epoch + 1, windowEnd]
new: active at epoch (with epoch ≤ windowEnd), or at some epoch in [epoch + 1, windowEnd]

pinEndFall_le_falls                            (PinBranchDrift.lean; from PQ)
  Σ v ∈ keys, (balanceAt z v − effectiveAt y v) ≤ (pinEndGainLoss config z anc windowEnd).falls
  for unslashed risers of z, the epoch's last state, for any anc; falls ≤ loss

effectiveFall_at_crossing_of_pq                (EffectiveFall.lean; an addition)
  from PQ, the slot that ends the epoch lowers an unslashed key that exits later by at most
  the fall read at z: its balance less any penalty at least its own
```

- **The riser set covers a departed key.** A key that leaves a core it enters later in the window is pending at an earlier end, so it is not active in the next epoch, but `pinUpcomingAt` holds it. `pinUpcomingAt_active` gives the epoch: the later of the next epoch and its activation.
- **The window hypothesis.** The fixed epoch is `epoch + MAX_SEED_LOOKAHEAD`, and the window ends at `epoch(fin) + d − 1`. So the producer needs `MAX_SEED_LOOKAHEAD ≥ d − 1`, the ruled `1 + MAX_SEED_LOOKAHEAD ≥ 4` at depth 4. It is a lemma hypothesis, discharged by `decide` on mainnet and minimal, where the value is 4.
- **Why `creditMax` reads the risers.** The proof charges a debited riser at its own credit. A pending riser can be debited inside the epoch, because the sweep pays balance above the maximum whatever the key's activity. So R has to take its largest credit over the same risers that its headroom and crossings already read.
- **Cost (`review/pq-ring-fcr-p-allowance/credit_max.md`, from `pin_allowance.py credit-max`):**
  - 0 on both free-seat rows (light orbit, and 34.8M ETH active) for every joiner priced. Each already holds an active 8,192 ETH key at orbit scale 1, and a pending key is in no previous orbit, so its credit is no larger.
  - The threshold row with one 8,192 ETH key at E+1 moves: G goes from 19,994.036 to 19,995.801 ETH per end. The margin goes from +4,449,753.698 to +4,449,720.162 ETH at d4 / 80%, which is −33.536 ETH, and by −5.295 ETH at d2.
  - No row changes status. Pending risers contribute only through the credit maximum here, at orbit scale 1.
- **The riser set now holds the keys active in the state's own epoch (accepted by the integrator).** A key active now that exits at the next epoch still rises at this end from deposits, and it is a voter or a counted quorum voter only through its earlier activity. It costs 0 on every priced row, which hold no such key, and `effectiveRise_le_pq` keeps its statement: `effectiveRise_le_pq_risers` takes risers from the current epoch on.
- **The loss's falls read the same risers.** A key of a later core of the call can be pending at an earlier end, and `key_le` charges its fall at weight 4 there. `effectiveFall_le_of_scales_risers` holds for such a key, and `effectiveFall_le_of_scales` keeps its statement as its instance.
- **Each end's fall is read at the epoch's last state.** `pinEndFall_le_falls` applies `effectiveFall_at_crossing_of_pq` at the last state `z` of the epoch, where no block of the epoch is left to pay. The reserve's fall at `z` subtracts the partials that `anc` queues, so it only grows, and the bound holds for any `anc`. So the producer needs neither the withdrawal-delay window from `fin` nor task 322's queue lemma at the ends. A pending key earns no penalty that crosses the downward band at the rows' balances, so this costs 0 on every priced row.
- **R keeps `depositCredit` for good (the integrator's ruling, which settles r1600).** Dropping it needs "no branch event charges a key that is not yet active", and that fails. Separator, in EthLib PR 80's depth-4 bits:
  - a key with `activationEpoch = S + 1` is pending at the end of S, a candidate for S + 1 and S + 2, and in core(S + 1) and B's core(S + 2);
  - it is slashed in S + 1, so it leaves the candidates at B's second update and is outside the counted core;
  - `admissible4` holds, and `endB4First` is `0 + 3 = 3`, so its change at the end of S weighs `+3`, the `3 · R` extra;
  - pending at that end, it earns no reward, and its only rise is an applied top-up, which only `depositCredit` pays.
- The zero-credit route would let `creditMax` read only the active keys again. It is optional, and no longer tied to `depositCredit`.

### From PQ within depth 4, the run gives `PinBranchDriftWithin`, and the headlines take `BridgeFits`

**Status: proved for pq-orbit-swarm task 324 (P-balance 4c); cross-family review pending.**
`PinBranchDriftWithin` keeps the text of EthLib PR 72, and its producer takes only premises the PQ headline already has.
So the headlines' open balance premise within depth 4 is now the bridge's fit alone.

#### Statement changes

```text
Execution.confirmedWalk_end_on_honest_heads_pq (and _of_windowsRead, _mainnet, _minimal and their
  _of_windowsRead forms)
old: (balance : PinBalanceDriftWithin (e := e) g limit)
new: (bridge : BridgeFits (e := e) g limit)
     -- the drift follows from pinBalanceDriftWithin_of_bridgeFits_run; deepBalance is unchanged

pinBranchDriftWithin_of_run                    (PinBranchDrift.lean; new, from PQ)
  PinBranchDriftWithin (e := e) g last
  hypotheses: pq, genesis, anchored, initial, upgraded, room, bounded, long, exitWindow, bands,
              withdrawDelay, caps, activation, ringWindow, delays (all headline premises)

pinBalanceDriftWithin_of_bridgeFits_run        (PinBranchDrift.lean; new, from PQ)
  the same hypotheses and BridgeFits (e := e) g last ⊢ PinBalanceDriftWithin (e := e) g last

drift_eq_sum_keys                              (PinBranchDrift.lean; new)
  the drift of PinBranchDriftWithin without its allowance, in ℤ,
    = Σ v ∈ U, (weightB · (bQ v − p v) + weightA · (bP v − p v))

drift_le_of_ends                               (PinBranchDrift.lean; new)
  per-key bounds on the branches' rises, falls and uplift ⊢ the drift is at most
    2·keptRise_A + 4·falls_A + 3·keptRise_B + 2·falls_B + the uplift charge
```

- **The drift splits per key.** `drift_eq_sum_keys` writes the drift as one term per key, with the branch weights `weightA` and `weightB` of the key's memberships. `key_le` bounds each term, and `keys_sum_le` sums them.
- **The membership cases of the GPT review of EthLib PR 72 are carried.** A key in pulled previous and next but not current weighs 4 on a branch-A fall. A key outside the voters that is only in counted previous weighs 3 on a branch-B rise, since `quorumVoters` spans two epochs.
- **The per-key sums go back to the ends' reserves.** `branch_ends` walks each branch from the split and sums each key's rises into the ends' kept rises and its falls into their falls. `runEndPart_le_pinEndReserve` bounds the weighted parts, 2 and 4 on A and 3 and 2 on B, by `Run.pinEndReserve`. No end's bound is a total that fails to split per key, so the stop condition is not hit.
- **The window ends at `epoch(pulled) + 1`.** Within depth 4 that is at most `epoch(fin) + 3`, so `SeedLookaheadAtLeastThree` keeps it inside each boundary state's fixed epoch.
- **The uplift is charged per key at five times.** Only cohort keys have an uplift, and they leave the call's next core. So each key's uplift weighs at most 5, and `five_le_pinCohortCoeff` puts `5 · Σ uplift` within `pinCohortCoeff · pinUplift`, part of `pinUpliftCharge`.
- **Due keys are charged through the kept rise.** A key outside the cohort has its price equal to its split balance, so its rise after the split is one of the ends' kept rises. The proof reads no `pinDueUplift` term, and `pinDueRise_le_pinDueUplift` stays unproved; that term of the allowance is unused by this producer.
- No figure moves: the allowance and `BridgeFits` keep their statements.

### A held head advances through an epoch that no block ran, given a candidate floor

**Status: new lemmas, cross-family review pending.
No existing statement changes; L3 later gives the PQ headlines a `heldAdvance` form ([L3](#the-receivers-committee-window-read-is-proved-from-the-held-head-advance)).**

**Only the PQ read runs an epoch transition from a held head.**
Before PQ, `Store.getSlotCommittee` (`Consensus/ForkChoice/FastConfirmation.lean`) takes the shuffling from the head state, `store.blockState head`, and cuts the committees with that state's seed under the seed lookahead.
It runs no epoch transition.
From PQ it reads the slot's shuffling source: the head's ancestor at the slot, processed to the start of the slot's epoch with `processSlots config .bls source start` when the ancestor's state is behind.
When no block of the head's chain ran that epoch, this runs the epoch transitions from a held state itself.
L3 (`ReceiverCommitteeWindowsRead`) and L4 (`NearWindowCounts`) read such advances, and leaf L12 supplies them.

**Without a candidate, the epoch transition from a held head fails.**
`pqProposerCandidates_nonempty_of_processEpoch` (`Transition/Totality/CandidateDraws.lean`, new) is kernel-checked.
From PQ, an epoch transition that succeeds had a nonempty `pqProposerCandidates` for the epoch `current + MIN_SEED_LOOKAHEAD + 1`.
Its premises are `MIN_SEED_LOOKAHEAD < MAX_SEED_LOOKAHEAD` and `0 < SLOTS_PER_EPOCH`.
So a held state whose registry has no unslashed validator active in that epoch cannot advance past its epoch end, and a read that needs the advance fails.
The spec halts the same way: phase0 `compute_proposer_index` asserts `len(indices) > 0`, and Gloas `compute_balance_weighted_selection` asserts `total > 0` for `total = len(indices)`.
This is the general case behind L2's `origin` restriction.

The statement is conditional: this entry exhibits no run from genesis that reaches such a held state while meeting the other premises of the headline.
A schedule in which the validators exit would also have to pass the earlier payload timeliness draws, which read the committees of every slot.
Such a chain may halt earlier, on a slot whose committee has no member.
The exit churn from PQ reads the balance of the current attesting set, so no bound on the time to such a state is claimed.

**The floor asks for `SLOTS_PER_EPOCH` candidates, enough for every draw of the epoch to have a list.**
One candidate is enough for the proposer draw.
The same transition draws a payload timeliness committee for each slot of that epoch, from the members of the slot's beacon committees.
Those committees are cut from the attesting set that the transition just wrote, whose core is a subset of the candidates (`computeCoreIndicesFrom_spec`) and whose orbit is drawn from the other candidates.
At least `SLOTS_PER_EPOCH` candidates give every slot a member (`slotCommitteeMembers_ne_empty`), under `MIN_SEED_LOOKAHEAD < MAX_SEED_LOOKAHEAD` and `SLOTS_PER_EPOCH ≤ ORBIT_SIZE`.
The threshold is 32 on mainnet and 8 on minimal.
It is a sufficient condition for the lists to have entries, not a threshold for the draws to end.
The draws still read the seeds and the effective balances ([pq-orbit-swarm task 317](#b-the-held-head-advance-assumes-only-the-proposer-and-payload-draws)).

**The floor is the PQ arm of the floor family, a liveness assumption on the registry.**
`HeldCandidatesFloor (e := e) horizon limit` (`FastConfirmation/HistoricalStatements.lean`, new) sits beside `HeldRunStakeFloor` and `HeldTerminalStakeFloor`.
It covers every held state of an honest store up to the limit, and every epoch end that `processSlots config .bls` reaches from it in an epoch before the horizon.
For each, the candidates of the epoch that its transition draws are at least `SLOTS_PER_EPOCH`.
It quantifies over the states reached, not only the held ones.
During a run of empty epochs the inactivity leak ejects validators, so a held state's candidates do not bound those of a later epoch end.
It replaces the premise `HeldHeadEpochTotal` that leaf L3 had proposed.
A held state with no candidate for its drawn epoch breaks the floor, so the floor excludes L2's all-exit case by assumption.

**The draw premise splits into the floor and a remainder.**
`Transition/Totality/CandidateDraws.lean` (new) adds the split, and leaves `DrawsEnd` and `EpochDrawsEnd` unchanged:
- `CandidatesFill` and `CandidatesFillAtEnds`: the floor, at one state and at each epoch end of a run;
- `EpochDrawsEndOfCandidates` and `DrawsEndOfCandidates`: the draws end once their lists have entries;
- `EpochDrawsEnd.of_candidates` and `DrawsEnd.of_candidates` prove the existing premises from the two.
  From PQ they prove the arms `proposers` and `ptcPq`.
  Before PQ the remainder is `EpochDrawsEnd` itself.

The proofs read three facts.
The stages before a draw keep its candidates (`EpochTrace.pqProposerCandidates_eq`, from `ActiveKept` and the new `EpochTrace.slashedFlagAt_eq`).
The update writes a set of at least `min ORBIT_SIZE candidates` members (`processAttestingSetUpdate_written`).
A committee count times `SLOTS_PER_EPOCH` is at most the set it cuts (`committeeCountOf_mul_le`).

**The advance theorem.**
`HeldHeadAdvanceInputs start step limits budget epochs lastEpoch horizon limit` (`FastConfirmation/HeldHeadAdvance.lean`, new) groups what the chain law `ChainHolds.processSlotsAcross_exists_ok` reads for an advance of a held honest state.
`HeldHeadAdvanceInputs.advance` proves that such a state advances to the start of each later epoch up to the horizon, within the registry limit, when the horizon precedes the next fork.
`HeldHeadAdvanceInputs.shufflingSourcesAdvance` gives `ShufflingSourcesAdvance` for any honest store up to the limit: the receiver's read for L3, and the caller's for L4.
Both infer `limits` from `inputs`, and their conclusions are unchanged.
The `heldAdvance` headlines take this structure in place of `windowsRead` ([L3](#the-receivers-committee-window-read-is-proved-from-the-held-head-advance)), and drop `counts` through the same theorem ([L4](#the-callers-near-window-counts-are-proved-from-the-held-head-advance)).

| Field | What it says | How it is discharged |
|---|---|---|
| `floor : HeldCandidatesFloor` | the candidate floor above | open: a liveness assumption on the registry |
| `draws` | `PqDrawsEndAtEnds` from each held state up to the horizon: the proposer and payload draws end once their lists have entries | open: an assumption on the hash of the draws, which the floor cannot discharge ([pq-orbit-swarm task 317](#b-the-held-head-advance-assumes-only-the-proposer-and-payload-draws)) |
| `anchorChain` | the anchor state keeps `ChainHolds` at an epoch whose chain reaches the horizon | open: an assumption on the anchor, like `room` |
| `depositBudget` | each run from the anchor state to a held honest state is within the deposit budget (`Run.DepositBudget`) | open: the specification does not cap the deposits of a run, as before PQ |
| `charged` | on each such run, each block's orbit charge is within the step's orbit bound (`Run.PqBlocksCharged`) | open; `Run.pqBlocksCharged_of_floored` proves it on each run that meets its inputs, under `TotalActiveFloor` after each block ([below](#the-orbit-charge-of-held-runs-follows-from-the-active-floor)) |
| `epochsOpen` | `PqEpochsOpen` up to the horizon, from each held state and each of its chain witnesses | open (see [the PQ run supply bound](#the-pq-run-supply-bound-is-open)). Previously one chosen `ChainWitness` per held state had to satisfy `PqEpochsOpen`; now every `ChainWitness` of that state must, for the same counts up to the same horizon. It also gives `Run.PqSupplyOpenAtEnds` on the ancestry run |
| `stores`, `fresh`, `consensus`, `checksBls`, `covers`, `inclusion`, `activationIncrement` | the honest stores start at the anchor with the BLS checks, the anchor header is fresh, and the facts `Run.chainHolds_of_inputs` reads | `Store.ForwardReachableWith.anchor` with the headline's `anchored` and `initial`; the headline's anchor premises; `blockStep_covers_pqMainnet` and the preset facts on mainnet. The headlines take the whole structure as one premise and construct none of its fields. A caller can construct `stores` from `anchored` and `initial`, and `fresh` from the anchor premises. `blockStep_covers_pqMainnet` (`Transition/Totality/ChainRun.lean`) gives `covers` only for `BlockLimits.mainnet`, `BlockStep.pqMainnet`, `RunStart.mainnet startEpoch`, `2 ^ 57` and 1894 epochs, not for an arbitrary `limits`. The standalone `Store.Reachable.chainHolds_of_blockState_pqMainnet` still takes `reachable`, `imported` and `fresh` |
| `conditions : ChainConditions` | the bounds of the chain | on mainnet, `chainConditions_pqMainnet` (`Transition/Totality/ChainRun.lean`) proves it only for `start = RunStart.mainnet startEpoch`, `step = BlockStep.pqMainnet`, `budget = 2 ^ 57`, `epochs = 1894` and `lastEpoch = startEpoch + 1894`, with `startEpoch ≤ 2 ^ 40`; the other fields must then hold at those same parameters. No producer on minimal |
| `orbit` | `SLOTS_PER_EPOCH ≤ ORBIT_SIZE` | `orbitFillsSlots_mainnet`, `_minimal` |
| `delays : config.UpgradeDelayFits` | an input of the chain law, which `ChainHolds.of_advanceSlotAcross` asks at every slot that ends at PQ, with or without an upgrade | `Config.upgradeDelayFits_mainnet` and `Config.upgradeDelayFits_minimal` (`Transition/PqUnqueuedExit.lean`), so it costs nothing on the shipped presets |
| `projection`, `slashingsNonzero` | the SSZ projection and the slashings-vector instance that the chain law reads, as fields | the instances of `Proofs/Containers/State.lean` on mainnet and minimal |

`HeldHeadAdvanceInputs.chainWitness` derives each held state's `ChainWitness`, which the field `chain` assumed before.
It gives a witness only for a held state within the horizon, while `chain` gave one for every held state; but the epoch clause of `chain` said nothing beyond the horizon, and `advance` reads only states within it.
It builds the store's own ancestry run from the anchor state, block by block, and passes it to `Run.chainHolds_of_inputs` (`ForkChoice/HeldChainHolds.lean`).
At each block, the parent's witness and `epochsOpen` give the open supply inputs of the slots before the block, so `Run.PqSupplyOpenAtEnds` is derived, not assumed.
The other inputs of the chain law are derived, not assumed.
`ChainConditions.advanceFacts` reads the nonempty vectors of roots and mixes, `MIN_SEED_LOOKAHEAD < MAX_SEED_LOOKAHEAD` and `0 < SLOTS_PER_EPOCH` from `conditions.run` (`roots`, `apart`, `ring.seedRoom`).
From PQ, `SignersAtEnds` and `EpochLimitBeforeAltair` say nothing, and `PqUpgradesOk` holds because no upgrade is due before the next fork.
`DrawsEnd` comes from `floor` and `draws` through `DrawsEnd.of_candidates`; `EpochDrawsEndOfCandidates.of_pq` supplies the arms that `draws` no longer asks.

#### Fields that stay named assumptions by design

These fields of `HeldHeadAdvanceInputs` stay named, and no task plans to discharge them inside the structure:
- `floor` (`HeldCandidatesFloor`) is a liveness assumption on the registry. It bounds a successful read of the future proposer candidates at each epoch end that the slots from a held honest state reach before the horizon: at least `SLOTS_PER_EPOCH`. It says nothing of the registry at other epochs, and no run fact keeps validators registered.
- `depositBudget`: the specification does not cap the deposits of a run, as before PQ.
- `anchorChain` is an assumption on the anchor, like `room`. A corollary for anchors reached from genesis is possible, but no task is filed for it.
- `epochsOpen` stays named here, as an input for each chain witness of a held state and each count up to the horizon. Its supply input is not derived from the run: pq-orbit-swarm task 124 gave an arithmetic obstruction at three numerical bounds, and derivability and reachability stay open ([entry](#the-pq-run-supply-bound-is-open)).
- The preset facts `projection`, `slashingsNonzero`, `orbit`, `delays`, `inclusion`, `activationIncrement` and `consensus` are fields so that the structure covers any preset. Each holds on mainnet and minimal: the instances of `Proofs/Containers/State.lean`, `orbitFillsSlots_mainnet` and `_minimal`, `Config.upgradeDelayFits_mainnet` and `_minimal` (`Transition/PqUnqueuedExit.lean`), `decide` for `inclusion` and `activationIncrement` on each preset, and `decide` for `consensus` at `.pq`.
- `checksBls`, `stores` and `fresh` describe the execution that the theorem is about. Its stores verify with the BLS checks and start at the anchor, whose state is at the slot of its latest block header.

`conditions` and `covers` are the chain's parameters, discharged on mainnet at fixed parameters (table above), with no producer on minimal.

Two fields are not on this list, and at this point each keeps its type in `HeldHeadAdvance.lean`:
- `draws`: pq-orbit-swarm task 317 restricts the `keys` arm of the draw structures to before PQ, and narrows `draws` to the PQ proposer and PTC hash arms, which then stay a named assumption beside `floor`.
- `charged`: the field stays; task 318 proves it with `Run.pqBlocksCharged_of_floored`, from an active-stake floor (`TotalActiveFloor` after each block) on runs to held states within the horizon whose epoch ends meet the open supply inputs. Neither floor follows from the other.

The field `sized` is gone: pq-orbit-swarm task 316 proves it from the run bounds ([below](#sized-is-proved-from-run-bounds-on-five-lists)).

#### `sized` is proved from run bounds on five lists

**Status: proved (pq-orbit-swarm task 316).**
`HeldHeadAdvanceInputs` drops `sized`, and `RunStart` and `RunBounded` gain fields.

From PQ, twelve lists of the state are progressive, with no limit in their type.
A root mixes in the count of each one as a 256-bit word, so `SszType.Sized` asks each count below `2^256`.
`ChainHolds.sized` (`FastConfirmation/HeldStatesSized.lean`, new) proves `SszType.Sized` for each PQ state of a chain within its epochs.
`ChainHolds.statesSized` (new) gives `StatesSized` along a run of slots from such a state, with the open supply input at each epoch end.
`HeldHeadAdvanceInputs.advance` derives it there, from the chain witness and `epochsOpen`, so its statement does not change.

Seven lists were already bounded on a chain:
- `RegistryIndexable` in the invariant bounds `validators` by `2^64`;
- `Shaped` ties the balances, both participation lists and the inactivity scores to the registry;
- `RunBounded.load` bounds `pendingDeposits` by the load, at most `2^40` by `RunConditions.load`;
- `RunBounded.consolidationQueue` bounds `pendingConsolidations` by its limit.

`RunBounded` now bounds the other five, each from a `UInt64` start in `RunStart` or from a cap:

| List | Bound in `RunBounded` | Where it grows |
|---|---|---|
| `builderPendingWithdrawals` | start + `elapsed · SLOTS_PER_EPOCH` + (header slot + 1), plus `2 · SLOTS_PER_EPOCH` from PQ | up to `SLOTS_PER_EPOCH` released payments at each epoch end (`processBuilderPendingPayments`); one parent payment in each block (gloas beacon-chain.md:1579–1584); two epochs of payments at the upgrade to PQ (`compute_builder_pending_withdrawals`, pq fork.md:422–439) |
| `builders` | start + load + `MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD` · (header slot + 1) | the builder deposit requests of each parent payload; the pending deposits that the upgrade to Gloas onboards, which the load counts |
| `pendingPartialWithdrawals` | at most `PENDING_PARTIAL_WITHDRAWALS_LIMIT` | a withdrawal request joins only while the queue is not at the limit (electra beacon-chain.md:1896, pq beacon-chain.md:2749) |
| `validatorPreregistrations`, `builderPreregistrations` | at most the larger of the start and `PREREGISTRATIONS_LIMIT` | a request joins only while the list is below the limit (pq beacon-chain.md:2930, 2964) |

The block rise reads the slot of the latest block header.
Each block raises it by at least one, since `processBlockHeader` asks `latestBlockHeader.slot < block.slot`.
Slots, epochs and upgrades keep it, so it bounds the blocks a run applied, and `BlockStep` gains no field.
`processBlock_lists` proves the rise of each block, and each slot, epoch and upgrade producer of `RunBounded` proves that it keeps the slot.
`Run.blockCount_le_headerSlot` (new) states the count for a whole run from Gloas: the header slot at the start plus the blocks of the run is at most the header slot at its end.
`advanceSlotAcross_headerSlot` (new) is its slot step.
The bound counts from slot 0, not from the run's start, so it is loose but sound.
Before Gloas the type bounds the partial withdrawals, and Electra starts them empty.
From Gloas each block keeps the cap once it holds (`ListsRise.partials`).
The preregistrations use the same guarded form: each step keeps a bound that is at least `PREREGISTRATIONS_LIMIT` once the list is within it.

The room for `Sized` comes from the typing.
The four new starts are `UInt64`, and so are the header slot, the epoch and every preset cap; the load is at most `2^40` on the chain.
So each bound is below `2^64 + 2^64 · 2^64 · 2^6 + 2^64 · 2^6 < 2^256`, the bound the integrator named for `SLOTS_PER_EPOCH ≤ 2^6`.
The proof uses the same arithmetic with each `UInt64` factor below `2^64`, so it holds for any preset.
`RunStart.mainnet` sets each new start to `2^40`; any `UInt64` start keeps the counts below `2^256`, so the value need not be tight.

Statements that change, old → new:

| Statement | Old | New |
| --- | --- | --- |
| `RunStart` (`Transition/Totality/RunBounds.lean`) | no start for the five lists | adds the `UInt64` fields `builderWithdrawals`, `builders`, `validatorPreregistrations` and `builderPreregistrations` |
| `RunBounded` (`Transition/Totality/RunBounds.lean`) | bounds the load, the queues, the churns and the core entry | adds `builderWithdrawals`, `builders`, `partialWithdrawals`, `validatorPreregistrations` and `builderPreregistrations`, the bounds of the table above. Every producer proves them: the slot and epoch steps, `of_processBlock`, each upgrade, `raise`, and the genesis and Altair witnesses. `ChainHolds` changes only through its `RunBounded` field |
| `RunStart.mainnet` (`Transition/Totality/RunStep.lean`) | no start for the five lists | each new start is `2^40` |
| `HeldHeadAdvanceInputs` (`FastConfirmation/HeldHeadAdvance.lean`) | field `sized : ∀ state, HeldHonestState limit state → ∀ count, (state.slot + count) / SLOTS_PER_EPOCH ≤ horizon → StatesSized config .bls ⟨fork, state⟩ count` | no `sized` field; `advance` derives it with `ChainHolds.statesSized` |

New public lemmas: `ChainHolds.sized`, `ChainHolds.statesSized`, `ChainHolds.of_advanceSlotsAcross_pq`, `commitmentSized_progressiveList`, `advanceSlotAcross_headerSlot` and `Run.blockCount_le_headerSlot` (`HeldStatesSized.lean`); `processEpoch_lists`, `processBlock_lists`, `ListsRise` and `listsRise_addBuilderToRegistry` (`RunBounds.lean`); `upgradeToPq_lists` (`RunUpgrades.lean`).

Two properties of upstream Gloas are recorded here and not raised as findings:
- The partial withdrawal check is `==`, not `>=` (electra beacon-chain.md:1896). It keeps the queue within the limit once it is within it, but gives no protection above the limit. Below Gloas the type bounds the queue, and the run keeps the cap from there.
- Gloas appends to `builderPendingWithdrawals` with no limit check, and its type `ProgressiveList[BuilderPendingWithdrawal]` sets no SSZ limit (`LIMIT = None`). So the bound on that list is a run fact, from the start bound and the rises above, not a guarantee of the specification.

The bounds before this change did not exclude an anchor whose `builderPendingWithdrawals` has `2^256 − 1` entries.
If such an anchor began a successful held run, and a payment of the previous epoch reached the quorum, one epoch end later the list would have at least `2^256` entries, and that state would not be sized.
This is a conditional separator: no such anchor and no successful held run from it were constructed.
The new `RunBounded.builderWithdrawals` excludes that anchor: `anchorChain` now carries a `UInt64` start bound on the list.

### Held states keep the facts of a chain when the anchor does and the runs meet the PQ inputs

Leaf L13 of the plan bridges a run to `ChainReaches`, so that a state an honest store holds keeps `ChainHolds`.
`Run.chainReaches` (`Transition/Totality/DepositBudget.lean`) reads a run as a chain of blocks before PQ only.
`Run.chainReaches_of_inputs` (`Consensus/Proofs/ForkChoice/HeldChainHolds.lean`) does so at every fork.
From PQ, each block of `ChainReaches` needs two inputs that a run alone does not give, so the run supplies them:
- `Run.PqSupplyOpenAtEnds`: each slot that ends an epoch from PQ meets `PqEpochSupplyOpenAt`, the open inputs of the PQ supply bound;
- `Run.PqBlocksCharged`: from PQ, the orbit's charge before and after each block is within the step's orbit bound, as `PqBlockCharge` asks (`Step.PqCharged` for one step).

`Run.chainHolds_of_inputs` then carries `ChainHolds` from the start of a run to its end, at every fork and preset.
`Store.Reachable.chainHolds_of_blockState` applies it to each state that a reachable store holds, through the run from the anchor state, and `…_pqMainnet` fixes the mainnet PQ chain: through `startEpoch + 1894` at a budget of `2^57` Gwei, with no equality between `startEpoch` and the anchor's epoch.
These are proofs, kernel-checked at every preset; no counterexample was found.

The bridge starts at the anchor state, not at genesis, for two reasons.
- No theorem gives `ChainHolds` at a `Genesis` state built from deposits; `runHolds_emptyGenesisState` covers the empty state only.
- `chainConditions_pqMainnet` covers 1894 epochs from the chain's first epoch, so `ChainHolds` counted from genesis has no usable `ChainConditions` at a PQ anchor far from genesis.

So `ChainHolds` at every held state reduces to four inputs: `ChainHolds` at the anchor state, the deposit budget of the store's runs (`Run.DepositBudget`, as before PQ), and the two PQ inputs above.
The headline supplies the store facts besides them through `HeldHeadAdvanceInputs`; the standalone `…_pqMainnet` still takes `reachable`, `imported` and `fresh`, and derives the absence of a next fork and `consensus` from `.pq ≤ fork`.
The signers' bound before PQ (`Run.SignersAtEnds`) holds on every run from a PQ state (`Run.signersAtEnds_of_pq`), so the mainnet PQ form does not take it.
`PqEpochSupplyOpenAt` is open already ([the PQ run supply bound is open](#the-pq-run-supply-bound-is-open)); `PqEpochsOpen` implies it at the step's epoch orbit term.
The orbit charge has no producer from the run alone; `Run.pqBlocksCharged_of_floored` gives it under `TotalActiveFloor` after each block ([below](#the-orbit-charge-of-held-runs-follows-from-the-active-floor)).

`HeldHeadAdvanceInputs` ([above](#a-held-head-advances-through-an-epoch-that-no-block-ran-given-a-candidate-floor)) uses the bridge: its field `chain` is replaced by `anchorChain`, `depositBudget` and `charged`, and the open supply inputs come from its field `epochsOpen`.

### The orbit charge of held runs follows from the active floor

**Status: new lemmas (pq-orbit-swarm task 318). No existing statement changes: `HeldHeadAdvanceInputs.charged` stays a field, and this route proves it for a floored registry.**

**The floor after each block gives the block's charge.**
`Run.pqBlocksCharged_of_floored` (`FastConfirmation/HeldBlocksCharged.lean`, new) proves `run.PqBlocksCharged step.orbit`.
The run starts at a state of a chain and meets the inputs of `Run.chainHolds_of_inputs`, except the charge.
It also meets `Run.PqBlocksFloored` (new): `TotalActiveFloor` at the state after each block of the run, which `Step.PqFloored` (new) asks of one step.
Two facts of the configuration and the step complete its premises: `0 < config.EJECTION_BALANCE.toNat`, and `orbitFloorBound preset config preset.MAX_EFFECTIVE_BALANCE_PQ.toNat budget ≤ step.orbit`.
The proof is an induction on the run.
The run before a block keeps `ChainHolds`, through `Run.chainHolds_of_inputs` and the charges of the earlier blocks.
That chain gives the block the other two inputs of `PqBlockCharge.of_floor`.
Each effective balance is at most `MAX_EFFECTIVE_BALANCE_PQ`, by `Shaped` and `CapOrder`, and the base-reward total is at most the budget, by `getBaseRewardTotal_le_budget`.
A block keeps the slot, both attesting sets and the base-reward total, so the floor after the block is also the floor before it.
`PqBlockCharge.of_floor` then bounds both charges of the block by the floor bound, which is within `step.orbit`.

**How a caller discharges `charged` with it.**
A caller whose registry meets the floor proves `charged` run by run with `Run.pqBlocksCharged_of_floored`.
The theorem asks what `HeldHeadAdvanceInputs.chainWitness` has for the runs it reads: the run ends within the chain's epochs, and its epoch ends meet the open supply inputs.
`charged` asks the charge on every run from the anchor to every held state, so a caller must supply those inputs, or the charge directly, on the other runs.

**The candidate floor does not give `TotalActiveFloor`.**
The two floors bound different quantities.
`floor` (`HeldCandidatesFloor`) asks `preset.SLOTS_PER_EPOCH.toNat ≤ candidates.size`, for the future proposer candidates at each eligible epoch end that a held state reaches.
`TotalActiveFloor` asks `attestingSet.orbitCandidateCount.toNat * config.EJECTION_BALANCE.toNat ≤ total.toNat`, for the stored orbit counts `C` of the previous and current epoch against the same state's base-reward total `T`, all active stake from PQ.
The first is a lower bound on a count; the second is an upper bound on a count.
No run fact bounds `C` from above either, as the docstring of `TotalActiveFloor` and [the ring section](#proofs-that-the-ring-breaks) record (r980, r981, r987).
A separator, as arithmetic only, takes a core of 6,144 validators at 32 ETH.
It adds 100,000 orbit candidates at 1 ETH each, ejected and still waiting in the exit queue.
Then `T` is 296,608 ETH and `C · EJECTION_BALANCE` is 1,600,000 ETH, so the floor fails, while the 106,144 candidates meet the candidate floor.
It separates the two inequalities, not two reachable runs: no run reaches this state in a check.

**Why `charged` stays the field.**
`charged` is the weaker premise.
A charge bound does not imply the floor, as arithmetic only: the charge bounds a product, the count times the base reward per increment, and the floor bounds the count alone.
For example, at `T = 2^50` Gwei and `C = 70,369`, the floor fails, since `C · 16 ETH > T`.
But the base reward per increment is `64·10^9 / √T = 1,907` Gwei, so `2 · 56 · 8,192 · C · 1,907 = 123,123,240,927,232` Gwei, below the mainnet step's orbit bound.
This exhibits no reachable held run.
Replacing `charged` with the floor would give up every registry whose active, unslashed orbit candidates average below `EJECTION_BALANCE` (16 ETH), for example an exit queue after an inactivity leak.
To keep PQ coverage, the maintainers ruled that `charged` stays, and the floor is one route to it.

**Mainnet: the floor bound equals the step's orbit bound.**
`BlockStep.orbit_pqMainnet` states `BlockStep.pqMainnet.orbit = orbitFloorBound Preset.mainnet Config.mainnet (8,192 ETH) 2^57`, 1,393,230,062,551,040 Gwei.
So for `BlockStep.pqMainnet` at the budget `2^57`, `BlockStep.orbit_pqMainnet.ge` gives the bound premise, and `decide` gives the ejection premise.
The independent arithmetic: `√(2^57)` rounds down to 379,625,062, and `2 · 56 · 8,192 · ((379,625,065 · 64 · 10^9) / (16 · 10^9))` is `917,504 · 1,518,500,260`.
`BlockStep.pqMainnet.orbit` was defined as this bound, so it has no room to spare: the next square, `379,625,063^2`, gives 3,670,016 Gwei more.
At the range of a `Gwei` total, `2^64 - 1`, the floor bound is 15,762,598,703,136,768 Gwei, 11.3 times the step's bound.
So the charge needs the chain's budget, not only the range of the total.

### The receiver's committee window read is proved from the held-head advance

Leaf L3 (pq-orbit-swarm task 160) proves the receiver's committee window read from `HeldHeadAdvanceInputs`.
`HeldHeadAdvanceInputs.receiverCommitteeWindowsRead` (`FastConfirmation/ReceiverWindowsRead.lean`, new) gives it from the structure and from premises that every PQ headline already takes: `forkWindow`, `ringWindow`, `fit`, `slots`, `pre`, `genesis`, `anchored`, `initial`, `anchorSlot`, `bounded`, `room` and `absent`.
The receiver's window ends at the slot before its current slot, so its last epoch is at most the receiver's store epoch, which `bounded` keeps within the horizon.
`HeldHeadAdvanceInputs.shufflingSourcesAdvance` then advances each shuffling source of the window.
`Store.Reachable.getCommitteesBetweenSlots_exists_of_pq` reads the window from those advances, the anchor's ring and well-formed sets (the run to the anchor starts before PQ), and the held registries within the limit (`room` and `bounded`).

**Two forms of each PQ headline.**
The theorems that took `windowsRead` keep it, under new names:
`Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead`, `…_pq_mainnet_of_windowsRead` and `…_pq_minimal_of_windowsRead`.
Their statements are the earlier ones word for word.
The names `Execution.confirmedWalk_end_on_honest_heads_pq`, `…_pq_mainnet` and `…_pq_minimal` now carry the `heldAdvance` form.
Each is the `windowsRead` form applied to `receiverCommitteeWindowsRead`, so the conclusions are the same.

```text
_of_windowsRead (the earlier statement):
     (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
       ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
heldAdvance form, in its place:
     {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
     (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
       limit)
```

**The net cost.**
Under the headline's other premises, `heldAdvance` implies the old read, so the old read is no stronger; whether it is strictly weaker is unknown.
So the `windowsRead` forms stay public, and a caller picks either.
All three `heldAdvance` headlines need the open fields `floor`, `draws`, `anchorChain`, `depositBudget`, `charged` and `epochsOpen`.
When L3 was reviewed, the chain part was one field, `chain`: a `ChainWitness` for each held state plus `PqEpochsOpen` for it.
The bridge above replaced it with `anchorChain`, `depositBudget` and `charged`, and `epochsOpen` now asks `PqEpochsOpen` of every witness of a held state.
The generic form also needs `projection`, `slashingsNonzero`, `orbit`, `delays` and `conditions`, and the store and run facts of the bridge (`stores`, `fresh`, `consensus`, `checksBls`, `covers`, `inclusion`, `activationIncrement`).
Preset laws cover `projection`, `slashingsNonzero`, `orbit` and `delays` on mainnet and minimal.
`conditions` has a mainnet producer only for one choice of the chain parameters, and none on minimal ([the field table above](#a-held-head-advances-through-an-epoch-that-no-block-ran-given-a-candidate-floor)).
The `heldAdvance` headlines no longer take `counts` ([L4, below](#the-callers-near-window-counts-are-proved-from-the-held-head-advance)); they still take the held stake floors `enough` and `terminal`, and the candidate floor bounds the candidates at the epoch ends of held states, not those stake floors.
No counterexample to the old read was found.
The call invariant and `StepCtx` keep the hypothesis `windowsRead`; only the `heldAdvance` headlines discharge it.

### The caller's near-window counts are proved from the held-head advance

Leaf L4 (pq-orbit-swarm task 161) removes the premise `counts` from the `heldAdvance` headlines `Execution.confirmedWalk_end_on_honest_heads_pq`, `…_pq_mainnet` and `…_pq_minimal`.
It adds no premise: the proof reads `heldAdvance`, which these headlines take since L3.
The conclusions do not change.
The `_of_windowsRead` forms keep `counts`, with their earlier statements.

```text
old: (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
       NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
new: (no premise)
```

`HeldHeadAdvanceInputs.nearWindowCounts` (`FastConfirmation/CallerSourcesAdvance.lean`, new) proves the old premise from the structure, `forkWindow`, `bounded` and `caller`.
It proves it for every parent, without the bound `anchorBlock.slot ≤ parent.slot`, and for every call and head of the caller.
`NearWindowCounts` asks that the caller's shuffling sources advance through the window of each near receiver, `parent.slot + 1 .. current − 1`.
It asks this for receivers at times from the call up to the limit.
That window ends before the receiver's current slot, so its last epoch is at most the receiver's store epoch, which `bounded` keeps within the horizon.
The caller's store at the call is honest and held at a time up to the limit.
So `HeldHeadAdvanceInputs.shufflingSourcesAdvance` advances each of its sources through the window.
Each `heldAdvance` headline passes this term to its `_of_windowsRead` form in place of `counts`.

The call invariant and `StepCtx` keep the hypothesis `counts`; only the `heldAdvance` headlines discharge it.

### The PQ headline takes no premise on the upgrade epoch

The plan allowed a premise `upgraded : config.PQ_FORK_EPOCH ≤ anchor.justifiedCheckpoint.epoch`, to be included only if the proof reads it.
Since spec `f7dcb5cba` the proof reads it: the rule reads checkpoint states lazily, and from PQ it remaps a checkpoint before `PQ_FORK_EPOCH` ([the lazy read](#the-checkpoint-read-is-lazy-across-the-upgrade)).
The headline's other premises imply it, so the headline is still stated without it.
`getForkchoiceStore` justifies the anchor at the epoch of the anchor state, and `Run.pqForkEpoch_le` puts that epoch at `PQ_FORK_EPOCH` or later for a PQ state reached from genesis, from `pre`, `genesis` and `pq`.
The headline therefore excludes no anchor that it covered before `f7dcb5cba`.
The store is single-fork: its anchor, and every block and state it holds, are of the fork of the headline, at or after PQ.
An execution that confirms across the upgrade would hold states of two forks, so the headline's executions exclude that case; they do not cover it.
The specification's guard against fast confirmation across the upgrade ([rules across the upgrade](#fork-choice-rules-across-the-upgrade)) is a note on `pq-orbit`, not code.
A theorem that discharges the cross-upgrade case from that guard is `T2` of the plan, and it cannot be stated until the store spans the upgrade.

### `CheckpointVoterTotalsRead` is proved from the run

From PQ the voters of fork choice in a justified state are the core of its current attesting set.
Reading the whole core's total suffices to read the total of its members in each window.
`CheckpointVoterTotalsRead (e := e) time` says that both reads succeed in each honest store's justified state up to `time`.
It was an open premise of SourceWindowMargin and of the PQ headline (leaf L5).
It is now a theorem, and the theorems of fast confirmation safety no longer take it.

**The proof.**
- `Store.Reachable.voterTotalRead_of_checkpointState` (`FastConfirmation/HistoricalTransport.lean`, new): from PQ a checkpoint state of a reachable store reads its voters and their total, when its active stake is below `2^64`.
  The state holds the set of its current epoch (`Store.Reachable.ringHolds_of_checkpointState`), so `getForkChoiceIndices` returns that set's core.
  The state is a block state, or one with its slots processed (`Store.Reachable.checkpointStatesFromBlocks`), so the members of its sets are registry positions (`Store.Reachable.attestingSetsInRange_of_blockState`, `AttestingSetsInRange.of_processSlots`).
  The core is among the active validators, so its stake is at most the active stake, and `getTotalBalance_ok_iff_stake` gives the total.
- `Execution.checkpointVoterTotalsRead` (new) derives `CheckpointVoterTotalsRead (e := e) time` from the anchor store, the run from genesis, `ringWindow` and `CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time`.
  The run starts before PQ, so `Run.ringHolds` and `Run.attestingSetsWellFormed` give the anchor state's ring and the range of its sets.
  The ceiling bounds the active stake by `2 * 10^17 < 2^64` Gwei.
  From PQ the ceiling itself follows from the run (`CheckpointStakeCeiling.of_run_of_pq`), so the PQ headlines take neither `voterTotals` nor `ceiling`.

**Statement changes.** Each theorem below drops the premise `voterTotals` and changes in nothing else, so each is stronger than before.
- `Execution.source_surplus_or_historical_evidence_with` (SourceWindowMargin) drops `voterTotals : .pq ≤ fork → CheckpointVoterTotalsRead (e := e) time`, and derives the read from its `genesis`, `pre`, `ringWindow` and `ceiling`.
- `Execution.isAncestor_getHead_of_historical_anchor_with` (HistoricalAnchor) drops `voterTotals : .pq ≤ fork → CheckpointVoterTotalsRead (e := e) time`, which it passed on only.
- `Execution.honestHeadsCover_of_viableAt` (HistoricalCoverage) drops `voterTotals : .pq ≤ fork → CheckpointVoterTotalsRead (e := e) time`.
- `Execution.honestHeadsCover_of_checked_call` (HistoricalCoverage) drops the same premise.
- `Execution.rootViable_of_checked_call` (HistoricalCoverage) drops the same premise.
- `StepCtx` (ConfirmedCalls) drops its field `voterTotals : .pq ≤ fork → CheckpointVoterTotalsRead (e := e) limit`.
- `Execution.callInvariant_of_run` (ConfirmedCallStep) drops `voterTotals : .pq ≤ fork → CheckpointVoterTotalsRead (e := e) limit`.
- `Execution.confirmedRoot_covers` (ConfirmedCallStep) drops the same premise.
- `Execution.confirmedRoot_covers_of_lt_pq` (ConfirmedCallStep) drops the same premise.
- The private `callInvariant_step` drops the same gated premise.
- `Execution.confirmedWalk_end_on_honest_heads_pq` drops `voterTotals : CheckpointVoterTotalsRead (e := e) limit`; its conclusion is unchanged.
- `Execution.confirmedWalk_end_on_honest_heads_pq_mainnet` drops the same premise; its conclusion is unchanged.
- `Execution.confirmedWalk_end_on_honest_heads_pq_minimal` drops the same premise; its conclusion is unchanged.
- `Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead`, `…_pq_mainnet_of_windowsRead` and `…_pq_minimal_of_windowsRead`, the forms that keep `windowsRead` and `counts` (leaves L3 and L4), drop the same premise; their conclusions are unchanged.

`Execution.confirmedWalk_end_on_honest_heads`, the theorem before Gloas, keeps its statement.
`receiver_fullMaximum_of_head_window` (HistoricalTransport) keeps `voterTotals`, since it reads no run; SourceWindowMargin passes it `Execution.checkpointVoterTotalsRead`.

## Validators and builders hold their XMSS keys from PQ

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

Ring `pq-orbit` [`d42ababda`](https://github.com/ethlabs-org/consensus-specs/commit/d42ababda50e8a054778f65c9714fd32e3cf49ea) follows upstream PQ's EIP-8530 key model; the mirror reads it at `1747ff569`.
From PQ, `Validator.pubkey` and `Builder.pubkey` are XMSS public keys, and `Validator` gains `vrf_root`.
The upgrade puts each key registered in Heze in place of the BLS key and gives every other validator and builder a key derived from its BLS key.
Every signature and VRF check reads the record, not the registration lists.

### One record at every fork, with the layout of the fork

`Validator` and `Builder` stay one Lean type at every fork, as in upstream EthLib `b7dcce8e9` and `fc8459a0`.
`Validator` gains `xmssPubkey` and `vrfRoot`, and `Builder` gains `xmssPubkey`.
The registry names its element codec: before PQ the Phase 0 (or Gloas) layout with the BLS key, from PQ the PQ layout with the XMSS key under the name `pubkey`, and `vrf_root` second for a validator.
From PQ the 48-byte `pubkey` field holds the request form, `XMSS_DEPOSIT_PREFIX` followed by the XMSS key; `Validator.KeysAt` and `Builder.KeysAt` say that the fields a layout omits are the ones its decoding gives back.
A record may hold fields that its layout omits, so the record and the state are lawful projections (`LawfulSszProjection`, upstream `eeb388d3a`), not lawful types.
`BeaconState.ofValue_toValue_of_keys` reads a state back when every validator and builder meets `KeysAt`.

The readers `getValidatorXmssPubkey`, `getValidatorVrfRoot` and `getBuilderXmssPubkey` keep their names and arguments and now read the record.
So the statements that name them keep their text, including the envelope backfill theorems.
Under the new model an unregistered original builder signs with a key derived from its BLS key, not with the zero key.
`DepositPubkey.lean` mirrors `XMSS_DEPOSIT_PREFIX`, the two legacy domains, `shake256`, `is_legacy_pubkey`, `compute_legacy_xmss_pubkey`, `compute_legacy_vrf_root`, `compute_deposit_pubkey` and `compute_deposit_vrf_root`.

### Statements that change with the representation

- `LawfulSszType Validator`, `LawfulSszType Builder` and `LawfulSszType (BeaconState preset fork)` no longer hold.
  Hypotheses of the form `[LawfulSszType (BeaconState preset fork)]` become `[LawfulSszProjection (BeaconState preset fork)]`; the theorems that took them read only the root and admissibility laws.
  The Serialization statements that change with the projections are listed in [Serialization statements that change with the projections](#serialization-statements-that-change-with-the-projections).
- `computeValidators_spec`: before, the output at each index was the result of `upgradePqValidator`.
  Now each index gives some `w` with `upgradePqValidator … = .ok w` and `out[i] = upgradePqKeys (upgradePqData pre i) w`: the epochs are assigned as before, then the keys.
- `computeValidators_kept`: before, the BLS key, credentials, effective balance and slashing flag were kept.
  Now only the last three are kept; the key fields take the assigned XMSS key and VRF root.
- `isValidIndexedAttestation_validators_of_pq`: before, a PQ attestation's validity did not read the registry, which is false once keys live in the records.
  Now it takes `keys`, the same XMSS key at every index, and concludes the same validity.

### Serialization statements that change with the projections

**Status: cross-family (GPT) review pending.**

Commits `e2864e459` and `a1f55239c` add `LawfulSszProjection` and `LawfulSszFieldsProjection`, which drop the read-back law of `LawfulSszType` and `LawfulSszFields`.
Every `LawfulSszType` gives a `LawfulSszProjection` (a low-priority instance), so a premise that becomes a projection is weaker, and its callers keep working.
A caller of the two renamed theorems below must change the name it cites.
Every `LawfulSszType` and `LawfulSszFields` instance keeps its statement, except the rooted fork list instance below; each projection instance is new.
The lists below compare the elaborated statements at `e2864e459^` and `a1f55239c`, including the binders that come from `variable` lines.

Ten declarations change their own text:

- `LawfulSszFields.roots_total {β} [SszFields β] [LawfulSszFields β] (b : β) …` → `LawfulSszFieldsProjection.roots_total {β} [SszFields β] [LawfulSszFieldsProjection β] (b : β) …`, with the same conclusion.
- `LawfulSszType.decode_cases {α} [SszType α] [LawfulSszType α] (data) …` → `LawfulSszProjection.decode_cases {α} [SszType α] [LawfulSszProjection α] (data) …`, with the same conclusion.
- `structure RootedForkList (switch fork) (α) [SszType α] (limit)` → `abbrev RootedForkList (switch fork) (α) [codec : SszType α] (limit) := RootedForkListWith switch fork α codec limit`.
  The structure is now `RootedForkListWith (switch fork) (α) (codec : SszType α) (limit)`, with the same fields, so a list can name a codec other than the instance.
- The `SszType (RootedForkList switch fork α limit)` instance: `[SszType α]` → `{codec : SszType α}`.
- The `LawfulSszType (RootedForkList switch fork α limit)` instance: `[SszType α] [LawfulSszType α] [AlwaysSized α]` → `{codec : SszType α} [LawfulSszType α] [AlwaysSized α]`.
  A `LawfulSszProjection` instance with `[LawfulSszProjection α]` is new beside it.
- `encodeElementsOnto_eq` and `encodeFixedElements_eq`: `[LawfulSszType α]` → `[LawfulSszProjection α]`.
- `RootedForkList.data_ofData`, `RootedForkList.data_ofForkList` and `RootedForkList.toForkList_ofForkList`: `[SszType α]` → `{codec : SszType α}`.

Forty declarations change only a binder that a `variable` line gives:

- `[LawfulSszType α]` → `[LawfulSszProjection α]` (30): `SszType.deserialize_eq`, `SszType.hashTreeRoot_eq`, `SszType.serialize_deserialize`, `SszType.serialize_eq`, `SszType.serialize_ok_iff`, `SszType.serialize_ok_or_overflow`, `SszType.serialize_size` (`Class.lean`); `SszType.forall_fits_map`, `SszType.map_toValue_of_ofElements`, `SszType.ofElements_ok` (`Collections.lean`); `SszType.buildProof_isValidMerkleBranch` (`Gindex.lean`); `SszType.AlwaysSized.of_countsBounded`, `SszType.hashTreeRoot_ok_iff`, `SszType.hashTreeRoot_total`, `SszType.sized_of_countsBounded`, `SszType.sized_of_hashTreeRoot` (`Root.lean`); `RootedVector.root_eq`, `hashTreeRoot_vector_leafRoots`, `hashTreeRoot_vector_packed`, `itemLength_mul_perChunk`, `mapM_hashTreeRoot_toValue`, `packElements_elementBytes`, `root_eq_leafRoot`, `serializeEach_elementBytes`, `serialize_elementBytes` (`Rooted.lean`); `hashTreeRoot_list_leafRoots`, `hashTreeRoot_list_packed`, `hashTreeRoot_progressiveList_leaves`, `size_packedChunks_le`, `size_sequenceLeaves_le` (`RootedList.lean`).
- `[SszType α]` → `{codec : SszType α}` (9), all in `RootedList.lean`: `RootedForkList.data_push`, `.data_set`, `.ext`, `.ofData`, `.ofForkList`, `.push`, `.set`, `.toForkList` and the `DecidableEq (RootedForkList …)` instance.
- Both changes (1): `RootedForkList.root_eq` takes `{codec : SszType α} [LawfulSszProjection α]` in place of `[SszType α] [LawfulSszType α]`.

The r1091 report counted 10 direct and 53 binder changes.
Its 53 counted the three simp lemmas and the rooted fork list instance of the first list again, and nine declarations whose elaborated statements do not change.
Three of them are `SszType.ofElements_map`, which now writes its `[LawfulSszType α]` binder itself, `SszType.ofElements_map_of`, which binds its own `α`, and `SszType.hashTreeRoot_binding`, which still takes `[LawfulSszType α]`.
The other six never took the binder, as `#check` shows: `SszType.AlwaysSized`, `SszType.hashTreeRoot_bytes32`, `extract_concatParts_run`, `spineRoot_cons`, `spineRoot_nil` and `spineRoot_spineLevels`.

### What the upgrade assigns

`compute_validators` at `1747ff569` reads `get_validator_pq_registrations`, which drops a registration whose key is derived from the BLS key of any validator, and `get_builder_pq_registrations` likewise for builders.
`upgradeValidatorRegistrations`, `upgradeBuilderRegistrations` and `pqRegisteredIndices` read the filtered lists.
For an index with several registrations the dictionary of `compute_validators` keeps the last one (`upgradePqData`, `upgradeBuilderPqData`); unit 1 proves owners distinct along Heze runs, but the mirror does not rely on it.

### Deposits reach validators by `compute_deposit_pubkey` (cut 3c)

**Status: cross-family (GPT) review pending.**

At `1747ff569` `apply_pending_deposit` and `process_pending_deposits` (`beacon-chain.md:2146–2233`) find a deposit's validator by `compute_deposit_pubkey(deposit.pubkey)`, among the XMSS keys of the records.
A deposit to a new key needs no signature: without BLS credentials it adds a validator with the XMSS key of `compute_deposit_pubkey` and the VRF root of `compute_deposit_vrf_root`, and a legacy deposit then exits that validator at once.
`process_deposit_request` (`:2706–2726`) consumes the preregistration of `compute_deposit_pubkey` of the request's key, legacy or not.
No deposit writes a registration any more.

- `depositRecordPubkey fork key` (`Transition/Operations.lean`) is the 48-byte key by which a deposit names its validator: the key itself before PQ, and `requestPubkey (computeDepositPubkey key)` from PQ.
  `depositTargetPosition` is the first validator with that 48-byte key.
  EthLib compares the 48-byte request form, not the 36-byte XMSS key: every PQ record holds the request form of its XMSS key there (`upgradePqKeys`, and the deposit below), so the two comparisons agree on every record EthLib writes or decodes (`Validator.KeysAt`).
  The new validator's own key is `depositRecordPubkey`, so a deposit that reaches no validator adds a key that no validator has (`depositRecordPubkey_not_mem`), which the frame laws read.
- `getValidatorFromDeposit`, `addValidatorToRegistryAltair` and `addValidatorToRegistry` take the XMSS key and VRF root of the new validator, by default `Validator.zeroKey`, which no layout before PQ reads.
  Every lemma about `addValidatorToRegistry` is stated for any keys (`{xmssPubkey vrfRoot}`); its other premises and conclusions are unchanged.
- `applyPendingDeposit` at PQ is the branch above, and `processDepositRequest` at PQ drops its XMSS-prefix guard.
  `PqDepositIdentity.createsValidator`, `mayEnter`, `registerDepositIdentity`, `isRegisteredXmssPubkey`, `isXmssDeposit`, `depositPqData`, `isXmssPubkey` and `xmssPubkeyOf` are removed, and with them the file `Transition/PqDepositIdentity.lean`; `xmssPubkeyOf` duplicated `requestXmssPubkey`, and `XMSS_DEPOSIT_PREFIX` stays in `DepositPubkey`. Also removed: `createsValidator_true`, `createsValidator_false`, and the `registerDepositIdentity` field of `EpochFrameCoreLaws` and of every law structure that extends it.
- Statements that change:
  - `applyPendingDeposit_known_increase`, `applyPendingDeposit_known`, `applyPendingDeposit_known_balances`, `applyPendingDeposit_of_blsCredentials`, `applyPendingDeposit_new_arms`, `applyPendingDeposit_new_valid` and `applyPendingDeposit_new_cases` take `depositTargetPosition state deposit.pubkey` in place of `state.validators.data.findIdx? (·.pubkey == deposit.pubkey)`; before PQ the two are equal (`depositTargetPosition_of_lt_pq`).
  - `applyPendingDeposit_new_pq`: before, the new validator registered when it could enter and otherwise exited at once, under `createsValidator`; now it holds the keys of its deposit, and exits at once exactly when the deposit is legacy.
  - `applyPendingDeposit_new_arms`, `applyPendingDeposit_new_cases`, `applyPendingDeposit_new_valid` and `applyPendingDeposit_cases` add the validator with `addValidatorToRegistry state (depositRecordPubkey fork deposit.pubkey) … (depositRecordKeys fork deposit).1 (depositRecordKeys fork deposit).2`, and lose the arm that registers.
    In `applyPendingDeposit_cases` the fresh key is `depositRecordPubkey fork deposit.pubkey ∉ validatorKeys state`.
    The `_of_lt_pq` forms keep their statements.
  - `applyPendingDeposit_of` loses its `register` premise, and its `add` and `exitAtOnce` premises are for any keys.
  - `DepositDroppable` reads `depositTargetPosition`.
  - `applyPendingDeposit_absent_balances` (DirectSafety `Apriori/Reserved/Operations.lean`) takes `depositTargetPosition u deposit.pubkey = none` in place of `u.validators.data.findIdx? (·.pubkey == deposit.pubkey) = none`; before PQ the two are equal.
  - `depositTargetStatus_applyPendingDeposit`: the exception is `.pq ≤ fork ∧ depositTargetPosition state pubkey = none ∧ depositRecordPubkey fork pubkey = depositRecordPubkey fork deposit.pubkey` in place of `.pq ≤ fork ∧ pubkey = deposit.pubkey ∧ pubkey ∉ validatorKeys state`.
    The key is compared in its normalized form, the 48-byte record key, since from PQ two deposit keys can name one validator.
    So only a key whose record key is that of the new validator, a key that reached no validator before, can change its tests when that validator exits at once.
    The earlier cut-3c form dropped the record-key equality, so it let every key that reached no validator change its tests; the equality makes it stronger (r1178).
    `processPendingDeposits_postponed` and `depositTargetStatus_applyPendingDeposit_of_lt_pq` drop the equality and keep their statements.
    `depositTargetStatus_of_not_mem` takes `depositTargetPosition state pubkey = none`, and `depositTargetStatus_eq` and `depositTargetStatus_of_ok` read `find? (·.pubkey == depositRecordPubkey fork pubkey)`.
    New: `depositTargetPosition_applyPendingDeposit`.
  - `processPendingDeposits_postponed`: its status exception is `.pq ≤ fork ∧ depositTargetPosition state p.1.pubkey = none` in place of `.pq ≤ fork ∧ p.1.pubkey ∉ validatorKeys state`.
    `processPendingDeposits_postponed_epochs` reads `find? (·.pubkey == depositRecordPubkey fork deposit.pubkey)` in place of `find? (·.pubkey == deposit.pubkey)`.
  - `processDepositRequest_success_iff`: at PQ the preregistration key is `computeDepositPubkey request.pubkey.bytes`, with no XMSS-prefix case.
  - `balanceNotRaised_processPendingDeposits`, `balanceNotRaised_processEpochAltair`, `leakEpoch_processEpoch`, `leakEpoch_advanceSlot`, `effectiveBalance_le_of_leakRun`, `twoThirds_of_leakRun` and `twoThirds_of_leakRun_start`: "no pending deposit carries the key" is `depositRecordPubkey fork deposit.pubkey ≠ key` in place of `deposit.pubkey ≠ key`.
    From PQ a legacy deposit tops up the validator whose request form is `requestPubkey (computeLegacyXmssPubkey deposit.pubkey)`, a key other than its own.
  - Ring `applyPendingDeposit_newKey` (D1), `applyPendingDeposit_knownKey` (D2) and `applyPendingDeposit_newKey_not_candidate` (D3) take `depositTargetPosition`; D1's new validator is `depositValidatorPq preset d`, exited at once when `depositIsLegacy d`.
    `depositRegisters`, `registrationIndices` and `applyPendingDeposit_registered_nodup` (D1′) are removed.
    `processDepositRequest_drops_unbound` drops its `isXmssPubkey` premise and reads the binding of `computeDepositPubkey request.pubkey.bytes`.
- `upgradeToPq_pendingDeposit_topUp` keeps its statement: the upgrade writes the request form of the XMSS key, and `computeDepositPubkey_requestPubkey` reads it back.

### Builder, preregistration and exit requests follow 3d396fa7a (cut 3c)

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

At `3d396fa7a` the request rules of PQ read keys through `compute_deposit_pubkey` or `pubkey[12:]`, and no request writes a PQ registration.
Every request function at that pin matches upstream spec head `ba67f6b` byte for byte; this entry cites the pin's `beacon-chain.md`.
A PQ record holds the request form of its XMSS key in its 48-byte key (`Validator.KeysAt`, `Builder.KeysAt`), so EthLib compares request forms where the pin compares XMSS keys.

- **Builder deposits** (`process_builder_deposit_request`, `:2784–2823`).
  The key is `compute_deposit_pubkey(request.pubkey)`, legacy or not.
  A preregistration of that key with other credentials rejects the deposit, and a matching one is used up (`useBuilderPreregistration`, which replaces `consumeBuilderDepositBinding`).
  A new builder needs no signature, holds the XMSS key, and a legacy deposit starts its exit at once.
  Before, an XMSS-prefixed deposit pushed a `BuilderPQRegistration` and other new builders exited by the `bda788d40` rule.
  `addBuilderToRegistry` takes the XMSS key of the new builder, by default `Validator.zeroKey`; the PQ layout stores it, so a new PQ builder with the zero key gave a wrong state root.
- **Builder exits** (`process_builder_exit_request`, `:2833–2852`) name the builder by `builderExitRecordPubkey`, the request form of `pubkey[12:]`, legacy or not.
- **Validator preregistrations** (`:3043–3068`) refuse the key of a validator and a key that a pending deposit names through `compute_deposit_pubkey` (`is_pending_validator`, `:1285`).
  Before, EthLib compared the raw 48-byte key of each pending deposit, so a pending legacy deposit of the derived key did not block the request, and it also refused keys that Heze registrations named.
- **Builder preregistrations** (`:3078–3099`) refuse only a preregistered key and the key of a builder.
  The extra registration check goes, with `isBuilderXmssPubkey`.
- **Voluntary exit requests** (`:3109–3128`) find the validator among `state.validators` by the request form of the key.
  Before, EthLib found it through `validatorPqRegistrations`, so a validator that a deposit created at PQ could never exit by request.
- **Consolidations** (`initiate_validator_consolidation`, `:1797`) do not touch registrations from PQ.
  `queueConsolidation` already calls `removeValidatorPqRegistration`, which changes nothing from PQ, so no code changes.
- **Withdrawal and consolidation requests** (`:2862`, `:2971`) return at once on a legacy key, as the pin's first lines do (`:2864–2865`, `:2976–2979`).
  The guards come before the switch check and the consolidation churn, so EthLib no longer fails where the pin returns.
  Past the guards, EthLib keeps the Electra lookup, which compares the whole 48-byte key.
  `LegacyRequests` proves that it agrees with the pin's `pubkey[12:]` lookup on a registry in request form:
  - `processWithdrawalRequest_legacy` and `processConsolidationRequest_legacy`: a request with a legacy key returns `.ok state`, with no premise on the registry;
  - `findValidatorByPubkey_legacy`: a legacy key names no validator in request form;
  - `Validator.pubkey_beq_of_keysAt`: a key that is not legacy compares as its last 36 bytes.
  `ConsolidationAccepted` gains the field `current`: from PQ neither key is legacy.
- Statements that change:
  - `builderBalanceSum_processBuilderDepositRequest_pq` takes `useBuilderPreregistration state request = some checked`.
  - `processBuilderDepositRequest_of_binding_mismatch` drops its prefix and key premises and reads the preregistration of `computeDepositPubkey request.pubkey.bytes`.
  - `processBuilderExitRequest_cases` and `processBuilderExitRequest_error_of_le` look the builder up by `builderExitRecordPubkey fork request.pubkey`.
  - `builderBalanceSum_addBuilderToRegistry` and `addBuilderToRegistry_error_of_le` hold for any XMSS key.
  - `applyBuilderDepositRequest` loses its `xmss` and `key` arguments; `isBuilderXmssPubkey` and `consumeBuilderDepositBinding` are removed.
  - `depositRecordPubkey` moves to `DepositPubkey`, unchanged; `builderExitRecordPubkey` and the `LegacyRequests` theorems are new.
  - `processVoluntaryExitRequest_cases`, `processValidatorPreregistrationRequest_eq` and `processBuilderPreregistrationRequest_eq` keep their statements.
  - `processVoluntaryExitRequest_exits` is new: an exit request keeps the state or exits a validator that `canRequest` admits.
  - `ConsolidationAccepted` gains the field `current`: from PQ neither key of the request is legacy. `processConsolidationRequest_eq_queueConsolidation` reads it, and `eq_or_queueConsolidation_of_processConsolidationRequest` supplies it.
- **The request form holds along a run** (`RegistryKeysAt.lean`, `RunKeysAt.lean`): `RegistryKeysAt state` says that each validator and each builder holds the request form of its XMSS key (`Validator.KeysAt`, `Builder.KeysAt`), and the new theorems `upgradeToPqMerged_registryKeysAt`, `upgradeToPq_registryKeysAt`, `upgradeNext_registryKeysAt_of_pq`, `advanceSlot_registryKeysAt`, `processBlock_registryKeysAt`, `Step.forkedKeysAt`, `Run.forkedKeysAt`, `Genesis.forkedKeysAt`, `Run.registryKeysAt`, `Run.validators_keysAt` and `Run.builders_keysAt` show that the upgrade to PQ establishes it and each slot and block keeps it; `Run.findValidatorByPubkey_legacy` and `Run.pubkey_beq_of_keysAt` discharge the `KeysAt` premise of the `LegacyRequests` lookup lemmas on the states of a run; the two request lemmas need no premise since the legacy guards.

### The PQ state holds no registration lists (cut 3c)

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

At `3d396fa7a` the PQ `BeaconState` removes `validator_pq_registrations` and `builder_pq_registrations` (`beacon-chain.md:706–709`), and `ACTIVE_FIELDS` leaves positions 46 and 47 empty (`:659`, gaps `8, 9, 10, 22, 23, 28, 46, 47, 50`).
EthLib's two fields become `During .hegota .pq`, `names` uses `duringNames`, and the PQ `activeFields` leaves 46 and 47 empty, so the PQ state root changes.
PQ still carries the two request lists in `ExecutionRequests` (`:639–640`) and ignores them.

- `processValidatorPqRegistrationRequest` and `processBuilderPqRegistrationRequest` take `heze : .hegota ≤ fork ∧ fork < .pq`, the proof that reads the lists.
  `processParentPqRegistrations` keeps its signature: it tests `.hegota ≤ fork ∧ fork < .pq` itself (`ParentPayload.lean:150–160`) and returns `.ok state` outside that interval, so from PQ it ignores the requests.
- The typed operation dispatch (`Exports/Transition.lean:160–169`) runs `validator_pq_registration_request` and `builder_pq_registration_request` only under the same test, so from PQ `runOperation` rejects both operation names, as before Heze.
- Every predicate and lemma that reads a list takes that proof in place of `.hegota ≤ fork`: `validatorPqKeys`, `PqRegistrationsDistinct`, `RegisteredValidatorsEligible`, `OwnersDistinct`, `PqKeysDistinct`, `regsNaming`, `mergeSources`, the request and removal lemmas of `PqRegistrations`, and their callers.
  Among them are `processParentPqRegistrations_eligible` (`PqRegistrations.lean`) and the ring's `processValidatorPqRegistrationRequest_regsNaming` and `processBuilderPqRegistrationRequest_keeps` (`PqRing/HezeKeys.lean`).
  Run statements of the form `∀ heze : .hegota ≤ x.fork, x.fork < .pq → P x.state heze` become `∀ heze before, P x.state ⟨heze, before⟩`, with the same content.
  They are `Run.registeredEligible`, `Run.validatorPqOwnersDistinct`, `Run.validatorPqKeysDistinct`, `ChainStep.registeredEligible`, `RegistryLifecycleTo.chainStep`, `Run.registryLifecycleTo`, `ChainStep.reachedExitsKept`, `Run.reachedExitsKept`, `upgradeNext_reachedExitsKept`, `Run.retired_validator`, `Run.slashedActivated_of`, the `Run.newly_slashed_withdrawableEpoch*`, `Run.slashed_withdrawableEpoch_mono_epoch*` and `Run.slashed_withdrawable_eq*` theorems, `RegisteredUnslashed.of_eligible`, `UpgradeReady.of_run`, `CapStep.processUpgrades`, `CapStep.run`, `CapStep.upgrade`, the field `ChainHolds.registrations`, and their private helpers.
  `upgradeNext_registeredEligible`, `upgradeNext_ownersDistinct` and `upgradeNext_pqKeysDistinct` conclude for `⟨late, before⟩`; `Hysteresis.upgrade` and `upgradeNext_pubkeysDistinct_of_pq` take their premise for the pair.
- The premise "the upgraded state keeps the registrations" goes from `upgradeToPqMerged_exists_ok`, `upgradeToPq_exists_ok`, `upgradeToPq_exists_ok_of_lookahead`, `PqUpgradeTotal`, `UpgradeReady`, `UpgradeDraws`, `UpgradeDrawsEnd`, `PqUpgradeDrawsEnd`, `PqUpgradeObligations` and `mergedDraws`: a PQ state has no list to keep.
- Removed, because they state facts about the lists from PQ:
  - `RegistrationsAppend` and its module, which said that from PQ the registrations only grow, with `registrationsAppend_advanceSlot`, `registrationsAppend_processBlock`, `registrationsAppend_processEpoch` and the `validatorPqRegistrations_*` frame lemmas there;
  - ring U4.1 `upgradeToPqRing_registrations` and U4.6 `upgradeToPqRing_distinct`;
  - the registration conjunct of `upgradeToPqMerged_carries`, `upgradeToPqRing_cases` and `upgradeToPq_carries`.
- The ring's `regsOf` and `registrationsOf` of a PQ state are empty, so the ring facts that read them hold with no registration.
- `OrbitV2Control` moves out of the built ring to `review/pq-ring-orbit-v2/`: it registers PQ data in a PQ state, which no longer has the list. It predates cut 3c and is not built.

### More statements that change with the key model

- `UpgradeFrame.pubkeysPrefix` and `UpgradeFrame.pubkeysDistinct` take `post < .pq`.
  The upgrade to PQ rewrites every key field, so it keeps no prefix, and two keys after it meet only on a collision of derived keys.
- `Run.pubkeysDistinct_or_legacyKeyCollision` (new) gives `PubkeysDistinct a.state ∨ LegacyKeyCollision run.legacyKeys` for a run from genesis, and `Run.pubkeysDistinct_of_noLegacyKeyCollision` (new) gives `PubkeysDistinct a.state` under `NoLegacyKeyCollision run`.
- `computeValidators_registered`: before, `out[i]? = some (computeRegisteredValidator pre v)`; now `out[i]? = some (upgradePqKeys (upgradePqData pre i) (computeRegisteredValidator pre v))`.
- `pqRegisteredIndices_contains` and `PqUpgradeReady.of_keyOnly` read `upgradeValidatorRegistrations pre`, the registrations that `get_validator_pq_registrations` keeps, in place of all of `pre.validatorPqRegistrations`.
- `frame_setBuilders` takes `Since .glamsterdam fork (Builders fork)`: the builder list names its fork.
- `setOrAppendRooted`, `setOrAppendRooted_getElem?`, `setOrAppendRooted_size` and `setOrAppendRooted_toForkList` take the element codec `codec` of the rooted list.
- Ring `keyOf_isSome_iff`: before, `(keyOf s i).isSome ↔ ∃ r ∈ regsOf s, r.validatorIndex = i`; now `(keyOf s i).isSome ↔ i.toNat < s.validators.data.size`, since the record holds the key.
- Ring `KStep.of_processRegistryUpdates` drops `twoSlots`.
- Ring `processParentPqRegistrations_regsNaming` adds the conjunct `after.validators = state.validators`.
- Ring `addValidatorPq_cases` describes the 1747ff569 deposit: the pushed validator holds `requestPubkey (computeDepositPubkey deposit.pubkey.bytes)`, the registrations stay, and the validator is `depositValidatorPq preset deposit`, exited at once when `depositIsLegacy deposit = true`.
  Before, it described the ff6b25d3e deposit, which could append a registration and exited an unregistered validator.
- `upgradeToPq_exists_ok_of_run` and `PqUpgradeTotal.obligations` read `PqUpgradeObligations pre`, which no longer takes `config` (cut 3b).
- Until the deposit port of cut 3c, EthLib's `applyPendingDeposit` at PQ creates a validator with the zero XMSS key and VRF root (`getValidatorFromDeposit`).
  Such a validator cannot sign; the ring model's `addValidatorPq` already gives it the keys of its deposit.

### Distinct keys from PQ assume no collision of legacy keys

The upgrade gives every validator that did not register a key derived from its BLS key, by SHAKE256.
Two different BLS keys of the run could derive one XMSS key, so from PQ the registry keys are distinct only if no such collision occurs.
`NoLegacyKeyCollision run` (`ValidatorKeysPq.lean`) says that no two different keys of `run.legacyKeys` derive one legacy key, and `NoLegacyKeyCollision.of_lt_pq` proves it for a run that ends before PQ.

- `Run.pubkeysDistinct` and `EpochCall.pubkeysDistinct` take `early : a.fork < .pq`.
  `Run.pubkeysDistinct_of_keys` and `EpochCall.pubkeysDistinct_of_keys` take `keys : NoLegacyKeyCollision run` at every fork.
- `validatorKeys_prefix_and_distinct_of_chainSteps` takes `within : PqUncrossed x.fork a.fork`: the run does not cross into PQ, whose upgrade rewrites every key.
  `validatorKeys_prefix_and_distinct_of_genesis_chainSteps` takes `early`.
- These lemmas take `within` or `uncrossed`: `Run.slashed_evidence`, `slashedAt_forward`, `ScheduledAllocation.ofReads`, `HeaderCheck.proposerIndex_eq`, `fresh_unslashed`, `stake_le_add_referenceLoss`.
- These take `keys`: `quorum_count`, `view_quorum_count`, `quorum_voters_recent`, `view_voters_recent`, `activeCount_le_refCount` with its `_of_lookahead`, `_mainnet` and `_minimal` forms, `reservedFrame_initial`, `cachedAbsence_of_lookahead`, `initialOwnership_exists`, `initialOwnership_endpointCover`, `increment_le_reference`, `ceiling_unit_of_guard_of_lookahead`, `floor_le_ceiling_of_lookahead`, `first_floor_of_guard_of_lookahead`, `slashed_waits`, `stake_le_add_referenceLoss`.
- `ReducedTransferProducer` takes `a.fork < .pq` and `b.fork < .pq`, as upstream does; its only producer reads the reference keys before PQ.
- `quorum_attestations` and `view_quorum_attestations` take `settled` and `late`, and `view_same_epoch`, `view_conflicting_fields_quorums` and `conflicting_fields_quorums` take `settledA` and `settledB`: a vote cast after the upgrade is read under the key of the record (`PqSettledFrom`, `Settled.lean`).
- `Run.depositsWitnessed`'s upgrade step takes `early : next.val.fork < .pq`.
  The upgrade to PQ rewrites every key, so no key after it is the key of a deposit.
- `selected_vote_key` is removed; `vote_key_of_uncrossed` gives it under `within`.

### Direct accountable safety when the upgrade lies in the shared prefix

**Ruling r1098: accepted.** fradamt chose option (a), the shared-prefix premise: "This is fine, we are accepting this at the upgrade."
The narrowing of the six direct-safety theorems below is accepted, not pending, as the ring's design notes record (ethlabs-org/pq-orbit-swarm `notes/analysis/2026-12-10-accountable-safety-under-rotation.md:109–112`).
The stake-form companions, option (b), are in [the entry after this one](#stake-form-companions-for-branches-that-split-before-pq-r1171-b); they add theorems and change none of these.

`accountable_safety`, `accountable_safety_third`, `accountable_safety_signed` and `accountable_safety_signed_third` take `upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x` in place of the bounds before PQ.
They add the alternative `LegacyKeyCollision shared.legacyKeys`.
`PqInSharedPrefix x` (`Settled.lean`) says that the shared prefix already reached PQ, so both tails read the keys that the shared upgrade wrote.
The forms `accountable_safety_of_lt_pq`, `accountable_safety_third_of_lt_pq` and the `_of_beforePq` signed forms keep the old statements with no new premise.

The premise is needed, and is not a gap of the proof.
Heze authorizes a registration only by the withdrawal address of the validator ([heze/beacon-chain.md:623–678 at `bd3d40b82`](https://github.com/ethlabs-org/consensus-specs/blob/bd3d40b82/specs/heze/beacon-chain.md)).
So two branches that split before PQ can register keys `kA` and `kB` for one index, with no slashable message.
After their upgrades the index signs under `kA` on one branch and `kB` on the other, so its double votes name no single key, and no two keys collide.
At `1747ff569` the PQ upgrade read the registrations of each branch with no finality check ([`merge_consolidation_registrations`, `get_validator_pq_registrations` and `compute_validators` in `pq/fork.md`](https://github.com/ethlabs-org/consensus-specs/blob/1747ff569be33c94f41d36284506caa94d1d72b6/specs/_features/pq/fork.md#new-compute_validators)), and the removed review control `HezeKeyControl.heze_keys_split` built this case.
From `895561cf3` the upgrade applies only finalized registrations ([the entry above](#the-upgrade-applies-only-finalized-registrations)), so that control no longer holds: a write after the finalized slot gives the derived key, which no one can sign with.
The premise stays for branches where one branch's pre-upgrade finalized checkpoint is missing from the other, where one validator can still hold a usable key on each branch.
Two different finalized checkpoints that both lie in the shared prefix give no second usable key: a write after the split is not finalized on its own branch.
Narrowing the premise to that case is the `PqInSharedPrefix` follow-up task.
The ring's design notes accept this case: ethlabs-org/pq-orbit-swarm `notes/analysis/2026-12-10-accountable-safety-under-rotation.md:109–112`.

**Ruling r1098, accepted for all six theorems (r1171).** Cross-family (GPT) review of the theorem changes: clean (8a4e, r1176).
`accountable_safety_justified` and `accountable_justified_unique` take `upgraded` in place of `uncrossedA`, `uncrossedB` and `keys`, and add the alternative `LegacyKeyCollision shared.legacyKeys` after a case split on it.
The old alternatives remain, and the collision alternative is added after them; the grouping of the disjunction follows each statement.
`accountable_safety_justified` concludes `AccountableOrHashEvidence … ∨ LegacyKeyCollision shared.legacyKeys`, and `accountable_justified_unique` concludes `j = k ∨ AccountableOrHashEvidence … ∨ LegacyKeyCollision shared.legacyKeys`, which Lean reads as `j = k ∨ (AccountableOrHashEvidence … ∨ LegacyKeyCollision shared.legacyKeys)`.
They carry `upgraded` for the reason above, which makes six theorems with that premise in place of four.
They had a bound on the tails before (`uncrossedA`, `uncrossedB`), and the argument cannot drop it: a tail that crosses into PQ on its own reads keys from its own registrations.
No other direct-safety headline has a narrowing.
They share the r1098 entry above and its ruling: fradamt accepted option (a), the premise, over (b) a stake-form disjunct and (c) a protocol fix, and r1171 records that the acceptance covers `upgraded` on all six theorems.

The building blocks move to `DirectSafety.Internal`, where they keep `uncrossedA`, `uncrossedB` (or `withinA`, `withinB`) and `keys`.
They are internal-grade, and no public theorem states a safety result under `keys` or `PqUncrossed`.
- `Internal.accountable_safety_justified_terminal` is consumed by `accountable_safety_justified` and by the store headlines `Store.Reachable.finalized_prefix_or_accountable` (through its private lemmas) and `Store.Reachable.finalized_ancestor_or_accountable`, which pass `PqUncrossed.refl` because every state of a store is in its fork.
- `Internal.accountable_justified_unique_terminal` is consumed by `accountable_justified_unique` and `Store.Reachable.justified_eq_or_accountable` in the same way.
- `Internal.accountable_safety_at_calls` is consumed by `accountable_safety`, which its `_third`, `_signed` and `_signed_third` forms use.
  `Internal.accountable_safety_at_calls_reference` is consumed by `Internal.accountable_safety_at_calls` and by `reducedTransfer_proved` (`Apriori/Common.lean`).
- `accountableKeys_subset_signedConflictKeys` and `signedConflict_of_accountable` stay public with `uncrossedA`, `uncrossedB` and `keys`.
  They conclude a set inclusion and a conflict of signed keys, not an accountability or safety statement about the runs.
  They are internal-grade, and `accountable_safety_signed` and `accountable_safety_signed_third` consume them.

### Stake-form companions for branches that split before PQ (r1171 b)

**Status: the cross-family review accepted the Lean, with changes to these docs.**
The form departs from the sketch of r1171(b) in four points, and uses the combined bound that r1171(b) allows; these are marked **(form)** below.
The integrator accepts this form for now, with the reading at mainnet scale stated below; restricting the reference to the positions of the core is a follow-up task.

This entry adds theorems and changes no statement.
The six theorems of the entry above keep their statements and their premise `upgraded`, and `Safety.lean` and `Signatures.lean` are unchanged.
`DirectSafety/KeySplit.lean` gives each of them a companion that takes every other premise, drops `upgraded` and gains one alternative, `KeySplitStake`.
No companion takes a new premise.

**The predicate.**
`KeySplitStake shared left right epoch` is the direct-safety bound with the validators matched by registry position:

```text
stake(refKeys x) <= 3 * (stake(evidenceKeys) + stake(keySplitKeys))
                    + 2 * max(derivedPositionDrift epoch left, derivedPositionDrift epoch right)
```

The three stakes are effective balances at `x`, read by `effectiveWeight x.state`, where `AccountableOrHashEvidence` reads its stakes.
A vote is read at its registry position, with the key that the registry holds there before the block of the vote (`Run.AcceptedAt`).
`SlashableAt left right i first second` says that position `i` cast two votes whose data a slashing would punish, the first under the key `first` and the second under `second`.
- `evidenceKeys` holds the reference keys whose position at `x` cast such votes under one key (`EvidenceAt`), or that a state of a tail holds slashed (`SlashedOnTail`).
  `slashable_of_slashableAt` gives `Slashable left right key` from `SlashableAt left right i key key`, so the first case is the slashable evidence of the six theorems.
  After an upgrade `evidenceKeys` is not a subset of `accountableKeys`: it holds the key of `x` at the position, and the votes were cast under the key that the upgrade wrote there.
- **(form)** `SlashedOnTail` counts a position whose validator a state of a tail holds slashed.
  It reads the slashed flag by position, where `accountableKeys` reads a slashing in a block of a tail that names the key.
- `keySplitKeys` holds the reference keys whose position cast such votes under two different keys (`KeySplitAt`).
- **(form)** The two sets are stated together, as r1171(b) allows.
  The proof takes two conflicting quorums, finds the positions that both count and splits each on its two keys, so neither set reaches the threshold alone.

**Why the validators are matched by position.**
**(form)** The drift of the six theorems (`derivedDrift`) matches a validator of `x` to a validator of a later state by its key.
The upgrade to PQ rewrites the keys, so after a tail upgrades that drift charges each rewritten reference key as lost and each new key as gained.
The bound by key then holds for the drift alone and says nothing about the conflict.
The upgrade keeps every registry position, so `derivedPositionDrift` matches by position, with the coefficients of `stateDrift`: twice the loss, once the gain and twice the boundary stake.
A validator that stays an FFG voter with the same effective balance across the upgrade then costs no drift.
A validator of `x` that is outside the core after the upgrade is charged as lost, so this drift is still an observed quantity, not a bound in closed form.
**(form)** From PQ the FFG voters are the core only, so `positionLoss` charges each unslashed reference position of `x` outside the core of a tail at its full balance.
So at mainnet scale the key-split alternative can be vacuous: the other terms of `KeySplitStake` reach the reference stake without it.
Take a state `y` of a tail, from PQ and inside the drift window, with distinct keys.
Let `R` be the unslashed reference stake at `x`, `C` the reference stake that the cores read at `y` can hold, and `S` the reference stake outside those cores that `y` holds slashed.
`positionLoss` skips the slashed positions, so the drift is at least 4 · max(0, R − C − S), and those positions count 3 · S through `SlashedOnTail` instead.
The upgrade core has at most `CORE_SIZE` = 6144 positions (`computeUpgradeCore_spec`), each of at most 2048 ETH at a Heze `x`, so one core holds C ≤ 12,582,912 ETH, and the current and the previous core at a later state hold at most twice that.
- With S = 0 the drift alone reaches `R` once R ≥ 4C/3: 16,777,216 ETH (2^24) for an upgrade inside the window, and 33,554,432 ETH (2^25) at a later state with two cores.
- For any `S` the drift and the slashed positions together reach `R` once R ≥ 3C/2: 18,874,368 ETH for an upgrade inside the window, and 37,748,736 ETH with two cores.

The key-split alternative carries content only below these sizes, as in the small-registry example below.
The bound needs such a state `y` inside the window, and `KeySplitAt` alone does not give one.
`KeySplitAt` and `Run.AcceptedAt` range over whole runs, while `derivedPositionDrift` stops one epoch past `epoch`, so a vote after an upgrade may lie past the window.
A reference restricted to the positions that stay in the core, in the pattern of `stateDriftOn`, might remove this condition; it is not tried here, and it is a follow-up task.

**The companions.**
Each concludes the alternatives of its theorem, then the collision alternative, then `KeySplitStake`:

| Theorem | Companion | Alternatives before the collision |
| --- | --- | --- |
| `accountable_safety` | `accountable_safety_or_keySplit` | `AccountableOrHashEvidence` |
| `accountable_safety_third` | `accountable_safety_third_or_keySplit` | the one-third bound, `HashEvidence` |
| `accountable_safety_signed` | `accountable_safety_signed_or_keySplit` | the signed bound, `HashEvidence`, `SigningEvidence` |
| `accountable_safety_signed_third` | `accountable_safety_signed_third_or_keySplit` | the signed one-third bound, `HashEvidence`, `SigningEvidence` |
| `accountable_safety_justified` | `accountable_safety_justified_or_keySplit` | `AccountableOrHashEvidence` |
| `accountable_justified_unique` | `accountable_justified_unique_or_keySplit` | `j = k`, `AccountableOrHashEvidence` |

**(form)** The collision alternative is `LegacyKeyCollision (shared.append left).legacyKeys ∨ LegacyKeyCollision (shared.append right).legacyKeys`, in place of `LegacyKeyCollision shared.legacyKeys`.
When the branches split before PQ the upgrades lie in the tails, so `shared.legacyKeys` is empty.
The keys of a state of a tail are then distinct only if no two keys collide at the upgrade of that tail, and `EnoughStake` and the quorum counts are stated by key.
`LegacyKeyCollision shared.legacyKeys` implies both alternatives (`LegacyKeyCollision.mono`).

Each companion is a case split on `upgraded`.
Where it holds, the theorem itself gives the first alternatives.
Where it fails, one of two new theorems gives `KeySplitStake`; they take no hypothesis on the forks, so the stake form holds at every fork:
- `keySplitStake_of_conflict`: a finalized field of the left run conflicts with a justified or finalized field of the right run at its epoch or later.
  It concludes `KeySplitStake … ∨ HashEvidence … ∨ LegacyKeyCollision (shared.append left).legacyKeys ∨ LegacyKeyCollision (shared.append right).legacyKeys`.
- `keySplitStake_of_justified_ne`: two justified fields at one epoch are equal, or `KeySplitStake` holds, or one of the two collisions does.

In the split case the one-third and the signed companions give the same `KeySplitStake`, with its drift and for the votes that the runs accepted.
A form by position with no drift, or for signed votes, is not proved here.
In the split case the `_third` and `_signed_third` companions keep the premises `stableA` and `stableB` of their theorems.
`StableKeys x u` fails at any state `u` after an upgrade, since the upgrade rewrites every key.
So these two give `KeySplitStake` only when the whole drift window lies before both upgrades, where no quorum vote is split.

**What a key in `keySplitKeys` shows.**
It is no evidence of a fault of the protocol, but of a key split that Heze allows.
Heze authorizes a registration by the withdrawal address alone, so one index may hold the key `kA` on one branch and `kB` on the other.
From `895561cf3` the upgrade applies only finalized registrations ([the entry above](#the-upgrade-applies-only-finalized-registrations)), so such a split needs each divergent registration to be finalized on its own branch before its upgrade.
No attester slashing can carry two votes under two keys.
**(form)** `KeySplitAt` holds in a second case too: one vote is cast before an upgrade, under the BLS key, and the other after it, under the XMSS key, on one branch or on two.
The upgrade leaves that pair unslashable as well, and no premise of the theorems separates the two cases.

**Controls.**
`keySplitKeys_eq_empty_of_lt_pq` proves that `keySplitKeys` is empty when both runs end before PQ: a position of `x` keeps its key along a run that does not reach PQ.
So before PQ the split term of `KeySplitStake` is zero; the positions slashed on a tail and the drift by position stay in the bound.
The control covers only the case where `upgraded` holds vacuously, so it does not exercise the split branch.
The two general theorems and the six companions depend on `propext`, `Classical.choice` and `Quot.sound` only.

**Example, a small registry.**
Take four validators of 32 ETH at `x`, in Heze, so the reference stake is 128 ETH.
Validators 0, 1 and 2 register one XMSS key on branch A and another on branch B, and validator 3 registers the same key on both.
Both branches upgrade, all four validators stay FFG voters with 32 ETH, and validators 0, 1 and 2 finalize conflicting checkpoints, each with 96 of 128 ETH.
No two conflicting votes share a key, so `accountableKeys` is empty.
No key of `x` has the request form of an XMSS key, so `derivedDrift` charges the four keys of `x` as lost and the four new keys as gained: at least 2 · 128 + 128 = 384 ETH.
The bound by key then reads 128 ≤ 3 · 0 + 2 · 384 or weaker, and holds for the drift alone.
By position the drift is 0, and `keySplitKeys` holds the keys of validators 0, 1 and 2, so `KeySplitStake` reads 128 ≤ 3 · (0 + 96) + 0.
The validators that voted on both branches under two keys hold 96 ETH, more than a third of 128 ETH.
The example holds only if both divergent registrations of each of validators 0, 1 and 2 survive finality: before its upgrade, each branch finalizes an epoch that starts at or after the slot of its registration.

**Example, a finalized registration narrows the keys.**
Take a minimal state with eight slots an epoch, and branches that split at slot 60, after the shared prefix finalized epoch 5, slot 40.
Validator 3 registered the key `k` at slot 30, in the shared prefix.
That registration is finalized on both branches, so both upgrades apply `k`, and validator 3 votes under one key on both: two conflicting votes of it are slashable evidence, not a key split.
Validator 1 registers `kA` on branch A at slot 65 and `kB` on branch B at slot 66.
On a branch that upgrades before it finalizes an epoch starting at or after its registration, the filter drops that registration, and validator 1 takes its derived key, which no one can sign with, so it casts no vote after that upgrade.
Validator 1 can enter `keySplitKeys` through two registrations only if, before its own upgrade, branch A finalizes an epoch that starts at or after slot 65 and branch B one that starts at or after slot 66.
This reads the filter against the definitions; it is not a kernel check.

### Checkpoint ancestry and fast confirmation end in the collision alternative

Every state of a store is in the fork of the store, so no run from the anchor to a held state crosses into PQ.
Only a collision of legacy keys in the run to the anchor can then break distinct keys.

- The headlines take no new premise and add the alternative `LegacyKeyCollision pre.legacyKeys`, after a case split on it: `Store.Reachable.finalized_ancestor_or_accountable` (checkpoint ancestry), and `Execution.rootViable_of_checked_call`, `Execution.observedRestart_covers_or_evidence`, `Execution.finalized_ancestor_of_heads_or_evidence`, `Execution.rootInFilteredTree_of_checked_or_evidence`, `Execution.honestTargetVotes_signed_of_checked_or_evidence` and `Execution.mem_supportersOf_of_duty_epoch_or_accountable` (fast confirmation).
- **Cross-family (GPT) review: clean (8a4e, r1176).**
  `Store.Reachable.finalized_prefix_or_accountable`, `Store.Reachable.justified_eq_or_accountable`, `Execution.finalized_prefix_or_accountable`, `Execution.justified_eq_or_accountable`, `Execution.finalized_read_or_accountable` and `Execution.held_finalized_read_or_accountable` drop `keys` and add the alternative `LegacyKeyCollision pre.legacyKeys`.
  The old alternatives remain, and the collision alternative is added after them; the grouping of the disjunction follows each statement, so a caller does not remove the collision with one top-level `.resolve_right`.
  They keep `early`, the premise of each headline above, that no upgrade is due at a held slot: it says the store stays in its fork, and the headlines keep it too.
  The private lemmas under them keep `keys`.
  Their callers below, which had kept `keys`, are converted in the same way (next bullet).
  The headline `Execution.mem_supportersOf_of_duty_epoch_or_accountable` passes the alternative on.
- **Cross-family (GPT) review: clean (8a4e, r1176).**
  These 23 lemmas, which took `keys : NoLegacyKeyCollision pre`, drop it and add the alternative `LegacyKeyCollision pre.legacyKeys`, after a case split on it: `Execution.finalizedFamily_or_historical_evidence`, `Execution.selectedCheckpointsAgree_or_evidence`, `Execution.heldFinality_or_evidence`, `Execution.crossStoreFinality_or_evidence`, `Execution.isAncestor_getHead_of_duty_epoch_or_accountable`, `Execution.isAncestor_getHead_of_historical_anchor_with`, `Execution.honestHeadsCover_of_checked_call`, `Execution.honestHeadsCover_of_viableAt`, `Execution.rootViableAt_of_checked`, `Execution.rootViableAt_of_checked_or_evidence`, `Execution.justified_comparable_of_checked`, `Execution.justified_eq_currentTarget_of_noConflictingCheckpoint`, `Execution.justifiedHonestlySigned`, `Execution.justifiedSigned_at`, `Execution.callRolloverRead_or_evidence`, `Execution.honestHeadsExist_or_evidence_of_gated`, `Execution.honestHeadsExist_or_evidence_of_gloas`, `Execution.rootHeld_of_honest_vote`, `Execution.rootInFilteredTree_of_checked`, `Execution.source_surplus_or_historical_evidence_with`, `segmentMembers_cover`, `walkMembers_cover` and `walk_holds`.
  The old alternatives remain and the collision alternative is added, as above, and no other premise changes.
  A caller that still holds `keys`, or a bound before Gloas or PQ (`NoLegacyKeyCollision.of_lt_pq …`), discards the collision alternative where it sits, so the theorems with a bound before Gloas or PQ keep their statements.
- `Store.ForwardReachableWith.pubkeysDistinct_of_blockState` and `Store.ForwardReachableWith.countedRun_enoughStake` move to `Store.ForwardReachableWith.Internal` and keep `keys`.
  Their conclusions are the distinct keys of a held state and a stake floor on its counted run, not accountability statements.
  `Execution.justifiedSigned_at` is their one consumer, through `counted_stake_large`, and `Execution.justifiedHonestlySigned` consumes that.
- The lemmas below them take `keys : NoLegacyKeyCollision pre` after `pre`, as upstream `8c63b62c4` and `9da3be19` do.
  Each theorem with a bound before Gloas or PQ discharges it with `NoLegacyKeyCollision.of_lt_pq`, so `Execution.honestHeadsExist_or_evidence`, `Execution.honestHeadsCover_of_historical_anchor` and `Execution.honestHeadsCover_of_signed_justification` keep their statements.
  `Execution.callInvariant_of_run` kept its statement in the same way until [it dropped its bound before PQ](#the-call-invariant-no-longer-stops-before-pq), and now ends in the collision alternative.

### Frames keep all three key fields

From PQ the record holds the XMSS key and the VRF root as well as the 48-byte key, so a frame keeps all three.
`Frame.keyFieldsPrefix` is new: the key fields of the validators before a step are a prefix of those after it.
The premise of `EpochCoreLaws.setValidatorAt`, and of `frame_setValidator`, `frame_setValidatorAt_of_whole`, `frame_setValidator_of_whole`, `setValidatorAt_of_sameBalance` and `setValidator_of_sameBalance`, is now `validator.keyFields = old.keyFields` in place of `validator.pubkey = old.pubkey`.
Every write of the form `{v with …}` that leaves the keys alone discharges it by `rfl`.
`PqRegistrationsKept` is replaced by `XmssKeysKept`, the equality of the key fields; `AttesterReadsKept.of_frames` takes `keys`.
`RegistrationsAppend.xmssPubkey_eq` and `upgradeToPq_validatorKeys` are removed: no PQ reader reads the registration lists any more.

### The ring model

- `computeValidators` places the keys as EthLib does, and `computeBuilders` is EthLib's.
  `computeValidators_ring_spec` adds that the key fields are those of `upgradePqKeys`, and reads `pqRegisteredIndices` of the filtered registrations.
- U4.2 `upgradeToPqRing_keyOf`: the record key is the one `hezeKeyOf` gives from the Heze state, its registered key or the key derived from its BLS key.
- The K2 range facts are retired: `InRange`, `InRange.unnamed`, `KeyEntriesInRange`, `HezeInRange` with its lemmas, `upgradeToPqRing_inRange`, `upgradeToPqRing_inRange_iff`, `KChain.depositKey_kept`, `KChain.unregistered_kept`, `upgrade_depositKey_of_keyEntries`, `upgrade_depositKey_of_hezeInRange` and `upgrade_depositKey_of_run`.
  InRange is trivial once every index has a record key.
- `upgrade_depositKey` now says that a created validator keeps the key of its record; it no longer takes `unnamed`.
- `addValidatorPq` mirrors `apply_pending_deposit` at `1747ff569` (`beacon-chain.md:2142–2177`).
  The new validator holds the XMSS key of `compute_deposit_pubkey` and the VRF root of `compute_deposit_vrf_root`, and a legacy deposit exits it at once.
  `addValidatorPq_summary` reads `depositIsLegacy`, and `addValidatorPq_notLegacy` gives a non-legacy validator the key its deposit names.
  With Pari's legacy set (r1120) it also concludes `legacyNext s t L = L` and takes `twoSlots : 2 ≤ SLOTS_PER_EPOCH`, which `addValidatorPq_legacyCreated` needs.
  `registerDepositKey`, `addValidatorPq_new` and the registration lemmas of the old deposit are removed.
- `upgradeLegacy merged` is the legacy set `L₀` at the upgrade, the validators that no registration kept by `get_validator_pq_registrations` names; `upgradeLegacy_computeValidators` reads their keys and exits from `computeValidators`.
- `HezeKeyControl`: `computeValidators_eq`, `upgrade_ok` and `candidate_after_upgrade` take `data`, the registrations the upgrade reads, and the registry after the upgrade is `registryWith key`.
  `heze_keys_split` keeps its statement.
- `upgradeToPqRing_exited` states `LegacyExited` over the legacy set at the upgrade ([Ring: K0 reads a ghost legacy set](#ring-k0-reads-a-ghost-legacy-set)).

### The upgrade carries the departure queues and rewrites the keys of pending deposits

`upgrade_to_pq` at `1747ff569` (`fork.md`) no longer restarts the exit and consolidation queues: the PQ state keeps the four queue fields of the Heze state.
It also rewrites the pending deposits with `compute_pending_deposits`.
A deposit whose key is the BLS key of a validator (the first one, as `validator_pubkeys.index` finds it) takes the request form of that validator's new XMSS key; any other deposit keeps its key, and every deposit keeps its amount.

- `restartDepartureQueues` is removed, and `upgradeToPq` is `mergeConsolidationRegistrations`, then `upgradeToPqMerged`.
  `computePendingDeposits` (`Transition/UpgradePq.lean`) mirrors `compute_pending_deposits`, and `upgradeToPqMerged` writes the pending deposits with it.
- **`computePendingDeposits pre validators` → `computePendingDeposits pre` (r1177; cross-family (GPT) review pending).**
  The specification indexes the output of `compute_validators` at the first old index with the deposit's key (`fork.md:369–372` at `1747ff569`), and raises if that index is out of range.
  The old helper took that output as an argument and kept the deposit unchanged when the array was too short: with one old validator, its pending top-up and `validators := #[]`, it returned the deposit with its BLS key, where the specification raises.
  `upgradeToPqMerged` never passed a short array, since `computeValidators` keeps the size of the registry, but the public helper diverged.
  The helper now reads the key from `pre`: the validator at that index after the upgrade holds the key of `upgradePqKeys (upgradePqData pre index)`, and `findFinIdx?` gives an index in range, so no short-array case remains.
  `upgradeToPqMerged` keeps its statement.
  `upgradeToPqMerged_pendingDeposits` concludes `… = computePendingDeposits pre` in place of `… = computePendingDeposits pre post.validators.data`, and `computePendingDeposits_size` loses its `validators` argument.
  New: `upgradeToPqMerged_pendingKey`, the key read from `pre` is the 48-byte key of the upgraded validator at that index, as the specification reads it.
  It takes the bound `i < pre.validators.data.size` only, and the bound after the upgrade follows from `computeValidators_spec`; the earlier form of r1177 also took `i < post.validators.data.size` (r1181).
- **Cost: the dictionary of registrations is built once (r1181; cross-family (GPT) review pending).**
  `upgradePqData pre index` filters the registrations, which derives the legacy key of every validator, on each call.
  `computeValidators` called it for each validator, and the r1177 form of `computePendingDeposits` for each deposit that names a validator, so both passes were quadratic in the registry.
  `upgradePqDataMap pre` folds the filtered registrations once into a `Std.TreeMap` by index.
  `upgradeToPqMerged` binds it once and passes it to the two workers `computeValidatorsWith` and `computePendingDepositsWith`, so one upgrade filters the registrations once.
  The registered test of `compute_validators` reads the map too (`data.contains i`), in place of the separate set `pqRegisteredIndices`, which filtered the registrations a third time.
  So the upgrade derives one legacy key per validator to filter, plus one per unregistered validator and at most one per deposit for the new keys.
  `upgradePqDataMap_getElem?` proves that the map holds `upgradePqData pre index` at each index, the last registration of the index, as the dictionary of `compute_validators` keeps it; `upgradePqDataMap_contains` proves that it holds an index exactly when `pqRegisteredIndices pre` does.
  The wrappers `computeValidators delay pre` and `computePendingDeposits pre` build the map themselves and keep their signatures and statements, and so does `upgradeToPqMerged`; `computeValidators_spec` and `upgradeToPqMerged_pendingKey` still read `upgradePqData` and `pqRegisteredIndices`.
  Two lookups are indexed (r1189).
  `upgradeValidatorRegistrations` puts the derived keys in a search tree, in place of a scan of the derived keys for each registration.
  `computePendingDepositsWith` reads each deposit's validator from `firstKeyPositions`, the first position of each key, built once with `insertIfNew` so that the first match wins, in place of a scan of the registry for each deposit, as `validator_pubkeys.index` does.
  Building the first-position index and looking up all `D` deposit keys takes `O((V + D) log(V + 2))` key comparisons, for `V` validators; filtering `R` validator registrations against derived keys takes `O((V + R) log(V + 2))`.
  The scans took `D · V` and `R · V` comparisons, `V²` when `D = V`; the queue of pending deposits is not bounded by the 16 deposits that an epoch processes.
  Every statement keeps its form.
  The lemmas `upgradeValidatorRegistrations_eq_filter` and `computePendingDepositsWith_eq_scan` state the two scans of the specification, and `firstKeyPositions_getElem?` gives `(firstKeyPositions validators)[key]? = (validators.findFinIdx? (·.pubkey == key)).map (·.val)`; the proofs that unfolded the scans rewrite with them.
  The builder registrations still scan the derived keys of the builders, which are few.
  `upgradeToPqMerged_pendingDeposit_topUp` and `upgradeToPqMerged_pendingAmounts` keep their statements.
- `upgradeToPq_merged`: before, the merged upgrade gave `mid` and `restartDepartureQueues config mid = .ok post`.
  Now its last conjunct is `mid = post`.
- `upgradeToPq_departureQueues` moves to `UpgradeMergeFacts`.
  Before, the earliest exit epoch of `post` was `compute_activation_exit_epoch` of the upgrade epoch, its exit balance to consume was the exit churn of `post`, and its consolidation queue was that of the merged state.
  Now each of the four queue fields of `post` equals the field of the Heze state `pre`.
- `Run.departureCallTraces_seats`: in the case that crosses the upgrade, the conjuncts `computeActivationExitEpoch preset (getCurrentEpoch pre) = .ok post.earliestExitEpoch` and `getExitChurnLimit config post = .ok post.exitBalanceToConsume` become `post.earliestExitEpoch = pre.earliestExitEpoch` and `post.exitBalanceToConsume = pre.exitBalanceToConsume`.
  `Run.exitReserveWithin_le` keeps its statement.
  Its calls after the cut now start from the churn that the calls before it leave, which `DepartureQueueTrace.left_le` (now public) bounds by the exit cap.
  Its PQ term is now all slack; [the next entry](#the-near-exit-reserve-bound-drops-its-pq-term) removes it.
- Premises dropped: `restart` from `upgradeToPq_exists_ok` and `upgradeToPq_exists_ok_of_lookahead`, the restart conjunct from `PqUpgradeTotal`, the restart clause and the `config` argument from `PqUpgradeObligations`, and `ended` from `PqUpgradeObligations.of_run`.
- Removed with the restart: `restartDepartureQueues_frame`, `restartDepartureQueues_exists_ok_of_merged` and the ring control `HezeKeyControl.restart_ok`.
  `PqRing.ExitRestartControl` (`no_trace_across_restart`, `earliest_le_of_trace`) is deleted: once the queue carries, the trace from the Heze exit queue continues into PQ, so its obstruction no longer holds.
- `upgradeToPqRing` (ring model) no longer resets the queues or writes the churn of the attesting set into them.
- New facts: `upgradeToPqMerged_queues`, `upgradeToPqMerged_pendingDeposits`, `upgradeToPqMerged_pendingAmounts`, `computePendingDeposits_size`, `upgradeToPqMerged_pubkey`, `upgradeToPq_epoch_lt` (the upgrade epoch plus one fits in 64 bits, which replaces the restart as the reason the upgrade epoch is not `FAR`) and `upgradeAttestingSets_next`.
- **A pending top-up stays a top-up** (`upgradeToPqMerged_pendingDeposit_topUp`, `ValidatorKeysPq.lean`).
  Take a pending deposit of the merged state whose key is that of a validator, the first such at `position`.
  After the upgrade the deposit at the same place keeps its amount, and if the keys of `post` are distinct, `position` is the first validator with its new key.
  So `applyPendingDeposit` tops up `position` and does not create a validator.
  Without the rewrite the deposit would keep a BLS key that no PQ record holds, and would create a new legacy validator.
  `upgradeToPq_pendingDeposit_topUp` reads it through the whole upgrade: the merge keeps the pending deposits and the keys, and `applyPendingDeposit` on the deposit after the upgrade is `increaseBalance` at `position` by the amount (Operations.lean, the known-key branch).
- `pqRegisteredIndices_named` (`PendingConsolidations.lean`, formerly private) is public, the converse of `pqRegisteredIndices_contains`: an index the upgrade registers is named by a registration of `upgradeValidatorRegistrations pre`.
  Before, the private form named a registration of `pre.validatorPqRegistrations`, which drops the filter of `get_validator_pq_registrations`.

### The near exit reserve bound drops its PQ term

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

`Run.exitReserveWithin_le_tight` and `Run.exitReserveWithin_le_of_runBounded_tight` (`FastConfirmation/ExitReserveBound.lean`) state the near exit reserve bound without the PQ term.
`Run.exitReserveWithin_le` and `Run.exitReserveWithin_le_of_runBounded` keep their statements and are now corollaries of them, so no caller changes.

```text
exitReserveWithin source epochs ≤
  exitReserveBoundWithin config preset fork T epochs +
  epochs * max 1 (cohortCap config source.validators.data.size) * MAX_EFFECTIVE_BALANCE +
  R * exitCountWithin source epochs
```

The old bound added `if .pq ≤ fork then capMaxAt preset fork + epochs * exitCapAt config preset T else 0` to the right-hand side.
The upgrade carries `earliest_exit_epoch` and `exit_balance_to_consume` (consensus-specs pq-orbit `3d396fa7a`, `fork.md`), so the exit calls before and after the cut are one queue.
The proof joins the two traces of `Run.departureCallTraces_seats` with `DepartureQueueTrace.append`, at the carried state, into one trace from the first Electra state.
That trace costs one overshoot and one churn per epoch, which `exitReserveBoundWithin` already holds.
Neither the premises nor `Run.departureCallTraces_seats` change.

On mainnet, `exitCapAt T = max(128 ETH, T / 2^15)` rounded down to 1 ETH, and `MAX_EFFECTIVE_BALANCE_PQ` is 8,192 ETH.
At `T` = 34,000,000 ETH the exit churn is 1,037 ETH an epoch and the consolidation churn is 518 ETH, so `exitReserveBoundWithin` is 1,555 · `epochs` + 16,384 ETH.
The removed term is 8,192 + 1,037 · `epochs` ETH.
The removed term is 51% of `exitReserveBoundWithin` at 1 epoch, 54% at 3 epochs and 57% at 8 epochs, before the cohort and `R` terms:

| `epochs` | new `exitReserveBoundWithin` | removed term | old `exitReserveBoundWithin` + term |
| --- | --- | --- | --- |
| 1 | 17,939 ETH | 9,229 ETH | 27,168 ETH |
| 3 | 21,049 ETH | 11,303 ETH | 32,352 ETH |
| 8 | 28,824 ETH | 16,488 ETH | 45,312 ETH |

### Public theorems that still take `keys`, `PqUncrossed`, `early` or `upgraded`

- `upgraded`: `accountable_safety`, `accountable_safety_third`, `accountable_safety_signed`, `accountable_safety_signed_third`, `accountable_safety_justified`, `accountable_justified_unique`.
- `keys` and `PqUncrossed`: the lemmas of the two sections above (`DirectSafety.Internal.*`, `accountableKeys_subset_signedConflictKeys` and `signedConflict_of_accountable` among them), and `NoLegacyKeyCollision.append`, `PqSettledFrom.of_append`, `PqSettledFrom.uncrossed_of_vote`, `PqInSharedPrefix.pqUncrossed`, `Run.legacyKeys_eq_nil_of_uncrossed`, `Run.pqUncrossed_prefix`, `keys_chainStep`, `within_pq_split`, `processUpgrades_induction_within`.
- `keys` in fast confirmation and checkpoint ancestry: `Store.ForwardReachableWith.Internal.pubkeysDistinct_of_blockState` and `Store.ForwardReachableWith.Internal.countedRun_enoughStake`.
  No public accountability or evidence conclusion there takes `keys`.
  The private lemmas of `CheckpointAncestry.lean`, `HistoricalCoverage.lean` and `HonestHeads.lean` keep it.
  Outside this list, `Internal.*`, `accountableKeys_subset_signedConflictKeys`, `signedConflict_of_accountable` and the key-distinctness, count and stake lemmas of the sections above still take `keys`, and none concludes a safety or accountability statement about two runs.
- `early : _ < .pq`: `Run.pubkeysDistinct`, `EpochCall.pubkeysDistinct`, `validatorKeys_prefix_and_distinct_of_genesis_chainSteps`, `Run.depositsWitnessed`, and the `_of_lt_pq` forms.

## Heze registration removal moves the last entry into the slot

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

[consensus-specs#5978](https://github.com/ethereum/consensus-specs/pull/5978) changes Heze `remove_validator_pq_registration` and `remove_builder_pq_registration` (`pq-orbit` `bd3d40b82`, `specs/heze/beacon-chain.md:308–326`).
Each removes only the first registration of its owner: the last registration moves into that slot, and the list drops its last element.
Before, Lean removed every registration of the owner and kept the order of the others.
`swapRemoveRegistration` (`Mutators.lean`) mirrors the new rule, and `removeValidatorPqRegistration` and `removeBuilderPqRegistration` call it.

The old preservation theorem for exits fails without a uniqueness invariant.
Take two registrations for the same eligible validator.
An exit removes only the first, so the second registration names a validator whose exit epoch is now finite.
Kernel controls in `review/pq-ring-heze-swap-remove/Controls.lean` evaluate the rule on lists of owners: `#[1, 2, 3, 2, 4]` without owner 2 becomes `#[1, 4, 3, 2]`, and `#[7, 7]` without owner 7 becomes `#[7]`.
These are constructed lists, not states of a run.
Ruling r1076 therefore adds owner uniqueness to the predicate itself.

- `RegisteredValidatorsEligible` (`PqRegistrations.lean`) is now a conjunction of two parts.
  The first is the old clause: each registration names a validator with execution credentials and exit epoch `FAR_FUTURE_EPOCH`.
  The second is new: no two registrations name the same validator index.
  The first part is named `RegisteredValidatorsEligible.Eligible`, and the projections `RegisteredValidatorsEligible.eligible` and `.ownersDistinct` give the two parts.
- Run invariance and input premises differ (r1180).
  Along a run from the upgrade to Heze, the stronger predicate costs no premise: every run theorem discharges it, as the next bullet shows.
  A theorem that takes the predicate for an arbitrary input state, such as a preservation step `processBlock_registeredEligible` or a field of `ChainHolds` given by a caller, now asks that caller for owner uniqueness as well.
  A theorem that reads only the first part takes `RegisteredValidatorsEligible.Eligible`, the premise it took before this change, and its callers pass `.eligible`.
  They are the public `mergeConsolidationRegistrations_exits`, `registryLifecycleTo_upgradeToPq`, `upgradeToPq_reachedExitsKept`, `upgradeNext_reachedExitsKept` and `CapStep.upgrade`, and the private `mergeCap_merge`, `CapStepR.upgradeToPq`, `CapStepR.upgrade` (`ValidatorStep.lean`), `departs_merge` and `departedSince_merge` (`Totality/ChainHolds.lean`).
  `CapStep.upgrade` (r1182): `registered : t.val.fork = .pq → ∀ heze before, RegisteredValidatorsEligible s.state ⟨heze, before⟩` → `… RegisteredValidatorsEligible.Eligible s.state ⟨heze, before⟩`, a weaker premise; its callers outside PQ pass an absurd case and need no change.
  So their statements match the ones before the swap-remove.
- For the results of a run from genesis the new part is an invariant, not a premise.
  A preservation theorem for an arbitrary input state, as in the bullet above, still takes it as a premise.
  The upgrade to Heze starts with no registrations (`upgradeToHeze_registeredEligible`).
  A registration request overwrites the registration of an owner that has one and appends only for an owner without one (`processValidatorPqRegistrationRequest_eligible`, through `processValidatorPqRegistrationRequest_indices_nodup`).
  An exit and a consolidation remove a registration, which keeps the owners distinct (`initiateValidatorExit_registeredEligible`, `queueConsolidation_registeredEligible`).
  Blocks, slots, upgrades and runs carry the predicate as before: `processBlock_registeredEligible`, `advanceSlot_registeredEligible`, `upgradeNext_registeredEligible` and `Run.registeredEligible` keep their statements and take no new premise.
  `ChainHolds.registrations` and the matching `RunHolds` field keep their shape and now also carry uniqueness.
- With distinct owners, an exit of validator `i` removes the only registration of `i`, and every other registration stays.
  `mem_swapRemoveRegistration` gives one direction: an entry after the removal was an entry before, with another owner.
  The new `mem_swapRemoveRegistration_of_ne` gives the converse, from the permutation of `swapRemoveRegistration_cases`: every entry with another owner stays, with no uniqueness premise.
- `removeValidatorPqRegistration_nodup` and `removeBuilderPqRegistration_nodup` keep their statements.
  Their proofs now read that the swap-remove result, followed by the removed entry, is a permutation of the old list (`swapRemoveRegistration_nodup`).
  `processBlock_ownersDistinct` and `Run.validatorPqOwnersDistinct` keep their statements and proofs.
- No theorem stated the order of the registrations or the removal of every registration of an owner, so no statement is restated.
- The builder registrations need no new invariant.
  No proof reads which builder registrations survive a builder exit; the existing `PqRegistrationsDistinct` facts hold through the swap-remove for any key.

## PQ builder entry binds the name to an XMSS key

The contract may preregister a builder key with withdrawal credentials.
A matching deposit consumes the binding, and a mismatch leaves the state unchanged.
Only builder keys and names conflict with a builder binding.

A returning builder keeps an actual registration of its name and key.
An absent registration does not match the all-zero key, so a fresh deposit can register that key.

PQ puts builder preregistrations at request type `0x08`, with at most four requests per payload.
The state puts builder bindings at position 49, leaves 50 empty, and puts the ring at 51 and 52.

`ExecutionRequests.typedLists_types` inserts `0x08` before voluntary exits at PQ.
`parentRequestsRoot_of_pq` checks that all three PQ-only lists are empty for a pre-PQ parent.
`applyParentExecutionPayload_ok_of_pq` adds the builder preregistration fold after the validator fold.
The forms before PQ are unchanged.

`processBuilderDepositRequest_eq` keeps the builder-only frame before PQ.
`processBuilderDepositRequest_builders` also permits writes to builder key registrations and preregistrations.
`builderBalanceSum_processBuilderDepositRequest_pq` adds exactly the amount when the deposit passes the prefix and binding checks and succeeds.
`processBuilderDepositRequest_of_binding_mismatch` leaves the entire state unchanged.
The exact known-key and new-key balance laws before PQ retain their conclusions and take the pre-PQ bound.

## Envelope backfill checks the block, the child and the signer

Upstream consensus-specs #5771, read at `1747ff569` (integrator rulings r1077 and r1079), adds the backfill of execution payload envelopes.
The spec pin of this file does not move.
Cross-family (GPT) review pending.

`executionPayloadEnvelopeMatchesBlock` is the shared check of an envelope against its block and bid.
The live check and the backfill both use it.
`verifyBackfilledExecutionPayloadEnvelope` adds the canonical-child commitment: the next block names the block hash of the payload as its parent hash.
It also asks the execution layer for the block hash of the payload.
`verifyBackfilledExecutionPayloadEnvelope_ok_iff` states these three checks.

`verifyBackfilledExecutionPayloadEnvelopeSignature` checks a signature only when the key of the signer is known.
The signer of a self-build is the proposer of the block.
Any other signer is known only if `isOriginalBuilder` holds: the registry holds the index, with a deposit epoch below the epoch of the block.
Otherwise the envelope is stored as received.
`..._of_unknown` states this at every fork.
Before PQ the key is the BLS key of the state, and `..._ok_iff_of_not_pq` and `..._of_signer_error` state that case.
`..._ok_iff_of_pq` states the PQ override.
A block before `PQ_FORK_EPOCH` returns without a check (`..._of_before_pq`), because the state holds no BLS key for it.
A block from `PQ_FORK_EPOCH` is checked with `xmss_verify` against the XMSS key of the state.
No branch checks a pre-PQ envelope against a migrated XMSS key.
`backfillBlock_ok` is a theorem of blocks and does not change.

**Changed error priority, no changed statement.**
`verifyExecutionPayloadEnvelope_ok_iff` keeps its statement, so the accepted envelopes are the same.
Spec `1747ff569` moves the signature check after the timestamp and the withdrawals.
It checks the fields in the order of the matcher: builder, gas limit, slot, block root, parent root, RANDAO, block hash, parent hash, requests root.
The Lean check now follows that order.
An envelope with a wrong builder and a wrong beacon block root used to fail with `envelopeWrongBlockRoot` when the signature verifies, because the old order checked the signature first, and now fails with `envelopeWrongBuilder`.
An envelope with an unregistered builder index, other than the one of the bid, used to fail with the accessor error of the signature check, and now fails with `envelopeWrongBuilder`.
The reason is that Lean mirrors the order of the assertions in the spec.
Only the first error of a rejected envelope differs.

**Keys of the PQ branch.**
The PQ branch reads the Heze-registration readers `getValidatorXmssPubkey` and `getBuilderXmssPubkey`, as `verifyExecutionPayloadEnvelopeSignature` does.
Spec `1747ff569` reads `state.validators[i].pubkey` and `state.builders[i].pubkey`.
The statements name the readers, so the key-model landing changes the reader and not the statements.
An original builder with no registration reads the zero key, so its envelope fails the check.

## Stored PQ caps can only raise the Electra maximum

Spec `30c8fc45e` accepts PQ compounding caps from 2,048 through 8,192 ETH.
Values outside that range read as 2,048 ETH, including a stored 64 ETH cap.
This keeps a validator with 2,048 ETH at the upgrade from losing effective balance at the next update.
The cap for non-compounding credentials does not change.

`min_le_withdrawalMax_of_compounding` uses the preset's cap order to recover the activation floor.
`withdrawalMaxEffectiveBalance_setMax_pq` uses the order between the Electra and PQ caps.
Neither changes its statement.

Spec `e9682eb09` clarifies that the next epoch's new candidates may enter its orbit at the upgrade.
`computeUpgradeAttestingSet` already passes that epoch's own candidates to `computeAttestingSet`.
The orbit pool removes only the retained core, which the upgrade epoch chose.

## The ring Python baseline has 26 failures

Ruling r1047 uses canonical ring `8ef6e98ff` as the Python baseline.
The checks below all failed on that head.

- 16 Gloas gossip and API publish cases use eight oversized inputs from the pinned release.
  The Gloas list types at `6a1619b43` reject these inputs in SSZ before the gossip checks run.
  The cases cover deposits, parent builder exits, payload attestations, builder deposits,
  builder exits, consolidation requests, withdrawal requests and payload withdrawals.
  L0 owns the test expectations and will keep the source vectors unchanged.
- Three Gloas slashing and upgrade checks share the indexed-attestation bound of 8,192.
  The upgrade test expects Gloas SSZ to decode 8,193 indices.
  The two slashing checks expect a transition rejection, which the SSZ guard preempts.
  L0 owns the test expectations and a separate decodable slashing control.
- Four preset and API map comparisons expect four attesting-set epochs and old Gloas size keys.
  The ring presets have three epochs, and the Gloas presets omit those keys.
  L0 owns the spec-derived comparisons, which pass with the current pin's
  `PREREGISTRATIONS_LIMIT` spelling.
- Two rejection catalog checks lack decisions for `attestingSetNotHeld`, `emptyCore`
  and `targetBeforeUpgrade`.
  L0 owns the table entries for the source checks that raise these errors.
- One Req/Resp check reaches a scheduled PQ digest through `DataColumnSidecarsByRoot` v1.
  `forkOfScheduledDigest` rejects every PQ digest before the response type is read.
  Fulu `DataColumnSidecarsByRoot` v1 specifies the Fulu sidecar type from Fulu onward.
  L0 owns the follow-up to route the affected protocols and test the spec's fork contexts.

The assembly's only failure absent from the baseline used old Heze registration widths.
The proposer test uses the 72-byte validator and 36-byte builder PQ fields from `6a1619b43`.

## PQ flag rewards use the previous attesting set

Spec `cf229747e` moves the two sync reward units to the participation flags at PQ.
Spec `2bd5af717` gives one unit to the source flag and one to the head flag, so the target flag keeps its Altair weight.
Source, target and head weigh 15, 26 and 15 out of 64.
The proposer still weighs 8, and sync rewards weigh 0.
Earlier forks keep the Altair weights.
The proposer inclusion denominator stays 448.

Spec `6a1619b43` divides previous-epoch flag participation by the total stake of that epoch's core and orbit.
A lighter current orbit cannot raise the previous epoch's reward share above one.
This changes the flag share, not the all-active-stake input to the base reward.
The Beacon API uses the same denominator for ideal flag rewards.
The 1,894-epoch mainnet wrapper derives the flag numerator from the cached floor and registry budget.
At PQ it uses the previous flag allowance for issuance only.

Ruling r1024 sets the public proof forms for the port of executable mirror `e30a7c017`.

- `newFlagsNumerator` takes the fork so it prices flags as the transition does.
- `syncParticipantReward_ok` requires a pre-PQ fork for the old exact formula.
  The uniform bound stays below `2^58` because the PQ reward is zero.
- `reward_weights_sum_eq_WEIGHT_DENOMINATOR` keeps the Altair identity.
  `reward_weights_at_fork_sum_eq_WEIGHT_DENOMINATOR` covers the fork-aware identity.
- `getFlagIndexDeltas_reward` and `getFlagIndexDeltas_getD` read `flagRewardBalance` for the flag share.
  Their reward and penalty formulas use `participationFlagWeight` at the state's fork.
- `getFlagIndexDeltas_rewards_le` reads the base reward rate from `getBaseRewardTotal` separately.
  At PQ the current all-active stake can be lower than the previous attesting stake.
- `addFlagDelta_reward_of_set`, `addFlagDelta_getD_self`, `penaltyEntries_le` and
  `processRewardsAndPenalties_of_leak` use the state's fork to weigh flags.

### EpochReads bounds the PQ gain from the previous attesting set

`processRewardsAndPenalties_balance_le_of_inactivityUpdates` and its `_of_orbitScaleFit` form use 56 flag weight at PQ.
They divide the PQ flag gain by the previous attesting set balance, floored at one increment.
`_of_lt_pq` keeps its statement with 54 flag weight and the current active balance.
The two forms keep their premises, loss bound and base-reward read.

Ruling r1029 sets the direct-safety issuance readers' forms. Their bounds that cover only pre-PQ keep 54 and 40.

- `replayRewards_credits_le_pq` and `replayRewards_credits_le_pq_of_registry` take
  `flagRewardBalance state = .ok flagTotal` and bound `credits * (flagTotal / INC * 64)` by
  `56 * perInc * (P / INC)^2` plus the orbit uplift. With full participation, an unchanged
  attesting set and a full orbit, the left side is 56 parts, so the old 54 fails.
- `passPenalties_le_pq` charges `participationFlagWeight fork 0 + participationFlagWeight fork 1`,
  41 at PQ, for the source and target flags.
- `syncCredit_le` requires `fork < .pq`: the PQ sync reward is zero and reads no slot count.

### The flag weights are 15, 26 and 15 (`2bd5af717`)

`participationFlagWeight` returns 15, 26 and 15 from PQ, where it returned 15, 27 and 14.
The three weights still add up to 56, so each statement that reads only that sum keeps its form: the issuance bounds `pqEpochIssuance` and `pqSlackIssuance`, the flag rise `pqFlagRise_le`, and the 56 parts of the EpochReads and direct-safety readers above.
The largest PQ weight is now 26, the largest weight of the earlier forks, and the source and target penalties weigh 41 in place of 42.

Each premise or conclusion that named the weight 27 names 26.
With `b = baseRewardCeiling cap`, the fit of the scaled flag deltas changes as follows.

```text
before:  b * 27 < 2^38 * 64
after:   b * 26 < 2^38 * 64
```

The old premise implies the new one, so each theorem that takes it is stronger, and no caller loses a premise that it could give.
The proof is `fork_weight_le` (`Totality/Rewards`), which bounds the weight of every flag at every fork by 26, where it gave 27; with the weights of `cf229747e` it fails, since `decide` finds the target weight 27.

| Statement | Before | After |
|---|---|---|
| `processRewardsAndPenalties_total`, `_total_of_root` (premise `pqFit`) and `_total_of_room` (premise `deltaFit`) | `b * 27 < 2^38 * 64` | `b * 26 < 2^38 * 64` |
| `PqEpochInputs.rewardsFit` (`Totality/EpochElectra`), `PqRunInputs.rewardsFit` (`Totality/RunStep`), `PqEpochOpen.rewardsFit` (`Totality/ChainHolds`) | first part `b * 27 < 2^38 * 64` | first part `b * 26 < 2^38 * 64` |
| `orbitDeltaFit_mainnet` (`Totality/Rewards`), the mainnet instance at the 8,192 ETH cap | `16,579,846,144 * 27 = 447,655,845,888 < 2^44` | `16,579,846,144 * 26 = 431,075,999,744 < 2^44` |
| `scaledRewardsFit_pqChainMainnet` (`Totality/ChainRun`), the instance of the 1,894-epoch wrapper | first part at 27 | first part at 26, from `orbitDeltaFit_mainnet` |
| `flagNumerator_le_pqEpochEnd_mainnet` (`Totality/PqFlagBalance`) | `weight ≤ 27` gives at most 17,892,589,705,217,998,848 | `weight ≤ 26` gives at most 17,229,901,197,617,332,224 |
| `scaledOrbitRoot_le_pqEpochEnd_mainnet` (`Totality/PqFlagBalance`) | `(source * 15 + target * 27 + head * 14) / 64` | `(source * 15 + target * 26 + head * 15) / 64` |

The mainnet figures follow from the constants alone.
The base reward bound at the 8,192 ETH cap is `8192 * (64 * 10^9 / 31622) = 8192 * 2,023,907 = 16,579,846,144` Gwei, and it holds no flag weight.
Times 26 it is 431,075,999,744, which is 40.8 times below `2^38 * 64 = 2^44`, and a scaled flag delta before scaling is at most `431,075,999,744 / 64 = 6,735,562,496` Gwei.
At the 13 ETH floor the rate is `64 * 10^9 / 114,017 = 561,319` Gwei per increment, and a budget of `2^57` Gwei holds 144,115,188 increments.
So the largest checked numerator of a cached PQ epoch end is `8192 * 561,319 * 26 * 144,115,188 = 17,229,901,197,617,332,224`, which is below `2^64` by a factor of 1.07; `PqFlagNumeratorFits.of_mainnet_floor` keeps its statement.
Where the rate and the participants read one total, as before PQ and in `RewardsFitRoot`, the numerator is at most `8192 * 26 * 64 * (379,625,062 + 2) = 5,174,854,504,415,232`, a factor of 3,564 below `2^64`; that figure already used the weight 26 and does not change.

The per-scale root bound of `scaledOrbitRoot_le_pqEpochEnd_mainnet` stays 30,814,898,240 Gwei.
Each flag's base sum is at most `E = 64 * (379,625,062 + 2) + 19,456 * 561,319 = 24,296,004,096 + 10,921,022,464 = 35,217,026,560`.
The weighted sum is largest when all three sums are `E`, where it is `E * (15 + 26 + 15) / 64 = E * 7 / 8 = 30,814,898,240`, with no remainder since 8 divides `E`.
The split of the 56 among the flags does not enter, so 15, 27 and 14 gave the same number.

The four `rewards_and_penalties` known answers of `tests/consensus/pq` are regenerated from the Python specification at `0baaf2e94` (`tests/consensus/pq/README.md`).
That commit adds only tests to `2bd5af717`, and both give the same bytes for the four cases.
`orbit_flag_deltas_scaled_inactivity_not` and `orbit_inactivity_penalty_not_scaled_in_leak` hold a validator that misses its target, and they disagree under the weights 15, 27 and 14.
The two cases with full participation agree under both: in their states the three floored shares add up to the same reward.

## The checkpoint read is lazy across the upgrade

**Status: cross-family (GPT) review accepted with documentation fixes, which are applied; maintainer gating pending.**

Spec `pq-orbit` `f7dcb5cba` replaces the eager store-state rewrite with a lazy `get_checkpoint_state`.
It removes the PQ overrides of `update_checkpoints`, `on_tick_per_slot` and `store_target_checkpoint_state`, and pre-upgrade blocks and checkpoints keep their pre-upgrade states, as at every earlier upgrade.
EthLib's store holds one fork, so it never modelled the rewrite, and the port drops the PQ override that mirrored it.

```text
old: Store.updateCheckpointsPq (ForkChoice/Handlers.lean): updateCheckpoints, and from PQ
       a newer justified checkpoint also stores its state (spec 11946ee99)
new: Store.updateCheckpoints alone, so a new-epoch tick and a new block move the checkpoints
     as phase0 update_checkpoints does and store no state
```

The callers `computePulledUpTip`, `onTickPerSlot` and `addBlock` write the checkpoints alone, and a newer justified checkpoint no longer stores its state there.
Every reader re-proves against `updateCheckpoints`: `CheckpointBlocks`, `Checkpoints`, `HonestEquivocators`, `HonestProposal`, `HonestProposalHead`, `HeadTotality`, `RealizedJustification`, `StoreEntries` and `UnrealizedCheckpoints` (`Consensus/Proofs/ForkChoice/`).
The step lemmas hold with `CheckpointStatesStep.of_eq rfl`, since `updateCheckpoints` adds no state, and the frames hold outright.
The new read is not a drop-in replacement for the removed insert.
On a cache miss, `updateCheckpointsPq` stored the state of the newly justified checkpoint `(J, r)` under that key.
`getCheckpointState` stores nothing: from `PQ_FORK_EPOCH` on it only looks `(J, r)` up, and for `J < PQ_FORK_EPOCH` it reads the key `(PQ_FORK_EPOCH, r)` instead of `(J, r)`.
Its remap computes the state of the block advanced to the start of the upgrade epoch with `processSlots` of the store's one fork, and discards the cache insert; it performs no Heze to PQ migration.
The two give the same state only for the same key, from the same block state, with the same transition checks: `computeCheckpointState` is then one function of those three.
The removed insert ran with its caller's checks, and the remap runs with `.bls`.

`Store.getCheckpointState` (`ForkChoice/Head.lean`) is new, and mirrors phase0 `get_checkpoint_state` at `f7dcb5cba`: the state that `checkpointStates` holds for the checkpoint.
From PQ a checkpoint from before the upgrade reads at the upgrade epoch, as `(PQ_FORK_EPOCH, checkpoint.root)`, through `storeTargetCheckpointState`.
The state that the remap computes is not kept in the store, so a read that needs it again computes it again.
`blockStateAtEpoch`, `computeCheckpointState` and `storeTargetCheckpointState` move from `ForkChoice/Handlers.lean` to `ForkChoice/Head.lean`, beside the read, with their names unchanged.

The nine reads of the spec route through it.
In Lean the phase0 and Gloas forms share one definition, so seven shared sites cover them, five in fork choice and two in fast confirmation:
`getProposerScore`, `justifiedTally` (the source of `getWeight`) and `isHeadWeak` (`ForkChoice/Head.lean`) for `get_proposer_score`, `get_weight` and `is_head_weak`, the phase0 and Gloas forms of each;
`isParentStrong` (`ForkChoice/ProposerHead.lean`) for `is_parent_strong`;
`validateOnAttesterSlashing` (`ForkChoice/Handlers.lean`) for `on_attester_slashing`;
and the two balance sources of the fast confirmation walk (`ForkChoice/FastConfirmation.lean`) for `get_previous_balance_source` and `get_current_balance_source`.

`on_attester_slashing` reads the justified checkpoint instead of the state of its block, which phase0 changed at `f7dcb5cba` as well.
The two attestations are valid in the state at the start of the justified epoch, not in the state right after the checkpoint's block.
An empty first slot of the epoch tells the two apart: the block state is the state of the last block of the previous epoch, and the checkpoint state has the empty slots of the epoch start processed.
Indexed attestation validation reads the validators' keys and the signing domain of that state, not its committees, so the acceptance of a slashing follows the keys and fork of the checkpoint state, as the spec reads.

`justifiedTally` reads through `getCheckpointState`, so it now takes the configuration.

```text
old: store.justifiedTally
new: store.justifiedTally config
```

Its readers change with it, among them `justifiedTally_of_state` and the walks of `Proofs/ForkChoice/Head.lean`, `Proofs/BeaconApi/Debug.lean`, `DebugReachable.lean` and `HistoricalTransport.lean`.

The PQ override and its lemmas retire with it:

```text
removed: Store.updateCheckpointsPq (ForkChoice/Handlers.lean)
         updateCheckpointsPq_eq, updateCheckpointsPq_checkpointsAdvance,
         updateCheckpointsPq_frame, updateCheckpointsPq_sameCheckpoints,
         updateCheckpointsPq_kept, updateCheckpointsPq_ne_tickNotAdvancing
           (Proofs/ForkChoice/Handlers.lean)
         updateCheckpointsPq_step (Proofs/ForkChoice/Checkpoints.lean)
```

A caller proves against `updateCheckpoints` and its simp lemmas `updateCheckpoints_blocks`, `updateCheckpoints_blockStates`, `updateCheckpoints_timeMs` and `updateCheckpoints_genesisTimeMs`.

In a PQ-anchored store every block is a PQ block, so the remap matters only at a pre-`PQ_FORK_EPOCH` anchor checkpoint.
EthLib's single-fork store cannot hold the Heze states that pre-upgrade blocks keep under the lazy rule, so `get_slot_committee` for slots before the upgrade, which now reads real Heze committees, is outside the model.
Fast confirmation across the upgrade, under the lazy checkpoint read with J < F, can see core drift: late F−1 registrations, exits, consolidations and balance changes miss J, and consolidations at F move weight between indices in different F−1 Heze slots. Covering it needs a store spanning both forks, which is outside EthLib's single-fork store. P4 at `f7dcb5cba` found no wrong confirmation.

### Statements quote the read they describe

The lazy read and the held read `checkpointState` differ only from PQ at a checkpoint before `PQ_FORK_EPOCH`.
There the lazy read gives the state of the checkpoint's block advanced to the upgrade epoch, which no state of the run built.

Statements about what the rule computes quote the lazy read, since the rule reads it.
They are `justifiedTally_of_state`, `getAttestationScore_ok_of_getHead` and `checkpointState_justified_of_getHead` (`Proofs/ForkChoice/Head.lean`), `isHeadWeak_ok_iff` and `isParentStrong_ok_iff` (`ProposerHead.lean`), `onAttesterSlashing_eq_ok_iff` (`Handlers.lean`), `getHead_exists`, `getHead_exists_of_gloas`, `getWeight_exists` and `getWeight_exists_of_gloas` (`HeadTotality.lean`), the Gloas head theorems of `PayloadGhost.lean`, `ProposerBoost.lean` and `Reachable.lean`, `getHead_eq_of_proposal` and its three variants (`HonestProposalHead.lean`), the two `Linked.getHead_eq_ghost*_of_onInvalidPayload` (`Optimistic.lean`), `isAncestor_getHead_of_duty_support` (`FastConfirmation/Supporters.lean`), and the three walk theorems of `FastConfirmation/ConfirmedRoot.lean`.

```text
old: (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
new: (justifiedState : store.getCheckpointState config store.justifiedCheckpoint = .ok state)
```

The fast confirmation skeleton keeps the held read, because its properties of the justified state come from states that the run holds.
`HonestRegistriesWithinLimit`, `CheckpointStakeCeiling`, `CheckpointVoterTotalsRead`, `CallObligations`, and every statement of `SourceWindowMargin.lean` and `HistoricalAnchor.lean` are unchanged.
Four of the theorems that describe the rule are proved before Gloas through the held read, and convert with `getCheckpointState_of_lt_pq`.

The skeleton meets the rule's lazy read at a few places, and one bridge closes each.
`Store.Reachable.getCheckpointState_justified` (`CheckpointBlocks.lean`) says that a reachable store reads its justified state lazily as it holds it.
`call_observed_getCheckpointState` (`FastConfirmation/ConfirmedCalls.lean`) says the same of a call's observed justified checkpoint, which is the anchor's or an earlier unrealized justified one (`call_observed_origin`).
Both take `anchorUpgraded : .pq ≤ fork → config.PQ_FORK_EPOCH ≤ getCurrentEpoch anchorState`, since no justified, unrealized justified or observed checkpoint falls below the anchor's epoch (`Store.Reachable.justified_epoch_ge_anchor`, `Store.Reachable.unrealizedJustified_epoch_ge_anchor`).
Where a theorem has the run from genesis, `Run.pqForkEpoch_le` gives `anchorUpgraded` from `pre` and `genesis`: in `honestHeadsExist_or_evidence_of_gloas`, `isAncestor_getHead_of_duty_epoch_or_accountable`, `isAncestor_getHead_of_historical_anchor_with`, `callInvariant_step` and the historical coverage step.

Three public theorems have no run in scope and take the premise:

```text
old: Execution.isAncestor_getHead_of_duty_epoch (FastConfirmation/DutySupport.lean)
     ancestor_head_of_window_margin (FastConfirmation/HistoricalTransport.lean)
     forkChoiceResponse_exists_ok_of_gloas (BeaconApi/DebugReachable.lean)
new: each also takes
       (anchorUpgraded : .pq ≤ fork → config.PQ_FORK_EPOCH ≤ getCurrentEpoch anchorState)
```

The premise is vacuous before PQ, and `Run.pqForkEpoch_le` proves it for an anchor reached from genesis.
`ancestor_head_of_window_margin` has one caller, which discharges it that way; the other two have no caller.
An earlier draft of this port gave six skeleton theorems a premise `preAnchor` on the state that the remap gives; this bridge replaces it, and the headline's discharge of it.

Spec `a5e2fd145` adds `get_head_state` and reads it in the block, attester-slashing and proposer-slashing gossip validations, so PQ signatures and fork domains verify against an upgraded state while the head block is still from before the upgrade.
`Store.getHeadState` (`Gossip/Seen.lean`) mirrors it: the state of the head block, which from PQ a head state from before the upgrade reads at the upgrade epoch through `getCheckpointState`.
The two block-gossip validators (`Gossip/Block.lean`) and the two slashing validators (`Gossip/Operations.lean`) read it.
From `476f6dc50` the payload-attestation validator reads it too ([Attestation gossip guards across the upgrade](#attestation-gossip-guards-across-the-upgrade)).
Every other gossip topic, beacon attestation among them, keeps the plain head state, as the spec does.
The public statements about those validators change their head premise with it:

```text
old: (head : store.headState config = .ok state)
new: (head : store.getHeadState config = .ok state)
```

They are `validateBeaconBlock_eq`, `_ignored` and `_eq_accept`, and `validateGloasBeaconBlock_eq` and `_eq_accept` (`Proofs/Gossip/Block.lean`); `validateProposerSlashing_eq`, `_eq_accept` and `_ignored`, and `validateAttesterSlashing_eq`, `_eq_accept` and `_ignored` (`Proofs/Gossip/Operations.lean`); `validateAttesterSlashingCheapFirst_eq` (`Proofs/Gossip/AttesterSlashingOrder.lean`); and `validateAttesterSlashing_structure_first`, `_structure_second`, `_structure_both` and `validateAttesterSlashing_range2_before_structure` (`Proofs/Gossip/AttesterSlashingFailures.lean`).
Before PQ `getHeadState` is `headState`.
The same single-fork scope note applies: a pre-`PQ_FORK_EPOCH` head state reads at the upgrade epoch through the remap, which is outside the model when the head is the pre-upgrade anchor of a PQ store.

## Attestation gossip guards across the upgrade

**Status: cross-family review pending.**

Spec `pq-orbit` `476f6dc50` adds two guards to the attestation gossip topics at the upgrade.

`validatePayloadAttestationMessage` (`Gossip/Payload.lean`) serves Gloas, Heze and PQ, so its slot bound depends on the fork.
The new `payloadAttestationEpochFloor` is `GLOAS_FORK_EPOCH` before PQ and `PQ_FORK_EPOCH` from PQ, and `payloadAttestationEpochReason` gives the matching reject reason, "pre-gloas" or "pre-pq".
Without the PQ bound, the clock disparity at the upgrade's first slot admits a vote for the last slot before the upgrade.
From PQ the vote's checks also read `Store.getHeadState` (`Gossip/Seen.lean`, from #156) in place of `Store.headState`, as `get_head_state` does at `a5e2fd145`.
Before PQ `getHeadState` is the plain head state, so nothing changes before PQ.

`validatePayloadAttestationMessage_of_seen` and `_recordPayloadAttestationMessage` (`Proofs/Gossip/Payload.lean`) take no head premise, and change only their floor premise:

```text
old: (gloasSlot : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot)
new: (floorSlot : payloadAttestationEpochFloor config fork ≤ computeEpochAtSlot preset message.data.slot)
```

`_recordPayloadAttestationMessage` states it for `other.data.slot`.
`validatePayloadAttestationMessage_eq`, `_ignored` and `_eq_accept` change their head premise, and the floor in their conclusions:

```text
old: (head : store.headState config = .ok state)
     ... config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot ...
new: (head : store.getHeadState config = .ok state)
     ... payloadAttestationEpochFloor config fork ≤ computeEpochAtSlot preset message.data.slot ...
```

`_eq` also changes the reason of its first reject from "payload attestation's slot is pre-gloas" to `payloadAttestationEpochReason fork`.
The new `validatePayloadAttestationMessage_of_before_floor` states the guard: a vote whose slot is before the floor is rejected first.

`validateSingleAttestationPq` (`Gossip/Attestation.lean`) ignores a target before `PQ_FORK_EPOCH`, after the target-epoch check and before the head state is read.
So a pre-upgrade target is not checked against a head state at all.
The readers in `Proofs/Gossip/Attestation.lean` gain the guard: `validateSingleAttestationPq_eq` has one more `ignoreUnless` in its chain, `_eq_accept` one more conjunct `config.PQ_FORK_EPOCH ≤ attestation.data.target.epoch`, `_ignored` one more case, and `_of_old_target` the premise `upgraded : config.PQ_FORK_EPOCH ≤ attestation.data.target.epoch`.
The new `validateSingleAttestationPq_of_pre_upgrade_target` states the guard.

The single-fork scope of [the lazy read](#the-checkpoint-read-is-lazy-across-the-upgrade) applies here too.
A PQ store whose head is a pre-upgrade anchor reads the head state at the upgrade epoch through the remap, and a store that holds Heze blocks is outside the model.
The spec's unit tests of both guards (`pq/unittests/test_fork_choice_upgrade.py`) cross the upgrade, so EthLib keeps no known answers for them.

## Fork choice counts the current core at PQ

Spec `b9cc5af44` removes the store and epoch-gap check from `get_fork_choice_indices`.
`getForkChoiceIndices` reads the current core of the balance source, even if the store has caught up.
The tally, fast confirmation and equivocator weights exclude the orbit.
Proposer boost and reorg thresholds use the unslashed current core.
Committees, rewards and the payload timeliness committee still use the full attesting set.

The score and head proof interfaces call the same tally without a config argument.
`forkChoiceBalances_of_lt` and the balance reads in the score proofs no longer take a store.
`Store.supportersOf` keeps the store for its votes and drops the config argument.
A supporter attests in the current epoch without a separate `ForkChoiceVotersAttest` premise.
A successful PQ voter read returns only the current core, which belongs to the current attesting set.
The supporter activity theorem still needs `AttestingSetsActive`.
`Store.forkVoters` reads the state alone, and the GHOST weight proofs use the same tally.
`Store.VoteCounted` becomes the state-only `VoteCounted`, which reads the current core at PQ.
`StaticPair` drops the store and config, and `StaticStore` and `Execution.Static` drop the config.
The static-pair stake theorems use these relations and the state-only voter read for supporters.
`Reachable.getHead_eq_ghost_withBoost_of_gloas` counts the state-only fork-choice voters.
`Store.stakeAgainstNode` uses those voters without taking a config argument.
The honest proposal head theorems use this same score without the config argument.
The honest-duty anchor proof reads the justified tally without a config argument.
The Debug API preserves the same node roots when it reads the justified tally.
`findLatestConfirmedDescendant_eq_or`, `onFastConfirmation_checked` and
`onFastConfirmation_confirmedRoot` use the state-only tally along the same confirmed-root walk.
`computeProposerScore_exists_of_pq` and its unslashed form assume a successful current-core read.
They bound the core stake in place of the next epoch's attesting stake.

Spec `5c920fa96` ranks the upgrade epoch's candidates once per set computation using the upgrade epoch's seed.
The next epoch keeps the members of that core who remain candidates and draws its orbit from its own other candidates.
A validator that first activates in the next epoch cannot enter that core by ranking alone.
Spec `0067c1d0b` clarifies the displacement docstring and tests the upgrade rule with a larger entrant.

### Fast confirmation takes phase0's honest support (pq-orbit c9f305954)

`pq-orbit` [c9f305954](https://github.com/ethlabs-org/consensus-specs/commit/c9f3059545b856758a1883f6882e9af6e468870e) gives `compute_honest_ffg_support_for_current_target` the body of phase0, against the core balance, and removes `get_core_participants_till_now` and its equivocation discount.
The body is the same at the `pq-orbit` head `21ca930a0`.
`Store.computeHonestFfgSupportForCurrentTarget` follows at every fork, with no branch at PQ.
The weight so far is `computeCommitteeWeightBetweenSlots` from the epoch start to `t - 1`, and the adversarial weight is `computeAdversarialWeight` of the same slots.
At PQ both read the current core members of those committees and the equivocators among them, as the old body did.
That holds when the pulled-up head state is at the store's current epoch.
It is when the head's block is not after the current slot, as `onBlock` requires of each block it adds.
Then the support and the two tests change their answers in two cases only:

- A window of at least one slot whose core members hold less than `EFFECTIVE_BALANCE_INCREMENT` now weighs that increment, through the floor of `get_total_balance`, where the old weight was their stake.
  When effective balances are whole increments, as each balance update writes them, that stake is 0, and the support falls by at most one increment (1 ETH on mainnet and minimal), so `3H - 2T` falls by at most 3 ETH.
- At `current_slot = 0` the last slot `t - 1` now fails, where the old body read an empty window.

An empty window, at the first slot of an epoch after slot 0, weighs 0 in both bodies.

Both cases separate the two readings in pyspec, on the minimal and mainnet presets.
The core is one validator of 8 ETH outside the committees of slot 0; no one has voted, and the target is not yet justified.
At `pq-orbit` `21ca930a0` and at `5db56f3d9`, the parent of c9f305954:

| Call | before c9f305954 | from c9f305954 |
|---|---|---|
| support at slot 1 | 6,000,000,000 | 5,250,000,000 |
| `will_current_target_be_justified` at slot 1 | true | false |
| support at slot 0 | 6,000,000,000 | fails (`t - 1` underflows) |

At slot 1 the old weight is 0; the new weight is one increment, so `T - W` is 7 ETH, and three times the support, 15.75 ETH, is below twice the total, 16 ETH.

```text
TargetCountBounds (Proofs/ForkChoice/FastConfirmation/TargetCount.lean), the hypothesis on soFar:
  old: (if .pq ≤ fork then soFar.toNat = stake (fun v => balanceAt state v.toNat)
          (Store.ffgPastMembers state participants)
        else ∃ last, subChecked slot 1 = .ok last ∧
          computeCommitteeWeightBetweenSlots config head state epochStart last = .ok soFar)
  new: ∃ last, subChecked slot 1 = .ok last ∧
         computeCommitteeWeightBetweenSlots config head state epochStart last = .ok soFar
```

The reason: the rule now reads that weight at every fork, so the bound on the slots to come is stated for the weight the rule subtracts.
Its conclusions still read `Store.ffgPastMembers`.
The proof of `Execution.honestTargetVotes_of_byzantineStakeAtMost` takes the PQ case through the same path as before PQ, and the build checks it (r1156, r1164).
`Execution.honestTargetVotes_of_byzantineStakeAtMost`, `quorum_of_count` and the readers of `willCurrentTargetBeJustified` keep their statements; their PQ instances now speak of the new support.

## Orbit redraw can charge the source's entire orbit stake

**Orbit redraw can charge the source's entire orbit stake, up to 16,777,216 ETH on mainnet. Its fraction of attesting stake and its effect on confirmation depend on the source and the observed margin** (r830, r832, r836).
For scale, pq-cl's realistic range is about 0.2–0.7% of attesting stake at 100k–310k validators, and 8.2% in the combined bad case.
The near exit bound of `ReceiverExits` charges the source stake that a window epoch omits. From PQ the orbit is redrawn every epoch, so a source attester can leave a later set with no exit (`redraw_drops`, `review/pq-ring-receiver-exits`, an arbitrary state, not a reached run).
The source-read proofs and `ExitReserveBound` elaborate at r984. `ConfirmedCalls` and `ReceiverExits` elaborate at r987j.
`ConfirmedCallStep` is **unbuilt on pq-ring ed90bb356** behind `PinDriftBound.Setting:781`.
The `EthLib.Consensus.Proofs` import root is **unbuilt on pq-ring ed90bb356** behind `PinDriftBound.Setting`, `ExitCarry` and `HonestProposalHead`.
`Run.omitted_le_nonExitOmitted` (CoreWindow) proves `omitted ≤ nonExitOmitted` for a state that a run from the source reaches at an epoch of `c .. c + 3`, so `omitted ≤ exitReserveWithin + nonExitOmitted` holds too.
`nonExitOmitted` counts every omission, exits included: an exiting core voter leaves the candidates, and the departed stake pays for it.
It is `turnoverNext + orbitStakeAt c + orbitStakeAt (c + 1) + 2 · (opening + churn + 2 · departed + fall)`, and 0 before PQ.
`turnoverNext` and `orbitStakeAt` are read exactly at the source.
The rest are four named run reserves, read at the update inputs (`UpdateInputWithin`): `RunCoreOpeningWithin`, `RunCoreChurnWithin`, `RunCoreDepartedWithin` and `RunUpdateFallWithin`.
For a source that a run from genesis reaches, `FastConfirmation/CoreReserves.lean` produces three of them (FCR leaf L9), with `CapOrder` as the only other premise:
- `runCoreOpeningWithin_of_run` gives `RunCoreOpeningWithin` at `MAX_EFFECTIVE_BALANCE_PQ` (8,192 ETH on mainnet), through `Run.coreEntryWithin`: the update keeps less than a waiting entrant's effective balance, or at most the cap in a leak, and the upgrade writes 0;
- `runCoreChurnWithin_of_run` gives `RunCoreChurnWithin` at `coreEntryChurnCap`, from PQ: the churn reads the current attesting set of at most `CORE_SIZE + ORBIT_SIZE` members at the cap, so on mainnet 8,192 · 8,192 ETH / 65,536 / 2 = 512 ETH;
- `runCoreDepartedWithin_of_run` gives `RunCoreDepartedWithin` at `CORE_SIZE · MAX_EFFECTIVE_BALANCE_PQ`, a full core (50,331,648 ETH on mainnet).

No churn limits the core stake that leaves the candidates in one update, since one block can slash many core validators, so a tighter departed bound needs a premise on the run.
Each is a proof, not a changed statement.
`RunUpdateFallWithin` stays an assumption; whether the drift `fall` may stay one is open.
The only proved balance-fall bound, `runFallWithin_of_drift`, needs a fork before Glamsterdam, and no PQ counterpart exists.
`UpdateInputWithin` reaches the update inputs by `c + 2`, so the `c .. c + 3` forms assume their reserves at the end of `c + 2`, although only the `c .. c + 4` forms read that update.
`MemberObligations` in `ConfirmedCalls` supplies the four bounds to the PQ receiver-exit proof in `ReceiverExits`.
The core displacement of one update is at most its budget (`admitEntrants_displaced_le`, `updateCore_removed_left`), and slashed core voters fall under the departed stake.
At ring `bc90a2e25`, `updateCore_budget` banks departed stake without admitting entrants only during a leak with a nonempty retained core.
If no previous core validator remains a candidate, the entry loop can refill the core even during a leak.
Ring `get_core_rank` at `a8b0e5ed6` orders equal balances by the epoch-seeded hash and then by index.
A displaced validator can weigh as much as its replacement, so the displacement bound uses a non-strict balance comparison.
For MarginDrift (lane E): `Run.windowOmitted_le_nonExitOmitted` bounds the voters of `c` and `c + 1` (`windowVoters`) omitted from both sets of `e` and `e + 1`; `Run.coreOmitted_le` bounds the core of `c` outside a reached core by `coreTurnoverNext` plus two budgets; the `_four` forms (`nonExitOmittedFour`, `Run.omitted_le_nonExitOmittedFour`, `Run.windowOmitted_le_nonExitOmittedFour`, `Run.coreOmitted_le_four`) reach `c + 4` with three budgets.
MarginDrift's fall counts honest unslashed stake only.
A slashed non-honest voter therefore needs no term.
Readers check "the source's orbit stake ≤ x" once, at the source; the 16,777,216 ETH figure is that check at `ORBIT_SIZE × MAX_EFFECTIVE_BALANCE_PQ`.
Whether the ring caps the orbit, adds a near-window reserve, or accepts this is with fradamt (pq-cl).
From PQ the near exit bound still depends on the four named run reserves above (group 1, r928b).
`MemberObligations` pays `nonExitOmitted source opening churn departed fall` on the PQ reference window, since that bound includes exits.
Adding `exitReserveNear source` is conservative: when it is positive, the sum demands strictly more reserve and can exclude otherwise covered PQ windows.
Before PQ the reference window pays only `exitReserveNear source` and needs none of the four bounds.
**Public signatures:** `Execution.receiverWindowExitsNear_of_sourceOnParentChain_of_pq` drops `lookahead`, `three` and `maxLookahead`; `Execution.sourceWindowReadsAbove_of_sourceOnParentChain_of_pq` drops `lookahead`.
Both proofs read the laws from their `RingWindow` argument.
The PQ source read needs no window stake ceiling: four sets at the PQ cap fit in 64 bits for mainnet and minimal (r984).
The pre-PQ source read still takes `CheckpointStakeCeiling` from the call context.
**r984 (accepted by r1062):** the pre-PQ `CheckpointStakeCeiling (2 * 10 ^ 17)` follows from a deposit budget on block runs.
`CheckpointStakeCeiling.of_depositBudget` (`ForkChoice/FastConfirmation/StakeCeiling.lean`) gives it when each honest checkpoint state up to the time is `ReachedWithinDepositBudget` at a budget of at most `2 * 10 ^ 17` Gwei; the mainnet budget of `chainConditions_mainnet` is `2^57`.
`ReachedWithinDepositBudget` (`Transition/Totality/DepositBudget.lean`) asks for one run before PQ that ends at the state within the epochs of a chain (6500 on mainnet, from an epoch up to `2^40`), with no chaining of runs.
Its blocks stay within the limits and spend at most the allowance (`Run.DepositBudget`; `10^15` Gwei of deposits and `2^23` of load on mainnet), and the signers hold at most the active balance at each epoch end (`Run.SignersAtEnds`, the pre-PQ condition).
The cumulative allowance is a caller assumption, since the specification does not cap the Gwei of the deposits.
As an arithmetic illustration that separates the per-block limit from the cumulative one: on mainnet, 101 blocks that each carry 16 deposits of 625 ETH stay within the block limit of `10^13` Gwei, but together bring in `1.01·10^15` Gwei, more than the allowance of `10^15`.
The illustration does not construct an accepted, reachable sequence of such blocks.
**OPEN (r984, owner Caspar side):** two premises stay the caller's.
(a) No theorem builds `ReachedWithinDepositBudget` for the honest checkpoint states of a store, so the ceiling is not derived for arbitrary pre-PQ checkpoint reads: the missing bridge is a run to the checkpoint state, and `ForkChoice/StoreRuns.lean` gives only the outgoing lookahead runs.
(b) The run starts where `ChainHolds … 0` holds, at a consensus fork and at the slot of its latest block header; no theorem builds `ChainHolds` at a deposit genesis.

## The core update ranks and cuts, and the core is stored in rank order

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

The mirror follows ring `pq-orbit` at [`fcf6be687`](https://github.com/ethlabs-org/consensus-specs/tree/fcf6be687/specs/_features/pq) for the attesting-set code.
The commits it follows: [`8dc82d0e2`](https://github.com/ethlabs-org/consensus-specs/commit/8dc82d0e2) and `79afbba74` write `update_core` as a ranked cut and an entry walk; [`a92addfb4`](https://github.com/ethlabs-org/consensus-specs/commit/a92addfb4) renames it `compute_core_indices_and_update_churn`, has it read its candidates, renames `compute_orbit` to `compute_orbit_indices` and removes `compute_attesting_set`; [`98f9ffe58`](https://github.com/ethlabs-org/consensus-specs/commit/98f9ffe58) ranks the upgrade core once in `initialize_attesting_sets`; [`1ed9f6d20`](https://github.com/ethlabs-org/consensus-specs/commit/1ed9f6d20) writes `sort_by_core_rank` in place; [`6a19d9df1`](https://github.com/ethlabs-org/consensus-specs/commit/6a19d9df1) stores the core in rank order; [`fcf6be687`](https://github.com/ethlabs-org/consensus-specs/commit/fcf6be687) stores the upgrade core for both upgrade epochs without filtering it by candidates, and tests core membership through a set.
The other commits after `4f23e3e64` change notes, tests or the block attestation budget (`d26e203ce`), which this lane does not port.

### What the library mirrors

- `computeCoreIndicesAndUpdateChurn` is `compute_core_indices_and_update_churn`; `computeCoreIndicesFrom` is its body after the read of the candidates.
  The departed balance sums over the list `[index for index in previous_core if index not in core]`, as the spec writes it, repeats included (r1186).
  During a leak with a nonempty surviving core, no one enters and nothing is cut: the core is the previous core's list, filtered, in its existing order.
  Otherwise, including a refill of an empty surviving core during a leak, the target is the top `CORE_SIZE` by rank of the surviving core and the candidates that are not exiting.
  Its validators outside the core enter in rank order while the budget lasts (`fundCoreEntrants`), and the budget is kept only while an entrant waits.
  In this branch the core is the top `CORE_SIZE` of the surviving core and the entrants admitted, in rank order for the epoch it is written for, best first.
  So the stored order can differ from the current epoch's rank order, even on a run: a leak keeps an earlier epoch's order, and ranks move with balances and seeds.
- `sortByCoreRank` is the `sorted(..., key=get_core_rank)` that the spec writes in place since `1ed9f6d20`.
- `computeOrbitIndices` is `compute_orbit_indices`. The orbit stays sorted by index.
- `computeAttestingSet` is no longer a spec function: it builds the `AttestingSet` that `process_attesting_set_update` and `initialize_attesting_sets` build in place, with the same code at both.
- `processAttestingSetUpdate` computes the core, then reads the candidates again for the orbit, as the spec does. `processAttestingSetUpdate_eq` restates it with one read, since the core update writes only `core_entry_balance`.
- `upgradeAttestingSets` is `initialize_attesting_sets`: `computeUpgradeCore` ranks the upgrade epoch's non-exiting candidates once, and both epochs store that core as it is, in the upgrade epoch's rank order (`computeUpgradeAttestingSetWith`).
  `computeUpgradeAttestingSet` and `writeUpgradeAttestingSet` keep the per-epoch form of `1a11b371e`, which ranked the upgrade core again for each epoch and filtered it by the epoch's candidates.
- `updateCore`, `admitEntrants`, `enterCore`, `canEnterCore` and `getCoreEntrants` stay as the entry loop of the earlier spec, the reference that the equivalence below compares with. The transition no longer calls them. The loop sums the departed balance once per index.

### The new update is the entry loop for a core within `CORE_SIZE`

`computeCoreIndicesFrom_eq_updateCore` (`Proofs/CoreUpdateEquivalence.lean`):

```text
theorem computeCoreIndicesFrom_eq_updateCore (distinct : candidates.Nodup)
    (seats : 0 < config.CORE_SIZE.toNat)
    (small : ∀ previousEpoch previous, liftArith (subChecked epoch 1) = .ok previousEpoch →
      getAttestingSet state pq previousEpoch = .ok previous →
        previous.core.data.size ≤ config.CORE_SIZE.toNat)
    (stored : AttestingSetsNodup state)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ loopCore, updateCore config state pq epoch candidates = .ok (after, loopCore) ∧
      ∀ index, index ∈ loopCore ↔ index ∈ core
```

It proves equal state, so equal `core_entry_balance`, and equal core membership, when the new update succeeds.
It does not prove that the two order the core alike, nor that they fail together: the new core is in rank order (in the leak branch, the previous core's order) and the loop's in index order.
`stored` is needed: the spec sums the departed balance over a list and the loop once per index. With a previous core `[0, 1, 1]`, candidates `[0]`, validator 1 at 32 ETH, no carry and a leak, the spec banks 64 ETH where the loop banks 32 ETH.
`seats` is needed: with `CORE_SIZE = 0` and an entrant, the loop raises `emptyCore` where the walk admits no one. `computeCoreIndicesFrom_no_seats` covers that case where it is used.
A previous core of more than `CORE_SIZE` is cut by the new update outside a leak and kept by the loop.
The next two invariants show that no run from before PQ reaches a core larger than `CORE_SIZE` or one with a repeat.
The proof reads each core as the top `CORE_SIZE` of a set (`topSeats`): the walk's entrants are a prefix of the loop's, and after each admission the loop's core is the top of the core and the entrants admitted.

### The core never exceeds `CORE_SIZE`, and no set repeats a member, on a run from before PQ

`AttestingSetsSized config state` says that each set `getAttestingSet` returns has a core of at most `CORE_SIZE` and an orbit of at most `ORBIT_SIZE`.
It starts at the upgrade's core: `computeUpgradeCore_spec` gives `upgradeCore.length ≤ CORE_SIZE`, and `upgradeToPq_sized` gives the property after `upgrade_to_pq`.
The update keeps it: `computeCoreIndicesFrom_bounds` gives `core.length ≤ max CORE_SIZE (size of the core before)`.
`Run.attestingSetsSized_of_lt` (existing statement) then gives it at the end of every run that starts before PQ, and `AttestingSetsSized.of_stagesBefore` up to the input of an update.
The new `Run.attestingSetsNodup_of_lt` gives `AttestingSetsNodup` the same way, with no premise on the seed lookahead, and `AttestingSetsNodup.of_stagesBefore` up to the input of an update.

### The upgrade's attesting sets are unchanged by `98f9ffe58` and `fcf6be687`

`upgradeAttestingSets_eq` (`Proofs/UpgradeAttestingSets.lean`), when `(getCurrentEpoch post).toNat + 1 < 2 ^ 64`:

```text
upgradeAttestingSets config post = (do
  let epoch := getCurrentEpoch post
  let post ← writeUpgradePreviousSet post
  [epoch, ← liftArith (addChecked epoch 1)].foldlM (writeUpgradeAttestingSet config) post)
```

The right side ranks the upgrade core again for each epoch, as before `98f9ffe58`; each write changes only the ring, which the ranking does not read.
The right side also filters the core by each epoch's candidates, as before `fcf6be687`.
That filter keeps every member, which the library proves rather than assumes (`computeUpgradeAttestingSet_eq`):

```text
theorem computeUpgradeAttestingSet_eq
    (core : computeUpgradeCore config post = .ok upgradeCore)
    (late : getCurrentEpoch post ≤ epoch) :
    computeUpgradeAttestingSet config post epoch =
      computeUpgradeAttestingSetWith config post upgradeCore epoch
```

A member of the upgrade core is a candidate of the upgrade epoch, so active then and unslashed, and its exit epoch is `FAR_FUTURE_EPOCH`.
So it is a candidate of every later epoch before `FAR_FUTURE_EPOCH` (`computeUpgradeCore_mem_candidates`).
At `FAR_FUTURE_EPOCH` both sides fail at the same read of the orbit seed, since a seed exists only for an earlier epoch (`getSeed_lt_farFuture`).
`upgradeAttestingSets_eq` discharges the epoch-order premises for the two writes and keeps its statement.

### No consumer requires index order

Since `6a19d9df1` the stored core is in rank order. The order is observable: SSZ keeps it, so it changes the state root, and `getForkChoiceIndices` (`ForkChoice/Head.lean`) returns the core list as stored.
No consumer in the library requires index order:
`AttestingSet.members` merge-sorts the core and the orbit, and committees, proposers and sync committees read `members`;
`getForkChoiceIndices` feeds `unslashedBalancesOf`, which marks the registry and walks it in index order;
`getTotalCoreBalance`, `getCurrentTargetScore` and the FFG support sum over the core or filter by it;
justification tests membership with `contains`.
No public statement of the library describes the stored core as sorted by index, so no such statement changes.

### `PqRing/Model.lean` is a stale model

The R1 review model `review/pq-ring/PqRing/Model.lean` still models the entry loop, a core sorted by index and the deduplicated departed sum.
It no longer describes the ring at `4f23e3e64` or later, and it is not ported (r1186). Its theorems hold of that model only.

### Statements that change

- `computeOrbit_spec` and `computeOrbit_exists_ok` are `computeOrbitIndices_spec` and `computeOrbitIndices_exists_ok`, for the renamed function.
- `processAttestingSetUpdate_spec`: before, the written set repeated no member unconditionally; now `AttestingSetsNodup state → written.members.Nodup`, since during a leak the core is the previous core filtered as a list. `AttestingSetsNodup.of_processAttestingSetUpdate` keeps its statement.
- `processAttestingSetUpdate_exists_ok` drops its premise `coreSize : config.CORE_SIZE ≠ 0`, which the walk does not need, and takes `nodup : AttestingSetsNodup state`: the departed list of a stored core without repeats sums to at most the registry's effective balance. Its caller in `Totality/EpochElectra` already holds that fact.
- Premises dropped: the fields `coreSize : config.CORE_SIZE ≠ 0` of `PqEpochInputs` (`Totality/EpochElectra`) and `RunConditions` (`Totality/RunStep`) are gone, since no proof reads them.
- `processAttestingSetUpdate_removed` (`CoreWindow`) takes `sized : AttestingSetsSized config update` and `nodup : AttestingSetsNodup update`: the removal bound fails for a larger core, which the update cuts without charging the budget, and needs the equivalence, which needs `stored`.
- These take `sized : AttestingSetsSized config source` and `nodup : AttestingSetsNodup source`: `UpdateInputWithin.removed_le`, `Run.omitted_le_nonExitOmitted`, `Run.windowOmittedAt_le_nonExitOmitted`, `Run.windowOmitted_le_nonExitOmitted`, `Run.coreOmitted_le`, `Run.omitted_le_nonExitOmittedFour`, `Run.windowOmitted_le_nonExitOmittedFour`, `Run.coreOmitted_le_four` (`CoreWindow`), `runFallWithin_of_pq`, `runDriftReserve_of_pq` (`MarginDrift`) and `UpdateInputUpTo.removed_carry_le` (`CoreDrift`).
- `Execution.receiverWindowExitsNear_of_sourceOnParentChain_of_pq` takes `sourceSized` and `sourceNodup`. Its caller in `ConfirmedCalls` discharges both from the run from genesis (the new `Execution.run_to_checkpointState`, then `Run.attestingSetsSized_of_lt` and `Run.attestingSetsNodup_of_lt`), so the fast-confirmation theorems above it keep their statements, and no headline gains a premise.
- `writeUpgradeAttestingSet_eq` and `foldlM_writeUpgradeAttestingSet_eq` (`Proofs/UpgradeAttestingSets.lean`) take `getCurrentEpoch p ≤ epoch` for each epoch written, since the per-epoch form filters the core and the upgrade at `fcf6be687` does not. `writeUpgradeAttestingSet_eq` takes the epoch implicitly. `upgradeAttestingSets_eq` discharges both and keeps its statement.
- `mem_getAttestingCandidates` moves from `Proofs/CoreDisplacement.lean` to `Proofs/AttestingSetUpdate.lean`, with the same statement.
- The review control `review/pq-ring/PqRing/HezeKeyControl.lean` re-reads the upgrade set: `hezeUpgradeSet` now ranks the upgrade core once and keeps its order; `heze_entrants` becomes `heze_ranked` and `heze_core`.

## WIP mirror of the core and orbit ring

fa80959a1 replaces the top-N attester records with an attesting set per epoch: a core of `CORE_SIZE = 6144` and an orbit of `ORBIT_SIZE = 2048`, drawn uniformly from the other candidates.
The library mirrors it line for line; the proofs are not yet ported.

At PQ, [`process_justification_and_finalization`](https://github.com/ethlabs-org/consensus-specs/blob/613c2731b/specs/_features/pq/beacon-chain.md#modified-process_justification_and_finalization) weighs each epoch's timely target participants only if they belong to that epoch's core (r999).
The denominator is the current core balance.
A nonempty orbit can separate this from the balance of the whole current attesting set: one 32 ETH core member and one 32 ETH orbit member give 32 ETH and 64 ETH respectively.

Spec `b9cc5af44` supersedes the `J < F` split: at PQ, fork choice reads only the current core of the balance source.
An orbit-only committee member with 32 ETH adds 32 ETH to the active committee stake and zero to its fork-choice weight.
PQ fast confirmation assumes a Byzantine fraction of core stake among past participants, whether or not justification has reached the fork (r1014).
At the first slot of the epoch the past set is empty.
The remaining budget counts unslashed honest members of the current core outside that past set.
A bound on the full set does not suffice: 32 ETH of Byzantine core and 96 ETH of honest orbit give a 25% Byzantine share of the full set and a 100% share of the core.
This example separates the premises; it is not a counterexample to fast confirmation.
The core-share form applies on both sides of `J < F` in TargetCount and ConfirmedCalls.
The committee weight bound needs the current core to cover only the validators whose stake is claimed.
`Store.ForkChoiceVotersCover state W` uses `getForkChoiceIndices state pq`; neither read takes a store or config.
`Sets` and `Committees` take `W = Store.activeMembers state participants` for the committees read by the rule.
`SiblingCap` takes the UInt64 image of the union of the two children's supporters; `N` supplies its own voter membership.
`Store.countedMembers state participants` is the same for any two stores with that balance source and those participants.
`store.equivocatorsOf state participants` and `store.parentVotersOf state participants block parentBlock` still read the store's evidence, without a config argument.

At `613c2731b`, r999 and r1008 give the following readings of the FFG theorems.
The two-thirds and one-third indicators compare support to current core balance at PQ and total active balance before PQ (r1011c).
The one-third indicator still accepts an unrealized justified target without a balance read.
Accountable safety at PQ concerns one third of the core stake less churn.
Orbit-only votes contribute no target stake.
The balance floor still supplies one increment when the counted target stake is zero.
Before PQ, each of these sets is still the active set.

- `justificationTargetIndices_member` keeps the underlying target vote and its epoch's core membership.
- `justificationBalance_ok` measures both targets against the current epoch's voters.
- `mem_signers_of_linkVote` puts a signed link vote in the target epoch's voter set.
- `stake_le_of_justificationTest`, `linkWithChurn_of_test` and `linkWithChurn_of_weigh` charge the stake that left the target voter set by the current epoch.
- `processJustificationAndFinalization_weighed` and `processJustificationAndFinalization_linkWithChurn` use that charge when a checkpoint is justified.
- `counted_quorumVoter` and `processJustificationAndFinalization_exists_voter` use the unslashed voters of the two recent cores.
- `weighJustificationAndFinalization_of_honest` and `processJustificationAndFinalization_justifiesCurrent` require two thirds of current core stake among counted votes.
- `processJustificationAndFinalization_finalizesTwoEpochs` requires that quorum in each epoch's own core.
- `advanceSlotAcross_justification` preserves the target epoch's core filter when the slot step caches block roots (r1017a, spec `613c2731b`).
- `advanceSlotAcross_justifiesCurrent` uses the counted votes and quorum of the pre-step state.
- `advanceSlotAcross_finalizesTwoEpochs` uses each pre-step state's own epoch and fork, even across an upgrade.
  With 32 ETH of core and 64 ETH of orbit, orbit-only votes meet the old threshold (192 ≥ 192) but miss the core threshold after the floor (3 < 64).
- `plausible_liveness_beacon` already requires both steps before Gloas, where these reads reduce to the active set and the unfiltered target participants.
- `justification_eq` uses the unchanged ring entries and balances when moving a state within an epoch; the unrealized-checkpoint conclusion stays the same.
- `processJustificationAndFinalization_justifies` and `advanceSlot_justifies` require each included voter to belong to the target epoch's core at PQ, even when that epoch is the previous one.
- `EnoughStake` and the terminal floor use `justificationKeys`, the keys of the current core at PQ and the current active set before PQ.
- `quorum_count` and `view_quorum_count` compare the counted keys against that same denominator. The order of realized justified checkpoints does not depend on which voters justify them.

The slack-link readers use the same voter sets (r1008c, spec `613c2731b`).
With a 32 ETH core and a 64 ETH orbit, the core alone passes its 64 ETH doubled threshold, but misses the 192 ETH doubled whole-set threshold.
The orbit alone has two thirds of the whole stake, yet its counted target balance is only the 1 ETH floor.

- `TargetSetsMatch` and `LinkWithChurn.slackLink` match the target set to its own core and measure missing voters against the current core.
- `processJustificationAndFinalization_slackJustifiedCheckpoints` and `advanceSlot_slackJustifiedCheckpoints` compare the current core stake with the increment floor.
- `processJustificationAndFinalization_slackBits` and `advanceSlot_slackBits` carry that comparison into finality.
- `SlackStepBounds`, `SlackStepBounds.of_toChainRoot`, `slackJustifiedCheckpoints_chainRoot_of_chainSteps` and `slackFinalized_chainRoot_of_chainSteps` state the size test on voters eligible at the step's fork.
- `SlackStepHypotheses.of_activeSetAt` and `JustifyingSetsAgree.of_beforePq` keep using the active set on runs that end before PQ.
- `justifyingAtOn_agree_of_pq` compares the cores from the same ring read; `justifyingAtOn_agree_of_beforePq` compares active sets.
- `JustifyingSetsAgreeOnAt.of_ne_upgrade` combines those cases away from the upgrade boundary.
- `SlackStepHypotheses.of_justifyingSet` and `SlackStepHypotheses.of_justifyingSetOn` require each member of the second set to be a voter at target epoch + 1 at every relevant justifying read.
  For a current target, the target voters already belong to the current voter set.
  For a previous target, target epoch + 1 is the current epoch.

At PQ, [`compute_weak_subjectivity_period`](https://github.com/ethlabs-org/consensus-specs/blob/613c2731b/specs/_features/pq/weak-subjectivity.md#modified-compute_weak_subjectivity_period) uses the current core balance in the numerator (r999).
The exit and consolidation churn limits still read the whole attesting set.
Core stake cannot exceed that set's stake, so the mainnet upper bound of 1658 epochs from Gloas still applies.
Both proofs keep the pre-PQ reads.
`wsBalance_le_active` compares both reads with the same increment floor.
`accountable_safety_of_weakSubjectivityPeriod` keeps its stake bound under its stated set-change premise: the smaller numerator permits no more churn.
`source_safety_of_weakSubjectivityPeriod` applies before Gloas, so its numerator remains the active balance.

The FFG proofs compare two justifying reads of checkpoint epoch `e`. Within one epoch no ring update intervenes. If the reads straddle a transition, the second boundary step starts at `e + 1`. Its successful inactivity update reads the checked previous attesting set even when no validator is eligible. A colliding write would have replaced the tag `e` with a later epoch and made this read fail. Agreement therefore needs no ring-size or lookahead premise. The separate agreement premise at the epoch before the PQ upgrade is unchanged.

### Core entry credit and the weak subjectivity window

| Statement | Old | New |
| --- | --- | --- |
| `Run.CoreLedger`, produced by `Run.coreLedger` and `Run.coreLedger_of_genesis` | Each of admissions and displacements plus closing credit fits opening credit, departures and a flat churn ceiling times the update count. | Both bounds remain. `admitted_limits` and `displaced_limits` also use the sum of the individual entry limits on the same trace. |

`Run.coreLedgerAux` proves both forms in one induction. Each update uses its own limit before the proof applies the uniform ceiling.
The sum counts limits, not expenditure. A leak with a retained core skips the churn read and can leave its allowance unused. If the read fails, the sum counts zero there.
Each stake uses the effective balances at its update. The bounds apply separately, not to the sum of admissions and displacements.

`DirectSafety.replacementCharge_pair_le` counts twice the displaced stake plus the admitted stake on each branch. In those units the two branches can spend six times the common opening credit, less three times the sum of their closing credits.
`DirectSafety.safetyMargin_of_entryCarry` uses `Run.coreEntryWithin` from genesis to charge at most two validator caps in stake units.

**OPEN: the weak subjectivity proof still owes `overlap` and `budget`.** The theorem takes `accountable`, `other` and `excess` as free natural numbers. A large enough `excess` makes the margin trivial. The result isolates the opening-credit charge.

- `overlap` needs a two-branch proof from conflicting finality. The reference core stake must fit three times the accountable stake (`accountable`), both replacement charges and `other`, the charge for repricing and all losses outside replacement.
- `budget` requires `other` plus three times both branches' combined entry limits and departure credits to fit `6 * E * churn + excess`. Here `E` is the period less the withdrawal delay, `churn` is the checkpoint's weighted churn and `excess` covers the amount above that allowance. Exit churn does not bound slashed departures.

Across successful updates, gross admitted stake plus closing credit is at most opening credit plus fresh entry churn on updates that can admit entrants plus the effective balance of departures.
In [`compute_core_indices_and_update_churn`](https://github.com/ethlabs-org/consensus-specs/blob/21ca930a0599526d6db3088a7ceca726ab2e9909/specs/_features/pq/beacon-chain.md#L1725-L1763), a leak with a nonempty retained core banks at most `MAX_EFFECTIVE_BALANCE_PQ`.
The upgrade starts with zero credit. An update that can admit entrants keeps zero or less than the balance of a waiting candidate. With protocol-bounded candidate balances, the opening credit of every such window is therefore at most `MAX_EFFECTIVE_BALANCE_PQ`, including during and immediately after a leak.

The `EntryCreditControl` fixture keeps validator 4 in the core through a leak.
At ring spec `30c8fc45e`, `update_core` can refill during a leak only if the core is empty.
The two 8,192 ETH departures bank 8,192 ETH of credit.
After recovery the 514 ETH retained validator is the whole attesting set.
The fixture's consolidation quotient is one, so half of consolidation churn gives 257 ETH.
With no further departures, the healthy update admits 8,449 ETH and leaves zero credit.
The control supplies candidates, finality and the stored set for two `updateCore` calls.
It does not execute full epoch transitions.

**Statement that changes.** `EntryCredit.capped_equality` records the retained core `[4]`
and the final core `[2, 3, 4]`.
The credit, admitted balance, fresh churn, and zero closing credit are unchanged.

At 33.7 million ETH of active stake, weighted churn is 1,884,333,333,333 Gwei per epoch: 1,028 ETH of exit churn, one third of 256 ETH of activation churn (rounded down in Gwei), 514 ETH of consolidation churn and 257 ETH of fresh core entry churn.
The weak subjectivity numerator counts only core stake (r999; see the core-only justification rule at [613c2731b](https://github.com/ethlabs-org/consensus-specs/commit/613c2731b)).
The period is **1,150 epochs** if the whole 33.7 million ETH sits in the core, leaving the orbit empty.
With 16,777,216 ETH in the orbit, the core holds 16,922,784 ETH and the same churn gives **705 epochs**.
The executable period does not change. To reserve both opening caps inside the same 10% decay allowance, subtract 16,384 ETH from 10% of core stake before dividing by twice the weighted churn, round down and add 256 epochs.
With no other excess this gives **1,145** and **700** epochs, five fewer in each case. With zero opening credit the carry costs no epochs.
Neither calculation establishes safety for arbitrary finalized views.

Core ranking reads the epoch seed and subtracts each ranked validator's effective balance from `MAX_EFFECTIVE_BALANCE_PQ` with checked arithmetic (`get_core_rank`, a8b0e5ed6).
A registry index alone guarantees neither read succeeds.

### What the library mirrors

- State: `attestingSets`, a vector of `ATTESTING_SET_EPOCHS = 3` (a preset value; 4 before 512002a6f) `AttestingSet`s indexed by epoch, each with its `epoch`, and `coreEntryBalance`. The PQ state has 51 places.
- 0ea9ee01d: `MAX_ACTIVE_VALIDATORS` is `CORE_SIZE`; the core and the orbit are `AttestingSetIndices`, bounded by the preset's `ATTESTING_SET_LIMIT = 2^14`, which `computeAttestingSet` checks as the SSZ container does (`listFull`); that is where the spec checks `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`. A deposit registers a new XMSS key whatever its balance.
- e181c0d1e: registration by request ends at the upgrade, so **late registration does not exist** at this pin (a new-key deposit still appends a registration, pq/beacon-chain.md:1787): L8's port (`processValidatorPqRegistrationRequestPq`, `e2684c6b3`) and its proofs in `Proofs.Transition.ParentPayload`, `RegistrationsAppend` and `Invariants` (`f34128b9c`) are retired, back to their pre-L8 form. `has_finalized_registration` and the late registration handler are gone: no registration request is processed from PQ. `is_attesting_candidate` is active and not slashed, and proposers are every active, unslashed validator. `compute_validators` exits every unregistered validator (exit at the upgrade epoch at the latest, withdrawable `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` later unless slashed), and nothing activates at the upgrade. A new validator that no registration names after the deposit (`is_registered_validator` on its index, read after the optional registration) exits at once, withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later; a registration that already names the new index keeps it. **Superseded at 0272625d3 (838e0dff4):** a new validator that the deposit does not register exits at once, whatever registration already names its index. a5f9's separator: a pre-named index plus a valid non-XMSS new deposit keeps the old registration, but no longer prevents the exit. The upgrade's departure queues restart (R1's `restartDepartureQueues`).
- ff6b25d3e: the upgrade exits each builder that did not register, as EIP-8530 does: `computeBuilders` makes it withdrawable at the upgrade epoch at the latest. `computeBuilderPendingPayments` clears its nonzero pending payments, and `computeBuilderPendingWithdrawals` appends, in payment order, the withdrawal of each that reached the quorum of the Heze state. A nonzero payment that names a builder outside the registry is an error, where the spec fails.
- 8044f5612 (r767, r816), pq-fast/gloas-min-ring-v2 on 11946ee99:
  - v2 is the ring rebased onto gloas-min 11946ee99. Its ring functions are those of 41b45ffff, and the fork-choice rules of 11946ee99 come from the main-line mirror by cherry-pick (r795): `validateOnAttestation` rejects a target before `PQ_FORK_EPOCH`, and `updateCheckpointsPq` stores the newer justified checkpoint's state.
  - The vote premise of the main line comes by cherry-pick too: `mem_supportersOf_of_duty_interval_core` carries the upgrade-epoch condition in its duty witness, for the selected duty slot alone (r831), and the epoch-aligned wrappers keep the condition on the first slot of the epoch.
  - The anchor epoch of the main line comes by cherry-pick too (r840): fast confirmation derives `PQ_FORK_EPOCH ≤` the anchor's epoch from genesis reachability (`Run.pqForkEpoch_le`), as the main-line entry says; no public statement changes.
  - 976e55186 changes only tests.
  - 8044f5612, **superseded at 1747ff569**, where the exit queue carries as well ([key-model entry](#the-upgrade-carries-the-departure-queues-and-rewrites-the-keys-of-pending-deposits)): **the upgrade carries the consolidation queue** (r808), as EIP-8530 does; only the exit queue restarts. `restartDepartureQueues` writes `earliestExitEpoch` and `exitBalanceToConsume` alone, and `consolidationBalanceToConsume` and `earliestConsolidationEpoch` keep the values of the merged Heze state. A reset queue would let a later consolidation's source become withdrawable first, so the sweep would withdraw its balance while it waits behind the carried source.
  - **Statements that change.** `upgradeToPq_departureQueues` (`Proofs.Transition.UpgradePq`) gives the restarted exit queue and, for the merged state of `mergeConsolidationRegistrations`, the carried consolidation queue; it no longer says the earliest consolidation epoch is the restarted one. New: `upgradeToPqMerged_consolidationQueue`. `restartDepartureQueues_frame` keeps its statement.
  - Known answers: the family `pq-reftests` runs six of the specification's own reference tests at 8044f5612, among them `fork_restarts_exit_queue_carries_consolidation_queue` and `fork_post_upgrade_consolidation_not_swept_while_queued`. The fork-choice tests of 11946ee99 cross the upgrade, and the two fork-choice unit tests produce no vectors, so neither runs.
- 41b45ffff (r719, r738), five commits on b46f3d41e:
  - 48c8fb1c7: **the upgrade writes an empty attesting set for the epoch before it**, and `get_attesting_set` drops its branch for epochs before the fork epoch.
    - `getAttestingSet` reads the ring at every epoch. `upgradeAttestingSets` first calls the new `writeUpgradePreviousSet`, which writes the empty set of `F − 1` when the upgrade epoch `F` is above `GENESIS_EPOCH`, and leaves the state unchanged at `GENESIS_EPOCH`. A ring of length zero is a division-by-zero error there, as for every ring write.
    - Behaviour at `F − 1` is unchanged: the read at the end of `F` returns the stored empty set where it returned the synthesized one. Justification runs before the set update, and the target balance floors to one increment, so `F − 1` still justifies with no vote only when the total active balance at `F` is at most 1.5 ETH. A read of an epoch before `F − 1` now raises `attestingSetNotHeld` where it returned an empty set; under `RingHolds` a read succeeds exactly in the window. This is an analysis, with no theorem of its own.
    - R1's model is re-pinned to 48c8fb1c7 (r765): `PqRing.Model.getAttestingSet` drops its pre-fork branch and the model upgrade writes `F − 1` too. See the 48c8fb1c7 entry below.
    - **Statements that change.** `RingHolds` (`Proofs.Transition.RingHolds`) holds at every epoch: it drops the premise `state.forkVersions.epoch ≤ e`. `exists_getAttestingSet_iff` drops the same premise. `RingHolds.of_upgradeAttestingSets` drops its premise that the fork epoch is the current epoch, and covers the write of `F − 1`. `AttestingSetsTagged.of_kept` (`Proofs.Accessors`) and `getAttestingSet_eq_of_ring` (`Proofs.Transition.Committees`) drop their `versions` premise. `RingHolds.held`, `SetsKept.getAttestingSet_eq` and the upgrade lemmas `upgradeAttestingSets_frame` and `upgradeAttestingSets_attestingSetsWellFormed` keep their statements.
  - 56c37e91b: **a leak banks at most `MAX_EFFECTIVE_BALANCE_PQ`.** During an inactivity leak `updateCore` sets `coreEntryBalance` to `min(coreEntryBalance + departed, MAX_EFFECTIVE_BALANCE_PQ)`; the sum is still checked, as the spec's `Gwei` raises. So one seat's worth refills at once after a leak, and the rest from later departures and churn.
    - **Statements that change.** The leak arm of `updateCore_budget` gives `(after.coreEntryBalance pq).toNat = min (old + coreBalanceSum left) MAX_EFFECTIVE_BALANCE_PQ.toNat`. In R1's model, `PqRing.Model.updateCore_of_leak` gives `coreEntryBalance := min kept MAX_EFFECTIVE_BALANCE_PQ`, where `kept` is the checked sum. `updateCore_spec` keeps its statement.
  - 5201d5022 and 6e265d34b change only notes: the first moves the late-registration note out of fork.md, and the second states the core entry bound with the carried budget.
  - 41b45ffff adds a test: an exited builder with a withdrawal queue longer than one payload is paid exactly its balance. The library is unchanged; the test is a known answer (`pq-withdrawals`).
  - Known answers: `leak_banks_at_most_max_effective_balance_leak`, `_after_leak` and `_later`, and `builder_withdrawable_with_long_queue_step_0` to `_2`.
- 48c8fb1c7 (r765), in the review model only (`PqRing.Model`): the upgrade writes an empty set for the epoch before it when that epoch exists, and `get_attesting_set` drops its pre-fork branch.
  - R3's `PqRing.WellFormed` follows. The fork guards are removed: `RingHolds s c` is now `∀ e, (s.setAt e).epoch = e ↔ inWindow c e`, and the reads inside the window return `s.setAt e` with no pre-fork arm.
  - `RingHolds` is stronger on arbitrary states. With `c = F = 3` and slot tags `[3, 4, 0]`, the old form holds, since it asked nothing below `F`. The new form fails, because `e = 2` is in the window and its slot holds tag 0. Every successful upgrade establishes the new form (`ringHolds_upgradeAttestingSets`), and the update and `Reachable` carry it, so runs owe nothing new.
  - At `F = 0` there is no epoch before, and the tags are `[0, 1, 0]`: only epochs 0 and 1 read successfully, and epoch 2 fails with `staleAttestingSet 2 0`.
- b46f3d41e (r712), one commit on 0272625d3: **a freed core seat is funded by the effective balance that left**, which closes gap (d).
  - `update_core` computes `departed`, the effective balance of the previous core validators that are no longer candidates. Out of a leak the entry budget is `core_entry_balance + get_core_entry_churn_limit + departed`, and every entrant is charged to it, into a free seat or in place of the lowest-balance validator. An entrant larger than the budget waits for the excess; the budget is kept for it.
  - During an inactivity leak no validator enters and `core_entry_balance` gains `departed`; before b46f3d41e it was reset to 0. So the seats freed during a leak refill after it.
  - `can_enter_core` admits any entrant into a core with a free seat, and `enter_core` replaces the lowest-balance validator only when the core is full. `canEnterCore` and `enterCore` take the config again, for `CORE_SIZE`. ee145c6a8's free fill at no charge in `admitEntrants` is retired.
  - `compute_weak_subjectivity_period` is unchanged: exit churn still weighs 1, since the seat an exit frees refills, now funded by what left. Only its comments change, and `gloasWeightedChurn`'s comment follows.
  - **Statements that change.** `enterCore_eq` (`Proofs.AttestingSetUpdate`) takes the config and splits on the capacity test: with `core.length < CORE_SIZE` it gives `core' = core.insert index`; otherwise `getLowestBalanceCoreValidator state core = .ok lowest` and `core' = (core.erase lowest).insert index` (r726). `admitEntrants_core` and `updateCore_spec` keep their statements. In R1's model, `PqRing.Model.updateCore_of_leak` no longer says the budget resets to 0: it gives the reads of the previous epoch and its stored set, `departed` (`departedBalance`) of that set's core, and the checked sum `coreEntryBalance + departed` as the new budget (r726). The control `admitEntrants_freeSeat` now enters with a budget of 64 ETH, and the new `admitEntrants_freeSeat_waits` shows that a free seat with a budget of 32 ETH keeps the 64 ETH entrant waiting.
  - **Newly proved, one update at a time** (`Proofs.AttestingSetUpdate`, restated for aea8 in r726):
    - `admitEntrants_budget`, the trace of the entry loop (r734): it admits a prefix of the entrants by `AdmitSteps`, a checked fold where each step has `canEnterCore = .ok true`, the entrant's effective balance within the budget left, a successful `enterCore`, and subtracts the balance. The fold reaches the returned core, and the stop is tested against it: the entrants run out and it keeps 0; the next entrant has `canEnterCore = .ok false` (`break`) and it keeps 0; or the next entrant has `canEnterCore = .ok true` and an effective balance above the budget left, which it keeps exactly. That waiting entrant is the carry's witness. `AdmitSteps.budget_eq` (remaining budget + admitted = budget) and `AdmitSteps.members` read the fold, and `admitEntrants_le` gives the bound and the membership in one.
    - `updateCore_budget`, the reads of one update: the previous epoch (`subChecked epoch 1`), the set stored for it, and `left`, the core validators of that set that are no longer candidates with their effective balances. The leak test picks the arm. With `.ok true` the core is the kept part of the previous core and `coreEntryBalance` becomes the old one plus what left. With `.ok false` it gives the churn, the entrants (`getCoreEntrants`), the loop's equation `admitEntrants … budget = .ok (admitted, kept)` with `budget = coreEntryBalance + churn + departed`, and `core = admitted.mergeSort`; `admitEntrants_budget` then gives the trace.
    - **The leak carry:** during a leak nothing enters, and at b46f3d41e the new `coreEntryBalance` was the old one plus `departed` exactly. Since 56c37e91b it is capped at `MAX_EFFECTIVE_BALANCE_PQ`. So the seats freed during a leak refill from the carried balance once it ends (fixtures `seat_freed_during_leak_leak` and `_after_leak`).
    - The bound over a window, what enters is at most the carry plus the churn plus what left, and the weak subjectivity period it gives, are R4's (r716). Since 56c37e91b the carry is at most `MAX_EFFECTIVE_BALANCE_PQ` in every window, and R4 restates the period to cover every window (r738).
- 0272625d3 (r705), eight commits on 7d9ddc33e:
  - 838e0dff4: `applyPendingDeposit` registers a new XMSS validator whose key no registration holds, and otherwise exits it at once, in one branch. The r667 check `isRegisteredValidator added pq index` is gone, along with `isRegisteredValidator` (spec `is_registered_validator`): a registration that already names the new index no longer keeps the validator.
  - 20877fe42: `validateSingleAttestationPq` ignores a target two epochs before the head state's ("attestation epoch is older than the head state's previous epoch"). The check comes after the target-epoch match and before any committee is read. `target_epoch + 1` is checked, as a `uint64`. `gossipHeadStateAtEpoch` splits into `gossipHeadState` and `gossipStateAtEpoch` so that the check reads the head state before it is processed. The PQ gossip lemmas (`_eq`, `_eq_accept`, `_ignored`) take `headOf`, `nextOf` and `advanced` in place of `head`. `_eq_accept` adds `¬ next < getCurrentEpoch head`, and `_ignored` gains that case, five cases in all.
  - 0272625d3: **scope note, no fast confirmation across the upgrade.** The committees of slots before the upgrade are read from upgraded states, where they are empty. So fast confirmation should not confirm a block across the upgrade until the justified checkpoint is at or after the upgrade epoch (fork.md, fork-choice.md). EthLib's fast confirmation does not enforce this. Its results across the upgrade are outside the spec's intent, and no fast-confirmation theorem covers that window.
  - b471df7f2: `get_beacon_proposer_indices` reads `get_attesting_candidates`. `pqProposerCandidates` already builds that list, so only its doc changes. 3795e1411 drops the unused `is_attesting_validator`; `isAttestingValidator` stays as a reader for the legacy PQ branch of `attestsIn`. The other commits are notes and tests.
- 7d9ddc33e (r697), two commits on 1dd41bfa6:
  - ee145c6a8: a seat freed by an exit or a slashing refills at no charge. `admitEntrants`, the loop of `update_core`, adds the entrant first when `core.length < CORE_SIZE`, without spending the budget. `canEnterCore` and `enterCore` act on a full core only and no longer take the config. `gloasWeightedChurn` weighs the exit churn 1 from PQ, where it was `floor(2E/3)`, so the weak subjectivity period shortens. `Proofs.WeakSubjectivity` restates `gloasWeightedChurn_eq_ok_iff` with `exitTerm` (all of `E` from PQ, `floor(2E/3)` before), and the 2·E < 2^64 premise now applies only before PQ. Its readers keep their statements, and `computeWeakSubjectivityPeriodGloas_le_mainnet` (≤ 1658) still holds. On mainnet the total is the attesting set's stake, at most 67,108,864 ETH (8192 seats of 8192 ETH). Over that range, at 1-ETH steps, the largest PQ period falls from 1380 epochs (1dd41bfa6) to 1171 (7d9ddc33e). Samples: 1,000,000 ETH, 588 → 514; 8,388,608 ETH, 1192 → 1042; 33,554,432 ETH, 1348 → 1149; 67,108,864 ETH, 1379 → 1170. **Open (r699):** weight 1 counts each exit as a seat that refills, but ee145c6a8 does not bound the refill: a freed seat can admit an entrant of up to `MAX_EFFECTIVE_BALANCE_PQ`. The period computation does not bound free refill stake. Bounding refill stake by departing stake would cover this part of the churn accounting; the safety theorem still assumes its window drift bound. The spec fix is pending with the spec thread and fradamt.
  - 7d9ddc33e: `get_core_entry_churn_limit`'s docstring says it meters displacement only.
- 1dd41bfa6 (r684), eight commits on ff6b25d3e:
  - 512002a6f: the state holds the sets of the previous, current and next epochs, `ATTESTING_SET_EPOCHS = 3`.
  - 53bf6bfad: `getAttestingCandidates` takes every active, unslashed validator in index order; it no longer reads the registrations, and `isAttestingCandidate` is gone. An index of `2^64` or more is an overflow, as in `getTotalActiveStake`.
  - 189ef1a58: `getSmallestCoreValidatorIndex` is renamed `getLowestBalanceCoreValidator`.
  - 9bc9e0553: `updateCore` returns the kept core, sorted, with `core_entry_balance` set to 0, during an inactivity leak.
  - 1dd41bfa6: `getAttesterBaseReward` gives an orbit attester `floor(base * C / K)` for its base reward, as `scale_orbit_deltas` does, and from PQ `process_attestation` builds the proposer's numerator from it at the target epoch (`addFlagReward` and `addAttesterFlags` take the target epoch).
    - `Proofs.Transition.BlockRewards` names that read `attesterRewardAt`: `getAttesterBaseReward` at the target epoch from PQ, and `getBaseReward` before it (`attesterRewardAt_of_lt_pq`).
      The share conclusions read it: in `foldlM_addAttesterFlags` and `processAttestationAltair_balance`, each share's base reward is `attesterRewardAt` at the attestation's target epoch, in place of `getBaseReward state total share.1`. `foldlM_addAttesterFlags_hasFlag` only gains the target epoch.
      Before PQ the statements are the old ones by `attesterRewardAt_of_lt_pq`.
      From PQ an orbit share can exceed the raw base, so the old statements fail there: with C = 2 and K = 1 the share is 2b (r720).
  - 7f27e3d9f (fork choice): `getForkChoiceIndices` is the attesting sets of the state's epoch and the next when the state is at most one epoch behind the store, else the core of its epoch. `get_attestation_score` (the vote tally, `forkChoiceBalances`), `is_head_weak`, and fast confirmation's `get_node_support_between_slots`, `compute_committee_weight_between_slots` (whose whole-epoch shortcut is gone from PQ) and `get_equivocation_score` read it. `calculate_committee_fraction` reads the attesting set of the epoch after the state's. `tallyVotes`, `getAttestationScore`, `justifiedTally` and `getEquivocationScoreOf` now take the config, to read the store epoch.
  - afb73c398 (gossip, r693): from PQ a subnet vote is the XMSS `SingleAttestationPq`, decoded at PQ as `GossipMessage.singleAttestationPq` and checked by `validateSingleAttestationPq`. The checks run in the order of `validate_beacon_attestation_gossip` (p2p-interface.md:548–604): the epoch checks first, then the committees, read from the head state processed to the target epoch (`gossipHeadStateAtEpoch`), then the leanXMSS signature against `get_validator_xmss_pubkey` with `checks.xmssVerify`. Before PQ, `validateSingleAttestation` keeps EthLib's #5294 selector (the voted block's state) and its BLS signature. The PQ vote has no Beacon API event (`objectEventOf` returns none), and the API submit path still takes the BLS `SingleAttestation`; neither is part of the pinned spec. **Scope:** PQ is reachable only through the typed decoder (`decodeGossipInput`) and `GossipMessage.validate`. The exported `gossipValidationOf` reads its fork with `forkOf`, which stops at Heze (Exports/GossipValidation:346, Exports/Parameters:171–177), so no export validates a PQ message. When the export reaches PQ, it should enable only the ported `beacon_attestation` topic, not every topic (r695). From PQ, `GossipMessage.validate` rejects the legacy BLS `.singleAttestation` without checking it ("single attestation must carry an XMSS signature from PQ", r695), so no typed producer can send a PQ vote through BLS.
- PTC window proofs read the attesting sets: `PtcDrawable` holds `nodup`, `inRange` and the `held` set of its epoch in place of `AttesterRecordsUnique` (a stale tag makes the draw fail, so `held` stays a premise). Only `computePtc_ok` takes `held`; `size_slotCommitteeMembers_le` and `PtcDrawsEnd.of_atCap` take `nodup` and `inRange`; `PtcDrawable.full_of_active_atCap` takes `AttestingSetsInRange` and `AttestingSetsActive`. The transports `slotCommitteeMembers_eq_of_eq`, `PtcDrawsEnd.of_eq` and `PtcDrawable.of_eq` ask that the fork epoch and the attesting sets agree, in place of the attester records.
- Duty answers: `dutiesResponse_attester_error` and `dutiesResponse_attester_error_code` take `AttestingSetsNodup`, `AttestingSetsInRange` and `AttestingSetHeld state epoch` in place of `AttesterRecordsUnique`; `getCommitteeAssignment_unique` takes `AttestingSetsNodup` and `getCommitteeAssignment_exists` takes the three.
- Upgrade proofs (`Proofs.Transition.UpgradePq`, on R1's merge/split/frame/restart structure at `27bf35a12`):
  - Restated for the ring rule of e181c0d1e: `upgradePqValidator_eq` (registered unchanged; unregistered exits at the upgrade epoch at the latest, withdrawable `delay` later unless slashed; no activation), `computeValidators_spec` and `upgradePqValidator_bounds` without the `finalized` argument, with unchanged conclusions for the bounds.
  - Restated for ff6b25d3e: `upgradeToPqMerged_builderFields` and `upgradeToPq_builderFields` give `computeBuilders` and the results of `computeBuilderPendingPayments` and `computeBuilderPendingWithdrawals`, on the merged state, in place of the carried builder fields.
  - New: `upgradeToPqMerged_steps`, `upgradeAttestingSets_frame` (the upgrade's sets change only `attestingSets`).
  - `Transition.UpgradePqTotality` restated for the ring rule: `upgradePqValidator_exists_ok_iff` drops the `finalized` argument and the kept-role test, so the upgrade fails only for an unregistered, unslashed validator whose epoch plus the delay overflows; `computeValidators_exists_ok_iff` drops the same test. `computeValidators_exists_ok_of_lt` keeps its statement.
  - Retired. The ledger keeps three kinds of successor apart: a named analogue in R1's model (L8's U-rows at `dbf563e1d`, which model fa80959a1 with finalized registration, so their finality clause does not carry to ff6b25d3e), a proved EthLib replacement, and a bridge that is still open.
    - `pqSignerIndices_of_upgradeToHeze`: by definition, Heze starts with no registrations (`upgradeToHeze`, Transition/Upgrade.lean:599), and `upgradeToPqMerged` carries them into the set input unchanged (Transition/UpgradePq.lean:205); analogue, U5 `computeUpgradeAttestingSet_members` (every member is a registered candidate). The empty-input corollary (a Heze chain upgraded before any registration has an empty attesting set) is **open**.
    - `pqSignerIndices_spec`: analogue, U1 `computeUpgradeAttestingSet_core` bounds the core by `CORE_SIZE`, and U2 `computeUpgradeAttestingSet_orbit` bounds the orbit by `ORBIT_SIZE`; U1 alone does not bound core and orbit together. The bound on the EthLib set is **open**.
    - `computeAttesterRecords_ok`, `_spec` and `_unslashed`: analogues, U1 for the core and `computeAttestingSet_spec` (UpgradeSets.lean:151–156) for the set; U5 gives unslashed members. The old strict order and distinctness need M5 or the premise that the registrations are `Nodup`; that bridge is **open**.
    - `upgradeToPqMerged_attesterRecords` and `upgradeToPq_attesterRecords`: analogue, U3 `upgradeAttestingSets_shape` gives only the epoch tags (F and F + 1) and the empty slots. Proved: `upgradeToPqMerged_steps` and `upgradeAttestingSets_frame`. **Open:** that a successful post-state read is the computed set. It needs the two computations and writes exposed by `upgradeToPqMerged_steps` and carried through the restart, and distinct write positions (the ring-size law: a one-slot ring aliases F and F + 1). It is separate from the totality of the upgrade sets, `upgradeAttestingSets_exists_ok` (`Transition.UpgradeAttestingSetsTotal`).
    - `upgradePqValidator_activation_le`: proved replacement, `upgradePqValidator_activationEpoch` (the activation epoch is unchanged), a corollary of `upgradePqValidator_eq`. U5 with R2's row is not a replacement: that row quantified over every validator.
    - `upgradeToPqMerged_records_activated` and `upgradeToPq_records_activated`: **open**. The successor is "a member of the post-upgrade ring is active at the set's epoch, so its activation epoch is not `FAR_FUTURE_EPOCH`", by L7's `eaff43a28` route (UpgradeAttestingSets), with no key premise. It lands when that branch is merged.
- Previous-epoch reads precede the set update: with three slots, the update at `E` writes `E + 2` over the slot of `E - 1`, so after it the previous epoch's `getAttestingSet` fails with `staleAttestingSet` (R3 `getAttestingSet_previousEpoch_after_update`). `process_epoch` runs rewards and eligibility before `process_attesting_set_update`.
- A registered validator below `MIN_ACTIVATION_BALANCE` waits at eligibility `FAR_FUTURE_EPOCH`: since e181c0d1e a new XMSS key registers whatever its balance, but the activation queue guard still needs the minimum, so the validator is queued only after a top-up (R3 `applyPendingDeposit_newKey`, `processRegistryUpdates_queue`).
- A new PQ validator either registers (an XMSS key no registration holds) or exits at once (838e0dff4). The earlier rule (e181c0d1e, r667) also left the validator unchanged when an older registration already named its new index. The two rules agree when every registration names an index below the registry size: the new index is the old registry size, so no registration names it and the extra case never applies. That premise is `registrationsInRegistry` of `applyPendingDeposit_registered_nodup`. On the ring the key row K2 (`upgrade_depositKey`, r724) needs less: only that no registration at the deposit's state `s₀` names the new index `|s₀.validators|`. The premise is read at `s₀`, not at the upgrade, because an abstract stamped step may append a registration that names any index at or past its old size. Three corollaries discharge it. `upgrade_depositKey_of_keyEntries` asks that the key entries (not the consolidation entries) of the Heze registrations are in range; by `upgradeToPqRing_inRange_iff` this is exactly `InRange` after a successful upgrade, which every stamped PQ step keeps. `upgrade_depositKey_of_hezeInRange` asks `HezeInRange` of the Heze state. `upgrade_depositKey_of_run` (`PqRing.HezeKeys`) proves `HezeInRange` on a run from the Phase 0 genesis, through EthLib's `Run.registeredEligible`. Upgrade success alone does not give `InRange`: the ring upgrade no longer reads the registrations through `computeAttesterRecords`. On the main line its source is `RegistrationsAppend`.
- Ideal rewards: the endpoint reports the unscaled core ideal, the per-epoch expected ideal for every registered validator; a realized orbit epoch pays `C / K` times it, and an epoch outside the attesting set pays 0.
- `getAttestingSet` raises `attestingSetNotHeld` where the spec's assertion fails. The executable spec reads the active indices, committee counts and churn limits through the checked forms, which raise there. The total `getActiveValidatorIndices`, `getCommitteeCountPerSlot` and `isAttestingAtFork` stay for proofs; each is documented as not the spec function, and no library code calls them.
- `AttestingSets.lean`: `getTotalActiveStake`, `getCoreEntryChurnLimit`, `getCoreEntrants`, `getSmallestCoreValidatorIndex`, `canEnterCore`, `enterCore`, `updateCore`, `computeOrbit` and `computeAttestingSet`. `getBaseRewardTotal` is `getTotalActiveStake` at PQ.
- Epoch: `processAttestingSetUpdate` runs after the proposer lookahead and before the PTC window. `scaleOrbitDeltas` scales the flag deltas of the previous epoch's orbit; the inactivity penalties are not scaled. Reserve rewards, pruning, seat updates and `exit_unseated_entrants` are gone. Registry updates activate as Electra does. The effective balance updates and the sweep use the plain maximum effective balance. Consolidations no longer raise a frozen effective balance.
- Upgrade: `mergeConsolidationRegistrations` (R1, `023306374`) runs first. The upgrade writes an empty set for the epoch before it (48c8fb1c7), and `computeUpgradeAttestingSet` writes the sets of the upgrade epoch and the next.
- Builder debt at the ring upgrade (R1, r731–r735):
  - **The old field broke at 0272625d3.** `BuilderDebtCovered.exitedClear` asked that a builder that has started exiting (a withdrawable epoch set) owe nothing at all: `pendingBuilderTotal + lateBidValue = 0`, and `BuilderDebtSettled.exitedClear`, its form inside a block, that it owe `pendingBuilderTotal = 0`. Ring `compute_builders` (fork.md) makes an unregistered builder withdrawable at the upgrade epoch while `compute_builder_pending_withdrawals` keeps its queued withdrawals and appends its pending payments that reached the quorum. Counterexample: a covered Heze state with an unregistered, non-exiting builder that has a queued withdrawal, or a nonzero payment at the quorum; after the upgrade it is withdrawable and owes that amount.
  - **The weaker field suffices.** `BuilderDebtCovered.exitedClear` and `BuilderDebtSettled.exitedClear` now ask only that a builder that has started exiting owe nothing in pending payments (`paymentsOwed = 0`); it may owe queued withdrawals and a late reserve. Before PQ nothing changes: the fork-guarded companions keep the old clearance at every step that keeps the invariant (r764). Both clear the queue and the payment debt (`fork < .pq →` `pendingBuilderTotal = 0`); only `BuilderDebtCovered.exitedClearBeforePq` also promises a zero late reserve, since `BuilderDebtSettled`, the form inside a block, never carried the reserve. The Gloas sweep of builders runs only once the whole queue fits in the payload (`get_builder_withdrawals` stops early only at the payload limit, and then the sweep adds nothing), and it pays the balance left after the queued withdrawals of the payload; the late path queues before the withdrawals of the same block. So the queue is paid before the sweep, and the sweep never pays a balance that a queued withdrawal needs. The spec thread's test 41b45ffff passes on that behaviour; R1's earlier reading, that the sweep could empty a builder before its queue, was wrong.
  - Proved: `BuilderDebtCovered.upgradeToPq`, with no premise beyond `PaymentQuorumPositive`, the preset fact the block and slot statements already take (the parent payment has no weight, so with a positive quorum a cleared parent payment is not queued, and its value moves from the debt to the late reserve). The withdrawals step uses `getExpectedWithdrawals_builder`'s new conclusion, that an unread queue leaves the sweep empty. `ForkedBuilderDebtCovered.processUpgrades` now takes `positive`. The interim `_of_noUnregisteredDebt` lemma is dropped.
- Upgrade totality (`Totality.UpgradeNext`, R1, r725–r732; aea8 accepted with changes):
  - The records step is gone, and three steps can fail where it could not. `upgradeToPqMerged_exists_ok` drops the records' registry premise and takes the conditions of the new steps: every nonzero pending payment names a builder (`named`), the payment quorum is computed (`quorum`), and the conditions of the attesting sets below. The two builder steps are proved: `computeBuilderPendingPayments_exists_ok`, `computeBuilderPendingWithdrawals_exists_ok`. Without `named` the upgrade fails: a nonzero payment whose builder index is past the registry stops `computeBuilderPendingPayments` with `builderIndexOutOfRange`, while every old premise holds.
  - The attesting sets are proved, not assumed (`upgradeAttestingSets_exists_ok`, `Transition.UpgradeAttestingSetsTotal`; the F−1 write that runs first, `writeUpgradePreviousSet_exists_ok`, needs only the positive ring length), from four facts: room for the seed of the epoch after the upgrade, `epoch + 1 + EPOCHS_PER_HISTORICAL_VECTOR < 2^64`, which the generic lookahead premises do not give when `MIN_SEED_LOOKAHEAD = 0` (with a lookahead of one epoch or more, as on mainnet and minimal, `nextSeedRoom_of_lookahead` derives it and `upgradeToPq_exists_ok_of_lookahead` drops it); the registry fits the shuffle, `≤ 2^40`, read from the drawable proposers of the upgrade epoch (`ProposersDrawable.few`); `AttestingSetFits` (proved for both presets); and `ATTESTING_SET_EPOCHS ≠ 0`, which `writeCircular` needs and no other premise gives. The orbit is a bounded shuffle, so no search can fail.
  - `upgradeToPq_exists_ok` reads `named`, `quorum` and the drawable proposers on the merged state. `PqUpgradeTotal` collects what `UpgradeReady` does not give: the merge premises, the seed room of the next epoch, the two parameter facts, the merged-state conditions and the restart. `upgradeNext_exists_ok` takes it as `pqTotal` beside `delayRoom`, and takes the registrations in range, the payload committee bound and the three epoch bounds from `UpgradeReady`.
  - **Open (r732):** `UpgradeReady.of_run` (Totality/RunStep) neither gives `pqTotal` nor needs changing to compile, but its Heze witness is stale. `UpgradeDrawsEnd` reads `PqUpgradeReady`, which names a registered validator active after the upgrade through `computeRegisteredValidator`. On the ring that is the identity, so a registered validator whose activation is still ahead no longer counts as active at the upgrade, as it did when eligibility was finalized (spec 488ade24c). The witness must now be registered and already active. **Superseded (r885):** a run gives every part of `PqUpgradeTotal` except r741's obligations. `upgradeToPq_exists_ok_of_run` (Totality/RunStep) derives the slots, the increment, `BalancesMatch`, the registry size, the balance sum, the epoch room, the payload committee bound and the ring size from the run's conditions, bounds and shape, and reads the stored cap and `AttestingSetFits` as preset facts. What remains open is `PqUpgradeObligations`: the builder indices of the merged payments, the quorum, drawability on the merged registry and the restart. **Closed (r741, r892):** `PqUpgradeObligations.of_run` (Totality/UpgradePqRun) proves the payments, the quorum and the restart from the run and the builder debt invariant, and the draw from `PqUpgradeDrawsEnd`, the one premise that stays open ([entry](#the-upgrade-to-pq-needs-a-registered-validator-a-named-premise)).
- Fork choice: `getSlotCommittee` reads a slot's committees from the head's ancestor at the slot, processed to the start of the slot's epoch.
- Static validators (`ForkChoice.StaticValidators`, R1, r778/r787): from PQ a node's supporters are the unslashed voters of `getForkChoiceIndices`, which depend on the store's epoch: on time the attesting sets of the state's epoch and the next, and when delayed the core of its epoch. Attesting at the state's epoch characterizes them in neither direction: a validator only in the next epoch's set supports without attesting, and when delayed an orbit validator attests without supporting. So `StaticPair`, `StaticStore` and `Execution.Static` count by `Store.VoteCounted store config state v validator`: active in the state's epoch before PQ, a member of `getForkChoiceIndices` from PQ. They take the store and config, and the two stake theorems keep their conclusions. The section "The static validator set counts the active stake" below records the pre-ring rule.
- Weak subjectivity: the weighted churn adds `getCoreEntryChurnLimit` at weight 1, and from PQ weighs the exit churn 1, since a freed core seat refills, funded by the effective balance that left (b46f3d41e).

### Choices and spec questions

- The walk to the ancestor starts at `⟨head, .pending⟩`, which gives the same root as `get_ancestor(store, get_head(store), slot)`.
- `processSlots` in `getSlotCommittee` uses `SignatureChecks.bls`, the real verifiers, as `getPulledUpHeadState` does.
- `min` of an empty core (`CORE_SIZE = 0`) is `AccessorError.emptyCore`.
- **Gossip committee state.** From PQ, as the pin says, the committees come from the head state processed to the target epoch (r693). a5f9 rejected keeping #5294 there: sibling branches with different target committees, or a vote for a long-skipped ancestor, give different committees in the two states. Forks before PQ keep #5294.
  fradamt kept the pin ("Yes", r730), so the PQ rule stays the head state.
  - **The remaining difference from EthLib master.** EthLib master's #5294 rule reads the voted block's state, advanced to the target epoch. The committees of a target epoch `e` come from its seed and its attesting set, which are fixed at the end of epoch `e − 2`. So the two rules agree whenever the head and the voted block share their history through the end of `e − 2`. They can disagree only on a vote for a branch that split from the head's chain by the end of epoch `e − 2`.
  - **consensus-specs master** reads the unadvanced head state. consensus-specs#5884 shows that this is broken.
  - **Pending proposals.** nflaig/consensus-specs#27 and #28 propose the voted-block rule. If it lands upstream, the pin and this mirror follow it.
- **Leak test in `update_core`.** `isInInactivityLeak` lives in `Transition.EpochRewards`, which imports `AttestingSets`, so `updateCore` cannot call it. `inInactivityLeak` in `AttestingSets` repeats the same test with an accessor error, at the same point of `update_core`. `inInactivityLeak_eq_ok_iff` (`Proofs.Transition.EpochRewards`) proves that `inInactivityLeak state = .ok leak ↔ isInInactivityLeak state = .ok leak`: the two agree whenever either succeeds, so they also fail together.
- **Epoch arithmetic in `get_fork_choice_indices`.** `Epoch` is a `uint64`, so `epoch + 1` is range-checked. `getForkChoiceIndices` computes the successor once with `addChecked`, before the comparison, then compares it with the store epoch and reuses it as `next_epoch` (r693). As in the old tally, a set member outside the registry is dropped from `forkChoiceBalances`, where the spec's `state.validators[index]` raises.
- **Dead PQ branches.** Since 7f27e3d9f no PQ path of the executable spec reaches the PQ branches of `attestsIn` and `committeeWeightOf`: fast confirmation filters by `getForkChoiceIndices` from PQ. They stay because five fast-confirmation proof modules (Basic, Indicators, MarginDrift, SourceWindowMargin, HistoricalTransport) still state their PQ lemmas through them. Removing them now would change definitions that lane D is porting. They go when lane D moves those proofs to the voter set; their doc comments say so.

### Open mirror gaps

Committees supporter membership at PQ: open, needs ancestor-shuffle agreement (owner R4).

Beacon API rewards at PQ (owner R4): unscaled flags stay below 2^58 in magnitude. A scaled component is at most floor((2^64−1)/K), where K is the previous orbit size. K ≥ 64 preserves the raw bound; K ≥ 2 fits Int64. Full participants pay no inactivity penalty and earn ideal flags outside the orbit or when its candidate count equals K. On a state reached by a run from before PQ, with `ORBIT_SIZE ≥ 2`, the answer never has `rewardOutOfRange`, singleton orbits included (`attestationRewardsResponse_ne_rewardOutOfRange_of_run`). `computeAttestingSet` stores C as the length of the candidate pool and draws K = min(`ORBIT_SIZE`, C), and the registry bounds the pool, so a reachable singleton has C = 1. At C = K each scaling step returns its input and the raw bound holds. `Run.orbitSizes` carries the draw sizes through every ring write and the upgrade into PQ. **Open:** a custom `ORBIT_SIZE = 1`, where every orbit is a singleton for any C. `ApiOrbitControl.singleton_orbit_range_error` is a constructed state with K = 1 and a stored count of 2^44, not one a run reaches: it turns a 568204 Gwei target penalty into 9995950479181348864 Gwei.

Included target votes at PQ (owner R4): from Gloas a block keeps each target flag at any position (`processBlock_participationKept_of_gloas`, `TargetFlagAt.of_processBlock_of_gloas`), since the operations of such a block deposit no validator and the lists of flags keep every entry. The votes kept along a run take a position as `.glamsterdam ≤ fork ∨ position < registry size`. Before Gloas an active index is inside the registry by `AttestingSetsInRange.of_lt`, so `includedVotes_votingSource_ge`, `processJustificationAndFinalization_justifies`, `advanceSlot_justifies` and `exists_epochContinuation` carry no range premise. A flag past the registry does not survive a deposit before Gloas, when the list of flags is longer than the registry, so no position-free form holds there. Cross-family review pending (r890).

`weight_add_weight_add_stake_le_withBoost` and `weight_add_weight_le_withBoost` are WIP before PQ (owner R4). Their PQ range bound needs the vote window derived from runs; the discount needs R2's ancestor-shuffle committee lemma.

**Covered at PQ (r904, r915, r973):** `DirectSafety.Apriori.Issuance`. From PQ `replayRewards` replays `scaleOrbitDeltas` of each flag's deltas: an orbit validator's entry becomes `delta * C / K`, for `C = orbitCandidateCount` (the non-core candidates of the previous epoch) and `K = |orbit|` of that epoch's set. The inactivity deltas are not scaled. The five statements:
  - `replayRewards_passes` and `replayRewards_credit_sum` are false as stated at PQ, since they equate the replay with the unscaled `getFlagIndexDeltas`. They keep `before : fork < .pq`. Their every-fork forms replay the scaled flags: `replayRewards_passes_orbit`, over `OrbitScaled` of each flag's raw deltas (`scaleOrbitDeltas` from PQ, the raw deltas before), and `replayRewards_credit_sum_orbit`, the sum of `orbitScaleAt` of each raw reward.
  - `replayRewards_credits_le` and `passPenalties_le` keep `before`, and their original inequalities at PQ are undecided and unread. Sufficient PQ bounds charge each orbit key only its uplift `x * C / K - x ≤ x * (C - K) / K` over the raw entry `x`, which is zero when `C ≤ K` (cross-family review pending):
    - `passPenalties_le_pq` adds `(C - K) * ((W_s + W_t) * BRF * E_orbit / (64 * isqrt T)) / K`, where `E_orbit` is the eligible stake of the keys of `S` in the orbit. The inactivity term is unscaled.
    - `replayRewards_credits_le_pq` (r659 route) adds `(T / INC * 64) * (C - K) * (r_0 + r_1 + r_2)`, where `r_flag` bounds the raw flag rewards of the previous orbit's members only; `replayRewards_credits_le_pq_of_registry` takes a bound over the whole registry. Both PQ bounds read Altair from PQ.
  - `replayRewards_penalty_scalar_cases` holds at every fork and takes no `before`: the scaling keeps a zero penalty zero (`orbitScaleAt_zero`).
  - **Mainnet factor.** `K = min(ORBIT_SIZE, C) = min(2048, C)`, and `C` is the count of active, unslashed validators outside the core of `CORE_SIZE = 6144`. With `A` such validators and a full core, `C = A - 6144` and `C / K = (A - 6144) / 2048` once `A ≥ 8192`. At about 1.06 million 32 ETH validators (34M ETH), `C / K ≈ 516`. In the scenario where every stake sits at 2048 ETH, about 16,600 validators give `C ≈ 10,458` and `C / K ≈ 5.106`. At the PQ maximum `MAX_EFFECTIVE_BALANCE_PQ = 8192` ETH, 34M ETH is about 4,150 validators, fewer than a full core of 6,144, so the full-core formula `C = A - 6144` does not apply. No protocol fact bounds `C` at this pin, so the uplift terms keep the factor on the orbit's own stake or rewards only.
  In the 34M ETH scenario with 1,062,500 active 32 ETH validators, `C = 1,056,356` and `K = 2048`.
  The active attesting set weighs 262,144 ETH, while the base reward reads 34M ETH.
  Full flags outside a leak give a credit ceiling of 10,751,930,820 Gwei (10.75 ETH), including 9,877,811,652 Gwei of uplift.
  Separately, one eligible orbit key missing all flags at inactivity score zero costs at most 3,580,159 Gwei, including 3,573,218 Gwei of uplift.
  These are sufficient bounds, not replayed states (r973).
  They are arithmetic instances of `passPenalties_le_pq` and `replayRewards_credits_le_pq`, not machine-checked full states.
  The other Apriori callers (Ceiling, Penalties, Producers, Band, Keys) read branches that end before Gloas and keep the `before` forms. Issuance elaborates on pq-ring 4d876cf00 (r947). Its readers Ceiling, Penalties, Producers and Band are unbuilt there, behind `DirectSafety.IntervalBounds` :2114/:2165; Penalties, Producers and Band also sit behind `Apriori.Contracts.Ledger`. Cross-family review pending (r890).

**OPEN PQ coverage gap (r914, owner lane D), Apriori readers and Reserved.** Each statement below took a pre-PQ premise on the apriori-reserved head; the sub-lists give the status of each. Every reader is on the pre-Gloas Apriori branch and discharges the premise from `_ < .glamsterdam`, so no result is lost today. The items kept or open below are gaps, not accepted cuts. Cross-family review pending (r890). **Elaborated** (r940, r973): every Apriori module below elaborates under an unstubbed `lake build --wfail` at lane D's c1105df56.
  - False as stated at PQ, rerouted or cut (lead's scoping on pq-orbit-swarm task 122):
    - `Contracts.FirstDrop.effectiveAt_le_withdrawalMax` (`early : x.fork < .pq`): from PQ a stored compounding cap can sit below the effective balance; only `capBoundAt` bounds it. Route: its readers (FirstDrop, LeakFloor, BalanceBounds and PreviousEpochRise) read `capBoundAt` instead. Open, and owned by pq-orbit-swarm task 337 (integrator's ruling on task 122): these readers are outside the files of task 122.
    - `Contracts.FirstDrop.step_decrease_of_regime` (`early : n.fork < .pq`): **cut.** The merge at the PQ upgrade moves effective balances, so `effectiveAt_upgradeToPq_of_ok` was false and is removed.
    - `Assembly.upgradeBalanceReplay_electra_nil` (`ok`, `beforePq : v.fork < .pq`): **cut.** The Hegota upgrade records the merge crossing.
  - Dropped, or proved in a PQ form (task 122). The statements of the public readers do not change:
    - Penalties' private `penaltyCohort_cohort`, `unslashed_le_cohort` and `electra_slashing`: `before : x.fork < .pq` → `sets : AttestingSetsWellFormed x.state`. The proofs read the current indices through `sets.inRange` and `sets.nodup`, and a current member is active by `sets.active` (`isActiveValidator_of_isAttestingAtFork`). The readers, all before Gloas, pass `AttestingSetsWellFormed.of_lt`; on runs `Run.attestingSetsWellFormed` gives `sets` under the seed-lookahead fit.
    - Ceiling's private `replayRewards_unscaled_credits_zero`: `before : fork < .pq` is dropped. It reads `replayRewards_credit_sum_orbit` in place of `replayRewards_credit_sum`. From PQ each flag credit is `orbitScaleAt` of the raw entry, and `orbitScaleAt_zero` keeps a zero entry zero. From Altair the base reward is the same at every fork, so an overflowing reward factor still leaves every raw entry zero.
    - PinDriftBound/Keys' private `effective_update_at`: the unused `_early : f < .pq` is dropped, since the update applies `withdrawalMaxEffectiveBalance preset f` at every fork. Its private readers `effective_floor_update` and `effective_ceiling_update` drop the `early` that only fed it.
    - `Contracts.Producers.ceiling_unit_of_guard`, `floor_le_ceiling` and PinDriftBound `first_floor_of_guard` keep `before`. Their PQ forms `ceiling_unit_of_guard_of_lookahead`, `floor_le_ceiling_of_lookahead` and `first_floor_of_guard_of_lookahead` take the seed-lookahead fit and `keys : NoLegacyKeyCollision shared` in place of `before`, and the private `reference_le_ceiling_initial` takes `sets` at every fork.
    - PinDriftBound `processPendingDeposits_exited_balance` holds at every fork. It reads `processPendingDeposits_postponed`: a deposit to the key is postponed, and the PQ arms of `applyPendingDeposit` leave existing balances alone.
  - Kept, false or undecided at PQ (task 122):
    - PinDriftBound/Keys' private `withdrawalMax_le` (`ef : f < .pq`, `eg : g < .pq`) is false at PQ. Kernel check (`decide`, outside the tree, mainnet, where `CapOrder.mainnet` holds): two compounding keys whose credentials store 8,192 ETH and 2,048 ETH have the caps 8,192 ETH and 2,048 ETH at `.pq`, so with `f = g = .pq` the first cap exceeds the second, although `frozen` holds. At `.hegota` both caps are 2,048 ETH. The public reader that inherits the premise is `Run.consolidation_credits_le_X_targets` (PinDriftBound/Keys, through the private `old_entry_bound`). `capBoundAt` alone does not repair it: on the 2,048 ETH key it is still 2,048 ETH. The reader needs the later cap at most the earlier one, and `Run.validatorCap_mono` proves the other direction. Route: a no-increase result for the assigned source at the same index, such as preserved cap bytes (bytes 1 and 2 of the credentials) for two PQ compounding records, with a separate case for the upgrade crossing; or an earlier budget that covers a raised cap.
    - PinDriftBound/Keys' private `ExitFarFrom.of_apply` and `ExitFarFrom.of_deposits` (`before : f < .pq`) are false at PQ. From PQ a deposit to a new key whose key field is legacy, with withdrawal credentials other than BLS (0x00), such as execution (0x01) or compounding (0x02) ones, appends a validator without a signature check and then exits it at the current epoch, with the withdrawable epoch at the exit plus the withdrawal delay (`applyPendingDeposit`). One ready deposit within the churn takes that branch of the pending deposits; with `n` the input registry size, the appended position has an assigned exit. From Heze a new key with BLS (0x00) credentials leaves the state unchanged. Kernel check (`decide`, outside the tree): a key field whose first byte is `0x80` is legacy, and the all-zero one is not; the exit itself is traced through the definitions. The public readers that inherit the premise are `ExitFarFrom.of_epoch` and `ExitFarFrom.of_chainStep` (PinDriftBound/Keys). `Run.exitReserveWithin_le_tight` (ExitReserveBound) already covers PQ: it reads `of_chainStep` only before PQ and proves its private `AppendedExits` from PQ. Route: for readers that need only an exit bound, reuse that disjunction, an exit far in the future or at most the bound epoch.
    - `Reserved.deposit_prefix_facts` (`early : fork < .pq`): its per-stage induction fails at PQ under its own premise, without the pins of a run. Validator-level separator, not a checked six-stage `EpochTrace`: take an unslashed validator with activation `FAR_FUTURE_EPOCH`, eligibility epoch 5, exit 10 (not `PQ_FORK_EPOCH`) and withdrawable epoch 10, at current epoch 15 with the finalized epoch at least 5. It meets the premise as a `PqUnqueuedExit`. Traced through `updateRegistryEntryElectra` and `isEligibleForActivation`: it skips the queue entry and the ejection, and the registry stage writes activation 20 without reading its exit. Kernel check (`decide`, outside the tree, mainnet config) on the record with activation 20: it is neither delayed nor a `PqUnqueuedExit`. The separator shows that the premise is too weak, not a PQ behaviour: a legacy deposit sets the withdrawable epoch to the exit plus the withdrawal delay, so no run reaches it that way. On runs the private pins `Activated` and `ExitGap` of ActivationExitOrder rule it out. The public readers that inherit the premise are `reservedReplay_epochPrefixDeposits_facts` and `reservedReplay_epochNext` (Reserved/Epoch). Route: a per-stage PQ form that keeps the fork-epoch exception and reads the reached-state `Pin` on exits before activation, with `UpgradeDelayFits` as a run delay reader takes; a bare delay bound on every validator with no activation is stronger than the stated exception. It is proved in ActivationExitOrder, outside the files of task 122.
    - `Contracts.Producers.epoch_penalty_envelope` (`before : fork < .pq`) is undecided at PQ; no PQ counterexample to the full envelope is known. Its PQ bound `passPenalties_le_pq` differs in two ways: the source and target flags weigh 15 + 26 = 41 from PQ, not the 40 of the envelope's 40 + 72 split, and it adds the orbit uplift `(C - K) * (...) / K`, which `epochPenalty` does not charge. It also needs well-formed sets, a successful read of the previous attesting set and the base-reward total; comparing that total with the active total uses active-set soundness. The public readers that inherit the premise are Penalties' `pre_run_penalties_upto`, `floor_all_runs_electra` and `issuance_electra`. Route: an envelope with the 41-weight term and the uplift, or an explicit scale-adjusted allowance, naming where the read and the well-formed sets come from (`OrbitScaleFitAt` bounds the multiplier on a successful read, but supplies neither the read nor the extra debits); or a proof that the old budget has slack for the actual PQ debits.
    - Open, outside the files of task 122: `Branch.activeEffective_le_funded` and `previousStake_le_start` (`before : x.fork < .pq`), owned by pq-orbit-swarm task 337, whose route is `sets : AttestingSetsWellFormed x.state` as for Penalties above, and IntervalBounds' private `intervalLoss_reference_indices` and `intervalLoss_sum_bound` (owner L6). FirstDrop's private `effectiveAt_upgradeNext_of_electra`, `effectiveAt_processUpgrades_of_electra` and `capped_epoch_replay_middle` follow their public readers above.
  - Not cuts:
    - `Run.exitsFall`, `Stop.selected_prefix_exit_gt`, `prefix_exit_gt_of_endpoint` and `retained_local_replay` take `eligible : ∀ heze, x.fork < .pq → RegisteredValidatorsEligible`. This is the Heze-window eligibility, vacuous from PQ and discharged on runs by `Run.registeredEligible` (form 7575622767).
    - `Contracts.Ledger.initial_active_exit_cutoff` and `Stop.inactive_charge_cutoff` take the same Heze-window premise, as `registered : ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze` (r950), for `Run.registryLifecycleTo`. Without it the merge at the PQ upgrade would raise an already-exited source's exit to the upgrade epoch (r942). Runs discharge it with `Run.registeredEligible genesis`. Ledger's `initial_active_sum_le`, `initial_active_slack_le` and `initial_unslashed_debit_le` take `AttestingSetsInRange`, which is vacuous before PQ and holds on runs. Ledger elaborates at c1105df56 (r940).
    - `totalActive_exists` takes `inRange` and `held`, `total_same_epoch` takes `inRange` in place of an unused `RegistryIndexable`, `producer_le_cohort` takes `AttestingSetsNodup` in place of the attester records, and `initialOwnership_exists` and `reservedFrame_initial` take `AttestingSetsActive`. Each is vacuous before PQ (`.of_lt`) and holds on runs from genesis (`Run.attestingSetsInRange`, `Run.attestingSetHeld_current`, `Run.attestingSetsWellFormed`).
    - `slashing_step_count_le` takes `caps : CapOrder` in place of `compounding`; this does not depend on the fork.
    - `Contracts.Cohorts.NewCohortCuts.exists` takes the same Heze-window `registered` for Ledger's `initial_active_exit_cutoff`; its callers discharge it with `Run.registeredEligible genesis`. `NewCohortCuts.slack_penalty_bounds` takes `inRange : AttestingSetsInRange x.state`, vacuous before PQ and discharged from genesis.
  - `Reserved.pendingRaise_kept` is removed: the ring's `passPendingConsolidations` no longer raises a frozen effective balance, so the lemma has no subject and no reader.
  - Listed elsewhere: Issuance (r904, owner R4c), `CachedAbsenceProducer` (below) and the five (α) switch lemmas (r909).

**OPEN PQ coverage gap (r904), Apriori Common.** `Contracts.Producers.CachedAbsenceProducer` takes `a.fork < .pq` and `b.fork < .pq`, so that its only reader, `composition_conditional_of_call_ledger`, keeps building; each is discharged from the headline's `_ < .glamsterdam`. This is a gap, not an accepted cut. From PQ the clash reads each recent key as active at the call, and the active indices are attesting-set members, which are active only under `AttestingSetsActive`. **PQ form coded, pending review:** `cachedAbsence_of_lookahead` states the absence at every fork under the seed-lookahead fit, which `Run.attestingSetsWellFormed` turns into `AttestingSetsActive`, as `ceiling_unit_of_guard_of_lookahead` does. Common and Producers elaborate at c1105df56 (r940). Cross-family review pending (r890).

**Reserve frame across the PQ re-switch: closed by spec d1489dc92 (r963).**
A switch request from a compounding validator no longer raises its cap with no new tokens held.
`Reserved.endpointCover_switch`, `endpointCover_processConsolidationRequest`, `Common.reservedReplay_consolidationRequest`, `SlotReplay.reserveCut_switch` and `reservedReplay_switchToCompounding` no longer take `early : fork < .pq`, and `switchToCompoundingValidator_lookup` no longer has option (a)'s PQ disjunct; all of them elaborate.
The `coverCap` route is no longer needed.

Gaps (a) and (b) are **open, owner R5** (r693).

- (d) **Closed by b46f3d41e (r712).** At 7d9ddc33e a seat freed by an exit or a slashing admitted, at no charge, an entrant of up to `MAX_EFFECTIVE_BALANCE_PQ`, which the weak subjectivity period does not count. Since b46f3d41e every entrant is charged to the entry budget, which gains the effective balance that left; `admitEntrants_budget` and `updateCore_budget` give the per-update trace and budget; the window bound is R4's (r716). The safety theorem still assumes its window drift bound.

- (a) The PQ attestation has no Beacon API event: `objectEventOf` returns none for `GossipMessage.singleAttestationPq`, since `ObjectEvent.singleAttestation` carries the BLS `SingleAttestation`.
- (b) The Beacon API submit path is still BLS at PQ: `PoolRequest.singleAttestations` decodes the BLS `SingleAttestation` and publishes it as the legacy `.singleAttestation` (BeaconApi/Submit:214). Until (b) is done, gossip validation rejects that message at PQ (r695), so the submit path fails cleanly and never verifies the wrong scheme. It is fixed when the API layer is in scope.
- (c) Closed: `Proofs.Gossip.Attestation` proves `validateSingleAttestationPq` in the shape of the gossip lemmas before PQ. `_eq` gives the chain of checks of p2p-interface.md:548–604 once the inputs are computed (head state at the target epoch, subnet, clock, committee, signing root, XMSS check, ancestry). `_eq_accept` holds exactly when every check passes. `_ignored` covers the five ignore cases. One is a target two epochs before the head state's (20877fe42); the last is any ignore from `voteOutcome`: the finalized checkpoint is not an ancestor, or, for a vote that sees the payload, its envelope is unverified or its payload optimistic. `_of_seen` gives the ignore when the seen keys already hold the attestation's key; `_recordAttestation` is that result after the caller inserts the key, which validation itself does not do. `_of_index` gives the reject for a data index above 1. `_of_old_target` gives the ignore for a target two epochs before the head state's from the checks up to the age guard alone, with no committee, subnet, signature or ancestry premise and no processed state (r707). The `_eq` family assumes that the later committee read succeeds, which the spec's own H−2 control (test_gossip_beacon_attestation.py:95–123) does not provide. As before PQ, no lemma characterizes rejection beyond these. Among `.ok` results, one that is neither accept nor ignore is a reject. Outside the premises that the helper reads succeed, validation can also return `.error`.

### Proofs that the ring breaks

`lake build Proofs` at the head of this mirror stops in 368 proof modules. Eleven fail on their own; the other 357 import one of them and are not checked. Of the 368, 119 name a removed object, such as `AttesterRecord`, `hasSeat` or `processSeatUpdates`.

Five modules fail in elaboration, each at its first error:

- `Consensus.Proofs.Accessors` :50, the attester record lemmas (`getAttesterRecord?` is gone).
- `Consensus.Proofs.Containers.Misc` :41, the `LawfulSszType AttesterRecord` instance.
- `Consensus.Proofs.ForkChoice.AttestationScores` :296, `unslashedActiveBalances` now raises (`Except`).
  Ported in `work/caspar/pq-ring-port-fc-gossip` (r616). `getAttestationScore_eq_fold` binds the read first, and a failed read is the score's `.accessor` error, as `tallyVotes` gives.
  `getAttestationScore_checked`, `_eq_of_checked` and `_toNat_eq_sum` take `balancesOk : unslashedActiveBalances state = .ok balances` and state the old body over `balances`.
  The new `unslashedActiveBalances_ok_of_getAttestationScore` gives `balancesOk` from a computed score, so a reader with a score carries no open premise.
- `Consensus.Proofs.Gossip.Message` :92, the gossip committee count is now the checked form, one more bind.
  Ported in the same branch, proof-only; `record_of_accept` keeps its statement.
- `Consensus.Proofs.Transition.FfgStake` :132, `getTotalActiveBalance_exists` gains `inRange : AttestingSetsInRange state` and `held : AttestingSetHeld state (getCurrentEpoch state)` (r637).
  From PQ the active indices are the attesting set's members, and `getTotalBalance` raises at a member outside the registry, so the existence claim needs both; `AttestingSetHeld` alone says only that the set is returned.
  `getTotalActiveBalance_exists_of_lt` keeps the old statement before PQ. Its reader `Ghost.computeProposerScore_exists` holds before PQ, where it discharges them. On runs, inRange comes from `Run.attestingSetsWellFormed`, and the current-epoch held from `Run.attestingSetHeld_current` (the library port of R3's `RingHolds`).
- `Consensus.Proofs.Transition.UpgradePq` :26, `pqSignerIndices` is gone.

These transition laws change statement at PQ (R3, r728–r731, `work/fradamt/pq-ring-r718`; R2, r738):

- `Transition.AttestingKept`: the records traversal goes, since the ring removes the records. The old `processEpoch_attesting` kept who attests at every epoch from `c - 1` to the fixed epoch. **It is false at `c - 1`:** the update writes `w = c + MIN_SEED_LOOKAHEAD + 1 = c + 2` into slot `(c + 2) % 3 = (c - 1) % 3`. So after any successful PQ epoch with `c ≥ 1` and `fork ≤ c - 1`, the read of `c - 1` fails with `attestingSetNotHeld (c - 1) (c + 2)`, where before it returned the set.
  `processEpoch_getAttestingSet_exact` states the reads after the epoch exactly. Outside the slot of `w`, the read is unchanged. In that slot, `w` reads the set written, and every other epoch fails with `attestingSetNotHeld e w`. `processEpoch_attesting_window` keeps who attests at `c` and `c + 1`. Readers of the previous epoch read it before the update, as `process_rewards_and_penalties` does.
- `Transition.RunKept` (r738): **the window of a run shrinks by one epoch, from `end ≤ e + 2` to `end ≤ e + 1`.** A run that starts at `c₀ = e` and ends at `e + 2` crosses a second epoch transition, at `e + 1`. That transition writes the set of `e + 3` into the slot of `e`.
  So the read of `e` fails with `attestingSetNotHeld e (e + 3)`, where before it returned the set. The exact premise is `RingApart state after e`: no epoch transition of the run writes the slot of `e`. The r760 change also accepted an epoch before the fork epoch, which `get_attesting_set` then answered without the ring.
  Since 48c8fb1c7 (b9c6b9238) every epoch reads the ring, so that case is dropped. On both presets, `RingApart.of_window` establishes `RingApart` from `e ≤ c₀ + 1` and `end ≤ e + 1`. `RecordsHeld` and the `records` field are gone, and the public readers change only in this PQ premise.
- **Fork choice readers of RunKept (r756, accepted provisionally in r788):**
  - **`active_or_newlyActive_of_voteOrigin` widens what PQ fast confirmation must account for.** From PQ the orbit is redrawn each epoch, so a validator that votes in the target epoch need not be in the attesting set of the epoch before, even when it is not newly active. The old third case, "its attester record starts at the target", has no ring analogue. The new third case is "it joined the attesting set at the target": `∃ _ : .pq ≤ fork, validator ∈ getActiveValidatorIndices targetState target ∧ validator ∉ getActiveValidatorIndices targetState previous`. Each orbit redraw can put such voters in that case, so it is no longer a rare activation edge. `HistoricalTransport` (:566), and so PQ fast confirmation, must count them as votes from validators that were not in the window of the previous epoch. The head bound becomes `head ≤ previous + 1`.
  - `committeesKept_of_voteOrigin`: the head bound narrows from `e + 2` to `e + 1`, the RunKept window. `HistoricalTransport` :480 discharges it from `horizon : epoch ≤ parent + 2` and the vote not being before the parent, so it used the extra epoch. On the ring a head state two epochs after `e` no longer holds the set of `e` (RingHolds), so its own committee read of the vote's slot gives `head ≤ e + 1`. **Closed: moot from PQ.** The narrowed bound is the premise `headRecent`, which applies only from PQ, and no fast-confirmation reader has to discharge it. On the PQ branch `HistoricalTransport` :775 reads `committeesKept_of_slotShufflingSource_of_voteOrigin`, which compares the target state with the shuffling source of the vote's slot and takes no bound on the head state. It calls `committeesKept_of_voteOrigin` only before PQ (:782), where `headRecent` says nothing. `SourceWindowMargin` (:685, :692), `Committees` (:134, :143) and `SiblingCap` (:280, :290) split the same way, and `TargetCount` :421 calls it under `early : fork < .pq`. The one caller from PQ is the shuffling-source lemma itself (`CommitteeAgreement` :682), which supplies `headRecent` for a source state no later than the vote's epoch.
  - `Store.Reachable.recordsHeld_of_blockState` and `Store.ForwardReachableWith.recordsHeld_of_checkpointState` retire with `RecordsHeld`. Their nine readers drop the call: `HeadTotality`, `JustifiedVotes`, `HistoricalTransport`, `IncludedVotes`, `ReceiverExits`, `HistoricalCoverage`, `RootViability`, `SourceWindowMargin` and `TargetCount`.
  - `FastConfirmation.IncludedVotes` (r868, r871): `includedVotes_votingSource_ge` asks voter activity at the target epoch only in block states above the seed that are in the seed's epoch (`getCurrentEpoch Ps = getCurrentEpoch seedState →`), which strengthens the theorem; its proof reads the premise nowhere else. The pulled-up state `W` and `Ps` are then in one epoch, so `RingApart Ps W` holds with no epoch transition between them, and the retired `recordsHeld_of_blockState` call is gone. The broad premise, over every state above the seed, is not provable at PQ: L6's control, checked by `decide` on an arbitrary state, not shown reachable, takes a PQ signer active at epoch 12, replaced at 11 with handover at 17 and refilled at 18 with activation 23, after which `isActiveValidatorAtFork .pq v 12 = false`.
  - **The `creditBound` band (r887, r935, r941).** `Preset.creditBound` takes an additional `fork` argument: callers use `preset.creditBound fork budget leavers`.
    Before PQ the flags of changed validators weigh 54 in total and there is no orbit uplift.
    At PQ the flags weigh 56, and the per-block bound is `preset.creditBound .pq budget leavers + orbitUpliftCredit`.
    The uplift uses the larger of the two recent orbit uplifts at each changed position, counted once for each epoch whose flags change.
    The proposer gets at most 56/448 of that sum, rounded down.
    The run theorems use a per-block ceiling `uplift` on this term without an orbit-scaling premise.
    With `OrbitScaleFitAt` for both recent epochs, the `_of_fit` corollaries instead use `max 1 scale * preset.creditBound .pq budget leavers`.
    At a mainnet budget of `2^57` Gwei and zero leaver stake, the base credit bound is 5,857,072,447 Gwei before PQ and 6,074,001,057 Gwei at PQ.
  - `RingWindow preset` (`ForkChoice.CommitteeAgreement`, r840/r843) is `MIN_SEED_LOOKAHEAD = 1 ∧ ATTESTING_SET_EPOCHS = 3`, with `RingWindow.mainnet` and `.minimal`. `Execution.exists_sent_of_votesBelow` takes it, and a PQ-guarded `AttestingSetsInRange anchorState`, in place of `sound`. `HistoricalSigners.justifiedSigned_at` and `justifiedHonestlySigned` take `window : .pq ≤ fork → RingWindow preset`. ConfirmedCallStep and PinJustified discharge it by contradiction, since they run before PQ. HistoricalCoverage is generic over the fork, so it threads the guard as `ringWindow` through `honestHeadsCover_of_byzantine_bound`, `honestHeadsCover_of_checked_call` and `rootViable_of_checked_call`. None of these three has a caller outside the file.
  - `FastConfirmation.TargetCount` (r840–r853): `TargetCountBounds` names the read of the unslashed active balances, now an `Except`: `∀ balances, unslashedActiveBalances state = .ok balances → …`, same meaning. Every reader takes its balances from `unslashedActiveBalances_ok_of_getTotalActiveBalance`, so none relies on a failed read. `getCurrentTargetScore_eq_stake` takes `AttestingSetsNodup` in place of `AttesterRecordsUnique`. **Closed (r863–r877):** `honestTargetVotes_of_byzantineStakeAtMost` replaces the interim `early : fork < .pq` guard with `pqInputs : .pq ≤ fork → checks = .bls ∧ RingWindow preset ∧ AttestingSetsWellFormed anchorState ∧ MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD`, whose `checks` conjunct is the real signature checks (`SignatureChecks.bls`), and asks `StaleHeadVotersInWindow` only before PQ (`stale : fork < .pq → …`). `walk_inputs` takes only `.pq ≤ fork → RingWindow preset`: `StepCtx.bls` gives the checks, the ring window with `exitWindow` gives the lookahead, and `AttestingSetsWellFormed.of_run_of_lt` on the run from genesis gives the anchor's sets. `callInvariant_step` (ConfirmedCallStep) holds at every fork and passes the ring window of the step context, `ctx.ringWindow`. The PQ cases the guard supplied are now proved:
    - the committees the rule reads: `mem_window_of_target_pq` reads the vote's slot in its shuffling source (lane D's `SlotShufflingSource`, `mem_getCommitteesBetweenSlots_of_pq` and the new `exists_slotShufflingSource_of_getSlotCommittee`), which keeps the target state's committees (`committeesKept_of_slotShufflingSource`). From PQ this holds for every head, so `StaleHeadVotersInWindow` is asked only before PQ;
    - nodup and in-range of the pulled-up head state's sets: from `attestingSetsWellFormed_of_getPulledUpHeadState` on the anchor premise;
    - `ForkChoiceVotersCover`: the pulled-up state is in the store's current epoch (`getCurrentEpoch_getPulledUpHeadState`), so `ForkChoiceVotersCover.of_onTime` gives it;
    - `ForkChoiceVotersAttest` is no longer used. It remains unproved from PQ, since it asks a member of only the next epoch's set to attest now (r684). The proof only needs the counted equivocators to attest, and they are members of the committees the rule reads. Each such member attests in the pulled-up state, because the slot's shuffling source and the pulled-up state have the same active indices in the epoch (`activeIndices_of_slotShufflingSource`).
  - PQ committee agreement for the fork-choice rule (`committeesKept_of_slotShufflingSource`) is proved for stores that run the real signature checks, `checks = SignatureChecks.bls` (BLS before PQ, leanXMSS from PQ). The rule replays the shuffling source with those checks. Under other checks, such as `acceptAll`, pending-deposit processing can differ, so committee membership is not guaranteed to agree. A source-level mechanism, which is constructed and has not been checked as a run: a permissive checker admits an invalid key, and a second deposit to it changes the deposit churn. A later top-up then crosses an incumbent's effective balance, which changes the selected core index. Readers on the PQ path (TargetCount, Committees, SiblingCap) take the real signature checks on that path only; their pre-PQ statements keep generic `checks` (r863, r866).
  - Cross-branch committee agreement (`committeesKept_of_slotShufflingSource_of_voteOrigin`, r880, r882) holds for any `checks`, with no checkpoint-equality premise. The rule's shuffling source for a vote's slot, on the head's branch, keeps the vote's target state's committees of the vote's epoch e whenever the head and the voted node descend from a known block at most one epoch before e: the caps' own `near` bound. With `MIN_SEED_LOOKAHEAD = 1` the seed of e reads the mix of e − 2, and the transition out of e − 2 writes e's attesting set, so both are fixed in the common block's state. A source behind e is replayed with the real checks within the ring window, so the two replays are never compared, and the r866 narrowing does not reach Committees, SiblingCap or SourceWindowMargin through this lemma.
  - Committees and SiblingCap no longer take the interim `before : fork < .pq` (cross-family review pending, r889). From PQ they read each slot's shuffling source and use the cross-branch lemma; before PQ they read the head state as before, with generic `checks`. Both take `window : .pq ≤ fork → RingWindow preset`. `lt_two_mul_honest_supportersOf_of_partialRange` takes `ForkChoiceVotersCover` over the active members of the committees it reads.
    The two SiblingCap bounds (`weight_add_weight_add_stake_le_withBoost`, `weight_add_weight_le_withBoost`) take `ForkChoiceVotersCover` over the union of the two children's supporters, with the window and the `near` epoch bound.
    The r684 `ForkChoiceVotersAttest` premise is gone.
    `ForkChoiceVotersCover` is the r684 premise that `.of_lt` discharges before PQ, since from PQ the store weighs only committee members that are voters of fork choice. SiblingCap's `inside` asks, from PQ, voter membership instead of activity, the shape of `stake_le_computeCommitteeWeightBetweenSlots_of_reads`.
  - **Open (r894, r915):** from PQ the SiblingCap bounds take the epoch bound `near : .pq ≤ fork → epoch(currentSlot) ≤ epoch(parent.slot) + 1`; `near_of_partialRange` gives it from a count range without a whole epoch. Before PQ the count's own range gives it. Whether the bounds hold from PQ without `near` is unproven: neither a proof nor a counterexample is claimed. The cross-branch lemma reaches only votes at most one epoch after the parent, and from PQ the rule has no whole-epoch shortcut.
  - New: `Store.Reachable.attestingSetsWellFormed_of_blockState` and `_of_getPulledUpHeadState` (`ForkChoice.AttestingSetsHold`) give well formed attesting sets for every block state and pulled-up head state of a reachable store, from `AttestingSetsWellFormed anchorState` and `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD`. The anchor premise holds before PQ by `AttestingSetsWellFormed.of_lt`, and at or after the upgrade on any anchor that a run reaches from a state before PQ (`AttestingSetsWellFormed.of_run_of_lt`, through `upgradeToPq_attestingSetsWellFormed`). **It is not discharged** for an anchor at or after PQ given only as a state, such as a checkpoint-sync anchor supplied without a run witness: there it stays a premise, as `Invariant anchorState` is. `TargetCount` replaces `AttesterRecordsUnique` with the `nodup` field of this result.
- `Transition.Totality.FlagsAttesting` (Q-mono, r903; cross-family review pending): the attester records are gone.
  A flagged validator attests when it is in the attesting set of the flag's epoch (`isAttestingAtFork`), read over the registry entry at its position.
  - **`window : RingWindow preset` replaces the records premise.** `FlagsAttesting.of_advanceSlot` took `RecordsFollowActivation state pq`; `ChainStep.flagsAttesting`, `flagsAttesting_of_chainSteps` and `_of_chainSteps_of_lt_pq` took `Invariant`, read only for the records. All four now take `window`, which `RingWindow.mainnet` and `.minimal` discharge. At the end of epoch `c` the transition writes the slot of `c + 2`, which under the window is not the slot of `c`, so the set of the epoch that ends is kept (`processEpoch_getAttestingSet`). Without the window that write could replace it.
  - **`FlagsAttesting.flagsActive_at` gains `active : AttestingSetsActive state`.** Membership in a set implies activity only through that invariant; `indexable` stays.
  - `FlagsAttesting.of_upgradeToPq` and `FlagsAttesting.of_processBlock` keep their statements. A block keeps every set read (`setsKept_processBlock`), and an attestation flags only committee members of its target epoch.
  - The only reader is the `Proofs.lean` index.
- `FastConfirmation.HistoricalStatements` (r869–r878): the committee reads take `config`.
  - `NewlyActiveVotersInHeadWindow`: the PQ case "its attester record starts at the target" becomes "it joined the attesting set at the target": active at the target in the target state, and not active there at the epoch `previous` with `previous + 1 = target`, as in `active_or_newlyActive_of_voteOrigin`.
  - `LateMargin` gains the store and counts the voters of `store.forkChoiceBalances config state`, following L0's DutySupport move (r872). Before PQ that read is the unslashed active list, so the pre-PQ statement keeps its meaning.
  - `WindowMarginDriftNear` counts the voters of the receiver store's `forkChoiceBalances` in each state (r886 (A), below). Before PQ that read is the unslashed active list, so the pre-PQ statement keeps its meaning.
  - **Open, accepted (r878):** `ReceiverCommitteeWindowsRead`, from PQ the honest receivers' committee windows read (HistoricalCoverage, on R3's threading head). Route: PQ `processSlots`/`processEpoch` totality (r741/r818) on the shuffling sources, whose sets RingStore holds. The upgrade half of that totality is proved on runs (r741): `upgradeToPq_exists_ok_of_run_draws`, under the named premise `PqUpgradeDrawsEnd`.
  - r881 narrows `ReceiverCommitteeWindowsRead parentRoot parent call time` to up-to-date honest receivers at times from the call to `time`. The receiver's head must descend from the parent, its store epoch must be at most the parent's epoch plus two, and the window must be the one after the parent, `parent.slot + 1 .. current − 1`. The shorter window `.. block.slot − 1` follows by reading each slot of the long window. The read is used only in the near branch. Before PQ, `getCommitteesBetweenSlots_exists` gives it from the held head state. `StepCtx`/`callInvariant_*` quantify the narrowed read over parents and calls.
  - `honestHeadsCover_of_viableAt` reads the justified state's current core from its reachable ring window.
    The current active-stake ceiling bounds the proposer score, so coverage needs no next-epoch stake bound.
  - **Statement change (R4a, r925–r928):** `SourceWindowReserveWith` weighs each window's counted members, `store.countedMembers config source participants`, in place of its active members. Before PQ they are the active members, so the pre-PQ meaning is unchanged. It is a run assumption.
  - **Statement change and open premise (R4a, r928 (b)):** `WindowExitBoundWith` is the old full-epoch clause asked only before PQ, and from PQ a new clause. From PQ, the counted members of the window outside a prefix `[first, finish]` that holds a whole epoch weigh at most the reserve. From PQ no window takes the total-active-balance shortcut, so the receiver's covered window weighs its own counted members. **The PQ clause is an OPEN premise, not a weakening.** It is discharged by group 1's ReceiverExits; for an on-time receiver its tail can hold orbit members of the set of `e_s` redrawn into a later set.
- `FastConfirmation.HistoricalTransport` (r878–r886): ported to the ring; no interim `fork < .pq` cut remains.
  - **Model voters (r886 (A)).** The sibling bound and `ancestor_head_of_window_margin` count the model on the store's fork-choice voters (`forkVoters`, as PayloadGhost does) and the window on its counted members (`countedMembers`), whose stake the PQ maximum reads. The margin and drift weights count the receiver store's `forkChoiceBalances` voters. Before PQ every one of these is the old set (`forkVoters_of_lt`, `forkChoiceBalances_of_lt`), so the pre-PQ statements keep their meaning. **Statement change:** `ancestor_head_of_window_margin`'s margin weights, and `WindowMarginDriftNear`'s (HistoricalStatements), move from `unslashedActiveBalances`/`unslashedActiveList` to those voters; MarginDrift (lane E) and SourceWindowMargin (R4) produce them.
  - Window weights from PQ (r910, r916). **What the weight needs:** for a non-reversed window whose committees read, the balance source's `getForkChoiceIndices` and the total of the window's members among those indices: `Store.WindowTotalRead`. It is conditional on the committee read, not evidence of it; each consumer supplies that read separately. `Store.computeCommitteeWeightBetweenSlots_exists_of_read_with` asks exactly that, with the total active balance and the member reads gated to `fork < .pq`. A reversed window weighs zero before any read. **How it is discharged:** `Store.VoterTotalRead` (all voters and their total) is sufficient (`VoterTotalRead.windowTotalRead`, by the subset total), and `exists_of_read` keeps that form for its callers.
  - **Closed by leaf L5 (r886, r910, r916):** `receiver_fullMaximum_of_head_window_of_read` takes the receiver's own read, `WindowTotalRead` of its window in its cached justified state. `receiver_fullMaximum_of_head_window` derives that from the uniform `CheckpointVoterTotalsRead`, and `Execution.checkpointVoterTotalsRead` proves that from the run, the ring window and the stake ceiling ([entry](#checkpointvotertotalsread-is-proved-from-the-run)). The read is of the core of the current set, whose members are registry positions, and whose stake is at most the active stake.
  - `votersInHeadWindow_of_newlyActive` drops `sound` and takes `ringWindow`. From PQ the near branch reads the vote's slot in its shuffling source, whose committees are the target state's (`committeesKept_of_slotShufflingSource_of_voteOrigin`); the far branch's newly active voters go to `NewlyActiveVotersInHeadWindow` (r881 (3)).
  - `ActiveVotersInHeadWindow` (r895, r901, r916), the premise on the far branch's voters active in the head state at the epoch `P` before the target. **Closed for `.bls` callers:** `Execution.activeVotersInHeadWindow_of_bls` proves it, with its preset facts gated to PQ (`MIN_SEED_LOOKAHEAD + 2 < EPOCHS_PER_HISTORICAL_VECTOR`, positive epochs, `1 ≤ MAX_SEED_LOOKAHEAD`, `RingWindow`), and `ConfirmedCalls` discharges it from `StepCtx.bls`. **It stays a named premise for generic checks** in HistoricalTransport and HistoricalCoverage, whose statements hold for any `checks`.
    - The proof goes through the shuffling source of each slot of `P`. `Store.ForwardReachableWith.headCommittees_of_shufflingSource` shows that the source keeps the head state's committees of `P` and their count, when the head state is within one epoch of `P` on either side.
      - A source that is not behind runs to the head.
      - A source that is behind is either the head state processed forward, or the head's checkpoint block state processed to the start of `P`. In the second case the store's prefix agrees with the rule's because both run `processSlots config .bls`.
    - `Store.mem_getCommitteesBetweenSlots_of_active_of_sources` then puts each validator active in `P` into the window. It is the PQ form of `mem_getCommitteesBetweenSlots_of_active`.
    - No storedness of a checkpoint state is needed.
  - `active_at_slot_of_committeeWindow` takes `fork < .pq`: from PQ a window reads shuffling sources, not the head state. Its only readers are the pre-PQ registry-window branch.
- `FastConfirmation.SourceWindowMargin` (r893; cross-family review pending, r889): ported to the ring, with no interim `fork < .pq` cut, no checks premise and no checkpoint equality.
  - **Statement change (r893):** `source_surplus_or_historical_evidence_with`'s margin weights count the receiver store's `forkChoiceBalances` voters, exactly `WindowMarginDriftNear`'s `sourceWeight`. The `preGloas` corollary keeps its `unslashedActiveList` statement through `forkChoiceBalances_of_lt`. `honest_vote_of_caller_margin` drops its unused `sound`.
  - **Option 1 (r905, r925–r928): every set is the store's own counted members, with no item 4.** The caller's supporters, equivocators and adversary cover are counted members of its windows, and its maximum weighs them (`stake_le_computeCommitteeWeightBetweenSlots_of_reads`). The discount bound reads the counted members of the parent's window. `callerCounted` and `receiverCounted` are gone from both public theorems. From PQ every window weighs its counted members, with no whole-epoch shortcut.
  - Near the parent both stores read the same committees from the shared parent state.
    `RunKept.committees_agree` and `RingApart.of_window` preserve the shuffling inputs.
    On the same committee and source state, both stores count the same voters.
  - **PQ committee-read totality (r955):** `callerReads` is discharged. New module `FastConfirmation.WindowReads`:
    - `Store.getSlotCommittee_exists_of_source`: a slot reads in a shuffling source that holds its epoch's set, with well formed sets, a registry within the limit, and a fitting seed. This is `getBeaconCommittee_exists`, which holds at every fork.
    - `Store.Reachable.getCommitteesBetweenSlots_exists_of_pq`: a reachable store reads every window of a known head from the anchor's slot on. Each block state holds its ring window and well formed sets (RingStore, AttestingSetsHold), and `RingHolds.of_processSlots` and `AttestingSetsWellFormed.of_processSlots` carry both to a processed source.
    - **Statement change (r968):** `source_surplus_or_historical_evidence_with` takes `pqWindows` (the committee windows fit) and `callerAdvances` from PQ. `RingWindow.seedRoom` supplies the lookahead bound. The run from genesis supplies the anchor's ring and well-formed sets.
    - **Open, narrower:** `callerAdvances : ShufflingSourcesAdvance`, that each behind shuffling source processes to its epoch's start within the registry limit. Route: R1's `processEpoch_exists_ok_of_run` (8062e9aa8) through `processSlots_exists_ok`, given a store-level run bound: every held block state is a bounded run state. Of `PqRunInputs`, `fit` (R4c's √total route), `horizon`, `half`, `orbitRoom` and `PqEpochInputs` stay open. The same lemma discharges HistoricalTransport's `ReceiverCommitteeWindowsRead` and HistoricalCoverage's `windowsRead` to the receiver's `ShufflingSourcesAdvance` (R3 wires it).
  - The receiver's full maximum reads `CheckpointVoterTotalsRead` from `Execution.checkpointVoterTotalsRead` (leaf L5), so SourceWindowMargin no longer takes `voterTotals`.
  - **Same-source loss is zero.** `voterLossIn` compares identical voter lists.
    Both stores get those voters from `Store.forkChoiceBalances source`.
    The surplus still carries `2 * voterLossIn`, which vanishes for every window.
    This does not bound changes between distinct source states or committee turnover.
  - **Short-window capacity (r939).** `WindowWithin n first finish` counts both endpoints.
    A reversed window is empty.
    The committee union counts repeated members once and has at most `n * c` members.
    `AttestingSetsSized` supplies `c = 256` for a reachable mainnet PQ store.
    `voterLossIn_le_capacity` and its mainnet form still hold and are unused by the margin readers.
- `FastConfirmation.RootViability` (r871; **cross-family review pending**, r890). The flag-position change (371d1ad0f, r948) lets it drop the private `anchorRange` that a0f9b8766 added (r902, r949).
  - `active_eq_of_common_origin` reads activity through `RunKept.activeIndices` under `RingApart.of_window`: from PQ both states end at most one epoch after the origin's. 5a0e6ef33's two epochs would let the transition at `E + 1` overwrite E's ring slot.
  - **Statement change:** `rootInFilteredTree_of_checked` and `honestTargetVotes_signed_of_checked` take `ringWindow : .pq ≤ fork → RingWindow preset` (r871) and `windowsRead : CallerEpochWindowsRead time`. `honestTargetVotes_signed_of_checked` drops `sound`, which it no longer reads (r873).
  - **Statement change in HonestHeads:** `rootInFilteredTree_of_checked_or_evidence` and `honestTargetVotes_signed_of_checked_or_evidence` take `windowsRead : CallerEpochWindowsRead time` and pass it on with their `window`. They have no readers outside HonestHeads.
  - **HistoricalCoverage is migrated (r952, option (a)).** `rootViableAt_of_checked`, `rootViableAt_of_checked_or_evidence`, the private `viableAt_or_alternative_of_checked_call`, `honestHeadsCover_of_checked_call` and `rootViable_of_checked_call` take `ringWindow` and `callerWindows : CallerEpochWindowsRead time`. ConfirmedCalls' `StepCtx` carries `callerWindows` next to `ringWindow`, as do `callInvariant_step`, `callInvariant_of_run` and `confirmedRoot_covers`. FastConfirmationSafety (before Gloas) discharges it with `callerEpochWindowsRead_of_lt`. `CallerEpochWindowsRead.mono` lowers the horizon.
  - **Statement shape (r991a):** `Execution.callInvariant_of_run` and `Execution.confirmedRoot_covers` bind `{u : ValidatorIndex}` before `counts`, so the window counts and `caller : u ∈ J` refer to the same validator. This adds no premise.
  - **Proved from PQ on a narrowed form ([entry](#callerepochwindowsread-is-proved-for-windows-that-the-heads-chain-reaches)); the form with the anchor guard can fail:** `CallerEpochWindowsRead`. From PQ the caller's committee window of an epoch must read when the caller's current slot starts the next epoch (`addChecked epoch 1 = .ok next`, `computeStartSlotAtEpoch preset next = .ok boundary`), so the window is the whole epoch. It must hold every validator that the head state lists as active in that epoch. Without that tie it was false on ordinary states: for the epoch after the boundary's, the window is empty and the active set is not. The guard is the separator that r970 approves, in place of r967's bare `first ≤ last`. It excludes two kinds of window that the unguarded form admitted:
    - reversed windows (`last < first`), where R3's `CallerEpochWindowsRead.active_eq_nil_of_reversed` (work/fradamt/pq-ring-windowreads a41ecc84b, on the unguarded form) proves that the premise forces an empty active set;
    - partial windows, such as a boundary one slot after the epoch's start, which R3b showed still pass `first ≤ last` but read only part of the epoch.
    - With the guard, `last + 1 = first + SLOTS_PER_EPOCH`, so the window is the whole epoch. A one-slot window occurs only when an epoch has one slot.
    - Reading needs each slot's shuffling source processed with `.bls` to the epoch start, the totality gap of R3's `ReceiverCommitteeWindowsRead`. Coverage is proved by `Store.ForwardReachableWith.mem_getCommitteesBetweenSlots_of_active_of_pq` (`FastConfirmation/EpochWindowCoverage.lean`). It takes a store reached with `.bls` checks from an anchor state that holds its ring, `RingWindow` and a ring of mixes longer than the minimum lookahead plus two. Then a successful read of the whole window holds every validator that the head state lists as active in the epoch. `Execution.callerEpochWindowsRead_of_run` proves the read when the head descends from a block of the epoch.
    - Before PQ it is vacuous, and `duty_of_active` reads the window from the head state as before.
    - **Anchor guard (r1063).** The premise also takes `anchorBlock.slot ≤ first`, before `.pq ≤ fork`.
      At a PQ anchor after epoch zero, if the caller's head, head state and current-slot reads succeed at its initial boundary, the preceding epoch's window cannot read.
      There `getAncestor` throws, whether the anchor's parent is unknown or is the anchor itself.
      The kernel control (`anchor_getAncestor_error`, `anchor_window_read_fails`, standard axioms) proves that the anchor store's read of a window that ends below the anchor's slot fails.
      `duty_of_active` is the only reader that applies the premise, and it derives the guard. Its window is the epoch of a known origin block, which is at or after the anchor (`Store.Reachable.anchorSlot_le`). The anchor starts an epoch, so the private theorem gains the premise `anchorBoundary`.
      Its public callers already carry `anchorAtBoundary`; every other reader only passes the premise on.
  - The counted-supporter lemmas in `Sets` elaborate (r982). `ConfirmedCalls` elaborates with a separate receiver-exit theorem for each fork range (r984); the focused check at c2ee9f4e3 found no declaration issues in 220 declarations. That build did not reach `ConfirmedCallStep` because `PinDriftBound/Setting` failed.
- The `ForkChoice.FastConfirmation` import root is **unbuilt on pq-ring 9440c4579**: its `ConfirmedCallStep` import fails at :934.
- `FastConfirmation.MarginDrift` (r902 §4, r913, r917, r932; cross-family review pending, r890; **elaborated on pq-ring 8b4891b02**: focused, unstubbed `--wfail` green, r940): the drift is restated on fork-choice voters.
  - **Statement change:** the margin weights are `voterBalanceAt store state v`, the receiver store's `forkChoiceBalances` voters, as in `WindowMarginDriftNear`. Before PQ these are the unslashed active validators.
  - The window weight's rise is `windowRise store before after`. Before PQ it is the active balance at each position; from PQ it is that of the store's `getForkChoiceIndices` voters. `Store.computeCommitteeWeightBetweenSlots_le_add_windowRise` holds at every fork, and `windowRise_of_lt` gives the old `activeRise`.
  - **Statement change:** `RunDriftReserve`, `RunFallWithin` and `RunRiseWithin` quantify over the reading store. `RunDriftReserve` and `RunFallWithin` ask that the store read the later state's voters.
  - **Premise dropped (pq-orbit-swarm #147, from the #125 recheck):** `Execution.windowMarginDriftNear_of_runDriftReserve` no longer takes `voterReads`, which said that from PQ each honest store reads the voters of its justified state.
    - Old: `… (reserve : RunDriftReserve source shift) (voterReads : .pq ≤ fork → ∀ w ∈ J, ∀ k state, (e.world k).time ≤ last → ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint = .ok state → ∃ balances, Store.forkChoiceBalances state = .ok balances) : WindowMarginDriftNear … ∨ HonestCollision e last`.
    - New: the same statement without `voterReads`.
    - Why the premise is derivable: the proof already holds `scoreOk : computeProposerScore config state = .ok score` for the receiver's justified state. From PQ, `calculateCommitteeFraction` binds `getForkChoiceIndices state pq`, which is the read that `forkChoiceBalances` binds, so a successful score gives the read. Before PQ the read always succeeds (`forkChoiceBalances_exists_of_lt`). The private `forkChoiceBalances_exists_of_computeProposerScore` proves both cases. `ConfirmedCalls` no longer derives the read from the ring.
  - **New reserve:** from PQ, `calculateCommitteeFraction` totals the unslashed members of the current core. So the window rise does not bound the proposer score's rise. `runDriftReserve_of_within` takes `RunScoreRiseWithin source r` on `scoreStake`, the stake that the score totals. Before PQ `runScoreRiseWithin_of_lt` discharges it from the active rise, as before.
  - **The window rise from PQ (r913, r917, r932).** `windowRise` reads the raw `getForkChoiceIndices` (`readsVoterAt`). The rise is summed over the window's deduplicated member positions `W` (`windowRiseOn`, `WindowSet`), not the whole registry: `Store.computeCommitteeWeightBetweenSlots_le_add_windowRiseOn`. `runRiseWithin_of_pq` gives `RunRiseWithin source (arrive + stale + rise)`, each term a run reserve over `W`:
    - `RunArrivalsWithin`: positions the store counts in the reached state outside the source union `windowVoters source` pay their full later weight.
    - `RunVoterRiseWithin`: counted positions inside the union pay their rise over the source balance. Arrivals and within-union rises are disjoint, so no rise counts twice.
    - `RunStaleWithin`: the source stake on `W ∩ reachedRawVoters ∩ sourceUnion \ sourceRawVoters`, the positions a stale read of the source left out. It is zero when no position with a positive source balance meets its charged conditions (`MarginDrift.lean:1366–1369`), and when a stale core is unchanged.
    - **Cost (r928 item 1, r932).** `staleCharge source = orbitStakeAt source c + orbitStakeAt source (c + 1) + coreEntryNext source` is one sufficient discharge (`runStaleWithin_of_staleCharge`): the price of this sufficient bound, not an established honest-run drift, and there is no witness either way. With an identical source and reached state the true quantity is zero. The denominator is `T(c)`, the source's stake of its attesting set of `c` (`CORE_SIZE = 6144`, `ORBIT_SIZE = 2048`). Worst case of `staleCharge` at a uniform effective balance: the two full orbits weigh half of `T(c)`, before core entrants. Reference capacity of a window (r932; orbit only, uniform EB, full 8192-seat set, at 32 ETH or 8192 ETH alike): 3.125%, 25% and 25% of `T(c)` for 1, 8 and 32 slots, **if** `W`'s shuffle set is the source epoch's set. That alignment is not proved, so the reserve keeps the actual intersection; a window across an epoch boundary splits per epoch. This is capacity, not drift.
    - **OPEN (r939): the short-window discharge.** `shift` and `stale` are fixed before the quantifier over every readable window, so the short-window capacity cannot be used yet. A window-length parameter `n`, shared with R4a, threads through `WindowSet`, `RunStaleWithin`, `RunDriftReserve` and the bridge, and the universal form stays as its corollary.
    - **Tighter discharges (open, no owner):** bound `RunStaleWithin` by `min(orbit, window capacity)` per epoch once the alignment is proved, sharing a pure set containment with R4a's `voterLoss` (r932); R4a's run invariant `orbit EB ≤ min core EB` (r928 item 1) bounds each orbit by a third of its core's stake.
  - **Statement change (r917, r932):** `RunRiseWithin` asks that the store read the source's voters and sums over a window's member positions. `RunDriftReserve` is a pair: `3 · fall + score ≤ shift`, and, for every window set `W` and given that read, `3 · fall + windowRiseOn W + score ≤ shift`. The bridge reads the source through a nonempty window's source weight (`Store.getForkChoiceIndices_ok_of_weight`); an empty window weighs zero and uses the first part. No `sourceReads` premise is added, and none is inferred from `getHead`.
  - **The honest fall from PQ:** `runFallWithin_of_pq` (accepted by L6) reads `RunHonestBalanceFallWithin`, each honest voter's effective fall at the reached state, under `clean`; omitted voters go to group 1's `Run.windowOmitted_le_nonExitOmittedFour` and `Run.coreOmitted_le_four`. A failed source read gives zero voter weights and zero fall.
  - **The pre-PQ arms take `early : fork < .pq` (class (b), r643):** `runFallWithin_of_balanceFall` (which also takes `room : c + 4 < 2^64 − 1`, since `exitReserveWithin` counts set exits only), `runRiseWithin_of_balanceRise` and `runDriftReserve_of_balances`. Their PQ counterpart is `runDriftReserve_of_pq`, which composes the PQ fall, the PQ rise and a `RunScoreRiseWithin` premise, so no PQ coverage is dropped. `voterBalanceAt_of_lt` reads every store's weight before PQ as `unslashedActiveBalanceAt`.
- `LivenessVotes` (**cross-family review pending**, r890): `Run.Honest.vote_eq` reads that a validator sits in at most one committee of an epoch from `AttestingSetsNodup`, in place of the retired `AttesterRecordsUnique`.
  - **Statement change:** it takes `lookahead : MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` and `sets : AttestingSetsWellFormed x.state`. Each vote reads an intermediate state of the run, which `Run.attestingSetsWellFormed` covers. It drops the unread `holds : Invariant x.state` (r873). No PQ coverage is lost: `sets` holds by `.of_lt` from a pre-PQ start, and `lookahead` holds on mainnet and minimal. Its reader is PlausibleLiveness.
- `FastConfirmation.HistoricalAnchor` (cross-family review pending, r890): ported to the ring.
  - The committee reads (`computeCommitteeWeightBetweenSlots`, `getCommitteesBetweenSlots`) take `config`, and `WindowExitBoundWith` takes `(config := config)`.
  - `isAncestor_getHead_of_historical_anchor_with` passes `ringWindow`, `pqWindows` and `callerAdvances` to `source_surplus_or_historical_evidence_with`. It passed `voterTotals` too until leaf L5.
  - `isAncestor_getHead_of_historical_anchor` holds before Gloas and discharges all three with `fork < .pq`.
  - HistoricalCoverage supplies `pqWindows` from `fit`. Its `NearWindowCounts` gives `callerAdvances` for each near up-to-date receiver from the call to the horizon. `StepCtx` and `callInvariant_*` carry `counts`.
  - The interfaces still allow a loss bound `B` (r955).
    HistoricalAnchor charges `2 * B` in the margin and uses `surplus_of_charged`.
    HistoricalCoverage and `MemberObligations` carry the PQ-gated `VoterLossWithin` bound.
    Callers can use `B := 0` because `voterLossIn` compares identical voter lists.
- `ForkChoice.RingStore` (r859–r862): from PQ every block state and checkpoint state of a reachable store holds the `RingHolds` window of its current epoch.
  The anchor must hold it. This replaces HeadTotality's `headsHeld` and the held part of `next` with theorems: `Store.Reachable.attestingSetHeld_of_blockState` and `attestingSetHeld_next_of_checkpointState`.
  - **The anchor block's epoch is a premise, `anchorHeld`, and it is necessary** (`attestingSetHeld_anchor_of_blockStates`): at the anchor root the conclusion is that premise. The public anchor relation stays `anchorBlock.slot ≤ anchorState.slot`.
  - **DebugReachable narrows to anchors whose block is at most one epoch before the anchor state.** It has only `≤`, and discharges `anchorHeld` with `anchorHeld_of_window`, whose `recent` premise is `epoch(anchorState) ≤ epoch(anchorBlock.slot) + 1`. With the anchor block two or more epochs back, the anchor state's ring does not hold that epoch (`RingHolds` is an iff), so from PQ the weak-head read of the anchor block fails. Before PQ no set is read (`AttestingSetHeld.of_lt`), and the gap excludes nothing. HonestHeads has slot equality and discharges it with `anchorHeld_of_slot_eq`.
  - HeadTotality bounds the PQ proposer score by the existing active-stake bound: the current core is contained in the current attesting set (`b9cc5af44`). It needs no next-epoch stake bound.
- `ForkChoice.HeadTotality` from PQ (r859–r864): `getWeight_exists_of_gloas` and `getHead_exists_of_gloas` cover PQ. `sound` is dropped.
  - `ring : AttestingSetsWellFormed anchorState` stays; readers discharge it with `.of_lt` or, for an anchor that a run reaches from before PQ, `.of_run_of_lt`.
  - `lookahead` is asked only from PQ; `Preset.seedLookahead_mainnet` and `Preset.seedLookahead_minimal` give it by `decide`. `window : RingWindow preset` is asked only from PQ too.
  - Supporters are active in the state that counts them (`attesting_of_mem_supportersOf`); this needs no caller premise.
  - `balancesOk` reads only the state. Before PQ it reads unslashed active validators; from PQ it reads the current core.
- `Transition.ActiveTotal` (same forms; r760): the stages before the effective-balance updates keep the total active balance with no premise on the start, in place of `RecordsKept` and `RegistryIndexable`. Before the pending deposits the registry keeps its size, so both totals fail or succeed alike. A trace that reaches the deposits passed the slashings, whose checked read of the total succeeded on a state with the start's registry size and sets, so every member of the current set is in the registry before any deposit appends a validator. `isAttestingValidator_eq_of_view` becomes `isAttestingValidator_eq_of_setsKept`, and `prune_totalActive_of_pq` is retired with the prune.
- `Transition.AttestationAccepted`: from PQ the flag reward is `get_attester_base_reward`, which scales an orbit attester's base reward by `C / K`, multiplying before it divides. **The old `processAttestation_exists_ok` is false at PQ:** its `room` charges `registry × 64 × baseRewardCeiling`, while an orbit attester's reward reaches `baseRewardCeiling × C / K`. A registry-wide replacement bound with the scaled ceiling is unusable: at mainnet (1.1M validators, `C / K` ≈ 538, ceiling 1.66e10) it is 6.28e20 > 2^64 even with budget 0, so the charge is over the actual attesters instead. Also `B × (2^31 − 1) > 2^64`, so a `2^31` bound on `C` cannot make the product safe.
  The theorem now takes a reward `ceiling`, a `rewards` premise over the actual attesters, and `room` over the actual attesters. `processAttestation_exists_ok_of_lt` keeps its statement. `processAttestation_exists_ok_of_pq` derives the target set from the attestation's own indices (`getAttestingSet_of_getAttestingIndices`) and discharges `rewards` with the ceiling `max B (B * C / K)` (`attesterRewardAt_le`, Nat division). It requires `B * C < 2^64` only when an attester is in the orbit, and no premise for the budget: a valid attestation names an attester, so `room` at that list bounds it. For illustration only: 8,192 attesters × 64 × 538 × 1.66e10 = 4.68e18 < 2^64.
- `Totality.EpochElectra` (r794): `processEpoch_total_of_electra` keeps its statement.
  Its private core runs the ring's epoch before PQ only, with the interim premise `before : fork < .pq`, and drops `pqInputs`, `seatsReady`, `holds`, `raiseRoom`, `ptcUnique` and the reserve term (r628); `SeatsReady` is retired.
  **PQ epoch totality (R1, r905, r915, r918; cross-family review pending):** `processEpoch_total_of_pq` is restated on the ring epoch, and `processEpoch_total_of_pq_records` stays retired. The private core drops `before : fork < .pq` and takes `PqEpochInputs` gated `.pq ≤ fork →`, so `processEpoch_total_of_electra` keeps its statement. Each stage reads the ring facts that the stages before it keep (`SetsKept`), the rewards read the proved PQ arm of `supply_le_of_head` under `OrbitHeadFit`, and the attesting-set update reads `processAttestingSetUpdate_exists_ok` (`Transition.AttestingSetUpdateTotal`). `PqEpochInputs` holds:
  - the ring window, the members in range and without repeats, and `AttestingSetFits` (`CORE_SIZE ≠ 0` until r1186);
  - at the state after the scores, `OrbitHeadFit`, `OrbitScaleFit` and `BaseRewardRoom`, and the PQ rewards fit. `head` no longer carries `PrevSetStakeWithin` (r977): the rewards totality reads `MeasuredParticipationLeActive`, which the core derives from `active`, `weighed` and `kept` after carrying the reads across justification and the scores (`rewardReads_congr`).
  - the core entry budget within `MAX_EFFECTIVE_BALANCE_PQ` (`coreEntry`, which a run proves, below), and two bounds on states inside the epoch, as `keys` and `syncEnds` already read: that maximum, one consolidation churn and the effective balances fit before the update (`movedRoom`, **open**, route below), and the payload-committee draws end on the state after the update (`ptcEnd`).
  The pending consolidations move balances only (`decreaseBalance`, `increaseBalance`), so they keep the registry and its effective-balance sum at every fork (`processPendingConsolidations_validators`, private). The PQ arm of `processPendingConsolidations_effectiveSupply_eq`, `≤ sum + passMoved`, is weaker than the truth since the freeze left (297e4786); no bound on the sum after the consolidations is assumed.
  With zero signer slack, the supply room widens by the smaller orbit bound, `min (orbitIssuance count bound) (orbitIssuanceRoot preset scale budget)`: `supply_le_of_head` proves the count form and `supply_le_of_head_root` the root form (its fit from `head`'s sets and `OrbitScaleFit` and the summed effective balances), and the smaller is kept (r980).
  From r1045 `processEpoch_total_of_pq` reads the slack forms of both bounds instead (Signer slack, below).
  **Fork flag weights (r1042, EpochElectra reviewed CLEAN at `3c28fde89`):** `PqEpochInputs.rewardsFit` reads weight 26, the largest PQ weight since `2bd5af717` (27 at that review), and `numerator` gives `PqFlagNumeratorFits` at the state after the scores.
  The weight 26 is the largest PQ flag weight (the target flag), so the check covers the largest single flag reward.
  `PqRunInputs.epochInputs` carries the cached bound across justification and the inactivity updates because neither changes the flag or balance reads.
  On mainnet `PqFlagNumeratorFits.of_mainnet_floor` bounds the numerator by 17,229,901,197,617,332,224 at a floor of 13 ETH, a budget of `2^57` Gwei and a cap of 8,192 ETH.
  With zero signer slack, the supply room of `processEpoch_total_of_pq` charged `pqEpochIssuance`, as `supply_le_of_head` does; r1045 replaces it with `pqSlackIssuance` (below), and before PQ the core keeps `epochIssuance`.
  **Signer slack (r1045, accepted in r1045a):** `processEpoch_total_of_pq` no longer takes `kept`, the bound of each flag's previous signers by the active total, which the run cannot supply (r1022a).
  It takes `ParticipatingWithin config state _ slack` instead: those signers outweigh the reward curve (`getBaseRewardTotal`) by at most `slack`, which the run caches at 19,456 ETH (r1025a).
  Its `supply` room reads that curve: `pqSlackIssuance curve slack` plus the smaller of `orbitIssuance count bound` and `orbitIssuanceRootSlack scale budget slack curve`.
  Both add the slack's increments, rounded up, at the curve's rate, so the ordinary issuance is `(BRF · (√curve + 2) + ⌈slack⌉ · per(curve)) · 56/64`; at zero slack they are `pqEpochIssuance curve` and `orbitIssuanceRoot`.
  On mainnet, at the 2^57 budget, the 13 ETH floor and a slack of 19,456 ETH, the root term is `scale · 30,814,898,240` Gwei, as `scaledOrbitRoot_le_pqEpochEnd_mainnet` has it.
  `supply_le_of_head_slack` and `supply_le_of_head_root_slack` (`Totality/Supply`) prove the two bounds; the existing `supply_le_of_head` and `_root` keep their statements, and their private cores now take the priced bound of each flag.
  `processEpoch_total_of_electra` keeps its statement.
  `PqRunInputs.epochInputs` (RunStep) and the `ChainHolds` accounting move to the slack forms (R4c2).
  **The run (item 4, r937, r987):** `processEpoch_exists_ok_of_run` takes `scale count bound` and `PqRunInputs` when `.pq ≤ fork`.
  Its `fit` field reads `RewardsFitRoot` with zero slack; `rewardsFitRoot_pqChainMainnet` proves it for the mainnet chain start.
  The run still takes the horizon and ceiling at the fork cap, the supply room with the orbit charge, and the epoch inputs it cannot supply (the sets, `head`, `rewardsFit`, `movedRoom`).
  `PqRunInputs.epochInputs` builds `PqEpochInputs` from them: the window and `setFits` from `RunConditions` (and `coreSize` until r1186), `coreEntry` from `RunBounded`, and `ptcEnd` from `EpochDrawsEnd.ptcPq`, so neither is asked twice. The core covers PQ, and the chain readers build these inputs from `ChainHolds` (phase 2, below). The core's `capped` and `capFits` now read `capBoundAt`, which is the old bound before PQ, so `processEpoch_total_of_electra` keeps its statement.
  **`EpochDrawsEnd.ptc` is vacuous at PQ (r918):** it states the window's draws on the state before the update. From PQ the window draws the epoch that the update writes, which that state does not hold, so the draw fails there and the premise says nothing. The PQ draw premise is `PqEpochInputs.ptcEnd`, on the state after the update. `EpochDrawsEnd` gains `ptcPq` of the same shape, and its `ptc` narrows to Gloas before PQ; `EpochDraws.ptcPq` reads the state after the update too (R1, r931).
- `Transition.ConsolidationMono`: `RecordsKept` drops out of `EpochCharged`, `EpochCharged.of_bound`, `EpochChargedCapped`, `runCharged_advanceSlotAcross` and `runChargedCapped_advanceSlotAcross`, since `processEpoch_consolidation_charged` takes no records premise.
  `upgradeToPq_earliestConsolidationEpoch` and `runCharged_crossing` keep their statements: since the r808 mirror the upgrade carries the consolidation queue end.
- `Transition.ConsolidationSplit` (its `le` part withdrawn after r808): `runCharged_advanceSlotAcross_into` loses its `RecordsKept` premise, as the ring removed the records; `Run.split_firstPq` and `Run.split_ne_far` keep their statements.
  `epochConsolidationChargeCapped_mainnet` is 1,576,960 on the ring, not 4,198,400.
- `Totality.RunUpgrades` (R1, r846, r856, r858): the PQ upgrade keeps `RunBounded` with no charge. `RunBounded.of_upgradeNext` and `of_processUpgrades` take `covered` (the budget covers either `effective` arm, from `RunConditions.effective_le_budget`), `slots` and `ratio : MergeRatio`. `MergeRatio` asks, only of a Heze state with a consolidation entry, that each effective balance is within the hysteresis multiple of its balance (`EffectiveWithinBalances`, new in `Supply`) and that the balances match. `upgradeNext_mergeRatio` gives it after every upgrade, and `ChainHolds` proves it at the first slot of an epoch from `EffectiveWithinBalances.of_processEpoch` (`EpochBounds`), so no caller takes it. `processUpgrades_effectiveBalanceSum_le` is retired: the merge can raise the sum. The separating arithmetic, 2120 against 2112 and 6360 against 288, refutes both `effective` arms without the premise on constructed values only. It is not a checked reachable witness.
- **Chains reach PQ epochs (r958; cross-family review pending).** `ChainHolds.advanceSlotAcross_exists_ok`, `processSlotsAcross_exists_ok_of_chain` and `ChainHolds.processSlotsAcross_exists_ok` replace `EpochsBeforePq`/`early` with `PqEpochsOpen`. At each PQ epoch end, that premise asks `PqEpochOpenAt`, the open inputs, and `PqEpochSupplyOpenAt`. `PqRunInputs.of_chain` builds the rest of `PqRunInputs` from the chain.
  - **Proved by the chain:** the ring window (`RunConditions.ring`); `inRange`, `nodup` and `ring` (`ChainHolds.sets`, `.ring`); `AttestingSetFits` (the `RunConditions` field `setFits`, decided on mainnet; the field `coreSize` was dropped at r1186); `ptcEnd` (`EpochDrawsEnd.ptcPq`, a run hypothesis as before PQ); and the core entry budget (`RunBounded.coreEntry`).
  - **The core entry budget is a run invariant, proved at every step.** `RunBounded.coreEntry : CoreEntryWithin` gives `coreEntryBalance ≤ MAX_EFFECTIVE_BALANCE_PQ` (new module `Transition/CoreEntryBound`). A block keeps it (`processBlock_coreEntryBalance`). An epoch writes it only in the update, from capped effective balances: a leak caps it at the maximum, and the entry loop keeps 0 or less than one entrant's effective balance. The other stages keep it (`coreKept_epochStage`). The upgrade writes 0 (`upgradeToPq_coreEntryWithin`). `PqEpochInputs.setRoom` splits into `coreEntry` (proved) and `movedRoom` (open, below).
  - **The fields of `PqEpochOpen` and how to supply them:**
    - `signers` (`SignersWithinActive` at the epoch end): it is false in general, since a validator exiting at the boundary still signed. Route: R4c's `ParticipatingWithin X` (r944), with `processEpoch_total_of_pq` restated to `P ≤ T + X`.
    - `fit` uses zero-slack `RewardsFitRoot`, proved for the mainnet chain start (r987). The score `horizon` and the 63-bit ceiling `half` remain separate conditions.
    - `orbitRoom` and `head`'s `OrbitHeadFit`: R4c2's `orbitIssuanceRoot` (`scale · epochIssuance`, r968/r972).
    - `head`'s `OrbitScaleFit` (group 1) and `BaseRewardRoom`.
    - `rewardsFit` at `scale`: R4c.
    - `movedRoom` (the largest PQ effective balance, one consolidation churn and the effective balances before the update fit 64 bits). Route, R1: the hysteresis bound at the state before the update, with balances at most the supply after the rewards.
    - `PqEpochSupplyOpenAt`: the existing open PQ run supply bound (R4c's √total route).
  - Unchanged: the mainnet chain wrappers keep `EpochsBeforePq` and `beforePqChain` (r955), and the empty-slot runs of `Totality.Run` keep `EpochsBeforePq`.
- `Totality.ChainHolds`, `Run`, `ChainBlock` and `ChainRun` read the open PQ run supply bound (R1, r839, r841, r858):
  - `ReserveFree` becomes `PqEpochSupplyOpen config checks budget forked count`, which asks `PqEpochSupplyOpenAt` at each PQ epoch end: `pqSupply` on the cached state and `pqRewards` on the potential. `consolidationRoom` and `consolidationRoom_of_bounded` go, since the epoch moves no consolidation queue.
  - The `signers` premises and `SignersAtEnds` ask only for epochs before PQ. `ChainReaches` gains the `budget` parameter that `PqEpochSupplyOpen` reads.
  - `ChainHolds` and `RunHolds` gain two proved fields, `inRange : AttestingSetsInRange` (now `sets : AttestingSetsWellFormed` with `setsCounted`, r914) and `ring : RingHolds state (getCurrentEpoch state).toNat`. Each slot, upgrade and block keeps them (`RunAttestingSets`, `RingHolds`), and before PQ they hold by `.of_lt`, vacuously. `RunConditions` gains `ring : RingWindow preset`, proved on mainnet by `RingWindow.mainnet`. The parameter is unconditional, so it excludes presets with another window even for runs that end before PQ. It is a restriction on the preset, not a new property of pre-PQ runs. `RingWindow` and its two preset facts move from `ForkChoice.CommitteeAgreement` to `Transition.RingHolds`, so that RunStep can read them, with their statements unchanged. `ChainBlock`'s slashing exit reads the current set through them, as `initiateValidatorExit_total_of_electra` now asks.
  - The totality theorems `ChainHolds.advanceSlotAcross_exists_ok` and the `Run` and `ChainRun` advances drop `quotients`. With `EpochsBeforePq` they never read the PQ supply bound.
  - **The upgrade to PQ succeeds on a run (r741, r892, r915, r924; cross-family review pending).** The advances take `pqOk : PqUpgradesOk config checks forked count` (per slot, `PqUpgradeOkAt`): at each reached state where an upgrade from Heze is due, the upgrade succeeds given the context of the run at that state (`PqUpgradeContext`: some run conditions and bounds, the shape, the eligible registrations and `MergeRatio`, with no start named). Two routes give it:
    - `PqUpgradesTotal.toOk`, from R1's unconditional law `PqUpgradesTotal` (r885): the success itself.
    - `PqUpgradesOk.of_draws pq debt draws`, from `pq : PqUpgradePreset preset config` (a positive payment quorum, the stored cap below `2^16` and `AttestingSetFits`; `PqUpgradePreset.mainnet` and `.minimal` prove them), `debt : ForkedBuilderDebtCovered` at the start of the run, and `draws : PqUpgradesDrawEnd`, which asks `PqUpgradeDrawsEnd pre` at each due Heze state, the one open premise ([entry](#the-upgrade-to-pq-needs-a-registered-validator-a-named-premise)). The slots and the upgrades on the way keep the debt (`ForkedBuilderDebtCovered.advanceSlotsAcross`, `.of_upgradesPass`), and `upgradeToPq_exists_ok_of_context` closes it.
    - A run of zero slots needs neither the quorum nor the debt: `PqUpgradesOk … 0` holds vacuously (r915).
    - `upgradeToPq_exists_ok_of_run_draws` (Totality/UpgradePqRun) proves the success from the context, the debt and the draws. R1's `upgradeToPq_exists_ok_of_run` gives the run-derived facts. `PqUpgradeObligations.of_run` gives the four obligations. The merged payments name builders because each one is part of its builder's debt, which the builder's balance covers (`mergedPayments_named`). The quorum holds because the merge keeps the effective balances within the budget (`effectiveBalanceSum_merged_le`, from `MergeRatio`). The restart holds because the upgrade fills the attesting set of its epoch (`restartDepartureQueues_exists_ok_of_merged`). The merged draw's size and cap come from the run (`mergedDraws`).
    - The advances no longer read the pre-merge Heze draw: their `upgradeDraws` asks `UpgradeDrawsEnd` only of upgrades from forks other than Heze. The public `DrawsEnd` (RunHypotheses) carries the same guard, `upgrading.fork ≠ .hegota`, and `Run` and `ChainRun` pass it through (aea8's review of M7's mirror). `DrawsEndAll` keeps the unguarded form and implies `DrawsEnd` (`DrawsEndAll.drawsEnd`).
    - The two corollaries discharge `pqOk` directly. From the empty genesis state no upgrade is due before Altair. From the Altair witness no upgrade to PQ is ever due, because mainnet's `PQ_FORK_EPOCH` is the far future.
  - `AltairWitness` follows the ring state: the witness sets `attestingSets` and `coreEntryBalance` in place of `attesterRecords`, and its `Invariant` has no records field.
  - Retired with the reserve: `PotentialPqDeposits` as a whole, `sharedPotential_reserveRewards` (`PotentialEpochSteps`) and `isAttestingValidator_or_isReserveValidator` (`Departures`).

Each attestation theorem has two forms. The `_of_inside` forms read only that the actual attesters are in the registry. The forms with `AttestingSetsInRange` are wrappers over them. `HonestBlockAttestationStep.processAttestation_collectedGroup` (at PQ) changes its premises (r738–r750). It drops the registry-wide `room` and takes, from `processAttestation_exists_ok_of_pq_inside`:
- `fits`: `B * C < 2^64` when an attester is in the orbit of the target's set;
- `room`: the charge `budget + |members| * 64 * max B (B * C / K)`, over the group's members, which are its actual attesters;
- `inRange : AttestingSetsInRange t`, which bounds the attesters, since they are members of the target's attesting set.

PQ validation reads XMSS registrations, not `getValidator`, so a valid aggregate does not bound its signers by itself; the attesting sets do.

Six import a removed library module:

- `Consensus.Proofs.Reserve` imports the removed `Consensus.Reserve`
- `Consensus.Proofs.Transition.AttesterRecords` imports the removed `Consensus.Transition.PqDeposits`
- `Consensus.Proofs.Transition.PqDeposits` imports the removed `Consensus.Transition.PqDeposits`
- `Consensus.Proofs.Transition.PqReserveExit` imports the removed `Consensus.Transition.PqDeposits`
- `Consensus.Proofs.Transition.PqSeatWrites` imports the removed `Consensus.Transition.PqDeposits`
- `Consensus.Proofs.Transition.Totality.Reserve` imports the removed `Consensus.Reserve`

The pending-attestation signers are in the registry only before PQ (r636, r640):

- `getPendingAttestingIndices_lt` and `getUnslashedAttestingIndices_exists_ok` take `early : fork < .pq`.
  From PQ a committee comes from an attesting set, which `AttestingSetsInRange` bounds; before PQ `AttestingSetsInRange.of_lt` gives it.
  Pending attestations exist only before Altair, so each caller passes its `before : fork < .altair`.

Retired or changed by the port of the base reward total and the handover (r614, r615):

- `Totality.Reserve` reads `getTotalActiveStake`, the base reward total of fa80959a1, in place of the reserve sum.
  Retired with the reserve: `reserveEntry`, `getReserveValidatorIndices_exists_ok`, `getTotalReserveBalance_le`, `getTotalReserveBalance_eq`, `sum_getReserveValidatorIndices`, `reserveEffectiveSum`, `activeSum_add_reserveSum_le`, `reserveDepartingSum`, `reserveEffectiveSum_previous_le`, `getBaseRewardTotal_le_deficit` and the private `foldlM_reserveSum_ok`.
  New: `stakeEffectiveSum`, `stakeEffectiveSum_le` and `getTotalActiveStake_exists_ok`. `getBaseRewardTotal_le_sum` and `_le` keep their statements.
  `getBaseRewardTotal_congr` drops its `records` premise. `sumMarked_le_of_previous` bounds by `stakeEffectiveSum` at the current epoch plus `exitingStake`, in place of the active and reserve sums, whose sum on the pin it equals.
- `Transition.DepartureQueue.HandoverBooking` keeps only `effectiveAtIndex`. Retired with the seat handover (no `moveToAttestingSet`, `replaceAttestingValidator` or `processSeatUpdates` at fa80959a1): `effectiveAtIndex_le_of_top`, `effectiveAtIndex_moveToAttestingSet`, `effectiveAtIndex_replaceAttestingValidator`, `processSeatUpdates_of_booked` and the private ranking lemmas.
- `Totality.Bound` `Config.PqQuotientsFit` asks nothing: the ring reads no PQ quotient, and it no longer asks for a positive `RESERVE_REWARD_QUOTIENT`, which the ring removes (r625). `Run`, `RunStep`, `ChainHolds` and `ChainRun` no longer take it (R1, r858).
- `Transition.EpochDecomposition` follows the epoch of spec 0ea9ee01d (r628, r629): `EpochStage` drops `reserveRewards` and `seats` and adds `attestingSetUpdate` (`processAttestingSetUpdate`) after `proposerLookahead` and before `ptcWindow`, with `preregistrationExpiry` last. `prefixStages` has eight stages, so `EpochPrefix`, `EpochPaymentsRun`, `epochBeforePayments`, `EpochPrefix.epochBeforePayments`, `EpochTrace.through_effectiveBalances`, `processEpoch_registryCut` and `processEpoch_randaoCut` lose the reserve and seat states and their equations, and the last two name the attesting set update.
- `Transition.Invariants` follows the ring (r625.2). `EpochBaseLaws` replaces `recordsPush`, `recordsPrune` and `recordsSet` with `coreEntryBalance` and `attestingSets`, the two writes of the new `EpochBaseLaws.processAttestingSetUpdate`, which `epochEdge` reads for `.attestingSetUpdate`. `Invariant` drops `records` (`RecordsKept` is gone), so `Frame.invariant` drops its `records` premise. Retired with the attester records and the seat pass: `EpochBaseLaws.moveToAttestingSet`, `.replaceAttestingValidator`, `.pruneAttesterRecords`, `.processSeatUpdates`, `.exitUnseatedEntrants`, `.increaseFrozenEffectiveBalance`, the `attesterRecords_*` lemmas of a block, `activationKept_processBlock` and `RecordsKept.of_processBlock`. `passPendingConsolidations` and `processRegistryUpdates` are proved from the library definitions, which no longer raise a frozen balance or run a PQ registry pass. a5f9 accepts these frame laws as a sufficient law, not a clean proof gate: replacing `coreEntryBalance` or `attestingSets` arbitrarily is no membership invariant, and dropping `RecordsKept` leaves a reachable ring invariant open. At spec e181c0d1e (r646) `processParentExecutionPayload_step_of` drops its `late` premise and `frame_processValidatorPqRegistrationRequestPq` retires, since the ring runs no late registration; `applyPendingDeposit` covers the exit of an unregistered new validator; `Genesis` drops its `records` arguments.
- `Totality.Rewards` covers the orbit scaling from PQ (r658, r681).
  Standalone rewards totality asks `MeasuredParticipationLeActive state altair` and `OrbitScaleFit state pq scale` from PQ (r977).
  The measured flag balance is at most the current active attesting set balance; this need not hold for the entire previous set.
  Both raw deltas times 64 are at most the base reward times the flag weight.
  At the 8192 ETH mainnet cap the largest raw delta is at most 6,735,562,496 Gwei, or 3,475,550,247,936 Gwei after scaling at 516.
  The PQ ceiling uses `max budgetIncrements scale`; before PQ the ceiling is unchanged.
  At a 1024 ETH budget and scale 32768 the PQ ceiling exceeds the old one; at a budget of 2^55 Gwei the ceilings agree through scale 36,028,797.
  Totality still needs well-formed sets and the full scaling fit to show the checked multiplication succeeds.
  `OrbitScaleFitAt state pq epoch scale` asks the same fit of the set of any epoch (r909 item 4(2), lane E), so R2's HonestAttestationList reads it at the previous and current epochs. `OrbitScaleFit` is its previous-epoch instance, by definition, so its readers do not change.
- `Transition.EpochReads` scales the flag terms of the per-validator rewards envelope from PQ (r877, narrowed by r879; cross-family review pending, r890).
  **The old `processRewardsAndPenalties_balance_le_of_inactivityUpdates` is false at PQ:** `scaleOrbitDeltas` multiplies an orbit member's flag deltas by `C / K`, so a member of a `K = 1` orbit with `C = 4` gains four times the unscaled flag envelope.
  The flag terms read `base * s`, with `s = max 1 scale` from PQ and `1` before; the inactivity term is not scaled.
  From PQ the theorem asks that each member of the previous attesting set be active in the previous epoch (`prevActive`), and that a previous orbit naming the validator name it once, with `C ≤ max 1 scale · K` (`fit`).
  Two constructed inputs separate the bound without these: an empty orbit with `C = K = 0` fits `scale = 0`, and the orbit `[j, j]` with `K = 2`, `C = 4`, `scale = 2` scales a delta of 1 to 4.
  `_of_lt_pq` keeps the old statement before PQ. `_of_orbitScaleFit` reads both premises from `AttestingSetsWellFormed` and `OrbitScaleFit`, for the readers `EffectiveRise` :1371 and `EffectiveFall` :3255 (L8).
- `Totality.Supply` follows the ring (r718).
  `rewardReads_congr` takes the attesting sets and the upgrade epoch in place of the attester records, and the seat pass's supply lemmas retire with it.
  The epoch cuts run at `.rewards`, since the reserve rewards stage is gone, and `processEpoch_supply_le` loses its reserve issuance term.
  `effectiveBalanceSum_applyPendingDeposit_le` covers the exit at once of e181c0d1e, which keeps the added effective balance.
- L7's attesting-set premises (r625.2): `Totality.Bound` `getTotalActiveBalance_exists_ok` takes `inRange : AttestingSetsInRange state` and `held : AttestingSetHeld state (getCurrentEpoch state)`, which `Totality.Reserve` discharges with `.of_lt` before PQ. In `Totality.Rewards`, `sumMarked_participating_le` and `participating_le_baseTotal_add_exitingStake` take `wellFormed : AttestingSetsWellFormed state`, and `processRewardsAndPenalties_total` takes `wellFormed` and `held`. These are class (b) (r643): each has a pre-PQ corollary, `getTotalActiveBalance_exists_ok_of_lt` and `sumMarked_participating_le_of_lt`, and L7 adds the run corollary.
- `Transition.BlockLedger` `activeBalanceTotal_eq` takes `inRange : AttestingSetsInRange a` (class (b), r643; cross-family review pending, r890), since from PQ the active indices are the current attesting set, and a member past the earlier registry would be marked in the later state only. `activeBalanceTotal_eq_of_lt` keeps the old statement before PQ.
- `Transition.SetsKeptBlock` adds `setsKept_processDeposit`, `setsKept_processVoluntaryExit`, `setsKept_processBlsToExecutionChange` and `setsKept_processExecutionRequests`, and `Transition.EffectiveKept` adds `getBaseRewardTotal_congr_of_kept` (B1). These are additions, for the BlockCredits port (ruling and cross-family review pending, r890). From PQ the base reward total is the stake of every active validator, which the attesting sets do not enter, so a step that keeps the epoch, activity, the registry and effective balances keeps it.
- `Transition.BlockCredits` follows the ring (V2 and P1; ruling and cross-family review pending, r890).
  `Kept` drops `records` and `reserve`, whose lemmas retired with the attester records and the reserve (a6ac38d91), and gains `sets : SetsKept s t`.
  `Reads s base` bounds the attester reward in place of equating the base reward: a validator active at the previous or the current epoch reads `attesterRewardAt` there, and its weight bounds that reward (a changed public definition). **The old `Reads` is false as a bound at PQ:** `getAttesterBaseReward` scales an orbit member's base reward by `C / K`, so the proposer credit can exceed the flag potential that base rewards weigh. Before PQ `attesterRewardAt` is the base reward (`attesterRewardAt_of_lt_pq`). New: `attesterRewardAt_congr`.
  `block_balances` and `processOperations_floor` take `lookahead : .pq ≤ fork → MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` and `wellFormed : AttestingSetsWellFormed s` (class b), since from PQ the signers of an attestation come from the attesting sets, which must be in the registry and active at their epochs. The block's slashings change exit epochs before its attestations run, so the operations carry the sets well formed through `AttestingSetsWellFormed.of_kept`. Before PQ both premises hold; `processOperations_floor_of_lt` keeps the old statement. `compoundingKept_beforeConsolidations` keeps its statement. Readers to adapt: `BranchLedger` (`block_balances`, `Reads`) and `EffectiveFall` :1555 (`processOperations_floor`).
- `Transition.BranchLedger` follows the BlockCredits port (V2 and P1; ruling and cross-family review pending, r890).
  Only the credit tally `Run.tally` and `Run.balanceCorrections_of_same_epoch` keep `lookahead : .pq ≤ x.fork → MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` and `wellFormed : AttestingSetsWellFormed x.state` (class b), which the run carries to each block through `Run.attestingSetsWellFormed`. `Run.withdrawableKept_of_same_epoch` takes neither premise (review recheck; pq-orbit swarm #150). The two served only to build the tally; the withdrawn-kept projection of that tally needs neither, since a block keeps every validator later without reading the attesting sets and a slot inside the epoch changes no validator. The theorem is proved by `Run.induction_of_same_epoch` over the block fact `livesStep_processBlock`, moved public from `RegistryKept.lean`, which reads it back proof-only. `Run.withdrawableKept_of_same_epoch_of_lt` keeps its statement and follows from the main theorem alone; `balanceCorrections` has no `_of_lt`, since its pre-PQ readers rewrite `base` with `attesterRewardAt_of_lt_pq` and `max_self`. Reader adapted: `EffectiveRise` (its two same-epoch calls).
  In `balanceCorrections`, `base i` is the larger of the attester rewards read at the previous and the current epoch (P1); before PQ both are the base reward, and `attesterRewardAt_le` bounds each by `max B (B * C / K)` from PQ.
  The two cap-sensitive conclusions, that off the debited validators the largest effective balance stays and that a changed one was converted, hold at every fork: the (G) guard `y.fork < .pq` is lifted, closed by spec d1489dc92 / 51e7fd76f (r963, r990, r995; cross-family review pending, aea8). A PQ switch request now only turns `0x01` credentials compounding, a recorded conversion.
  For that, `BlockLedger.Ledger.kept` also keeps the largest effective balance off the converted validators: `withdrawalMaxEffectiveBalance preset fork later = withdrawalMaxEffectiveBalance preset fork validator`, next to the compounding test (a strengthening of a public structure, r995). This reverses r896, whose PQ arm of `ledger_processConsolidationRequest` let a compounding validator raise its cap with no conversion; the mirror at 671717e1f removed that arm. Readers adapted proof-only: `BlockCredits`, `EffectiveFall`, `ExitCharges`, `EffectiveRise` and `QuorumDriftBound`.
  Readers to adapt: `EffectiveRise` (:1214, :1215, :1581), `QuorumDriftBound` (:197, :200) and `RegistryKept` (:390).
- `Totality.Supply` covers the orbit scaling from PQ (r659).
  Before PQ, `measure_le_of_head`, `supply_le_of_head` and `processEpoch_supply_le` use `epochIssuance` with flag weights totaling 54 and no orbit charge.
  From PQ they use `pqEpochIssuance` with weights totaling 56 and add `count * (bound * 56 / 64)` (integer division).
  `OrbitHeadFit` requires well-formed sets, at most `count` non-core candidates and base rewards at most `bound`.
  At PQ each flag's signers belong to the previous attesting set, so their share of its stake is at most one.
  The zero-slack hypothesis (`kept`) separately bounds each flag's participating stake by current active balance for issuance.
  The successful participation read supplies the previous set; neither held field nor `PrevSetStakeWithin` is a supply premise.
  This argument does not change the separate rewards totality theorem, which lacks `kept`.
  The `_root` supply theorems charge `orbitIssuanceRoot preset scale budget = scale * preset.pqEpochIssuance (max INC budget)` from PQ (r1032).
  Each orbit index occurs only once and lies in the registry, so its raw flag rewards sum to at most the registry sum.
  `OrbitHeadFitRoot` takes well-formed sets, `C ≤ scale * K` for the previous set read, and a budget bounding the effective-balance sum. A successful rewards pass needs neither `budget < 2^64` nor the other two scaling-fit inequalities for this supply bound.
  At a mainnet budget of 2^57 Gwei and zero slack, the root bound is `scale * 21,259,003,584` Gwei per epoch, or 10,969,645,849,344 Gwei at scale 516.
  **65,704 is the largest scale** for which the budget plus 6,500 epochs of that bound stays below 2^63 Gwei: it leaves 46,634,138,535,936 Gwei; 65,705 exceeds the limit by 91,549,384,760,064 Gwei.
  The historical 54-weight root bound used 20,499,753,456 Gwei per scale and a maximum scale of 68,137.
  For comparison, at `count = 2^20` the PQ count form gives about 1.52·10^16 Gwei at the one-increment floor (`bound = 16,579,846,144`) or 2.62·10^12 Gwei at the 33.7M ETH floor (`bound = 2,850,816`).
- `Totality.SupplyBlock` covers the orbit scaling of the proposer's attestation reward (r829).
  From PQ a new flag pays the proposer `attesterRewardAt`, which is `⌊b·C⌋/K` for an orbit attester, so the flag potential weighs each position at its base reward plus `orbitBase`, the orbit's uplift `base * C / K - base` at the epoch of the flags: together `max base (base * C / K)` (r914 §3, 9762; block forms reviewed r969). At `C ≤ K` the orbit adds nothing, so an unscaled flag is charged once.
  `processBlock_supply_le` and `attestations_supply_le` read `(W after + O after − (W state + O state)) / 448`, with `O = orbitFlagWeight`, zero before PQ (class c); `processBlock_supply_le_of_lt` keeps the old statement.
  `blockRewardCap` adds `orbitFlagBound`, the orbit members' uplifts, zero before PQ. `orbitFlagBoundGross` keeps the gross form, each member at its whole scaled base reward, and `orbitFlagBound_le_gross` bounds the first by the second. `blockRewardCap_le` takes `AttestingSetsCounted state` and a registry bound `size`, and adds `orbitWeightBound` at the budget (class b and c). Its run-facing form `blockRewardCap_le_of_cap` reads each index at `min budget cap`, for a cap on each effective balance (r926); `blockRewardCap_le_of_lt` keeps the old statement.
  **Lifted (r914/r943; class c, cross-family review pending).** A chain's blocks may be at PQ. `ChainHolds.of_stateTransitionAcross` (Totality/ChainBlock) and `ChainReaches.block` (Totality/ChainRun) no longer take `early : fork < .pq`.
  - `ChainCharge`'s capped weight reads `flagRewardWeight + orbitFlagWeight`, both at the block's base reward per increment. `ChainCharge.of_processBlock` reads the PQ forms `processBlock_supply_le` and `processBlock_supplyPotential_le`. `processBlock_weights_le` (new, SupplyBlock) shows that a block does not lower that weight.
  - After the block, the orbit's part is at most the orbit's flag charge of the state after it (`orbitFlagWeight_le_bound`), and the block cap reads the charge of the state before it (`blockRewardCap_le_charge`). Each block of `ChainReaches` carries `PqBlockCharge`: from PQ both charges are within the chain's orbit bound (r979, 9762).
  - `BlockStep` gains `orbit`, a bound on the orbit's flag charge, and `BlockStep.Covers.rewards` and `.cap` each add it. `ChainReaches` takes the chain's orbit bound as a parameter, and the chain theorems take `orbit ≤ step.orbit`. The pre-PQ mainnet wrappers fix it at 0, so they no longer need `beforePqChain`; they keep `EpochsBeforePq`.
  - `ChainHolds` and `RunHolds` carry `sets : AttestingSetsWellFormed` and `orbitSizes : OrbitSizes config state`. The `setsCounted` projection reads the registry bound from `orbitSizes`; the draw size is `min(ORBIT_SIZE, candidate count)`. Slots and blocks preserve both facts, and the PQ upgrade establishes them.
  - `RingWindow` becomes a structure with a third field, `seedRoom : MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD`, which the sets need. The first two fields keep the projections `.1` and `.2`, so its readers are unchanged. `RingWindow.mainnet`/`.minimal` prove it by `decide`.
  - **Broken property at `6a1619b43`: a flag share of one does not bound ordinary epoch issuance by current active stake.**
    The denominator counts the previous attesting set, but the base reward uses the current active registry stake.
    Two 32 ETH signers, one of whom exits at the boundary, give a share of 64/64 with only 32 ETH on the base reward curve.
    In an executed reward-step fixture, 4,350 previous core signers of 8,192 ETH exit and a 32 ETH signer remains.
    With no orbit and all flags set, the balances rise by 11,155,596,014,387 Gwei, exceeding the proposed ordinary and orbit allowances together by 246,300,010,291 Gwei.
    This is a reward step on constructed inputs, not a run from genesis.
    The conditional mainnet wrapper proves slot advancement through 1,894 epochs (60,640 block slots).
    At `2^57` Gwei, PQ block flag weight including the orbit is 34,060,912,696,096,832; division by 448 gives 76,028,822,982,359 Gwei, 177,017,641 below the 76,029 ETH cap.
    The cached epoch-end floor and participation allowance add no block charge.

    The legacy 6,500-epoch wrapper admits PQ blocks with zero orbit charge: its pre-PQ cut covers only the final slot advance.
    Under r1036a, pre-PQ blocks keep the 70,315 ETH cap; a PQ block uses 76,029 ETH.
    `RunStart.afterChain` reserves the cap of one block, not the sum of all block caps.
    With the legacy step's other terms unchanged, reserving the larger cap once leaves 27,817,394,030,267,904 Gwei under the supply-ratio ceiling; the all-pre-PQ reserve leaves 27,823,108,030,267,904 Gwei.
    r1036b keeps this single reserve: `afterBlocks` charges `step.supply` per block, while `ChainCharge.supply` charges epoch rewards, issuance, departures and whistleblower rewards without a block cap.

    r1036c also prices ordinary attestation rewards and departures by fork, even for an empty orbit.
    An all-pre-PQ run keeps the old conclusion: 6 ETH of rewards per epoch and a 42 million ETH departure allowance for the chain.
    A PQ epoch charges 6,074,254,013 Gwei for ordinary rewards: its weight of 2,721,265,797,544 divided by 448, rounded up.
    At the maximum registry load of 21,004,288, the PQ departure allowance is 43,530,982,925,533,184 Gwei for the chain, not for each epoch.
    With both PQ charges and one transient block reserve, the mixed-run calculation leaves 26,285,928,305,142,194 Gwei under the supply-ratio ceiling at 6,500 epochs.
    `blockStep_covers_mainnet` selects the envelope by the last fork of the block history.

    The three public reward totality forms take `PqFlagNumeratorFits` only from PQ; `of_mainnet_floor` derives it from the cap, registry budget and 13 ETH floor.
    `processRewardsAndPenalties_total_of_root` needs `ParticipatingWithin` only before PQ; the 19,456 ETH allowance at PQ bounds issuance, not reward execution.
    `processRewardsAndPenalties_total_of_room` retains the 54-weight ceiling before PQ and uses the 56-weight ceiling from PQ.
    At each cached PQ epoch end, `PreviousActiveWithin` assumes the previous signers for each flag outweigh the current active registry by at most 19,456 ETH (r1025a).
    This allows one epoch of booking capacity plus one 8,192 ETH validator for each queue: `(2048 + 8192) + (1024 + 8192)` ETH.
    It is a scenario term because booking and exit can observe different balances and the wrapper has no queue invariant.
    At the 13 ETH floor the extra ordinary issuance is at most 9,555,894,656 Gwei, compared with 5,907,328 Gwei at 34 million ETH.
    The ordinary charge of 30,814,898,240 Gwei exceeds the existing charge by 6,518,894,144 Gwei per epoch.
    Including that excess alongside the orbit allowance leaves 13,466,601,837,056 Gwei at 1,894 epochs; 1,895 misses by 597,213,061,184 Gwei.
    `processSlotsAcross_exists_ok_of_chain_pqMainnet` derives `PqEpochsOpen` at each cached boundary, both in the block history and in the final slot advance.
    `ScenarioEnds` keeps the legacy signer condition only before PQ.
    From PQ it requires the candidate stake floor, the absolute 13 ETH floor and `PreviousActiveWithin` at 19,456 ETH.
    Only the candidate floor is assumed before each PQ block; a successful block preserves it.
    Supply and shared potential use the same extra epoch allowance: 10,884,609,863,680 Gwei for the orbit plus 6,518,894,144 Gwei for the ordinary excess.
    The scaled-orbit root also counts the excess before scaling: the per-scale ceiling is 30,814,898,240 Gwei.
    The absolute 13 ETH floor at cached PQ epoch ends bounds the checked numerator; active stake on mainnet is about 34 million ETH.
    A positive orbit candidate count already implies at least 16 ETH under the candidate floor, so only a zero count needs the absolute term.
    Carrying core sizing in `ChainHolds` could reduce the absolute floor to 2 ETH; a numerical law for loss of active stake could remove it.
  - **Historical before `6a1619b43`: 2,078 epochs under the old weights, candidate floor and zero-slack signer premise (r979–r981, r987).** The figures below describe that version only.
    The r1004 wrapper `processSlotsAcross_exists_ok_of_scenario_pqMainnet` used the law R scenario premise (r1004h): for each rewarded flag, previous signer stake could not exceed the current attesting balance.
    The 1,894-epoch wrapper above replaces that PQ premise with a bound against the active registry and allows 19,456 ETH of slack.
    - The wrapper assumed that each rewarded flag weighed at most the current attesting balance; `le_getBaseRewardTotal` bounded that balance by the active registry stake used by the base reward curve.
      `ParticipatingWithin` ranges over the three weighted flags: bit 3 can be set independently in a participation byte, but the rewards loop never reads it.
    - At the 8192 ETH cap and a budget of 2^57 Gwei, the largest flag numerator is at most `8192 * 26 * 64 * (379625062 + 2) = 5174854504415232 < 2^64`.
      This discharges the numerical flag fit, not the measured participation or the other epoch-end assumptions.
    - Its blocks charge the orbit within `orbitFloorBound` at the 8192 ETH cap, 1,343,471,846,031,360 Gwei of weight (`orbitFloorBound_mainnet`, recomputed by 9762), which `PqBlockCharge.of_floor` gives under the floor. The step's `epochOrbit`, 10,496 ETH, budgets the epoch orbit's count bound under the same floor, `8192 · 1,518,500,260 · 54 / 64` ≈ 1.05·10^13 Gwei; its rewards, 3,005 ETH, cover the block weight over 448.
    - The old `chainConditions_pqMainnet` and `blockStep_covers_pqMainnet` gave 2,078 epochs with 12,981,960,380,416 Gwei left; 2,079 would have overrun by 575,335,623,680 Gwei.
    - **`TotalActiveFloor` is a scenario assumption, not a run fact.** It asks `C · EJECTION_BALANCE ≤ getBaseRewardTotal` for the sets of the previous and current epoch, where `C` is a set's orbit candidate count. The epoch charge needs this floor at each PQ epoch end of the advance, on the cached state before scoring; a block-state floor does not imply it there. At a budget of `2^57` Gwei the count bound is 10,495,873,797,120 Gwei, leaving 126,202,880 Gwei below 10,496 ETH (r995b).
      - Why it is not a run fact: the candidates are the active, unslashed validators (`getAttestingCandidates`), and nothing in the transition keeps their effective balances, on average, at or above the ejection balance. An ejected validator stays an active candidate until its exit epoch. One candidate below 16 ETH does not by itself falsify the floor, which is an aggregate. No checked execution exhibits a violation, and long exit queues are a scenario in which it can fail, not a condition equivalent to failing.
      - The bound reads `count · per ≤ (√T + 3) · INC · F / E` (`count_mul_perIncrement_le`), which is 1,518,500,260 at `T ≤ 2^57`; the floor gives only that. The integer floors make `C · per` non-monotone in `C`. For example, `C = 8,963,271` gives `per = 169` and `C · per = 1,514,792,799`, above `9,007,199 · 168 = 1,513,209,432`.
      - **Scenario estimates, not chain bounds:** at 32 ETH tops the orbit costs about 40.9 + 11.7 ETH per epoch, about 245,832 epochs under 0.75·2^57. At 8192 ETH tops the unrounded estimate is 2088 epochs. Only 2078 is proved.
      - The measured case, 34M ETH active with about 1.06M candidates (base reward per increment 347), costs about 2,534 + 724 ETH per epoch at 8192 ETH tops. 6500 epochs at those numbers is an estimate, not a theorem: it bounds `C · per` by measurement, not by stake, and no wrapper reads it (r981).
    - The mainnet proof supplies `PqEpochOpen.fit`. Open epoch-end inputs include the signers, `orbitRoom`, the head fits, scaled `rewardsFit`, `movedRoom`, and the epoch orbit fit `PqEpochOpen.fits`.
    - The step charges the epoch orbit as its own term (§2 of the r972 form, r979): `BlockStep.pqMainnet` has rewards 3,005 ETH and `epochOrbit` 10,496 ETH, the count bound `8192 · 1,518,500,260 · 54 / 64` Gwei under the same floor. Their sum is the former 13,501 ETH, so the chain top and the 2078 epochs are unchanged.
  `AttestingSetsCounted` (new module) is a run fact, not a premise: `compute_attesting_set` counts the candidates outside the core, the candidates are validators, and `Run.attestingSetsCounted` keeps it from any start before PQ.
  `processBlock_getTotalActiveBalance` takes no attesting-set premise (r914 §3): from PQ a block keeps the registry's size (`processBlock_validators_size`) and the attesting sets, so each member reads the same effective balance or lies outside both registries (`getTotalBalance_eq_of_size`, now public in ActiveTotal). `flagSumOf_foldlM_addAttesterFlags` takes the target and reads `attesterRewardAt`.
  Size: on a mainnet state of 10^6 validators of 32 ETH, `CORE_SIZE` 6144 and `ORBIT_SIZE` 2048, `blockRewardCap` is 2.767 ETH without the orbit term and 5.504 ETH with the gross orbit term (`orbitFlagBoundGross`). The budget form `orbitWeightBound` at the budget takes each orbit member at the whole budget, so it is about `size` times `flagWeightBound`; `blockRewardCap_le_of_cap` takes each at `min budget cap` instead.
- `Transition.Operations` follows the new-validator arm of `apply_pending_deposit` (spec e181c0d1e, beacon-chain.md :1775–1795; r653, r667).
  From PQ a new validator that may not enter is added and exits at once (spec 0272625d3, 838e0dff4: one if/else, register or exit; r706). r667's arm for an index a registration already names is gone.
  The exit write sets its exit epoch to the current epoch and its withdrawable epoch `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later, by `addChecked`.
  `applyPendingDeposit_new_pq` now gives the index from `getIndexForNewValidator` and two arms: registration when it may enter, or the exit write.
  `applyPendingDeposit_new_arms`, `_new_cases` and `_cases` gain a third tail, the exit write at the index of the added validator, under `.pq ≤ fork`; the unchanged arm is their existing `after = added`.
  **Superseded at 0272625d3 (838e0dff4):** the pre-named arm above (a registration already naming the index keeps the validator, the `after = added` case) no longer exists: the deposit registers the validator or exits it at once. `isRegisteredValidator` is gone. L7 restates `applyPendingDeposit_new_pq` and its readers. a5f9's separator: a pre-named index plus a valid non-XMSS new deposit keeps the old registration, but no longer prevents the exit.
  `applyPendingDeposit_new_valid` states that the validator pushed is the deposit's validator, or from PQ that validator with exit epoch `getCurrentEpoch state` and the withdrawable epoch that `addChecked` gives for the delay.
  `applyPendingDeposit_of` takes an `exitAtOnce` premise for that write only: it holds from PQ, at the position the deposit appends, with the validator read there and the checked delay.
  `_new_cases_of_lt_pq` and `_cases_of_lt_pq` keep their statements. The new `exitAtOnce_spec` gives the registry and balances after the write.
- `AttestingSetUpdate` and `UpgradeAttestingSets` follow the candidates of 1dd41bfa6: the candidates are the active, unslashed positions of the registry, so they repeat none. `getAttestingCandidates_spec` gives `candidates.Nodup` and `slashed = false` in place of the sublist of the registrations. `processAttestingSetUpdate_spec` and `computeUpgradeAttestingSet_spec` give `written.members.Nodup` unconditionally. `AttestingSetsNodup.of_processAttestingSetUpdate` and the three upgrade theorems drop their `registered` premise. `mergeConsolidationRegistrations_registered_nodup` retires. `updateCore_spec` covers the new leak arm with its statement unchanged.
- `Run.attestingSetHeld_current` and `Run.attestingSetHeld_previous` port the `RingHolds` window to the library, as `Transition.RingHolds`.
From the fork epoch on, a read succeeds exactly for an epoch from one before the current to one after. They need `MIN_SEED_LOOKAHEAD = 1` and `ATTESTING_SET_EPOCHS = 3`, both preset facts. The upgrade fills the window, the update moves it on by one, and every other step keeps it (`RingHolds.of_setsKept`). The window starts trivially before PQ.
- `Run.attestingSetsWellFormed`: a run keeps its attesting sets well formed when `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` (1 + 1 ≤ 4 on mainnet and minimal). Before PQ no set is read. `upgradeToPq_attestingSetsWellFormed` covers the upgrade. From PQ, `AttestingSetsWellFormed.of_kept` carries the bundle over every step that keeps the set reads (`SetsKept`, from `setsKept_processBlock` and `setsKept_epochStage`), with ActiveKept's per-step law for activity. The update re-establishes it inside the epoch.
  To prove `SetsKept` over the epoch stages, `EpochBaseLaws` now extends `EpochCoreLaws` (its laws less the two writes of the update), and `EpochFrameBaseLaws` extends `EpochFrameCoreLaws` likewise. The theorems that read no update write moved to the core namespaces. Field notation follows the parents, so every instance and reader keeps its syntax.
- `AttestingSetsWellFormed` gains `tagged : AttestingSetsTagged` (r687): every held set with a member has an epoch at most `MIN_SEED_LOOKAHEAD + 1` after the current one.
  The update (`AttestingSetsTagged.of_processAttestingSetUpdate`) and the upgrade writes establish it, and `AttestingSetsTagged.of_kept` carries it across every step that writes no set and does not lower the current epoch. `AttestingSetsWellFormed.of_writeCircular` takes the window of the written epoch as a premise.
- `Transition.EpochPending` reads the exit-at-once arm (r681).
  A kernel-checked control lemma shows that the exit arm changes the `depositTargetStatus` of the deposit's key.
  From PQ, a new validator that exits at once has the current epoch as its exit epoch, which is below the far future whenever the current epoch is (the control's condition `getCurrentEpoch added < FAR_FUTURE_EPOCH`). Its key's `depositTargetStatus` then turns from `(false, false)` to `(true, w < nextEpoch)`, where `w` is its withdrawable epoch. The pass reads each status where it reaches the deposit, so a later deposit to that key in the same pass reads the new status.
  `depositTargetStatus_applyPendingDeposit` keeps every key, or from PQ changes only the deposit's own key when no validator had it. `_of_lt_pq` keeps the old equation.
  `PassPendingDepositsFacts` takes `statuses`, the tests where the pass reads each deposit (`statusesAt`), with `statusStart` relating them to the start. `used`, `appliedFilter` and `movedFilter` select by `statuses` (`selectByStatus`). `statusOk` is unchanged. `filters_of_lt_pq` gives the old start-of-pass filters.
  `processPendingDeposits_postponed` selects by `statuses`. `processPendingDeposits_postponed_of_lt_pq` keeps the old statement, and `processPendingDeposits_postponed_epochs` takes `fork < .pq`.
- `Transition.Committees` reads the attesting set in place of the attester records.
  From PQ, `getActiveValidatorIndices` and `getActiveValidatorIndicesChecked` read `getAttestingSet` of the epoch. So `ForkActiveAt`/`ForkActiveKept.getActiveValidatorIndices_eq` and `…Checked_eq`, `CommitteesKept.of_eq`, `CommitteesKept.of_forkActiveAt`, `getAttestingIndices_eq_of_eq` and `getAttestingIndices_eq_of_forkActiveAt` take `sets`, equal reads of that set, in place of `records`. The new `getAttestingSet_eq_of_ring` discharges it from equal fork epochs and rings.
  `CommitteesKept.of_seed` and `getAttestingIndices_eq_of_seed` drop their `active` premise, which the committees no longer read: they read only the checked indices and the seed.
- `Transition.WithdrawalAmounts` and `Transition.BalanceCappedWithdrawals` follow the sweep of e181c0d1e (r650, r652): the sweep reads `sweepMaxEffectiveBalance` at every fork, with no freeze cap.
  `SweepCap` is that cap at every fork, with its signature unchanged.
  `getValidatorsSweepWithdrawals_loop_capped`, `getExpectedWithdrawals_capped` and `processWithdrawals_capped` drop their `frozen` premise on active validators without a seat, so each statement is stronger; `below : cap ≤ sweepMaxEffectiveBalance` suffices.
- `Transition.WithdrawalsPass` reads the same sweep: its totality loop drops the PQ branch on `getEffectiveBalanceCap`.
- `Transition.PaymentReleaseRun` and `Transition.PaymentFactsRun` follow the upgrade through the consolidation merge (r761): `PaymentFacts.upgradeToPq` and `ForkedPaymentFacts.processUpgrades` take `positive : preset.PaymentQuorumPositive`, which `BuilderDebtCovered.upgradeToPq` already read, and keep their conclusions.
  The upgrade keeps each pending payment or clears it (the private `paymentAt_upgradeToPq` in `PaymentReleaseInvariants`), and queues only nonzero payments.
- `Transition.EpochUpdates` follows the update and the registry pass of e181c0d1e (r650, r664): `UpdateHysteresisAt` reads `withdrawalMaxEffectiveBalance` at every fork, `processRegistryUpdates_ok_of_pq` gives the Electra pass with the computed activation epoch, and `sameSizes_seatPass` is retired with the seat pass.
  `hysteresis_of_updateHysteresisAt` and `processEffectiveBalanceUpdates_hysteresis` drop their premise `fork < .pq` and hold at every fork.
  `processRegistryUpdates_ok_of_electra` and `processRegistryUpdates_invariant_of_electra` drop it too and hold from Electra onward, including PQ.
- `Gossip.Attestation` follows the checked committee count of the gossip checks (ring mirror, 0ea9ee01d on). From PQ `get_committee_count_per_slot` raises when the state does not hold the attesting set, so the checks read `getCommitteeCountPerSlotChecked`. Every validation lemma keeps its statement (r693). The proof reads the count only when the target epoch is the epoch of the slot. In that case the successful `getBeaconCommittee` premise already read the same count (`getCommitteeCountPerSlotChecked_of_getBeaconCommittee`, `Proofs.Accessors`); otherwise the epoch check rejects first. `validateAggregateInCommittee_eq_accessors` now reads the checked count of the target epoch, as the check does. The PQ validator `validateSingleAttestationPq` has no proofs yet.
- `Transition.EpochRewards` follows the rewards of ff6b25d3e (r676): from PQ `scaleOrbitDeltas` visits each entry of the previous epoch's orbit and sets that validator's flag reward and penalty `delta` to `floor(delta * C / K)` in 64-bit checked arithmetic (`C` the orbit's candidate count, `K` its size), so a validator listed twice is scaled twice and an empty orbit leaves the deltas unchanged; the inactivity deltas are not scaled, and the base reward total is `getTotalActiveStake`.
  New: `processRewardsAndPenalties_altair_steps` gives the raw flag deltas, the applied ones (the raw ones scaled from PQ, the raw ones before) and the inactivity deltas; `_sameSizes` and `_frame` read it and keep their statements.
  `processRewardsAndPenalties_balances_of_altair` gains the raw deltas and the scaling relation: it states the balances over the applied deltas, which are the raw ones only before PQ.
  `getFlagIndexDeltas_reward` keeps its statement: the participant's summed balance names its validator, where the old proof read it from the active indices.
  `eligibleAtPosition_active_or_slashed` gains `activeSets : AttestingSetsActive state`: from PQ an attesting index is active only by that invariant.
  `le_getBaseRewardTotal` gains `activeSets`: from PQ the active balance sums the attesting set and the base reward total sums every active validator, so the members must be active. `getFlagIndexDeltas_rewards_le` gains `activeSets` for it.
  `processRewardsAndPenalties_measure_le`, `_balanceSum_le`, `_measure_le_of_participating_le` and `_balanceSum_le_of_participating_le` gain `before : fork < .pq`, with their conclusions unchanged; they are interim pre-PQ corollaries. From PQ an orbit reward is `floor(reward * C / K)`, and `C / K` can exceed one, so the raw bound fails. A separator: one 32 ETH validator, orbit `[0]`, `C = 2`, all flags set; the raw reward, 9,659,817 Gwei, is exactly the old ceiling, and the scaled reward is 19,319,634 Gwei. The PQ bound is the orbit-scaling form (r658, r659; `OrbitScale`, `work/caspar/pq-ring-port-orbit-scale`) and is **open** in this module.
  `processReserveRewards_rel` is retired with `processReserveRewards`, which the ring removes; the orbit scaling inside `processRewardsAndPenalties` replaces the reserve's pay, and `processRewardsAndPenalties_altair_steps` states it.
- `Transition.Requests` follows the consolidation pass of e181c0d1e, which has no freeze cap: a transfer is a debit and then a credit at every fork.
  `increaseFrozenEffectiveBalance_cases` retires. `passPendingConsolidations_of` drops its `frozen` callback, and its conclusion is unchanged. `PassRegistry` keeps its statement.
- `Transition.Totality.EffectiveBalances` follows the update of ff6b25d3e, which is unchanged since e181c0d1e (r680): `effectiveBalanceUpdateCap` is `withdrawalMaxEffectiveBalance` at every fork, and `CapReads` drops `records`.
  `processEffectiveBalanceUpdates_effectiveBalance_eq` and `processEffectiveBalanceUpdates_effectiveBalance` drop `fork < .pq` and hold at every fork, `updateEffectiveBalance_transplant` and `processEffectiveBalanceUpdates_congr` drop their slot-and-records premise, and `effectiveBalanceUpdateCap_congr` drops its `CapReads` premise and takes the two states explicitly.
- `Transition.Totality.RegistryPq` follows the registry pass of ff6b25d3e (r681): `processRegistryUpdates_total_of_pq` is the Electra pass with the computed activation epoch, and `seatPass_total_of_pq` is retired with the seat pass.
  `processRegistryUpdates_total_of_pq` drops its conjunct that attester records follow activation, since the ring has no records.
  On the ring that role belongs to `AttestingSetsActive`: every attesting-set member is active at its epoch.
  `AttestingSetsActive.of_processAttestingSetUpdate` keeps it across the attesting-set update, and `AttestingSetsActive.of_processRegistryUpdates` across the registry pass.
  The latter assumes each held non-empty set is tagged before the current epoch plus one plus `MAX_SEED_LOOKAHEAD`: the pass starts no exit earlier, and it activates only validators that were active at no epoch.
  `AttestingSetsActive.of_processRegistryUpdates_of_window` discharges that from the epoch update's window, each held non-empty set tagged at most `MIN_SEED_LOOKAHEAD + 1` after the current epoch, with `Preset.SeedLookaheadsOrdered` (proved for mainnet and minimal by `decide`). The window joins L7's `AttestingSetsWellFormed` (r687); the `_of_wellFormed` form follows once L7 names the field.
- `Totality.Consolidations` follows the same pass: `passMoved` replays a debit and a credit at every fork, and `passPendingConsolidations_effectiveBalanceSum_le` keeps its type.
  `processPendingConsolidations_total` drops its PQ premise `room`, which only the frozen raise read; its conclusion is unchanged.
- `Transition.Totality.RegistryElectra` follows L7's attesting-set premises (r643 class b, r684): `initiateValidatorExit_total_of_electra`, `foldlM_updateRegistryEntryElectra_exits` and `foldlM_updateRegistryEntryElectra_total` take `inRange : AttestingSetsInRange state` and `held : AttestingSetHeld state (getCurrentEpoch state)` from PQ, since the exit churn reads the current attesting set.
  Each has an `_of_lt` corollary with its old statement before PQ, and `processRegistryUpdates_total_of_electra` keeps its statement.
  `RegistryPq.processRegistryUpdates_total_of_pq` takes the same two premises and drops `summed`, which `carried` implies.
  On runs, `inRange` comes from the `inRange` field of `Run.attestingSetsWellFormed`, and `held` for the current epoch from `Run.attestingSetHeld_current`, as for FfgStake; `AttestingSetsWellFormed` has no held field.
  Until those land, the two premises are open on runs.
  `processRegistryUpdates_total_of_pq` also drops `maximum`, which only the churn before Gloas reads, and the shared proof takes it as `fork < .glamsterdam → …`.
  The readers EpochElectra:526, ChainBlock:1162 and EpochExits:1004, which must now supply the pair, are not verified.
- `Transition.Totality.PqDepositQueue` (r692): `PqDeposits.consolidationChurn_total` takes `inRange` and `held` from the current attesting set (r643 class b), since the PQ consolidation churn reads the total active balance.
  It is a PQ-only statement (`pq : .pq ≤ fork`), so an `_of_lt` corollary would be vacuous and none is added.
  `moveToAttestingSet_total` and `replaceAttestingValidator_total` are retired with the seat refill. On the ring the attesting-set update (`processAttestingSetUpdate`, core entry by `getCoreEntryChurnLimit`) admits validators and books no consolidation churn.
  No totality lemma for `processAttestingSetUpdate` exists on pq-ring 165eb0c8f; that totality is open.
- `Transition.Genesis` follows the checked genesis test of the ring: `isValidGenesisState` returns `Except AccessorError Bool`, since it reads the checked active indices.
  `isValidGenesisState_iff` states `= .ok true` and takes `within : state.RegistryWithinLimit` and `held : AttestingSetHeld state GENESIS_EPOCH`; its right side is unchanged.
- `Transition.Totality.Genesis` and `Transition.Totality.RegistryLoadUpgrades` read the ring (r702); proofs only, with no statement changed. At genesis, before Altair, the exit-at-once arm of `applyPendingDeposit` cannot occur, and it keeps the slashed balances at every fork. `upgradeToPq_registryLoad_le` reads the upgrade through the consolidation merge: `upgradeToPq_validators_size`, `mergeConsolidationRegistrations_shape` and `restartDepartureQueues_frame` keep the registry size and the deposit queue.
- `Transition.Upgrade` `UpgradeFrame.invariant` drops its `records` premise with the retired `RecordsKept`; the upgrade invariants keep their statements.
- `Transition.BalanceNotRaised` follows the ring epoch (r628, r629): `seatPass_kept` and `seatPass_fields` retire with the seat pass, and `processAttestingSetUpdate_kept` and `processAttestingSetUpdate_fields` give the same conclusions for the attesting set update.
  `balanceNotRaised_processEpochAltair` loses the reserve state and its edge, which retire with the reserve rewards; its balance bound starts at the rewards.
- `Transition.InactivityLeak` follows the orbit scaling of the flag deltas (r720).
  The new `orbitScaleAt state j x` applies `x ↦ x * C / K` (rounded down) once for each occurrence of position `j` in the previous epoch's orbit, with `C` its candidate count and `K` its size, as `scaleOrbitDeltas` does; before PQ it is `x`.
  `processRewardsAndPenalties_of_leak` keeps its hypotheses, and its balance equation applies `orbitScaleAt` to the source and target weights; the inactivity penalty stays unscaled. It adds no Nodup or run premise: a repeated orbit index is scaled once per occurrence.
  New: `orbitScaleAt_of_lt` (identity before PQ), `orbitScaleAt_of_not_mem` (identity outside the orbit), `orbitScaleAt_zero`, and `le_orbitScaleAt`, which gives `x ≤ orbitScaleAt state j x` only under `K ≤ C`, since `C` is unconstrained (r720: `C = 0` takes a raw 1 to 0).
  `processRewardsAndPenalties_of_leak_voter` keeps its statement.
- **`Transition.PendingConsolidations`: the withdraw order across the PQ upgrade, fixed in the spec at 8044f5612** (r808; before it, r754 recorded the defect). The restart of `earliest_consolidation_epoch` at the upgrade let a source queued behind a carried one withdraw first and voided its consolidation (pyspec repro r757).
With the fork at epoch e on mainnet constants, a carried source A ends with withdrawable epoch at most e + 16384.
A source B queued after the fork gets withdrawable epoch about e + 261.
So B is fully withdrawable while still queued, and its entry later moves a zero balance.
Since 8044f5612, `upgrade_to_pq` carries `consolidation_balance_to_consume` and `earliest_consolidation_epoch`, and only the exit queue restarts; since 1747ff569 neither queue restarts.
  So `PendingConsolidationsOrdered` keeps its pre-r754 statement at every fork: `bound < v.withdrawableEpoch` and `PendingWithdrawOrdered` hold with no fork guard. At the upgrade, every unslashed carried source's withdrawable epoch moves to `min(old, e + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)`, and a slashed source keeps its withdrawable epoch. That keeps the queue order and the cap against the carried earliest epoch, and an unslashed source stays past `bound` since that delay is positive.
  The merge moves a consolidation into a merged source to that source's target (`mergeConsolidationRegistrations_retarget`, new in UpgradeMergeFacts: sources stay, a new target is in the registry and holds a registration). A run keeps the pair apart because a registered validator has no exit (`RegisteredValidatorsEligible`) and a pending source has one; an arbitrary state can merge `(0, 1)` into `(0, 0)` (`review/pq-ring-pending-consolidations/MergeSelfControl.lean`, arbitrary-state control).
  Retired with the ring upgrade: the private `upgradeToPq_pendingConsolidations` and `upgradeToPq_copied`, which the merge and the restart falsify, and `pqSignerIndices_registered`. `Transition.PqRanking` retires `pqSignerIndices_eligible`, `Run.pqSigner_afterSlot`, `pqSignerIndices_size` and `pqSignerIndices_priority` (R1, r814): they describe `pqSignerIndices`, which the ring removed, and nothing reads them. Their ring analogues are lane E's U1–U5 on `computeUpgradeAttestingSet`. `computeValidators_candidate_iff` and `computeValidators_rankedPrefix` stay.
- **The fork-choice voter set** (7f27e3d9f).
  `ForkChoice.Head` and `ForkChoice.AttestationScores` state the score over `forkChoiceBalances`: the unslashed active validators before PQ, and from PQ the unslashed validators of `getForkChoiceIndices`. `forkChoiceBalances_of_lt` and `forkChoiceBalances_ok_of_getAttestationScore` are new, and `unslashedActiveBalances_ok_of_getAttestationScore` keeps its statement.
  `ProposerHead` `isHeadWeak_ok_iff` (accepted, r710): from PQ an equivocator counts toward a weak head only if it is a voter of fork choice in the justified state, as `is_head_weak` at spec 1dd41bfa6 reads it; before PQ every equivocator of the head's committees counts, as before.
  `FastConfirmation.Basic` restricts to before PQ the statements of the head-state shuffle and of the whole-epoch shortcut: `computeCommitteeWeightBetweenSlots_of_covered`, `mem_getSlotCommittee`, `mem_getCommitteesBetweenSlots`, `mem_getCommitteesBetweenSlots_of_active`, `getCommitteesBetweenSlots_exists` (in place of `AttesterRecordsUnique`), and the two `_congr` lemmas, whose count premise is now the checked count. `computeAdversarialWeight_of_gt` takes the voter read from PQ.
  The delayed case of `getForkChoiceIndices` (the core of the state's epoch only) is not shown sound; readers that need it take it as an explicit hypothesis (r684).
  `ForkChoice.Supporters` (option (A), r708): `supportersOf config state node` is the voters that `forkChoiceBalances` reads whose vote counts for the node, and `∅` when that read fails. Both stake lemmas hold at every fork: `stake_supportersOf` (their stake is the score) takes no new premise, and `stake_supportersOf_eq_sum` takes a successful read of the balances (`forkChoiceBalances config state = .ok balances`) and sums over them. `voteCountsFor_of_mem_supportersOf` is unchanged.
  `attesting_of_mem_supportersOf` and `isActiveAt_of_mem_supportersOf` keep their conclusion, that a supporter attests (is active) in the state's epoch J.
  They take no voter premise: the attesting form needs only the registry within its limit, and the active form adds `AttestingSetsActive`.
  From PQ a successful voter read returns only the current core, and the core belongs to the current attesting set.
  So the supporter attests without the premise.
  `ForkChoice.Ghost`: `computeProposerScore_exists` takes `fork < .pq` and no attesting-set premise (r776). From PQ, `computeProposerScore_exists_of_pq` follows the committee fraction over the next epoch: it takes a checked `getCurrentEpoch state + 1 = next`, `AttestingSetHeld state next` and the registry within its limit.
  It also takes the stake of `getActiveValidatorIndices state next` at most the cap, with the same `ProposerScoreFits` arithmetic. `getAttestationScore_eq_weight_of_reads` states the score as the weight of the new `Store.forkVoters config state`, the positions of the voters of fork choice (none when their read fails), and `forkVoters_of_lt` equates it with `voters state` before PQ. The pre-Gloas `getAttestationScore_eq_weight` keeps its statement over `voters state`.
  `ForkChoice.PayloadGhost` and `ForkChoice.ProposerBoost`: the Gloas GHOST-equivalence theorems, which cover PQ, state their weights over `store.forkVoters config state`, and `stakeAgainstNode` takes the config and counts the fork-choice voters. Between Gloas and PQ these are `voters state` by `forkVoters_of_lt`. The pre-Gloas theorems keep `voters state`.
  `FastConfirmation.Indicators`: from PQ the committee weight and the node support count a committee member only if it is a voter of fork choice. `stake_le_computeCommitteeWeightBetweenSlots_of_reads` and the voter characterization of `exists_stake_of_getNodeSupportBetweenSlots` say "active before PQ, a voter from PQ", with no premise. `stake_le_computeCommitteeWeightBetweenSlots`, whose members attest in J, takes `ForkChoiceVotersCover`: from PQ every validator attesting in J is a voter. **Counterexample without it:** when the state is delayed only the core of J votes, so an orbit member of J attests and is not weighed. `attestsIn_of_attesting`, `exists_attesting_of_attestsIn` and `stake_le_computeCommitteeWeightBetweenSlots_of_covered` take `fork < .pq`; Indicators no longer reads the PQ branch of `attestsIn`.
  `FastConfirmation.Sets` (option (A)): the new `countedMembers config` is the committee members the store counts, active before PQ and from PQ held voters of fork choice. `equivocatorsOf` and `parentVotersOf` take the config and build on it, so `stake_equivocatorsOf` and the discount's stake equation hold at every fork. `countedMembers_subset_activeMembers` takes no premise, and the Lemmas 4 and 3 theorems take `ForkChoiceVotersCover` over the active members of the committees; the whole-epoch one holds before PQ. The discount witness `exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount` takes the voter read, since the empty range reads it; the bound `le_honest_parentVotersOf_of_computeEmptySlotSupportDiscount` does not (r783): at the slot after the parent its discount is zero, and otherwise the store's support read gives the voters.
  `DirectSafety.Identity` (r783): `selected_vote_key` takes `start : AttestingSetsInRange g.state`, the run's start with every attesting-set member in its registry, so that a voter of the run is a position of the registry where it votes. `Run.attestingSetsInRange` carries the range alone along a run, without the lookahead bound of `Run.attestingSetsWellFormed`. `DirectSafety.Fields` passes `AttestingSetsInRange.of_lt` at the phase-0 genesis, so `quorum_attestations`, `view_quorum_attestations` and `DirectSafety.Parameters` keep their statements.
  `FastConfirmation.Supporters`: `isAncestor_getHead_of_duty_support` takes the voter read and states its honest duty majority over the voters of fork choice.
  From Gloas the GHOST weight counts `forkVoters`; before PQ the read is the active, unslashed list.
- **Scope limit, fast confirmation across the upgrade** (r705, ring 0272625d3): a block is not fast-confirmed across the upgrade until the justified checkpoint reaches it, because pre-upgrade committees read as empty from upgraded states. The proofs make no fast-confirmation claim across the upgrade; the Basic lemmas above hold before PQ, and their PQ forms are follow-up rows.

- **`MaxEffectiveBalancesAligned` gains a fourth conjunct** (`Proofs/Accessors`, r663, accepted by 8a4e; ported to the ring unchanged): `MAX_EFFECTIVE_BALANCE_PQ % EFFECTIVE_BALANCE_INCREMENT = 0`.
  - Why: the merge sets a target's effective balance to `min(b − b % inc, MAX_EFFECTIVE_BALANCE_PQ)`, so with the PQ cap off the increment grid `UpgradeFrame.aligned` (`EffectiveBalancesAligned` kept across an upgrade) is false.
  - Control (kernel-checked on main line, `review/pq-upgrade-readers/AlignedCapControl.lean` at 389128f01, 8a4e's example; not copied to the ring): the minimal preset with a 2048.5 ETH PQ cap and its 1 ETH increment; a 2040 ETH compounding target takes a 9 ETH source, so its balance is 2049 ETH and its effective balance 2048.5 ETH, a remainder of 0.5 ETH. The three old conjuncts, `CapOrder.pq` and the two-byte bound hold, and every successful upgrade of that state fails `EffectiveBalancesAligned`.
  - **Narrowing, generic presets only:** every statement that takes `MaxEffectiveBalancesAligned` now also requires the PQ cap to be a whole number of increments. This includes the consumers that never reach PQ (pre-PQ fork choice, direct safety, totality and invariant statements), which do not use the conjunct. Mainnet and minimal satisfy it (`maxEffectiveBalancesAligned_mainnet`, `_minimal`, still `by decide`).
  - Where `CapOrder` is in scope, the conjunct is `CapOrder.pqStored.2` (Totality/Bound), not a new assumption.
  - Positional readers moved from `.2.2` to `.2.2.1`: `withdrawalMaxEffectiveBalance_aligned` (Accessors) and ExitCharges `cap_values_aligned`.
- `Transition.ForkBoundary` reads the ring's PQ upgrade through the merge (L2's main-line 167c67166 with `Transition.UpgradeMergeFacts`), proof only. On the ring `upgradePqValidator` takes no finalized epoch, so `UpgradeMergeFacts.upgradePqValidator_exit` takes none either, and the upgrade's frame reads the builders by count, since `computeBuilders` may lower a builder's withdrawable epoch.

- `Transition.ActiveKept` follows the ring epoch: from Electra, PQ included, the registry pass activates after the fixed epoch, so one `BlockKeeps` law covers every stage of every fork.
  `stepKeeps_seatPass` and `replaceAttestingValidator_of` retire with the seat pass; `stepKeeps_processAttestingSetUpdate` covers the attesting set update, and `activeKept_epochTrace` gives activity kept along any trace of epoch stages from Altair, such as the prefix up to the update.
  `getAttestingIndices_eq_of_foldlM` takes `sets : SetsKept state first` in place of the retired attester records, from `Transition.SetsKeptBlock` (`setsKept_processBlock` and the steps before the votes).
  `upgradeNext_validators_of_pq` states the validators through the consolidation merge (L2's r672 form, ported unchanged); `ChainStep.exit_assigned_activated` keeps its statement.
- `Transition.EligibilityAssigned` and `Transition.EligibilityAppended` follow the registry pass of 0272625d3, which is the Electra pass at PQ and so activates.
  Q at PQ's registry stage now needs a finalized epoch below FAR, as before PQ. The arbitrary-state control is `review/pq-ring-registry-q/RegistryQControl.lean`: a 16 ETH validator with no eligibility epoch is activated when the finalized epoch is FAR (`entry_breaks_q`, `registry_breaks_q`), and the same stage keeps Q with the finalized epoch 8 (`registry_keeps_q_of_finalized`). On a run the old checkpoints stay below FAR, so no run-level statement changes.
  `eligibleKept_processRegistryUpdates` and `activatedEligible_processRegistryUpdates_pq` take `finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH`.
  `eligibleKept_updateRegistryEntryElectra` (PQ, no premise) retires; `eligibleKept_updateRegistryEntryElectra_of_finalized` covers every fork.
  `eligibleKept_seatPass` retires with the seat pass. `processEpoch_of_stages_finalized` offers the finalized premise to `.registry` in place of `.seats`.
  `eligibleKept_upgradeToPq` keeps its `finalized` premise unused, since the ring's upgrade activates no one.
- `Transition.NearExitHandover` follows the same registry pass (r776; cross-family review pending, r890): `nearExitKept_updateRegistryEntryElectra` and `nearExitKept_processRegistryUpdates` take `finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH`.
  The control's state has its consolidation queue end at 0, below FAR, and the write keeps it, so the relation demands Q there, which `entry_breaks_q` refutes. The epoch, slot and transition forms already take the old checkpoints and keep their statements.

- `Transition.Totality.PqDepositQueue` (r692): `PqDeposits.consolidationChurn_total` takes `inRange` and `held` from the current attesting set (r643 class b), since the PQ consolidation churn reads the total active balance.
  It is a PQ-only statement (`pq : .pq ≤ fork`), so an `_of_lt` corollary would be vacuous and none is added.
  `moveToAttestingSet_total` and `replaceAttestingValidator_total` are retired with the seat refill. On the ring the attesting-set update (`processAttestingSetUpdate`, core entry by `getCoreEntryChurnLimit`) admits validators and books no consolidation churn.
  No totality lemma for `processAttestingSetUpdate` exists on pq-ring 165eb0c8f; that totality is open.
- `Transition.RegistryLifecycle` follows the ring epoch: the reserve and seat stages retire, so `EpochStage.Edge.records`, `EpochStage.records_other_of_mem` and `EpochTrace.records` exclude six stages (no `reserveRewards`), `EpochStage.Edge.records` and `EpochStage.Edge.validators_eq` drop their `seats` premise, and `registryLifecycle_seatPass` retires; the attesting set update keeps the five fields.
  The PQ upgrade reads the ring's `upgradePqValidator`, which takes no finalized epoch and keeps every activation: `upgradePqValidator_lowers_exit` and `upgradePqValidator_lifecycleTo` drop `finalized` (and `lowers_exit` its now-unneeded `assigned`), and `upgradePqValidator_lowers_activation` retires, since no activation is lowered.
  Through the merge, `registryLifecycleTo_upgradeToPq`, `RegistryLifecycleTo.chainStep` and `Run.registryLifecycleTo` take L2's `registered : RegisteredValidatorsEligible` premise (main-line dee774720, ported), with `ChainStep.registeredEligible` and `Run.registryLifecycleTo_of_genesis`.
- `Transition.PartialWithdrawalQueue` follows the ring epoch and deposit (R3, r800; head 6d5433a26). `rewards_departureQueues` reads the orbit-scaled flag deltas, `pendingDeposit_departureQueues` covers the PQ exit-at-once arm (a direct `setValidator`, outside the exit queue), and `passPendingConsolidations_departureQueues` drops the frozen-raise branch. **Retired:** `departureQueues_frozen`, since `increaseFrozenEffectiveBalance` left with the seat pass and freeze; nothing read it. No other statement changes.
- `Transition.ValidatorCaps` follows the ring's `CapStep.run` (R3, r800, r807). `Run.effectiveBalance_le_capBoundAt` and `Run.effectiveBalance_capped` read `CapStep.run_of_genesis`. `Run.compounding_of_exit_assigned` and `Run.validatorCap_mono` keep their statements on a run from any start: they read only the cap bound, an assigned exit and the credentials, which the PQ upgrade keeps without the start's registrations (`CapsRise`, private). A merged source may take the upgrade epoch as its exit, and a successful upgrade computes the first exit epoch after it (`upgradeToPq_departureQueues`), so that epoch is not `FAR`. No statement changes.
- `Transition.DepartureQueue.Charges` and `Frames` follow the ring (R3, r811, r816, r820). No public statement changes. On the ring no PQ step moves an existing validator's assigned exit: the seat, unseated-entrant and reserve exits are retired, and the exit-at-once deposit writes only the exit of the validator it appends. The only exit outside the queue that an existing validator takes is the upgrade's: the consolidation merge sets a source's exit to the upgrade epoch (`MergeCap`), and `upgradePqValidator` keeps an exit or lowers it to that epoch, which is the PQ fork epoch. So the step relation keeps only the exit, and the run theorems (`Run.departure_charge_of_assigned`, `Run.departure_charge_exit`, `Run.departure_baseline`) prove the fork-epoch case of `PqUnqueuedExit`. The private `PqUnqueuedExit.of_kept` is retired: a5f9's example (exit 10, eligibility 11 to 10, activation 25) refutes it, and the registry pass's eligibility write refutes it on an actual step.
- The seat bookings of `DepartureQueue` retire with the seat pass (R3, r777). On the ring the attesting set update pays entry from `coreEntryBalance`, so no step books a seat in the consolidation queue and no step gives a first attester record an exit.
  - **Retired:** `Step.handoverCharges`, `Run.handoverCharges`, `HandoverCharge`, `HandoverCover` and its laws (`SeatCover`), and the handover conjunct of `SeatStep`. Each states a fact about attester records and seat handovers, which no longer exist.
  - `SeatBlock` is ported, not retired: it proves the PQ block's departure coverage. Its churn-at-input argument now reads the attesting sets, which a block keeps (`SetsKeptBlock`), and the registry size, which no PQ block step changes, in place of the attester records.
- **Retired with the ring (R3, r825, r833):** `DepartureQueue.SeatEpoch` and `DepartureQueue.SeatRecords`. Neither had a public declaration, and only `Seats` imported them. SeatEpoch traced the departure queues through the seat pass, the prune, the frozen raise and the unseated entrants, and SeatRecords traced the finite exits of first attester records; the ring has none of these. The PQ epoch's departure calls come instead from `Sites`' Electra epoch path, which now holds at every fork from Electra (`epoch_departures`): an epoch calls the exit queue only in its registry pass, each call at the exit churn of the epoch's input, and keeps the consolidation queue. The two PQ stages, the attesting set update and the preregistration expiry, write no queue and no exit, and the stages before the registry pass keep the attesting sets.
- `LivenessContinuation.exists_epochContinuation` takes no `AttestingSetsInRange` premise (R2, r903, r906; dropped by R4b's flag-position 371d1ad0f, r948): from Gloas a block keeps each target flag at any position, and before Gloas a committee member is a registry position by `.of_lt`. See "Included target votes at PQ" under Open mirror gaps. It takes one new premise, `seedLookahead : MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` (`Preset.seedLookahead_mainnet`, `_minimal`), for L6's `Run.Honest.vote_eq`, which reads `shared.attestingSetsWellFormed seedLookahead (.of_lt …)` (r923). **PlausibleLiveness, which discharges it, is unbuilt on pq-ring f0ec28a7e** (r940), blocked by `DirectSafety.IntervalBounds`.
- `DirectSafety.FundingEpoch` follows the ring (R2, r873 §E). The funding replay has no seat pass and no reserve rewards, so `funding_before_of`, `funding_epoch_of` and `funding_epoch` return to their pre-PQ premise lists. `funding_before_of` drops `seats`, `reserve` and `bounded`, and its `ordinary` premise no longer excludes `.reserveRewards` or `.seats`. `funding_epoch_of` loses the same exclusions, and `funding_epoch` drops `signers` and `settled`, which only the reserve event needed. These are strengthenings (r890). The readers `FundingSlot` (:404) and `Apriori.Penalties` (:1120, :1179) pass the old premise lists and are the next layer (R2).
- `DirectSafety.FundingSlot` follows the ring's PQ upgrade merge (R2, r873/r875). The merge moves each consolidation source's balance to its target, so the upgrade can raise the funded stake by the balance it credits; the replay already records it as the one `.crossing` event, bounded by `mergeLimit`. `funding_slot_of`'s `upgradeBound` now reads the upgrades' crossings, `potential y ≤ potential advanced + (crossings.map fundingCredit).sum`, and `funding_slot` drops `signers` and `settled` after `funding_epoch`. The merge step is proved per position: one counted after the merge was counted before (the merge keeps activations and exits only at the current epoch), and its `max(effective, balance)` rises by at most its balance rise (a written effective balance is at most the balance). Reader `IntervalBounds:70` passes the dropped `signers`/`settled`.
- `DepartureQueue.Sites`: from Gloas every prefix of a block up to a consolidation site keeps the attesting sets and the registry size of the block's input, proved from the request handlers that prefix runs: a deposit request only queues a pending deposit (`processDepositRequest_registry_balances`), and the withdrawal and consolidation requests write registry entries in place (`sameSizes_*`). With one registry size an index outside the registry fails both total reads alike, so `consolidationSite_rate` keeps its statement with no range premise. The builder requests and the Heze and PQ requests of the parent payload run after the consolidation requests (ParentPayload:166–181), so no site reads them, and this frame does not cover them.
- `DepartureQueue.PreElectra`: `activeCount_le_size` and `validatorChurnLimit_le_cohortCap` take `fits : .pq ≤ fork → activeCount s ≤ size` in place of the retired attester-record premise. Every caller is before PQ and passes the same argument. `fits` is sufficient, not necessary: a reader that needs only a bound on `activeCount` uses `validatorChurnLimit_le_of_active` directly, and a PQ caller discharges `fits` from `AttestingSetsNodup` and `AttestingSetsInRange` (`length_getActiveValidatorIndices_le`). Separator: without `Nodup`, an attesting set holding index 0 twice over a one-validator registry has `activeCount = 2 > 1`.
- **`ExitReserveBound` on the ring (L7, r830, r832, r837, r847; cross-family review pending, r890):** `Run.exitReserveWithin_le` and `Run.exitReserveWithin_le_of_runBounded` read R3's cut trace and hold from PQ again. **Builds on pq-ring c64d57ac7.**
  From PQ the bound adds one exit window: the churn of the restarted exit segment plus one overshoot; before PQ it is unchanged.
  The blockers at f0ec28a7e (`DirectSafety.IntervalBounds`, `Transition.RegistryKept`, the undeclared `isAttestingValidator_eq_true_iff` read at r936) and at 273d555cd after L7's e7aef964c (`DirectSafety.IntervalBounds`) are resolved.
  PinJustified (L7, 00787d5bb), blocked by IntervalBounds and HistoricalCoverage, builds with them.
  - The near exit reserve counts exits only, on every fork (group 1's `exitReserveWithin`, r832). It counts the voters with an assigned exit `c < exit ≤ c + n`, with the same voters and effective balance weights. So it bounds a smaller quantity than all voter departures: from PQ an orbit redraw or a core displacement leaves the voter set without an exit, and the reserve does not count it.
  - **Why every window member is charged:** the attesting set update pays core entry from `coreEntryBalance` and writes no validator. The only exits PQ writes outside the queues are at most the current epoch: the upgrade's merge and lowered exits, and a new validator that may not enter. So every exit in the window comes from a queue call.
  - **The restart, once:** the exit trace splits at the run's Heze→PQ upgrade (`Run.PqUpgrade`). The calls after the cut start from the restarted queue, whose carry is the exit churn of the PQ state, a state of the run. So from PQ the right-hand side adds `capMaxAt preset fork + epochs * exitCapAt T`: one more window of exit churn and one overshoot. Before PQ it is unchanged. **Since 1747ff569** the upgrade carries the exit queue, and the calls after the cut start from the churn the earlier calls leave; the statement and its PQ term stay ([key-model entry](#the-upgrade-carries-the-departure-queues-and-rewrites-the-keys-of-pending-deposits)), but the tight forms `Run.exitReserveWithin_le_tight` and `Run.exitReserveWithin_le_of_runBounded_tight` state the bound without it, and the PQ term survives only in the corollaries `Run.exitReserveWithin_le` and `Run.exitReserveWithin_le_of_runBounded` ([The near exit reserve bound drops its PQ term](#the-near-exit-reserve-bound-drops-its-pq-term)).
  - `risesHandover` is dropped, a strengthening; no reader is outside the file. `booked` is dropped too (r936), since no ring epoch books a consolidation and the proof never read it.
  - **r936 (aea8 rejected 50d0f279c):** `active_of_attestingAtFork` is dropped. It was false from PQ, where attesting means membership of an attesting set (`review/pq-ring-exit-reserve-bound`), and it cited a lemma the ring no longer has. `mem_exitWindow` drops `indexable` and its activation conjunct: it reads the lookup, `exit ≠ FAR` and `c < exit ≤ c + epochs` from the window filter at every fork. The new `mem_exitWindow_activated` gives `activation ≤ c` only from `AttestingSetsInRange` and `AttestingSetsActive`. The bound never read activity, and the restart term is unchanged. Unbuilt on pq-ring 313853719: blocked upstream by RegistryKept (L8, 5db21bf62), IntervalBounds (L6) and the Apriori cone that `PinDriftBound.Keys` imports.
- `DirectSafety.CountPath`: `activeCount_le_refCount` takes `sets : AttestingSetsNodup x.state` in place of the retired `Invariant.records` (accepted provisionally at r897; **cross-family review pending**, r890). From PQ `activeCount` is the length of the attesting set, so the bound needs the set to repeat no member. New: `activeCount_le_refCount_of_lookahead` discharges `sets` on a run from genesis through `Run.attestingSetsWellFormed`. It needs `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD`, which holds on mainnet and minimal; `activeCount_le_refCount_mainnet` and `activeCount_le_refCount_minimal` discharge it, so a caller on a shipped preset carries nothing. Both readers, `Ceiling.windowAssignments_le_budget` and `Penalties.pre_cohort_cap`, are before PQ and pass `(AttestingSetsWellFormed.of_lt _ _).nodup` (R2).
- **Open PQ bound, owned by L7:** `ExitReserveBound`'s public bounds `Run.exitReserveWithin_le` and `Run.exitReserveWithin_le_of_runBounded` read `Run.departureCallTraces_seats`, whose handover clause is retired (r777). Until L7 restates them on the ring, charging the exit restart once at the `Run.PqUpgrade` cut, they are not established from PQ. **Unbuilt on pq-ring 4d876cf00** (r936): restored because its closure by 50d0f279c is not verified (r947).
- `DirectSafety.IntervalBounds`: `funding_step_of_run` keeps `delays : .pq ≤ a.fork → config.UpgradeDelayFits` from the posted form and drops its `roots` and `signers` premises. The proof reads only the delay inequality, for the pending consolidations of a slot (`pendingConsolidation_invariant`). R2's `funding_slot` (ffa021c8f, r902) no longer reads the signers or the activity of a slot.
  So neither dropped premise was read, and dropping them strengthens the theorem (r873).
  Its reader `Apriori/Branch.lean` drops the two arguments (lane D). The ring's `upgradeBalanceReplay` records the PQ merge of consolidations as a crossing event with limit `mergeLimit`, which may be positive. So the upgrade sites have two kinds of crossing (Dencun to Electra with limit 0, and Heze to PQ), and `Step.balanceEvents_credit_sources_any_fork` lists the crossing source after PQ. It and `Step.balanceEvents_withdrawals_any_fork` take no `registered` premise ([The DirectSafety recheck drops unneeded premises](#the-directsafety-recheck-drops-unneeded-premises)). Ported from R2's main-line draft aec596418 by a three-way merge.
- `Transition.ReachedExitKept` takes the same premise through the ring's merge and restart (main-line dee774720, ported unchanged): the merge raises a reached exit of an already-exited consolidation source to the upgrade epoch on an arbitrary Heze state.
  `upgradeToPq_reachedExitsKept` adds `RegisteredValidatorsEligible pre`. `upgradeNext_reachedExitsKept`, `ChainStep.reachedExitsKept` and `Run.reachedExitsKept` add the r668 guarded premise on their start, and the new `Run.reachedExitsKept_of_genesis run shared genesis` discharges it. No reader outside the file.
- `Transition.ValidatorStep` follows the ring: the seat, freeze and reserve steps retire, the deposit's exit-at-once arm is a cap step, and the PQ upgrade reads each validator through the merge.
  - `CapStep.unqueued` keeps only "an assigned exit stays assigned" (r784). It drops its two PQ conjuncts: a `PqUnqueuedExit` stays one, and an assigned exit with an activation of `FAR` keeps that activation. No reader outside the file used them.
    Lane E's constructed activation refutes the second for an arbitrary one-step frame: it writes an activation to a validator with an assigned exit.
    The revised order predicate of ActivationExitOrder is not preserved on an arbitrary row either (r784): take activation `FAR`, eligibility already finalized, and an assigned exit later than the computed activation and not `PQ_FORK_EPOCH`. Activation keeps the exit assigned, but none of the predicate's three disjuncts survives. The honest exit-at-once row does preserve it.
    The stronger reachability facts stay on `Run`.
  - `CapStep.upgrade`, `CapStep.processUpgrades` and `CapStep.run` take one premise when they reach PQ (r668, r673, r807): `registered`, the anchor's `RegisteredValidatorsEligible` when it is at Heze.
    `CapStep.upgrade` guards it by `t.val.fork = .pq`, the other two by `.pq ≤ t.fork`.
    `registered` rules out a stale, already-retired source whose epochs the merge overwrites (9762's case in r668).
    The upgrade epoch is never `FAR`: a successful upgrade computes `computeActivationExitEpoch` of it (`upgradeToPq_departureQueues`), so `epoch + 1 + MAX_SEED_LOOKAHEAD < 2^64` (r807). No `SLOTS_PER_EPOCH` premise is needed.
    Their conclusions are unchanged.
  - `CapStep.run_of_genesis` needs no premise: a genesis anchor is Phase 0, so `registered` is vacuous. `CapStep.run_of_lt_pq` needs none either, for a run that ends before PQ.
  - Open: a run from an arbitrary checkpoint anchor at Heze needs `registered` at that anchor, which the state alone does not give.

## The DirectSafety recheck drops unneeded premises

The cross-family recheck of the DirectSafety entries at pq-ring c64d57ac7 found five statements in `DirectSafety.IntervalBounds` and the `Internal` namespace of `PinDriftBound` that asked for more than their proofs need, or documented a case that cannot occur.
Each change below only weakens a premise or removes an unreachable disjunct, so each new statement implies the old one, and the build proves it.

- **`Step.balanceEvents_credit_sources_any_fork`** (`Proofs/DirectSafety/IntervalBounds`).
  - Old: the conclusion allowed `(.pq ≤ y.fork ∧ e.source = .reserve)` among the sources with credit, and the lemma took `registered : .pq ≤ y.fork → ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze`.
  - New: no reserve disjunct and no `registered`.
  - Why: no step records a reserve event (`Step.balanceEvents_no_reserve`, `IntervalFunding`), so the disjunct never held, and the docstring now says so. The source and fork classification of an event never read the registrations: a block event comes from the block's replay, an epoch event cannot be a withdrawal, and the upgrade replay records only `.crossing`.
  - Callers: `Step.balanceEvents_credit_sources_of_lt_hegota` and `Step.balanceEvents_credit_sources` drop the argument and one case.
- **`Step.balanceEvents_withdrawals_any_fork`** (`Proofs/DirectSafety/IntervalBounds`).
  - Old: took the same `registered`. New: takes none.
  - Why: the withdrawals event of a block comes from the block's replay, which reads no registration. Its in-file caller drops the argument.
- **The lifecycle keeps `registered`, privately.** `intervalLoss_step_sites` no longer takes it. The three lifecycle conjuncts of `intervalLoss_EventBetween` are guarded by `intervalLoss_Registered x y`, the same premise, and `intervalLoss_EventBetween.lifecycleTo` takes it. Only the upgrade to PQ needs it: there `compute_validators` can lower an exit, and the registrations bound which exits it lowers. `intervalLoss_SiteStep` takes a guard `P` (default `True`) on its lifecycle field, so the upgrade sites carry it and every other site is unchanged.
- **`PinDrift.Internal.cap_le_cap_of_run`** (`PinDriftBound/BalanceBounds`).
  - Old: `early : y.fork < .pq`. New: `range : y.fork < .pq ∨ .pq ≤ z.fork`.
  - Why: the old premise excluded every run that ends at PQ, but the cap falls only on a run that crosses into PQ. The pre-PQ arm is the old proof, and the PQ-start arm is the proof that `capCeil_path` already used (no upgrade is due from PQ, so each step keeps the key's own cap). A run from before PQ to PQ stays excluded: the cap can fall at the upgrade (the control under `PinDriftBound` follows the ring, above). `effective_le_cap_at` keeps `early`.
  - Callers: every caller passes `.inl`, and `capCeil_path` passes `.inr` from PQ.
- **`PinDrift.Internal.inactive_from_exit`** (`PinDriftBound/BalanceBounds`) and **`PinDrift.Internal.inactive_of_exited`** (`PinDriftBound/CreditBudgets`).
  - Old: `registered : ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze`. New: `registered : .pq ≤ y.fork → ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze`.
  - Why: a run that ends before PQ keeps each assigned epoch exactly (`Run.registryLifecycleTo_of_lt`), so it needs no registrations. A Heze-only run whose start has none is now covered.
  - Callers: the callers in `BalanceBounds`, `CreditBudgets` and `Whistleblower` pass `fun _ => toFin.registeredEligible h.genesis`.
- **Voters lemmas:** unchanged. `active_of_activeVoters`, `activated_of_activeVoters` and `activated_of_quorum` consume only the range and activity parts of `sets`, as the PinDriftBound entry says.
- **Review:** cross-family review pending.

## An exit before entry is a named PQ exception

- **Declarations:** `PqUnqueuedExit` and the new `ExitBeforeEntry` (`Proofs/Transition/PqUnqueuedExit`); `EpochStage.Edge.activationExitOrder` and `EpochStage.Edge.exit_withdrawable_delay` (`Proofs/Transition/ActivationExitOrder`).
- **Why:** from PQ a new validator that may not enter exits at once on deposit (spec e181c0d1e), and the registry pass may still queue and activate it after that exit. Control: `review/pq-ring-activation-exit-order/ExitAtOnceControl.lean` (queued at epoch 10, activated at 25; it predates cut 3c, cites the removed `mayEnter` branch, and is not built). Ruling r779 option 1, accepted in r784. Option 1 adds a third case to `PqUnqueuedExit`, `ExitBeforeEntry`.
In it the exit comes before the activation and the eligibility, and the withdrawable epoch is the deposit's delay after the exit (at least that if slashed). A spec fix that lets such a validator skip the queue (option 3) removes the case.
- **Change:** `PqUnqueuedExit` gains a third disjunct, `ExitBeforeEntry`: the exit comes before the activation and the eligibility; unless slashed the withdrawable epoch is exactly `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` after the exit, and at least that if slashed. The `Run.*` order, gap, delay and reached laws keep their text; their exception is wider by this case.
- **Proof:** a private pin joins the run invariant: from PQ an assigned exit before the activation is at most the current epoch, and is the PQ fork epoch or an exit before entry. The deposit's exit-at-once arm sets it, the queue and the PQ activation keep it, slashing only raises the withdrawable epoch, and the upgrade pins a lowered exit at the fork epoch and keeps an earlier one through the pre-PQ order.
- **Narrowing:** the two one-stage `EpochStage.Edge` lemmas take `fork < .pq`. From PQ one stage alone does not bound such an exit; only the pin of a run does. Their readers (`Apriori/Reserved/Epoch`, `ValidatorStep`) are before PQ.

## The per-validator fall and rise estimates break at the crossing for a merged validator

- **Declarations:** `effectiveFall_le` (`Proofs/Transition/EffectiveFall`) and `effectiveRise_le` (`Proofs/Transition/EffectiveRise`); new `Step.mergeLoss`, `Run.mergeLoss` (EffectiveFall), `Step.mergeGain`, `Run.mergeGain` (EffectiveRise), with `_append` and `_eq_zero` lemmas.
- **Before:** each validator falls by at most its computed fall, and the upcoming validators rise by at most the sum of crossings, bands and transfers.
- **After:** the per-voter fall adds `tailS.mergeLoss v`, and the summed rise adds `∑ tailS.mergeGain i` (r829 (ii), (iii)). Each term sums, over the slot steps of the branch whose upgrades cross into PQ, what the upgrades remove or add at that position, read from the step's actual `advanceSlot` output. It is 0 on a branch that ends before PQ (`_eq_zero`), so the one reader, `QuorumDriftBound`, keeps its statement.
- **Reason:** the merge sets a consolidation source's effective balance to 0 and recounts a target from the combined balance. The separator is a source and a target, each with 32 ETH actual and effective balance: the source ends at 0 with a fall gap of 0, and the target ends at 64 with no upward band crossed before the merge (r829, source-level, not an executed genesis run).

## The per-validator fall reads the orbit scaling and the voter's own cap from PQ

Integrator ruling and cross-family review pending (r890).

- **Declaration:** `effectiveFall_le` (`Proofs/Transition/EffectiveFall`).
- **Orbit scaling:** a new `{scale}` and `orbit : ∀ (pq : .pq ≤ P.fork) set, getAttestingSet P.state pq (getPreviousEpoch P.state) = .ok set → C ≤ max 1 scale * K`. From PQ the base penalty in `penalty` is `base i * max 1 scale`, matching the scaled down bound of EpochReads :463.
- **Cap:** from PQ the conclusion adds `if .pq ≤ P.fork ∧ capR v < effective v then effective v else 0`, with `capR` the voter's own cap read at `R`, and `maskCap` reads `MAX_EFFECTIVE_BALANCE_PQ`. From PQ an effective balance can exceed the voter's own cap (the run law is `capBoundAt`), and the update then clamps it to that cap. The control is a 0x02 voter with credential bytes `0x40 0x00`, cap 64 ETH, effective balance 2048 ETH: `updatedEffectiveBalance` gives 64 ETH (kernel-checked, arbitrary state).
- **Loose by design:** a voter above its cap at `R` is charged its whole effective balance rather than `effective − cap`. A 0x01 voter's cap is `MIN_ACTIVATION_BALANCE`, and bytes 1–2 are never read for it. Only 0x02 credentials decode bytes 1–2 as the cap; zero there, or a value out of range, gives the Electra cap. So only nonstandard 0x02 credentials sit above their cap. The tight charge would restate the block floors on `min(effective, cap)`; it is a follow-up if a PQ reader needs it.
- **Proof:** a voter within its cap at `R` stays within it through the epoch, since no block, slot or parent payload lowers a cap (`Internal.withdrawalMaxEffectiveBalance_processBlock`, `_advanceSlot`, `_processParentExecutionPayload`, through `CapStepR.capRises`).
- **Before PQ:** the statement is unchanged up to `if False`. The one reader, `QuorumDriftBound`, discharges both vacuously.

## The consolidation merge can move an effective balance at the PQ upgrade

- **Declarations:** in `Proofs/Transition/EffectiveKept`: `balanceDrift_upgrades_upper`, `balanceDrift_upgrades_active`, `UpgradesReach`, `UpgradesMerge`, `Run.ReserveOn`, `Run.not_reserveOn_of_lt`, `Run.outsideAll_of_invariant`, the floor family (`Run.effectiveAt_ge_of_balanceFloor`, `Run.effectiveAt_ge_min_capAt`, `effective_loss_from_floor`), and the gain and admission results (`effective_gain_from_balance`, `joining_growth_from_admission`, `Run.effective_origin`). In `Proofs/Transition/UpgradeMergeFacts`: `MergeKeepsAt`, `upgradeToPq_effectiveBalance_cases` and `upgradeToPq_effectiveBalance_of_mergeKeepsAt`.
- **Why:** the merge sets an activated source's effective balance to 0 and recounts a target's from its merged balance. A source and a compounding target, each with 32 ETH of balance and effective balance, end at 0 and 64 (UpgradeMerge:42–51, 59–70). Heze registration checks an unexited validator and its credentials, not inactivity, so activation does not prevent it. Amendment 2, ruled in r820 and refined in r829 and r832.
- **The merge facts:** `upgradeToPq_effectiveBalance_cases` says that after the upgrade each effective balance is kept, 0, or at most the balance. `MergeKeepsAt pre i` compares only the two effective-balance reads across the merge of `pre`; it is what every reader below uses. `upgradeToPq_effectiveBalance_of_mergeKeepsAt` turns it into the kept effective balance.
- **Actual, not possible, preimages:** a PQ state can be the upgrade of more than one Heze state (UpgradePq:255–259), so a premise over every preimage could charge the wrong one. Every premise and `Run.ReserveOn` bind the Heze state the run actually passes through: the slot's own `advanceSlot` output, then the due `upgradeNext` steps from it (`UpgradesReach`), ending at a Heze state with the upgrade to PQ due.
  - `balanceDrift_upgrades_active` keeps its conclusion and takes `unmerged`: `MergeKeepsAt heze i` at each such Heze state reached from `s`.
  - `Run.ReserveOn tail i` says that some slot step of the run reaches such a Heze state whose merge changes `i`'s effective balance (`UpgradesMerge`). A run that ends before PQ refutes it (`Run.not_reserveOn_of_lt`), so every `_of_lt` form keeps its statement.
- **Which results carry the exception:**
  - `balanceDrift_upgrades_upper` takes the max bound `effectiveAt t i ≤ max (effectiveAt s i) (actualBalanceAt t i)` (r820 (b)).
  - The gain, admission and origin results need only the per-state invariant and the max bound, so they carry no exception. `effective_gain_from_balance`, `joining_growth_from_admission` and `Run.effective_origin` lose their `∨ tail.ReserveOn i` disjunct, which is a strengthening. `Run.OutsideAll` is the per-state condition only.
  - The two lower-side run results keep `∨ tail.ReserveOn i`: `Run.effectiveAt_eq_of_balanceBand` and `Run.effectiveAt_ge_of_noEscape`. Their inductions take `¬ tail.ReserveOn i`.
  - The floor family takes `unmerged : ¬ tail.ReserveOn i`, as a guard. **Open:** r829 asks for a three-way split: kept; cleared with zero balance; target rounded to the cap. On an arbitrary Heze state the split fails without distinct registration owners: a validator cleared as a source can then take another source's balance, and that pair later leaves `target_of` when the second source has a second entry (the spec's dict overwrite). It keeps effective balance 0 on a positive balance. The guard stays until a floor-specific control is checked, or until the floor family takes `OwnersDistinct` at the Heze state (`Run.validatorPqOwnersDistinct` gives it on runs from genesis), under which the split holds.
- **Outstanding reader ports (L8):**
  - `EffectiveRise` `rise_edge` (:719–801): the max bound reads the final balance, not the balance before the merge, so it carries the merge gain as a funded arm (r829 (ii)).
  - `EffectiveFall` `crossing_fall`: it charges the actual merge loss as a per-index term of the actual step (r829 (iii)). The per-validator fall estimate breaks at the crossing for a consolidation source.
  - `Apriori/Ceiling` `FloorTrace.slot_transport` discharges `unmerged` from `endEarly` (done on L8's branch).
- `OutsideReserve.or_reserve` retires in favour of `OutsideReserve.of_invariant`, and `balanceDrift_slot_upper` loses its reserve disjunct (a strengthening), as r820 accepts.

## The upgrade band through the consolidation merge needs three conditions

- **Declaration:** `Hysteresis.upgrade` (`Proofs/Transition/Upgrade`). Its conclusion `HysteresisUnraised after.state` is unchanged.
- **New:** `OwnersDistinct` and `Run.validatorPqOwnersDistinct` (`Proofs/Transition/RegistrationOwners`): from Heze until PQ, each validator of a run from genesis holds at most one registration, with no premise.
- **Before:** it took `holds`, `electraFloor`, `electraCap` and `capped`.
- **After:** it also takes three conditions, and its reader (`hysteresisUnraised_of_run_slot`, EffectiveKept) has each:
  - `pqCap : MAX_EFFECTIVE_BALANCE_ELECTRA ≤ MAX_EFFECTIVE_BALANCE_PQ`, which is `CapOrder.pq` of the reader's `caps`;
  - `bands : preset.IncrementWithinUpwardBand`, which the reader already carries;
  - `owners`: at a Heze start state, the owners of the validator registrations are distinct. `Run.validatorPqOwnersDistinct` gives it on runs.
- **Reason:** spec [fa80959a1](https://github.com/ethlabs-org/consensus-specs/blob/fa80959a1/specs/_features/pq/fork.md#new-merge_consolidation_registrations) (fork.md :145–206) runs `merge_consolidation_registrations` before `compute_validators`.
  The merge gives each target the sources' balances and recounts the target's effective balance once, as `min(b − b % inc, MAX_EFFECTIVE_BALANCE_PQ)`, and stores the PQ cap only when that is above the Electra cap.
  Every other position keeps its validator and balance, or ends with neither (a source).
  - Without `pqCap` the PQ cap clips a target below the Electra cap, so its cap does not rise and the band reads the Electra cap.
  - Without `bands` the recounted effective balance can be up to `inc − 1` below the balance, above the upward band.
  - Without `owners` a source with two consolidation entries moves its balance to the first target and then replaces that pair in `target_of` (the spec's dict overwrite), so the first target is never recounted. Heze keeps the owners distinct (`processParentPqRegistrations_distinct`), so this is not a spec defect.
  The proof does not read `set_max_effective_balance` back: above the Electra cap, the up band does not apply whatever the stored cap.
  The forms follow r645 and r651 and are ported to the ring unchanged.
- **Evidence:** arbitrary-state controls under `review/pq-upgrade-readers-l8/` on main-line ec70d82fd (`work/caspar/pq-upgrade-readers-l8`), not copied to the ring, kernel-checked on constructed Heze states at slot 80 that are not runs from genesis. Each shows `Hysteresis pre` and that every `upgradeToPq` result from `pre` fails `HysteresisUnraised`; that the upgrade succeeds is not checked there.
  - `ClippedCapControl`: minimal with `MAX_EFFECTIVE_BALANCE_PQ = 64 ETH` (GPT reviewer 9762's case). A 64 ETH target and a 32 ETH source end at 96 ETH of balance on 64 ETH of effective balance under a 2048 ETH cap.
  - `IncrementBandControl`: minimal with upward multiplier 1. A 1000 ETH target and a 32.999999999 ETH source end at 1032.999999999 ETH on 1032 ETH.
  - `MergeBandControl`: minimal. A 32 ETH source with entries naming two 1000 ETH targets leaves the first at 1032 ETH of balance on 1000 ETH.

## Summary for the gloas-min landing

This summary repeats, in short, what the entries below record; each item links to its entry.

### What unit 3 proves at PQ

- The FFG chain theorems on the justifying sets hold through the upgrade, on a run from the Phase 0 genesis: `slackJustifiedCheckpoints_justifyingSet_on`, `slackFinalized_justifyingSet_on` and `slackFinalized_justifyingSet_on_of_subset` ([entry](#the-ffg-chain-theorems-read-the-justifying-sets)).
- The near exit reserve bound `Run.exitReserveWithin_le` holds from Electra at every fork, PQ included ([entry](#the-near-exit-reserve-bound-holds-from-electra-with-one-fork-schedule-cut)).
- A run is total through the Heze to PQ upgrade: `upgradeToPq_exists_ok`, and `UpgradeReady` has its PQ arm ([entry](#run-bounds-across-pq)).
- An honest block applies at PQ under the XMSS signer premise: `applySignedBlock_of_processBlock_pq`, and the PQ arm of `exists_signed_of_processBlock` ([entry](#the-honest-proposers-xmss-block-signature-verifies-an-assumption)).
- `active_of_run` holds at PQ on a run that does not cross the upgrade ([entry](#activity-along-a-run-is-lifted-to-pq)).
- `processPendingBalances_total` covers every fork ([entry](#pending-balance-totality-at-every-fork)).
- `lives_processParentExecutionPayload` holds at every fork from Gloas: no parent request lowers an assigned exit ([entry](#no-parent-request-lowers-an-assigned-exit)).
- Within a PQ epoch a balance stays within the hysteresis band plus the block credits ([entry](#within-a-pq-epoch-a-balance-stays-within-the-band-plus-the-block-credits)).
- The reserve potential bounds the reserve issuance of a run by a static start bound; the per-step payment is not yet proved ([entry](#the-reserve-potential-pays-the-reserve-issuance-of-a-run)).

### The upgrade to PQ needs a registered validator: a named premise

**The upgrade to PQ fails when, after the merge, no registered, unslashed validator is active at the upgrade epoch.** So the run theorems take `PqUpgradeDrawsEnd` as a named premise (r745, r892). It is not a run invariant: registration is voluntary, so no run fact gives a registered validator.

- **Why it fails.** The upgrade draws the proposers of its epoch on the upgraded registry (`initializeProposerLookahead`). `computeValidators` exits every validator that is not registered on the merged state at the upgrade epoch. The merge exits each consolidation source and drops every consolidation entry. PQ proposer candidates are the active, unslashed validators (`pqProposerCandidates`). With none, `computeBalanceWeightedSelection` throws `noCandidates`. The spec says the same: "The upgrade needs at least one registered validator, as every later epoch does" (fork.md at 488ade24c). Superseded at pq-orbit `196f71028`: the upgrade now needs `SLOTS_PER_EPOCH` registered, unslashed, active validators in each of `F` and `F + 1` (`PqUpgradeLiveAt`, [above](#) in this file's 196f71028 entry).
- **Control.** `upgradeToPqMerged_registered_candidate` (Totality/UpgradePqRun) proves that a successful upgrade of a merged state has a registered, unslashed validator active at its epoch. `upgradeToPq_ne_ok_of_no_candidate` is the contrapositive for the whole upgrade. An empty attesting set is fine (r685/r686). The proposer draw is what fails.
- **The premise.** `PqUpgradeDrawsEnd pre` reads the merged state `m`. For each offset up to `MIN_SEED_LOOKAHEAD`, a validator registered on `m`, unslashed, is active at the upgrade epoch plus the offset (`PqUpgradeReady m`). Given one, and the size and cap of the upgraded registry, the draws of that epoch end, a hypothesis as at the other upgrades.
- **Why the merged state.** `PqUpgradeReady pre` does not give a candidate. A validator whose only registration is a consolidation entry counts in `pqRegisteredIndices pre`. The merge drops that entry, and exits the validator if it merges, so `computeValidators` exits it.
- **Sufficient pre-state condition.** `PqUpgradeReady.of_keyOnly` gives `PqUpgradeReady m` from the Heze state. It needs, for each drawn epoch, an active, unslashed validator that holds a key entry and that no consolidation entry names. The merge keeps its key entry, its activation, its slashing and its exit (`mergeConsolidationRegistrations_exit_of_keyOnly`).
- **Main line.** Pari's main-line `UpgradeNext` row uses the same name and the same merged-state meaning (r898).

### Assumptions that PQ headline theorems still carry

| Premise | Mainnet value or reason | Discharge, or open | Review |
|---|---|---|---|
| `boundary` at `PQ_FORK_EPOCH - 1` (FFG) | forced by the spec: the upgrade gives attester records only to its signers, so an unregistered active validator splits the two reads of that epoch ([entry](#the-ffg-chain-theorems-read-the-justifying-sets)) | open by design; lifting it would change the model | 9762: control ACCEPT, docs ACCEPT-WITH-CHANGE, docs fixed in `de6d6aab6` |
| `separated : ForkEpochsSeparated` | excludes one slot that upgrades to both Electra and PQ; no planned network does ([entry](#the-near-exit-reserve-bound-holds-from-electra-with-one-fork-schedule-cut)) | none needed on mainnet; minimal never starts Electra | aea8 ACCEPT on F2's receiver bound |
| `HonestXmssBlockSignature` (Model B; `xmssSigns` in `LivenessBlock`) | the honest proposer's leanXMSS block signature verifies, as `get_block_signature` computes it ([entry](#the-honest-proposers-xmss-block-signature-verifies-an-assumption)) | `honestXmssBlockSignature_of_getBlockXmssSignature` under Model A, for the signature that `getBlockXmssSignature` returns, given the registered key and the block's epoch | Model B: a5f9 ACCEPT-WITH-CHANGE, docs fixed in `921cd6d48`; Model A: a5f9 ACCEPT at `4d7bed142`, re-checked at `c701bc5b8` |
| `xmssVotes` (PQ GathersVotes arm) | the attester analogue of Model B: the leanXMSS signature of each honest gap voter on its vote root verifies under `getValidatorXmssPubkey` | open; pending row (Q-mono's PQ GathersVotes arm) | pending |
| `distinctRoots`, restated as a collision disjunct (r415) | the collector groups votes by data root; the restated form concludes the gathering or two different `AttestationData` of one epoch with one root | pending row (Q-mono's PQ GathersVotes arm, restated per r415) | pending |
| `covered` (block credits) | bounds the leavers of a boundary; read by the band row's `leavers` ([entry](#within-a-pq-epoch-a-balance-stays-within-the-band-plus-the-block-credits)) | open; pending row (discharge (a1) by `Run.leaverStake_le`, which keeps the block credit constant and carries the leavers' gains as a separate run sum) | pending |
| `attestingTotal` | at most `2^14 · 2048` ETH of attesting balance; booked part at most 2,560 ETH per epoch | discharged by `RecordsWellFormed.counted`, through `getTotalActiveBalance_le_of_wellFormed`; pending row `work/caspar/pq-unit3-seating` | comes with the `seating_le` review |
| `chained = false` (no chained consolidations) | a behaviour premise, not a protocol fact: no booking whose source has a consolidation pending into it ([entry](#the-reserve-potential-pays-the-reserve-issuance-of-a-run)) | open by design; the main bound (`chained = true`) does without it | proposed corollary |
| **The open premises of the PQ fast-confirmation headline** (`Execution.confirmedWalk_end_on_honest_heads_pq`) | `PinBalanceDriftWithin` (which also pays the ledger bridge), `PinDeepBalanceDriftWithin` (the same past depth 4 up to `pinDeepLimit`, [entry](#past-depth-4-the-pq-pin-covers-depth-5-under-the-open-deep-balance-premise)) and the open fields of `HeldHeadAdvanceInputs` are named premises that no theorem derives from PQ ([entry](#the-premises-of-the-pq-headline)); `ReceiverCommitteeWindowsRead` ([L3](#the-receivers-committee-window-read-is-proved-from-the-held-head-advance)) and `NearWindowCounts` ([L4](#the-callers-near-window-counts-are-proved-from-the-held-head-advance)) follow from `HeldHeadAdvanceInputs`, and the `_of_windowsRead` forms keep both as premises; `QuorumDriftWithin` follows from the run, given the anchor premise `upgraded` and `delays` ([entry](#quorumdriftwithin-has-a-producer-from-pq)); `CheckpointStakeCeiling` follows from the run ([entry](#checkpointstakeceiling-follows-from-the-run-from-pq)), and `CheckpointHeadWeightCeiling` from `CheckpointStakeCeiling` ([entry](#checkpointheadweightceiling-follows-from-the-stake-ceiling-from-pq)); `CallerEpochWindowsRead` is proved ([entry](#callerepochwindowsread-is-proved-for-windows-that-the-heads-chain-reaches)), and so is `CheckpointVoterTotalsRead` ([entry](#checkpointvotertotalsread-is-proved-from-the-run)); `PinCoreLedgerLaw` is proved ([entry](#pincoreledgerlaw-holds-at-update-input-prices-and-the-balance-premise-carries-the-ledger-bridge)), and so is `PinExitEnvelopeLaw` ([entry](#the-split-cores-scheduled-exits)) | open; the balance side of leaf L8 (`PinBalanceDriftWithin`, `PinDeepBalanceDriftWithin`), and the open fields of `HeldHeadAdvanceInputs` | cross-family review pending |
| **`CallerEpochWindowsRead`: proved from PQ on a narrowed form** (`StepCtx.callerWindows`, r952, r970, [entry](#callerepochwindowsread-is-proved-for-windows-that-the-heads-chain-reaches)) | From PQ the caller reads the complete epoch at the start of the next epoch and covers every active validator listed by its head state, for windows that start at or after the anchor block's slot. At a PQ anchor after epoch zero, if the caller's head, head state and current-slot reads succeed at its initial boundary, the preceding epoch's window cannot read (a checked Lean control). Below the anchor's slot the ancestor walk throws, and the anchor is the only head that the anchor store returns. So the read of any window that ends below the anchor fails. A reversed window would force an empty active set ([`CallerEpochWindowsRead.active_eq_nil_of_reversed`](https://github.com/ethlabs-org/EthLib/blob/a41ecc84b53a62038cdb3feca946dbe39f8b30a8/EthLib/Consensus/Proofs/ForkChoice/FastConfirmation/HistoricalCoverage.lean#L600-L620)). An ordered prefix also need not cover the epoch. With 32 attesters and one committee in each of 32 slots, the first slot holds one attester. | Vacuous before PQ. From PQ, `Execution.callerEpochWindowsRead_of_run` proves the read and the coverage when the head descends from a block of the window's epoch; without that block the read can fail ([entry](#callerepochwindowsread-is-proved-for-windows-that-the-heads-chain-reaches)). | r970; cross-family review ACCEPT-WITH-CHANGE (GPT), changes applied |
| **PQ run rewards fit: proved for the mainnet chain** (`PqRunInputs.fit`, `PqEpochOpen.fit`) | The generic PQ reader takes `RewardsFitRoot` with zero slack. At the 8192 ETH cap and `2^57` Gwei budget, the target flag bounds all three numerators by `5,174,854,504,415,232 < 2^64`. | `rewardsFitRoot_pqChainMainnet` proves the fit at the chain's starting score of zero; the horizon bounds later scores. Other epoch-end assumptions remain. | r987 |
| **PQ run supply bound: both halves proved on chains from open inputs** (`pqSupply`/`pqRewards`, and `PqEpochSupplyOpen` on chains) | from PQ an epoch raises the supply and the potential by at most `epochIssuanceBeforeAltair budget + epochOrbit`; `processEpoch_supply_le_pq` and `sharedPotential_le_of_head_pq` prove them from `PqEpochSupplyInputs` ([entry](#the-pq-run-supply-bound-is-open)) | the inputs open | 9762 ACCEPT-WITH-CHANGE; r972 §2 cross-family review pending (r890) |
| ~~`reserveFree`~~ | superseded by the PQ run supply bound: the ring retires the reserve and `reserveIssuanceAt` ([entry](#the-pq-run-supply-bound-is-open)) | retired | r839, r841 |
| ghost total of `unexitedStake` rises (`RunConditions`) | about 1.74M ETH a year on mainnet, with a constant 5 read from the source ([entry](#run-bounds-across-pq)) | open until the amortisation lemma | a plain bound by deposits and issuance fails: consolidations re-add stake without inflow, and hysteresis lets effective balance rise faster than balance |
| `rises` | a departing validator's effective balance rises by at most `R` ([entry](#the-near-exit-reserve-bound-holds-from-electra-with-one-fork-schedule-cut)) | open; documented as open in its entry. `risesHandover` is retired with the handovers on the ring | aea8 ACCEPT of F2's receiver bound |
| **`PqUpgradeDrawsEnd`** (the advances' `pqDraws`) | without a registered, unslashed, active validator on the merged state the upgrade has no proposer candidate and fails (`upgradeToPq_ne_ok_of_no_candidate`); registration is voluntary, so no run fact gives one ([entry](#the-upgrade-to-pq-needs-a-registered-validator-a-named-premise)) | open by design; `PqUpgradeReady.of_keyOnly` gives the witness half from a key-only, active, unslashed validator of the Heze state | r745, r892; cross-family review pending |
| `ProposersDrawEnd` at the upgrade | a hypothesis, as at the other upgrades ([entry](#run-bounds-across-pq)) | `UpgradeDraws` from a registered validator at the cap | 8a4e ACCEPT-WITH-CHANGE, re-review ACCEPT at `74b444a16` |
| `fitPrevious`, `fitCurrent`, `wide` (honest attestation budget) | `OrbitScaleFitAt` at both recent epochs bounds each attester's flag reward by `B * max 1 scale`, for `B = baseRewardCeiling` = 16,579,846,144 Gwei on mainnet; `wide : B * 2^26 < 2^64` holds there (`B * 2^26 ≈ 2^59.95`). `C < 2^26` does not bound the caller's `scale` from above, and an empty orbit allows `scale = 0` ([entry](#from-pq-the-honest-attestation-budget-counts-the-actual-signers)) | open; owner group 1's `OrbitScaleRun` | 9762 ACCEPT-WITH-CHANGE, changes applied; cross-family review pending |
| `ptcPq`, `pqDelayRoom` | mainnet: 32 ≤ 512; a last epoch up to `2^40 + 2.25e6` ([entry](#run-bounds-across-pq)) | fields of `RunConditions`, which a run supplies | 8a4e ACCEPT-WITH-CHANGE on L7's (B) branch at `5e4337928` |

### Properties that break at PQ

The [forced rows](#forced-rows-the-evidence-for-each-r394-audit) list 78 public theorems that take `fork < .pq`, each with its evidence and verdict.
- Removed by the spec, BLS signatures and aggregates: 16 rows.
- Removed by the spec, other objects (sync committee, light client, payload attestations in blocks, the BLS RANDAO reveal): 13 rows.
- Broken, with a control or a checked witness: 15 rows.
- Broken, with a cited reason and no kernel control yet: 17 rows, `isValidIndexedAttestation_lt_size` and `topicBound_eq_pectra` included.
- Pre-PQ facts by design: 15 rows.
- Not forced: `reservedReplay_upgrades`, being widened (r410), and `getSignedProposerPreferences_ok`, the BLS duty, whose PQ duty is `getSignedProposerPreferencesXmss`.
- `exists_honestBlock_gathersVotes` keeps `beforePq`: a PQ block cannot gather every vote of a long gap ([entry](#an-honest-pq-block-cannot-gather-every-vote-of-a-long-gap)); the BLS signer cut is [here](#the-signed-honest-block-holds-before-pq-a-temporary-cut).

### Mainnet figures

- Reserve start bound at L5's landing head `871121181`, without / with chained consolidations ([entry](#the-reserve-potential-pays-the-reserve-issuance-of-a-run); a5f9 ACCEPT and evaluation):
  - one year at a budget of `2^58`: 6.67M / 25.10M ETH;
  - twelve years at `2^57`: 28.29M / 249.5M ETH, 19.63% / 173.13% of the budget, so the bound with chains is vacuous there.
- Caveat: the figures take `registry = budget / 32 ETH`; a run supplies `registry` from its load, `2^22` on mainnet, which is below that, so they are upper bounds for the mainnet run (r417).
- The steady reserve run charge is about 832,603 ETH a year at 35.2M ETH active ([entry](#run-bounds-across-pq)).

## Background

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
The parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## State and parent requests

Port A1 through A8, P1 and P4 onto the reviewed fork schedule.
A1 through A8 are the code changes that the list below describes.
They cover fork-aware activity, the state and request containers, parent requests, the PTC size, retained registrations, the readers that these force, and the caller guards.
P1 is the proofs of the request containers and `PqRegistrations`, and P4 is the `EpochRewards` proof for the A8 guard.
Keep P2 and P3 separate until each narrowed public theorem has a statement record and an independent review.
The consumer manifest covers all readers broken by sync removal or PTC sizing, including exports.
Record each changed public statement in its old and new form, separating fork generalizations from narrowings.
Independent primitives can land first; the canonical state needs both the final request shape and the fork-sized PTC window.

- Use fork-aware activity for active indices, eligibility and ejection.
- Store the 49-position state and the nine-field request container together.
- Use the PQ committee size in the state and check the sizes of every reader's bit and index types.
- Store each block's votes at its committee length, including Heze-sized entries after PQ.
  The majority threshold reads the stored length; the PQ vote-margin rule belongs to fork choice.
  P5 records the public vote-array signatures and the fixed-length corollaries for earlier blocks.
- Keep validator and builder registrations after PQ exits.
- Dispatch parent requests in spec order and use the parent's request type for its root.
- Adapt constructors, sync-committee readers and their proofs without exposing a partial PQ block decoder.
- Keep `processPayloadAttestation`, `recordBlockPtcVotes` and `notifyPtcMessages` unreachable at PQ in this unit.

Before landing, compare the state and request SSZ bytes and roots with pyspec `01c5c8943`.
For state, use 0, 1 and 65 preregistrations.
For requests, compare 0, 1 and 64 entries and require rejection at 65, above the per-payload limit.
Check the seven-field Heze parent root separately.
The focused strict build and declaration audit are required alongside parity.

The registry unit owns seat activity in `Reserve` and `PqDeposits`.
The block and request unit owns activity in `processVoluntaryExit`, `GloasBid` and `Registration`.
Neither the intermediate 48-position state nor the eight-field request layout implements this fork.

## Theorem changes at PQ

This record targets the [canonical transition](https://github.com/ethlabs-org/consensus-specs/tree/01c5c89433cd1c4602b5d08104ece6adb996987a/specs/_features/pq) and distinguishes checked component proofs from changes not yet integrated.
`FAR` means `FAR_FUTURE_EPOCH`.
A counterexample at a single transition need not be reachable from genesis.
Do not use it as a counterexample to a theorem quantified over runs without also checking reachability.

### Fast confirmation registry transport is bounded at PQ

This is the largest property loss recorded here.
At PQ, fast confirmation's registry transport holds only while the queried epoch is less than `C + 1 + MAX_SEED_LOOKAHEAD`, where `C` is the checkpoint epoch.
On mainnet that is 5 epochs past the checkpoint, about 32 minutes.
Beyond it, during non-finality, the theorems say nothing at PQ.

Before PQ an entrant needs eligibility at or below the finalized epoch, so no validator outside the checkpoint registry is active at any later epoch.
At PQ a replacement admits a fresh validator at a new index, with activation at least `current + 1 + MAX_SEED_LOOKAHEAD`.
Two branches past that point can admit different keys at the same index.
The readers need a key shared through the checkpoint registry, so a weaker conclusion only moves the gap to their consumers.

- `PendingTail`: the old clause, or at PQ `epoch + 1 + MAX_SEED_LOOKAHEAD ≤ activationEpoch`.
  The eligibility clause is dropped at PQ because refill and reserve top-ups reset eligibility.
  Control: `freshAdmission_leaves_pendingTail` (09c14861a), a constructed minimal PQ state; the bound is met with equality, 15 = 10 + 1 + 4.
  After a fresh admission in that state the old clause fails, so the control excludes the old shape.
- The window premises are gone.
  `active_registry_of_pendingTail` (`Transition/PendingTail.lean:490`) holds at every fork with only `tail` and `contains`.
  `registered_of_shared_checkpoint` and the committee-window readers hold in their general forms at every fork, with no `.pq ≤ fork → epoch < C + 1 + MAX_SEED_LOOKAHEAD` premise carried to their public consumers.
  This matters for PQ fast confirmation, which reads the general forms at PQ forks.
  The `_of_beforePq` forms keep the old statements.
  The reader analysis and tail controls show containment holds at 16 and fails at 17 and 40 for `C = 12`, lookahead 4.
- Later work: a conclusion about keys rather than indices could recover coverage under non-finality.
- Independent GPT review pending.

Head totality does not break this way on one chain.
`isHeadWeak` (`is_head_weak`) reads the justified registry only for indices in `equivocatingIndices`.
`onAttesterSlashing` validates the slashing against the justified state, and at PQ an index with no registration there has the zero XMSS key, so a late entrant never becomes an equivocator.
The PQ proof of `ActiveEquivocatorsRegistered` uses that store invariant instead of the registry transport above, keeping the statements at every fork.
The invariant needs a cryptographic assumption, `SignatureChecks.XmssZeroKeyRejectsOn`: no XMSS check the run made accepts a signature under the zero key.
It also needs a proved run invariant: at PQ every registration names an index inside the registry.

A justified switch is a PQ-specific break.
Take a late entrant registered on branch A whose slashing was validated against A's justified state, then a switch of the justified checkpoint to branch B with a shorter registry.
A boosted block whose parent is on A, at an epoch at or after the entrant's activation, makes `isHeadWeak` read an index outside the justified registry.
Before PQ this cannot happen, because `isHeadWeak` reads only committee members, which are active and so inside the finalized registry.
At PQ, after such a switch, head totality is proved only while the read epoch is less than `F + 1 + MAX_SEED_LOOKAHEAD`, with `F` the common finalized checkpoint.
Control: the conditional kernel lemma `isHeadWeak_error_of_late_equivocator`; reachability of the switch is a spec trace.
The zero-key law is restricted to the calls of the run.
A law over every input could be false for the concrete `leanXmssVerify`, since a preimage chain may exist.
The honest-head theorems take it on the attester-slashing calls of the run, at PQ only.
The question of a guard in `is_head_weak` went to the pq-cl Space.

Revision guide: `6f16c01c` contains the upgrade role and field proofs.
Candidate `77aec851` contains the registry split, legacy hysteresis bound, guarded eligibility, successful deposit outcomes and independent start-index proof.
The append cutoff was checked separately at `75ab0a83` and the actual-cap transports at `68f7aa3a`.
These revisions are not a single passing build.

### Upgrade, lookahead and registration

- **[consensus-specs#5975](https://github.com/ethereum/consensus-specs/pull/5975) closes the lag on validator PQ registration.**
  `pq-orbit` includes the change as `bfc0d92d6`.
  Heze accepts both execution credential prefixes, `0x01` and `0x02`, for validator PQ registration.
  `processValidatorPqRegistrationRequest` follows that rule through `hasExecutionWithdrawalCredential`.
  At PQ, the ring's `apply_pending_deposit` rejects only `0x00` (BLS) when it checks a new validator's withdrawal prefix.
  It accepts `0x01`, `0x02` and any other non-BLS prefix at that check.
  Our counterparts to `processValidatorPqRegistrationRequest_cases`, `ValidatorPqRegistrationFrom`, `ValidatorPqRefreshReady`, `_handoff` and `_registrations_ok` follow the `0x01`-accepting rule.
- `upgradeNext_validators_of_electra`: full validator-array equality after every successful upgrade starting at Electra or later is valid only outside Heze to PQ.
  For example, the upgrade at epoch 10 lowers the assigned exit 14 of an unregistered validator to 10 (control `upgrade_lowers_assigned_exit`, `review/pq-departure-queue/Controls.lean:35`).
  The checked PQ replacements are `computeValidators_spec`, `upgradePqValidator_eq` and `computeValidators_kept`: length and indices survive, the four roles determine the epochs, and pubkey, credentials, effective balance and slashing flag are unchanged.
  The proposed equality premise is `post.val.fork < .pq`, on the **output** of the upgrade; it is not present at `77aec851`.
  Readers include `ActiveKept`, `LookaheadActive`, `RegistryKept`, `RegistryLifecycle` and `PinDriftBound.Keys`; the replacement proofs alone do not repair those readers.
- `Run.registryKept` takes the no-crossing guard `y.fork < .pq ∨ .pq ≤ x.fork`; `EpochStage.Edge.registryKept` holds at every fork.
  A run that crosses the upgrade to PQ can fail two fields of `RegistryKept`.
  The upgrade lowers an assigned exit after the PQ fork epoch to that epoch, which breaks `life`.
  For an unregistered, unslashed key with an assigned exit, the upgrade also sets the withdrawable epoch to the minimum of the old one and the fork epoch plus the delay, which breaks `withdrawable` (`upgradePqValidator_eq`).
  For example, with the fork at epoch 10 and a delay of 4, exit 20 and withdrawable 24 become exit 10 and withdrawable 14.
  This example is about one validator; it is not a run witness.
  From PQ the stage form reads the at-fork stage lifecycle and the fact that `applyPendingDeposit` keeps the withdrawable epoch at each existing position.
- `Run.lookaheadActive`: retain `LookaheadActive x.state` for every fork; do not introduce a PQ exception for the upgrade.
  At `01c5c8943` the specification draws the upgrade lookahead from the post-upgrade signers with the same seeds instead of copying the Heze lookahead.
  This requires a nonempty signer draw and does not change the PTC window rule.
  Before: `(covers) (genesis) (run) : LookaheadActive x.state`.
  After: it adds `ceiling : .pq ≤ x.fork → PqRunCeiling config checks g x`, which binds only when the run reaches PQ.
  `PqRunCeiling` takes A2's run inputs: `PQ_FORK_EPOCH ≠ FAR`, an epoch charge with its `EpochCharged` law, and a split at the first PQ state whose `runCeiling` is below FAR.
  The upgrade to PQ draws the lookahead again (`upgradeNext_proposerLookahead_redraw`).
  From PQ the proof carries Q and fork-aware activity of each entry, and A2's transport keeps the kept entries.
  Q needs a queue end below FAR: `replaceSmallest_breaks_of_far` and `moveToActiveValidator_breaks_of_far` break it at FAR.
  A booking moves the entrant's activation past the lookahead (`moveToActiveValidator_unactivates`, an arbitrary-state control).
  None of these controls is a reached run.
  Of the two `CreditBudgets` readers, one already implies pre-PQ; `exited_not_proposer` needs exclusion of an already exited validator, not activity of every cached proposer.
- `Run.registeredEligible`: the old result gives `RegisteredValidatorsEligible x.state heze` whenever `.hegota ≤ x.fork`; the approved result also requires `x.fork < .pq`.
  A registered validator with compounding credentials that exits at PQ can remain in the registration list with a finite exit epoch, contradicting the required `exitEpoch = FAR`.
  The direct callers `Run.registeredValidator` and `Run.registeredValidator_afterSlot` read a Heze run and still meet the new bound.
  The approved bound is in the return type of the draft, before `∀ heze`; it is not a checked combined proof or a concrete run witness.
- `slashValidator_registeredEligible`: the draft adds `fork < .pq` to the unchanged preservation conclusion; slashing registered validator 0 assigned exit epoch 70 without removing its registration.
- `processBlock_registeredEligible`: the draft adds the same bound; a successful PQ block with a self-build bid and a voluntary exit for validator 0 assigned exit epoch 70 and retained the registration.
  That witness no longer applies: the PQ block body carries no voluntary exits (`voluntaryExits : Until .pq fork …`, `Containers/Block.lean:120`).
  The cut is still forced through a slashing in the block: from PQ `removeValidatorPqRegistration` keeps the list (`Mutators.lean:163–169`), so `slashValidator` reaches `initiateValidatorExit`, which assigns a finite exit and keeps the registration.
  Kernel control: `blockSlashing_not_registeredEligible` (`review/pq-unit3-f-controls/BlockSlashingControl.lean`, `work/caspar/pq-unit3-f-controls` at `3bbb83988`): a whole PQ block at slot 80 with one proposer slashing of registered validator 0 succeeds, gives it a finite exit and keeps the registrations.
  The theorem permits the witness's `acceptAll` signature checks and constant-true engine; this is not a claim about a BLS-valid block.
- `processRegistryUpdates_registeredEligible`: the draft adds the same bound; the complete registry update ejected validator 0 at epoch 70 and retained the registration.
  Each transition was evaluated separately on the same minimal PQ input at `263eb5fe`: one active registered compounding validator, 16 ETH effective, exit initially `FAR`.
  In each case Lean checked eligibility before the call, ineligibility afterwards and an unchanged registration list, then returned `Except.ok 70`.
  These independently reviewed executable counterexamples are neither kernel proofs of negations nor genesis-run witnesses.
  The three helpers have only in-file readers in `RegisteredValidators`; their revised proofs still need a combined build.
- `initiateValidatorExit_registeredEligible`: the old implication from eligible registrations before a successful exit to eligible registrations afterwards now requires `fork < .pq`.
  An exiting registered validator can keep its registration with a finite exit epoch at PQ.
  The slashing, voluntary-exit, withdrawal-request and registry-update proofs in `RegisteredValidators` use this implication.
- `queueConsolidation_registeredEligible`: the same preservation conclusion for successful consolidation now requires `fork < .pq`.
  PQ can retain the source registration while assigning the source a finite exit epoch; `eligible_consolidationRequest` must distinguish the forks.

### The upgrade merges consolidation entries first and restarts the departure queues

`upgradeToPq` is now `mergeConsolidationRegistrations`, then `upgradeToPqMerged` (the former body), then `restartDepartureQueues`.
- **The merge** (`Transition/UpgradeMerge.lean`, consensus-specs 3d396fa7a fork.md:79–212; [ported from fa80959a1](#the-consolidation-merge-finds-its-targets-before-any-move)): each validator whose registration is a consolidation entry is consolidated into its target, with no churn, if the target holds a key registration, has compounding credentials and the same withdrawal address.
  - The target takes the source's balance, its effective balance is set from that balance up to `MAX_EFFECTIVE_BALANCE_PQ`, and above `MAX_EFFECTIVE_BALANCE_ELECTRA` it stores `MAX_EFFECTIVE_BALANCE_PQ` as its maximum.
  - The source exits at the upgrade epoch with no balance and no effective balance.
  - Pending consolidations into a source and partial withdrawals of a source move to its target.
  - Every consolidation entry is removed, so each registration left holds a key.
  - It fails where the specification fails on a generic preset: `SLOTS_PER_EPOCH = 0` (the epoch, read when a source moves), `EFFECTIVE_BALANCE_INCREMENT = 0` (only when a target is rounded), and a maximum whose count of increments needs more than 16 bits (only when a maximum is stored). Mainnet and minimal reach none of them.
- **The restart** (b002504af fork.md:341–347 and :384–385): both earliest epochs become `compute_activation_exit_epoch` of the upgrade epoch, and the two balances to consume become the exit and consolidation churn limits of the PQ state. Before, the Heze values were copied. **Superseded at 1747ff569:** the Heze values are copied again, and `restartDepartureQueues` is removed ([key-model entry](#the-upgrade-carries-the-departure-queues-and-rewrites-the-keys-of-pending-deposits)).
- **Changed statements** (Proofs/Transition/UpgradePq; each now takes `merged` with `mergeConsolidationRegistrations pre = .ok merged`, which `upgradeToPq_merged` provides):
  - `upgradeToPq_validators`: `computeValidators … pre = .ok post.validators.data` becomes `computeValidators … merged = .ok post.validators.data`.
  - `upgradeToPq_balances`: `post.balances.data = pre.balances.data` becomes `= merged.balances.data`.
  - `upgradeToPq_validator_bounds`: the validator before is read in `merged`, not `pre`; the epoch bound still reads `getCurrentEpoch pre`.
  - `upgradeToPq_attesterRecords`: `computeAttesterRecords … pre` becomes `computeAttesterRecords … merged`.
  - `upgradeToPq_exists_ok` (Totality/UpgradeNext): the old statement is now `upgradeToPqMerged_exists_ok`. The new one adds the premises of the merge and reads two registry premises on the merged state:
    - the merge succeeds where the specification does (`mergeConsolidationRegistrations_exists_ok`, `Proofs/Transition/UpgradeMergeTotal`): `SLOTS_PER_EPOCH ≠ 0`, a nonzero increment, `MAX_EFFECTIVE_BALANCE_PQ / EFFECTIVE_BALANCE_INCREMENT < 2^16`, balances and registry of one size of at most `2^64`, registrations inside the registry, and twice the sum of the balances below `2^64` (a move never raises the sum, so no moved balance overflows, even for a source that is its own target);
    - the registrations inside the registry and the drawable proposers are read on the merged state; the epoch premises stay on `pre`, since the merge keeps the slot;
    - the restart of the departure queues is a premise. On mainnet it cannot fail: the epoch would need to reach `2^64 − 5`, the churn quotients are `2^15` and `2^16`, and the attesting total is at most `2^14` records of 8,192 ETH, about `1.34 · 10^17` Gwei, below `2^64`.
  - `upgradeToPq_earliestConsolidationEpoch` (ConsolidationMono) no longer holds: the earliest consolidation epoch is reset, not copied. `upgradeToPq_departureQueues` states the new values.
  - `upgradeNext_supplyPotential_le` and `processUpgrades_supplyPotential_le` (Totality/PotentialUpgrades, r814/r815) take `registered : RegisteredUnslashed pre`: the validator that each consolidation entry of a Heze state names as its source is unslashed. A key registration moves nothing, and a target may be slashed: its share gains at most the moved balance whatever its flag.
    - **Without it the bound is false.** `getConsolidationTargets` has no slashed check. Take a slashed source S with balance `b` and a consolidation entry naming an unslashed key holder T. Before the upgrade, S's share of the supply potential is 0, since the slashings counted it. The merge moves `b` to T. T's share rises by at most `b`, and by exactly `b` when T's balance is at least its effective balance, as for L6's chosen target; so the potential can rise by up to `b`. L6 checked this in the kernel on a constructed Heze state: 32 ETH before the merge, 64 ETH after. That control separates the merge only; it does not show the state `Shaped`, the full upgrade succeeding, or the state reachable from genesis.
    - With the premise, the merge only moves balance from unslashed sources: a target gains at most the source's balance, the source loses at least it, and each target's effective balance is cut to at most its balance.
    - Callers carry nothing new. `RegisteredUnslashed.of_eligible` gives it from `RegisteredValidatorsEligible` and `SlashedExitAssigned` (a registered validator has no exit, a slashed one has an exit), which ChainHolds already holds. `RegisteredUnslashed.of_run` gives it after a slot of a run, from `Run.registeredValidator_afterSlot`. `upgradeNext_registeredUnslashed` keeps it across each upgrade, since the upgrade to Heze starts with no registration.
  - Unchanged statements, new proofs: `upgradeToPq_builderFields`, `upgradeToPq_proposerLookahead` (the lookahead does not read the queues, `initializeProposerLookahead_queues`), `upgradeToPq_records_activated`.
- **Readers to port:** the files that use those lemmas or unfold `upgradeToPq`; those that unfold it are marked †.
  - DirectSafety: Apriori/Contracts/FirstDrop, Apriori/Ownership, FundingSlot †, IntervalFunding.
  - Transition: ActivationExitOrder, ActiveKept, AttesterRecords †, BuilderDebtBlock, ConsolidationMono †, DepartureQueue/Charges, DepartureQueue/SeatRecords, DepartureQueue/Seats †, DepositCarryCore †, EffectiveKept, EligibilityAppended, EligibilityAssigned, ForkBoundary †, ForkVersions †, PaymentFactsRun, PaymentReleaseInvariants, PaymentReleaseRun, PendingConsolidations †, ProposerLookahead, ReachedExitKept, RegistryLifecycle, RootLinks †, Upgrade, ValidatorStep.
  - Totality: FlagsActive †, FlagsAttesting †, PotentialUpgrades †, Quiet †, RegistryLoadUpgrades †, RunUpgrades †, Shape †, UpgradeNext †.
  - The departure queues across the upgrade are read by ConsolidationMono `upgradeToPq_earliestConsolidationEpoch` (and its reader ConsolidationSplit:136), PendingConsolidations' private `upgradeToPq_copied` (:2466) and `upgradeToPq_pendingConsolidations` (:1955, :3475; the merge also moves pending consolidation targets), and DepartureQueue/Seats' private `upgradeToPq_queues`.

### The consolidation merge finds its targets before any move

**Status: cross-family (GPT) review pending.** This entry cannot land until that review is clean.

Cut 3d ports `merge_consolidation_registrations` from fa80959a1 to 3d396fa7a (`fork.md`:79–212).
The pin splits it into helpers: `get_consolidation_targets` (:84–115), `apply_upgrade_consolidation` (:123–136), `settle_consolidation_target` (:144–155) and `retarget_pending_operations` (:163–175).
`upgrade_to_pq` (:498–501) still runs it first, on the Heze state, before `compute_validators`.
EthLib mirrors each helper (`getConsolidationTargets`, `applyUpgradeConsolidation`, `settleConsolidationTarget`, `retargetPendingOperations`) and drops `mergeConsolidationEntry` and `setTargetEffectiveBalance`.

The targets are now read on the Heze state before any balance moves.
A move writes no credentials and no public key, so the checks read the same values as before.
The result changes in four cases:

- A source with several qualifying entries moves its balance once, to the target of its last entry, at the position of its first entry in `target_of`. Before, each entry moved the balance the source had then.
- A validator that holds a key and also registers an entry can be both a target and a source, and the moves follow `target_of`, so its balance can stay on it after it exits.
- A public key names the last validator with it (the dictionary of :93–95). Before, the first.
- The merge reads the epoch only when a source moves, so with no qualifying entry it succeeds even at `SLOTS_PER_EPOCH = 0`. `upgradeToPq` and the ring model's `upgradeToPqRing` now read the epoch before the merge, as `upgrade_to_pq` does (:499), so the upgrade still fails there.

The first two need two registrations of one validator, which `RegisteredValidatorsEligible` excludes; the third needs two validators with one public key; the fourth needs a generic preset.

The known answer `minimal/pq/fork/merge_consolidation_registrations/merge_retargets_pending_operations` (`pq-merge` in `lake exe known-answers`) exercises the first three and the retargeting; its pre and post states come from the pyspec at 3d396fa7a (`tests/consensus/pq/README.md`).

No public theorem statement changes. Every merge fact, including `mergeConsolidationRegistrations_shape`, `_pubkeys`, `_positions`, `_queues`, `_registrations_eq`, `_exits`, `_retarget`, `_keeps`, `_exists_ok` and `upgradeToPq_effectiveBalance_cases`, keeps its statement, with new proofs through `mergeConsolidationRegistrations_ok`.
One public definition changes (cross-family (GPT) review pending):

- `MergeKept` (`Proofs/Transition/UpgradeMergeTotal`) reads one state, `MergeKept pre b`, instead of a pair of a state and a target list. The targets now come from `getConsolidationTargets` before the moves, so the moves no longer carry them; `getConsolidationTargets_mem` gives that each target is in the registry. Only `mergeConsolidationRegistrations_exists_ok` reads it.

The new public helpers `findLastValidatorByPubkey`, `consolidationTargetStep`, `setConsolidationTarget`, `lookupConsolidationTarget`, `mergeKeyHolders` and `mergeConsolidationEntries` (`Transition/UpgradeMerge.lean`) are additions only: no statement before this cut names them.

Two hypotheses are no longer used, and stay so that no statement changes:

- `mergeConsolidationRegistrations_eq_self` keeps `SLOTS_PER_EPOCH ≠ 0`, which the pin no longer needs when no entry qualifies.
- The private `mergedAt_merge` (`Proofs/Transition/Upgrade`) keeps distinct owners: the targets are fixed before the moves, so the proof no longer needs them.

### Epoch and deposit transitions

- `processRegistryUpdates_ok_of_electra`: from Electra onward, success used to imply exactly the Electra per-index fold; now that equation also requires `fork < .pq`.
  PQ first folds `updateRegistryEntryElectra config 0`, then reads consolidation churn from the resulting state and runs refill.
  On proof candidate `35659128482`, Lean execution of the old registry stage (the earlier `refill`) at minimal PQ slot 80 with one active and one reserve validator of 64 ETH each and consolidation quotient 1 advanced the earliest consolidation epoch from 0 to 15 with two seats; it is a historical registry-stage check, not a current control.
  At this head a simpler state separates both lemmas: an expired attester record, no validators and no seat candidates, with valid churn parameters.
  The Electra fold is empty, but PQ prunes the record before the fold and the empty later passes do not put it back (`Transition/EpochUpdates.lean:129–136,144–181,195–213`).
  This is a reason derived from the source, on an arbitrary state, not a new kernel run (a5f9).
  With one seat and otherwise identical inputs the stage succeeded and kept 0.
  These are executable stage checks, not kernel-certified equalities or whole-epoch witnesses.
  `processRegistryUpdates_ok_of_pq` describes the PQ branch and `sameSizes_processRegistryUpdates` retains its cross-fork conclusion.
- `processRegistryUpdates_invariant_of_electra`: the same new bound restricts the old implication from preservation by each Electra step to `P after`.
  For example, take `P` to say the attester records equal the input records: the per-entry writes never edit records, but PQ prunes an expired one (a5f9).
  Readers of the two registry lemmas include `PartialFunding` (already pre-PQ), `ActiveKept`, `ActivationExitOrder`, `BalanceNotRaised`, `Invariants`, `PendingConsolidations`, `PendingTail`, `RegistryLifecycle`, `SyncCommitteeProvenance`, `ValidatorStep`, `DepartureQueue.Frames`, `DepartureQueue.Sites` and `RegisteredValidators`.
  The latter twelve require analysis of what each reads, not a common pre-PQ premise.
- **Historical, before `0272625d3`:** `processEffectiveBalanceUpdates_hysteresis` required `fork < .pq` because a seatless validator's update cap was its effective balance.
  The ring uses the withdrawal cap at every fork, so success under `IncrementWithinUpwardBand` implies `Hysteresis after` without that restriction.
  Superseded: see [Effective-balance hysteresis at every fork](#effective-balance-hysteresis-at-every-fork).
  `processEffectiveBalanceUpdates_updateHysteresisAt` uses the actual update cap for every fork.
  `UpdateHysteresisAt.epochTail`, `.setSlot` and `.upgradeToPq` preserve those bounds given them at input.
  In `EffectiveKept`, `hysteresis_of_epochTransition` feeds `hysteresis_of_advanceSlot`, `hysteresis_of_run_slot`, `hysteresis_of_crossing_slot` and `hysteresis_of_processSlots`; the transport check does not verify these callers.
- `scheduled_eligibility`: the conclusion still assigns the booked activation and finite eligibility, with eligibility after the fork possible only for a new validator.
  The revised helper additionally reads the input validator and requires `path = .fromReserve` to imply `refillCandidate forkEpoch s v = true`.
  Without that guard, a non-replaced input with eligibility `FAR` retains `FAR` when moved to active.
  `moveToActiveValidator_entry` gives the unconditional field update: reset eligibility for a replaced validator, otherwise preserve it.
  This is a helper-contract change, not a pre-PQ cutoff; there is no external Lean caller of `scheduled_eligibility` on the checked candidate.
- `processDepositRequest_of_fusaka`: unconditional equality with `addPendingDeposit` from `.fusaka ≤ fork` now also requires `fork < .pq`; the equation is unchanged.
  At PQ, an XMSS request for a preregistered key with mismatching credentials returns the input state, even with room in the pending queue.
  `processDepositRequest_success_iff` distinguishes that no-op from a successful bounded append, including removal of matching preregistrations before append.
  The start-index reader no longer uses the append equation; there are no remaining direct Lean callers on the repaired candidate.
- `processDepositRequest_ok`: the old successful-result theorem gives an appended queue, unchanged validators and balances, and an update to only the start index and pending queue.
  The checked pre-PQ theorem at `57ae316d` adds only `fork < .pq` and keeps those conclusions.
  At minimal PQ slot 7, start with an empty queue and one zero XMSS key with repeated `01` credential bytes, a zero VRF root and expiry 99.
  A request of amount 17 and index 3 with repeated `02` credential bytes returns the identical state; changing only those bytes to `01` leaves zero preregistrations and one pending deposit.
  Both results were checked by Lean reduction.
  The all-fork replacements are `processDepositRequest_success_iff`, `processDepositRequest_fields` and `processDepositRequest_registry_balances`.
  Readers such as `RegisteredDeposits` need the queue case split, while `FundingBlock` and `BlockLedger` can still use unchanged validators and balances without a new fork premise.
  `Invariants` and `Totality.ShapeBlock` also destructure the whole-state equality; at PQ they must allow the preregistration write.
- `writesRegistry_processDepositRequest`: success implied `WritesRegistry state after` from Electra onward; the candidate at `20ca840a` adds only `fork < .pq`.
  The matching slot-7 request above changes `validatorPreregistrations`, a field that `RegistryWrites.apply` always preserves.
  The shared frame is unchanged; `writesRegistry_processExecutionRequests` already assumes a fork before Gloas.
  `PayloadInputs` and `SyncCommitteeProvenance` use `processDepositRequest_fields` instead to retain their all-fork deposit cases.
  An independent OpenAI reviewer approved the Anthropic-authored restriction and built `RegistryWrites` on tree `3dc3d9cbd`.
  For an arbitrary minimal PQ base, the matching request leaves zero preregistrations and one pending deposit, but the frame requires one preregistration.
  Changing only the credentials to the mismatching value leaves the state unchanged.

### Parent request roots

- `parentRequestsRoot_of_before`: for a parent from before Heze, the Gloas-root equation used to apply whenever `.hegota ≤ fork`; it now also requires `fork < .pq` of the child.
  The parent-epoch premise and the equation, including its error case, are unchanged.
  At minimal PQ with a pre-Heze parent at slot 0 and a PQ child (Heze epoch 2, PQ epoch 3) and just one XMSS exit, the old equation predicts `preForkParentPqRegistrations 1`.
  Production checks the exit count before hashing and returns `tooManyOperations 1 0` instead.
  `parentRequestsRoot_of_pq` describes the PQ branch: a pre-PQ parent requires empty voluntary-exit and preregistration lists and uses the Heze root; a PQ parent uses the full root.
  Both theorems and the counterexample passed a prefix check at `41ec304f`; this does not establish a full `ParentPayload` build.
  No direct Lean caller of the restricted theorem was found at that revision.

### Parent payload and registry writes

At `c86c9c342`, `ParentPayload` builds with `--wfail` on the checked `Requests` dependency `ca846275d`.
The legacy `parentRequestsRoot_of_not_before`, `applyParentExecutionPayload_ok` and `processParentExecutionPayload_ok` gain `fork < .pq`; their conclusions stay unchanged.
They have 0, 1 and 29 external matching lines, respectively, on that base.
The two theorems fail for different reasons (a5f9).
`parentRequestsRoot_of_not_before`: for a Heze parent before PQ, one preregistration makes `parentRequestsRoot` return `tooManyOperations 1 0`, where the old equation gives the full request hash (`Transition/ParentPayload.lean:231–244`).
`applyParentExecutionPayload_ok`: a successful application with one fresh valid preregistration grows the preregistration array from 0 to 1, which the old reconstruction leaves empty (`Transition/PqRegistrations.lean:91–103`).
A failing root check is no witness for the second, which assumes a successful application.
`parentRequestsRoot_of_pq` describes the PQ root, `processParentExecutionPayload_cases` separates no change from successful application, and `applyParentExecutionPayload_writes` identifies the writes after settlement and requests.
The hash and availability projections remain fork-general.

At `d6fe940ab` with `ca846275d`, the full `RegistryWrites` module passes `--wfail`.
The withdrawal-request frame stays fork-general because initiating a reserve exit either leaves the state unchanged or writes a validator.
This check does not cover the other 24 migration modules.

### Effective balance cap and callers

At `db6010b0e`, `processEffectiveBalanceUpdates_effectiveBalance_eq` and `processEffectiveBalanceUpdates_effectiveBalance` gain only `fork < .pq`.
Their conclusions still use `withdrawalMaxEffectiveBalance`.
The first computes the effective balance with that cap; the second says the result is unchanged or at most that cap.
The owner's kernel check uses mainnet, PQ, default credentials, 40 ETH effective, eligibility epoch 5, and activation, exit and withdrawable epochs all `FAR`.
At a balance of 35 ETH the reserve cap is 40 ETH and the update returns 35 ETH; the withdrawal cap is 32 ETH and predicts 32 ETH.
Thus neither the equality nor the disjunction holds at PQ.
With reward readers `fa1ba951e`, the full Totality `EffectiveBalances` and `Registry` targets at `db6010b0e` pass `--wfail`; their downstream callers are not covered.
At `84a2b0922`, `processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap` exposes the fold equation with the cap on the validator entering the pass.
`updatedEffectiveBalance_frozen` proves a successful update leaves the effective balance unchanged when it equals the cap, the balance is at least that cap, and the preset satisfies `IncrementWithinUpwardBand`.
Neither lemma needs a change to the voter or block theorem.
On the local test merge `c4de195f9` with reward readers `fa1ba951e`, the owner built the full Totality `EffectiveBalances` and `Registry` targets with `--wfail`.
Both `_eq_sweepCap` and `_eq` use only the three standard axioms.
On the combined test base `f59ed72f8`, the sweep owner built the full `EpochUpdates` module containing the frozen-cap lemma and the full `EffectiveBalances` module containing `_eq_sweepCap` with `--wfail`.
The withdrawal transition and proof modules, `WithdrawalAmounts` and `BalanceCappedWithdrawals` passed there too; this does not verify the voter or block readers.

An independent OpenAI reviewer approved the Anthropic-authored legacy corollaries at `db6010b0e` and the all-fork sweep equation at `84a2b0922`.
The reviewer reproduced the 35 versus 32 ETH result and checked a sweep that pays 1 ETH from a reserve with a frozen 32 ETH cap and a 33 ETH balance.
The owner also checked the legacy corollaries on `4f6b9227a` with the combined deposit and reserve invariants.

The 23 caller sites on the review base are:

- `RegistryKept:96`, `BalanceNotRaised:1013`, `EffectiveFall:326`, `EffectiveKept:934,1181,1436,1545`, `InactivityLeakVoter:544`, `InactivityLeakTrace:165`, `EffectiveRise:454`.
- `Totality/PotentialEpochSteps:171`, `EpochAltair:41`, `AtCap:486`, `Supply:145`, `EpochElectra:530` (all under `Totality`).
- `FastConfirmation/PinDriftBound/EventsKept:272` and `Keys:329`.
- `DirectSafety/Apriori/Whistleblower:1035`, `Contracts/FirstDrop:1800`, `Contracts/Producers:402`, `Reserved/Epoch:202,832`, `Baseline:103`.

All four `EffectiveKept` callers quantify over arbitrary forks.
`effective_origin_slot` and `balanceDrift_band_update` need the split of the actual update, not the legacy cap.
For `balanceDrift_reference_update` and `balanceDrift_escape_update`, the reference bound against the withdrawal cap does not imply the same bound against the reserve cap.
This is a proof gap, not a counterexample to either caller.

### The cap law reads `capBoundAt` from PQ

From PQ a compounding validator's cap is the maximum stored in its credentials ([b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance)).
A stored cap can be below the 2048 ETH that the same validator had before PQ, so the upgrade can leave an effective balance above its cap.
So the steps keep `capBoundAt` instead of the cap (r530; r547).
Before PQ, `capBoundAt` is the cap (`capBoundAt_of_lt_pq`).
From PQ, for compounding credentials, it is the larger of the cap and `MAX_EFFECTIVE_BALANCE_ELECTRA`.
For other credentials it stays the cap (`capBoundAt_of_not_compounding`).
`CapStep.capped`, `CapStep.monotone`, `CapStep.upgrade_capped` and `EffectiveBalancesCapped` read it.
r446's form bounded the balance by the effective balance at the first PQ state, which no step relation can carry.

The bound does not fall at any step, so `CapStep.monotone` holds across the upgrade with no exception (`capBoundAt_fork_mono`).
A validator without compounding credentials has the cap `MIN_ACTIVATION_BALANCE` on both sides of the upgrade.
A consolidation target is compounding, and a switch to compounding only raises the cap.
`capBoundAt_le_capMaxAt` bounds it by the largest cap of the fork under `CapOrder`.

**Coverage.** At PQ the per-validator law is `EB ≤ cap` except for one case: a compounding validator whose stored cap fell below 2048 ETH.
For that validator the law is `EB ≤ 2048 ETH`, the case of controls (b) and (c).
The cap floor (671d9d0e1) would close it, since stored caps would then never be below 2048 ETH.
`withdrawalMaxEffectiveBalance_le_capBoundAt` and `capBoundAt_of_lt_pq` relate the two bounds.

`processPendingDeposits_total`, `processPendingBalances_total` and the `room` of `processPendingConsolidations_total` read the run cap law `capBoundAt` (r577, r579).
They are unchanged before PQ (`capBoundAt_of_lt_pq`).
At spec b002504af a stored cap below 2048 ETH read as itself, so at PQ a compounding effective balance up to 2048 ETH could exceed it, and the old form had no premise to give.
That is historical: `CapCrossingControl` showed it as written at c148015f9, where `caps_at_pq` read a 100 ETH stored cap as 100 ETH.
At this pin a stored cap below 2048 ETH reads as 2048 ETH, which the ported control's `caps_at_pq` now shows, so that case no longer reproduces.
The new overflow term `capBoundAt + balanceSum < 2^64` comes from `capBoundAt_le_capMaxAt`, `raiseRoom` and the supply bound below `2^63`.

**Block-level cap readers (`RetiredValidator`, `ShapeBlock`) take `CapOrder` in place of the single order field; conclusions unchanged (r566, r580, r585).**
ShapeBlock's `processBlock_shaped` does so since r580.
`processBlock_retired_validator`'s premise was `MIN_ACTIVATION_BALANCE ≤ MAX_EFFECTIVE_BALANCE_ELECTRA`; it is now `caps : CapOrder preset`, and the conclusion is unchanged.
It reads the retired fact from `CapStep.block`, which needs the whole order since r527.
The switch proof uses `pqStored` and `pq` to read back the PQ maximum and prove the cap does not fall.
The retired fact itself holds on every preset, since the switch writes only credentials; this is a stronger premise, not a counterexample.
`processBlock_validatorCap_mono` takes `CapOrder` for the same reason (r553).
Their callers in `Apriori/Penalties` already have it.

### The epoch limit before Altair reads the 8192 ETH cap

`Preset.epochLimitBeforeAltair` divides by `largestEffectiveBalance`, which now includes `MAX_EFFECTIVE_BALANCE_PQ` (8192 ETH).
So `epochLimitBeforeAltair_mainnet` states `2 * 10^6 ≤` instead of `9 * 10^6 ≤` (r599).
`epochLimitBeforeAltairAt` reads `largestEffectiveBalanceAt`: before PQ use master's maximum over all pre-PQ forks; from PQ use the current all-fork maximum.
It is not the cap of the fork itself: Phase 0 reads 2048 ETH, though its cap is 32 ETH (`capMaxAt`).
From PQ it is the old limit (`epochLimitBeforeAltairAt_of_pq`).
Before PQ `epochLimitBeforeAltairAt_mainnet_of_lt_pq` keeps the old statement, `9 * 10^6 ≤`.
The run readers (RunStep, Run, ChainRun, ChainHolds) still read the fork-free limit.
For a mainnet run starting before Altair, even one ending before PQ, the reader uses the exact limit of 2,251,799 epochs; the rounded guarantee drops from nine million to two million.
Their penalty bound goes through `RewardsFitBeforeAltair` and the Rewards lemmas that bound each effective balance by `largestEffectiveBalance`, about 15 sites in other files.
Reading the step's fork there would give the 32 ETH cap at every pre-Altair step.
That port is the follow-up row (r602, after the gate): runs ending before PQ then get `9 * 10^6` back.

### Registry totality for generic configurations

`processRegistryUpdates_total_of_electra` gains `fork < .pq` after its Electra lower bound; its success and post-state conclusions stay unchanged.
The old premises require a nonzero exit churn quotient, not a nonzero consolidation churn quotient.
At slot 0 with an empty mainnet-preset PQ registry and ceiling 5, every old premise holds when only `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` is changed to zero.
The PQ update cannot return a state because computing consolidation churn divides by zero.
The [Lean witness](https://ampcode.com/artifacts/pq-registryelectra-totality-concrete-counterexample-lean-d228ccee-cff1-4358-9ea5-14bd9b00effd) also proves the same state succeeds under the unmodified mainnet configuration.
Both standard configurations have nonzero consolidation quotients; no PQ totality theorem for them follows from this control.
At PQ, the public `processRegistryUpdates_total_of_pq` (RegistryPq) proves success under the PQ quotient, record, balance and cursor-room hypotheses: the slot, balances and effective balances stay, and consolidation-cursor room remains.
It does not export the Electra exit-cost and carry inequalities.
The callers are `Totality/EpochElectra:552,571` (PQ and pre-PQ) and `Totality/EpochExits:835` (pre-PQ); the restriction does not establish that either caller must change its statement.

An independent OpenAI reviewer approved the Anthropic-authored pre-PQ corollary at `352c4ac1e` and reproduced a second counterexample with a positive quotient.
A full consolidation queue with two seats fails where the one-seat control succeeds; with an open queue the successful booking advances the earliest epoch from 0 to 15.
The slot-80 fixture checks a registry step, not a whole epoch.
The owner built `Totality.RegistryElectra` on `4f6b9227a` with only the standard axioms for the corollary.
No epoch budget or carried premise follows without a proof that the booking fold fits and preserves its budget.

### Active indices and fork-indexed data

`isActiveValidator` checks the activation and exit epochs; from PQ the index list is the attesting set, so it also needs an attester record.
For example, at epoch 5 a validator activated at 0 with exit `FAR` and no attester record is active but absent from the PQ active-index list.
This example explains each predicate substitution below in `Proofs.Accessors`.
The PQ index list also excludes a replaced signer from its replacement epoch onward.
`isActiveValidatorAtFork` no longer reads its fork: it is `isActiveValidator` (`Accessors.lean:105–106`), so "fork-aware activity" below is ordinary activity.
From PQ, `getActiveValidatorIndicesChecked` returns `.ok` of the record-based indices, with no conversion to 64 bits (`Accessors.lean:213–214`).

- `mem_getActiveValidatorIndices_of_isActiveAt`: ordinary activity implies membership only with the added `fork < .pq` premise; `mem_getActiveValidatorIndices_of_attesting` takes `isAttestingAtFork` instead, and `mem_getActiveValidatorIndices_pq` states PQ membership.
  Readers to migrate include fast-confirmation indicators, sets, receiver exits, historical transport, margin drift, balance bounds, whistleblower and exit charges; also committee agreement, head totality, sibling cap and the inactivity-leak voter.
- `getActiveValidatorIndicesChecked_eq_ok_iff`: success with the pure list is equivalent to every fork-active position fitting in 64 bits, instead of every ordinarily active position.
- `getActiveValidatorIndicesChecked_error`: the statement is unchanged (the only error is overflow); its proof filters by fork-aware activity.
- `getActiveValidatorIndicesChecked_eq_error`: an out-of-range active position implies overflow only before PQ.
  From PQ the read never fails, so the overflow conclusion is false whenever an active position reaches `2^64`.
- `lt_of_getActiveValidatorIndicesChecked_ok`: a successful read bounds every active position by `2^64` only before PQ.
  From PQ the read succeeds without converting any position, so success bounds none.
  Kernel controls: `big_checked`, `eq_error_fails` and `lt_ok_fails` (`review/pq-unit3-f-controls/ActiveIndexControl.lean`, at `3bbb83988`): a PQ state with `2^64 + 1` registry entries and one record reads `.ok [0]`.
- `mem_iff_of_getActiveValidatorIndicesChecked_ok`: membership is equivalent to an indexed validator satisfying fork-aware activity.
- `mem_getActiveValidatorIndices_of_indexable`: the membership characterization under indexability uses fork-aware activity.
- `mem_getActiveValidatorIndices`: the membership characterization under the registry size bound uses fork-aware activity.

Before PQ, `isActiveValidatorAtFork_before_pq` recovers the old test; in every fork `isActiveValidator_of_atFork` recovers ordinary activity in the forward direction.

The following statements track fork schedules and wire types, rather than weakening a consensus invariant:

- `forkAtEpoch_eq_glamsterdam_iff`: the former Gloas interval also requires `epoch < PQ_FORK_EPOCH`, since PQ takes precedence even for an unordered configuration.
- `forkAtEpoch_eq_hegota_iff`: `HEZE_FORK_EPOCH ≤ epoch` becomes `HEZE_FORK_EPOCH ≤ epoch ∧ epoch < PQ_FORK_EPOCH`; at the PQ epoch the selected fork is PQ.
- `ForkEpochsOrdered`: the ordered schedule now also requires `HEZE_FORK_EPOCH ≤ PQ_FORK_EPOCH`.
- `Fork.pairwise_lt_timeline`: the ordered list now ends in PQ after Heze.
- `Fork.mem_timeline`: the list containing every fork now includes PQ.
- `Enr.forkAtEpoch_nextDigestEpoch`: an epoch assumed not to be a fork must also differ from the PQ epoch.
- `nextForkVersion_of_nextDigestEpoch`: the same exclusion applies to the next-version reader.
- `forkEpochs_mem_digestEpochs`: the membership conjunction also includes the PQ epoch.
- `length_digestEpochs_le`: the upper bound changes from nine to ten fork epochs plus the blob schedule length; a distinct PQ epoch can contribute one element.
- `length_ptcAttesters_le`: the payload-timeliness committee type gains a fork index; PQ and Heze no longer share a single committee length.
- `mem_of_ptcAttesters`: the same fork index now selects the committee type for the attester membership proof.

### Sync aggregate proof domains

PQ blocks have no sync aggregate and PQ states have no sync committees.
There is no PQ aggregate-processing call to instantiate the old Altair-onward equations; this is a change to the typed operation's domain, not a failing signature check.
Each of the following checked component proofs now takes `.altair ≤ fork ∧ fork < .pq` instead of `.altair ≤ fork`:

- `processSyncAggregate_ok`: success still gives a `SyncAggregateRun` whose result is the output; the following size and balance-frame proofs read it.
- `processSyncAggregate_eq_result`: a `SyncAggregateRun` still suffices for successful processing with that result; `HonestBlock` reads it.
- `processSyncAggregate_signed`: successful processing still implies its signature check; no external direct caller on the checked candidate.
- `sameSizes_processSyncAggregate`: successful processing still preserves registry and balance lengths; readers include `FundingBlock`, `PinDriftBound.Setting` and `BlockLedger`.
- `processSyncAggregate_eq`: successful processing still changes only balances; readers include `EffectiveKept` and `DepartureQueue.Frames`.

Consumers that handle blocks across forks must split on the presence of the aggregate; this domain change does not provide a PQ light-client replacement.

The following readers replace `.altair ≤ fork` with `.altair ≤ fork ∧ fork < .pq` to match their operations; their conclusions otherwise stay unchanged:

- `EpochBaseLaws.processSyncAggregate` and `frame_processSyncAggregate` describe successful aggregate processing.
- `EpochBaseLaws.processSyncCommitteeUpdates`, `frame_processSyncCommitteeUpdates`, `processSyncCommitteeUpdates_inside`, `processSyncCommitteeUpdates_current`, `processSyncCommitteeUpdates_next` and `sameSizes_processSyncCommitteeUpdates` describe the sync committee update.
  The two `SyncCommitteeProvenance` readers at lines 654 and 910 have not been checked in their module.

`processBlock_operationsInput` remains all-fork: its last conjunct tests `.altair ≤ fork ∧ fork < .pq` rather than `.altair ≤ fork` and returns the state after operations when there is no aggregate.
Readers include `RegisteredValidators`, `EffectiveKept`, `Totality.EffectiveBlock`, `Totality.ExitsBlock`, `RegistryLifecycle`, `LivenessVotes`, `PinDriftBound.Keys` and `HonestBlock`.
The four `EpochParticipation` declarations at `11b4abfe7` passed their full module check on `1b5cfee6f` with only standard axioms.
The five `Invariants` changes at `0873eeb9e` removed the sync diagnostics, but the module did not build.
On tree `3dc3d9cbd`, an independent OpenAI reviewer approved the eight Anthropic-authored sync retypings and the guard in `processBlock_operationsInput`.
`EpochParticipation` built there with only standard axioms; ten unrelated errors prevented an `Invariants` module pass there.
`RegisteredValidators` must split the guard, and `EffectiveKept` must carry the two-sided fork condition where the committee API requires it.
The review did not certify the callers.

At `3089436fc`, `processBlock_parts_of` changes the sync callback and its final guard from `.altair ≤ fork` to `.altair ≤ fork ∧ fork < .pq`.
`BlockOperationLaws.processBlock` changes only its sync callback; the conclusion `R state after` is unchanged.
The old statements no longer typecheck against `processSyncAggregate`.
An independent OpenAI reviewer approved both Anthropic-authored statements, checked equivalence before PQ and checked that the guard returns `.ok last` at PQ.
`BlockStep` built with `--wfail` and both declarations used only the standard axioms.
The builds for `EffectiveKept`, `DepartureQueue/Frames`, `DepartureQueue/PreElectra`, `DepartureQueue/Sites` and `ValidatorStep` stopped in imports before checking their callers.

### Recording votes in maps of different lengths

`setPtcVotes_get_of_not_mem` preserves an optional array lookup instead of a vector element.
`setPtcVotes_get_of_mem` guarantees `some (some value)` only when the position fits the stored array: writing to an empty array returns no element.
`size_setPtcVotes` proves the size is unchanged.
`mem_ptcPositions` and `Store.recordPtcVotes_onlyPtcVotes` index positions by `Fin (ptcSize preset fork).toNat` rather than the preset's fixed PTC size.
The membership and store-frame conclusions are unchanged, as is the statement of `Store.onPayloadAttestationMessage_onlyPtcVotes`.
Before PQ the position types have the same size.

At `8dc900a6`, `Store.onPayloadAttestationMessage_votes` drops both full-array size premises.
Its unconditional lookup conclusions become separate implications: if the position fits the timeliness array its timeliness lookup returns the vote, and likewise for the availability array.
The write preserves each array's size.
`onPayloadAttestationMessage_votes_of_sized` recovers the unconditional lookups when both input arrays have the expected size, as the old vectors did.
An independent OpenAI reviewer approved both Anthropic-authored statements at that revision, checked the vector-to-array bridge and tested empty, short and unequal arrays with distinct vote values.
Both declarations used only the standard axioms; no direct callers were found.
This check did not build the later `HistoricalTransport` and `SiblingCap` caller repairs at `3cd8e984e`.

`setPtcVotes` now returns `Except ForkChoiceError`, and `recordPtcVotes` propagates it.
It folds once over the positions of the message, with both arrays, and at each position writes the timeliness and then the availability.
A write at a position past the end of an array fails with the new `ForkChoiceError.ptcPositionOutOfRange position size` (code 55).
The earlier `setIfInBounds` and `mapIdx` forms skipped such a position without a word.
The spec writes both lists by index, position by position, so such a store makes it raise an `IndexError` at the first failing write; the Python rejection table records that.
The error carries the position and the size of that array, so the order matters.
With positions 0 and 2, and arrays of sizes 2 and 0, the first failure is the availability write at position 0, and `setPtcVotes_error_order` pins it.
`emptyPtcVotes` sizes each array to the committee at the fork of its block.
The new failure needs a store whose array is shorter than the committee of the message's fork, so a store built by EthLib's handlers behaves as before whenever the committee does not grow across forks.
`setPtcVotes_spec` replaces `size_setPtcVotes`, `setPtcVotes_get_of_not_mem` and `setPtcVotes_get_of_mem`.
It takes the premise that the call succeeds, and gives the sizes, the unselected positions and the selected positions of both arrays.
`setPtcVotes_ok_of_inside` and `setPtcVotes_error_of_outside` state when the call succeeds and when it fails, and `setPtcVote_of_inside`, `setPtcVote_of_outside` and `setPtcVote_ok` do so for one write.
The statements of `recordPtcVotes_onlyPtcVotes` and `onPayloadAttestationMessage_onlyPtcVotes` keep their conclusions.
`onPayloadAttestationMessage_votes` drops its two premises, old → new:

```text
old: (timelySized : ∀ votes, (store.payloadTimelinessVote gloas)[root]? = some votes →
        (ptcSize preset fork).toNat ≤ votes.size)
     (availableSized : the same for payloadDataAvailabilityVote)
new: no premise on the vote arrays; the conclusion is unchanged
```

The conclusion speaks only of the positions that the message selects, and an accepted vote has written each of them.
A write succeeds only at a seat, so the success of those writes puts each selected position inside both arrays.
The old premises asked for a seat at every position of the committee, which the conclusion does not use.
For example, with only position 0 selected and arrays of length 1 in a larger committee, the new theorem applies and the old one did not.
The old statement is an instance of the new one, so no caller loses a fact.
The theorem has no callers in the repository.

`Store.counts` uses `isActiveValidatorAtFork fork` in place of `isActiveValidator` to match `unslashedActiveBalances`.
A replaced PQ signer can still have a supporting vote but contributes no weight to the attestation score; before PQ the predicates agree.
The reviewer accepted the caller audit: `HistoricalTransport` needs fork-aware activity for its private membership premise, and `SiblingCap` projects it to ordinary activity.
`PayloadGhost`, `Optimistic` and `Reachable` built on the author's combined check `8a232ed4`; `FastConfirmation.Supporters`, `HistoricalTransport` and `SiblingCap` were not reached.

### Payload reveal from committee votes

At `84be2867a`, `Store.shouldExtendPayload_of_timely`, `Store.isAncestor_full_getHead_of_timely` and `Store.Reachable.isAncestor_full_getHead_of_timely` retain their conclusions.
Each replaces the two vote vectors of length `preset.PTC_SIZE.toNat` with arrays.
Each majority uses half its own array length instead of `ptcThreshold preset`.
At PQ, both arrays must also satisfy `hasPayloadVoteMargin config`.
These are sufficient conditions for extension from votes alone, not necessary conditions for extension.
Before PQ the margin premise is vacuous; the old thresholds are recovered when both arrays have the old vector length.
The only callers are the two forwarding theorems in the same file.

The author kernel-checked a concrete minimal PQ store with a verified parent and a boosted child built on the empty parent payload.
Both eight-seat arrays have five yes votes and three no votes; both pass majority but fail the margin at boost 40.
`shouldExtendPayload` returns `.ok false` in that store; this is not a reachability witness.
The [PQ fork-choice rule](https://github.com/ethlabs-org/consensus-specs/blob/01c5c89433cd1c4602b5d08104ece6adb996987a/specs/_features/pq/fork-choice.md#modified-should_extend_payload) requires both lists to pass majority and margin when the boosted child of the verified root builds empty.
In each list the score is `5 - 3 = 2`, below the strict cutoff `score > 8 * 40 // 100 = 3`.
This refutes a majority-only array port, not the literal old minimal vector premise: five yes votes do not exceed half of sixteen seats.
An independent OpenAI reviewer approved the three Anthropic-authored statements as sufficient conditions and checked the first proof in isolation.
On the local merge `8184e211b` with the real `PayloadInputs` at `68f4a718`, the author built `Invariants`, `PayloadInputs`, `Reachable` and `PayloadReveal` with `--wfail`.
All five public `PayloadReveal` theorems used only the three standard axioms.
The independent reviewer reproduced the four-module build on tree `b973d03b4` and replayed the concrete store on that tree and `482d3152c`.
The same three statements are carried by `work/caspar/pq-unit3-forkchoice-reds` at `3690e9e7b`, built with `--wfail` on the integration head `8e9fda1dc`.

### The static validator set counts the active stake

`StaticPair`, `staticPair_self` and `staticStore_getForkchoiceStore` read `isAttestingAtFork` where they read `isActiveValidator`.
So each validator it names counts in the active stake at the state's epoch.
It is active before PQ, and attesting from PQ.
The supporters of a node read `unslashedActiveBalances`, which from PQ keeps only the attesting set.
A static set stated by activity then no longer matches the supporters that `stake_honest_supportersOf_eq_of_staticPair` and `stake_supportersOf_le_of_staticPair` compare.
A validator of the PQ reserve is active and not attesting, so it satisfies the old activity condition but is never a supporter.
Before PQ `isAttestingAtFork_of_lt` makes the new condition plain activity, so the statements are unchanged there.
Nothing in the tree calls these declarations; `Models.Network.Execution.Static` is stated through `StaticStore` and is unchanged in form.
`work/caspar/pq-unit3-forkchoice-reds` at `3690e9e7b` builds `StaticValidators` with `--wfail` on `8e9fda1dc`.

### Properties retained and limits of the checks

- `depositRequestsStartIndex_processDepositRequest_of_fusaka` still covers PQ without a new premise: from Heze onward the state has no start-index field.
- `getBeaconProposerIndices_active` still establishes ordinary activity for a freshly drawn proposer; it is not a statement about every entry in an inherited lookahead.
- `refill_candidate_at_visit` preserves the selected input record through earlier refill visits; successful moves keep registry size and all exit epochs.
- The `DepartureCoverage` conjunct of `epochStage_coverage` concerns original indices, so a failed admission appending an immediately exited validator is not a counterexample.
  Its separate `RegistryLifecycle` conjunct cannot assume assigned activation is immutable: re-entry at an original index can move activation from 0 to 16 while its exit stays `FAR`.
  The original-index exit claim is retained, but a checked refill or top-up step is not a full deposit-batch or whole-stage proof.
  Successful re-entry can also change the consolidation queue; it refutes the unchanged-queue frame, not exit coverage.

### Fork-aware draw contracts

The [sync witnesses](https://ampcode.com/artifacts/pq-synccommittee-totality-unconditional-counterexamples-lean-968c9f13-26e1-44de-bda0-f2359105e8eb) and [proposer and PTC witnesses](https://ampcode.com/artifacts/pq-lookahead-ptc-totality-decision-record-lean-witnesses-16a02612-9329-4584-b4d6-aa3ebf435a4d) distinguish empty candidates from arithmetic room.
An unslashed validator at the draw cap, activated at 0 and replaced at 3, passes ordinary activity at epoch 5 but cannot sign at PQ.
The Opus proof owners and independent Astra reviewer agree on these changes; agreement does not imply a downstream build.

- `mem_getEligibleValidatorIndices_of_active`, `SyncDrawEnds.of_atCap` and `ProposersDrawEnd.of_atCap`: the activity witness changes from `isActiveValidator v epoch` to `isActiveValidatorAtFork fork v epoch`.
  The new theorem covers PQ; the before-PQ activity equivalence recovers the old premise for earlier forks.
- `getActiveValidatorIndices_eq_of_eq`, `SyncDrawEnds.of_eq`, `ProposersDrawEnd.of_eq`, `ProposersDrawable.of_eq`, `slotCommitteeMembers_eq_of_eq`, `PtcDrawsEnd.of_eq` and `PtcDrawable.of_eq`: the comparison now requires `.pq ≤ fork' ↔ .pq ≤ fork` in addition to the prior hypotheses.
  Equal registries need not select equal indices or preserve draw success across the PQ boundary; the witnesses include successful Heze controls.
- `PtcDrawsEnd`: the selection count is `ptcSize preset fork` instead of `preset.PTC_SIZE`, as in the actual committee draw.
- `PtcDrawsEnd.of_atCap`: the sufficient room bound uses `(ptcSize preset fork).toNat * registrySize < 2^64` instead of `preset.PTC_SIZE.toNat * registrySize < 2^64`.
  The old bound suffices on mainnet and minimal, not for arbitrary preset sizes; this does not refute termination when the new bound fails.

Affected readers include `EpochDraws.proposers`, `EpochDrawsEnd.ptc`, their draw-totality consumers in `Totality/RunHypotheses`, and the two transports at `Totality/Upgrades:73,249`.
The caller stack is for dependency testing, not evidence that these modules build.

The `sync` and `proposers` fields of `EpochDraws` likewise require `isActiveValidatorAtFork` rather than `isActiveValidator`.
Before PQ these predicates agree, including in the `RunFromAltair` caller.
On the combined test merge `b69effb7`, the owner built `Totality.ProposerLookahead` and `Totality.PtcWindow` with `--wfail` and found only standard axioms in the changed theorems.

`EpochDrawsEnd.ptc` uses `(ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64` as its callback antecedent, replacing `preset.PTC_SIZE.toNat` as the first factor.
`processEpoch_total_of_electra.ptcEnd` makes the same substitution.
Its `ptcRoom` uses the actual count times `registryLoad state`, which bounds the size of the moved registry.
These are sufficient bounds on the number of draws, not necessary conditions for termination.
Neither `EpochDraws.drawsEnd` nor `DrawsAtCap.drawsEnd` needs the draft `ptcSmall` premise or `ptcSize_le_presets`.

`RunConditions.loadRoom` replaces `preset.PTC_SIZE.toNat * start.load < 2 ^ 64` with `(max preset.PTC_SIZE preset.PTC_SIZE_PQ).toNat * start.load < 2 ^ 64` (`Totality/RunStep.lean:115–133`).
Its sync and geometry conditions do not change.
The same bundle requires `ptcPq : PTC_SIZE_PQ ≤ PTC_SIZE`, so the max equals the old `PTC_SIZE` for every admissible `RunConditions`.
A PQ size of `2^63` with load 2 separates only the isolated products; it violates `ptcPq`, so it does not separate the full bundles.
The field gives enough arithmetic room; it is not necessary for a particular draw to end.
On mainnet the product is `512 · 2^22 = 2^31`, far below `2^64`; at the general load cap of `2^40` it is at most `2^49` on mainnet and `2^44` on minimal.
Review: an independent reviewer accepted the arithmetic and, after one change to this wording, the entry as revised here.

An independent OpenAI reviewer approved the Anthropic-authored contracts at `d58c6f455` and checked the arithmetic controls at `3b5c3a08`.
The changes affect `RunStep`, `ChainHolds` and their mainnet instances; `Run`, `AltairWitness` and the two `Upgrades` transports need proof changes only.
An explicit nine-target build on the merge of `d58c6f455` and `6ae9f3f17` stopped in dependencies before it checked any of the nine target modules.
That run did not test the separate PQ proposer redraw.

### Epoch-stage expiry obligation

`EpochStepLaws` has no expiry field on the integration base.
The proposed additional obligation is `∀ state (pq : .pq ≤ fork), R state (processPreregistrationExpiry state pq)`.
The old fields allow equality of the preregistration lists as the relation; expiry can remove expired entries.
The proposal preserves `epochEdge` at PQ without requiring preservation across arbitrary list writes.
It affects the mutator and block frames, the conjunction constructor, and the step or frame laws in `PendingConsolidations`, `BlockCredits`, `EpochExits`, `RegistryLoad`, `FlagsActive`, `RegisteredDeposits`, `DepositCarryCore`, `BlockLedger`, `BuilderDebtSlots` and `EffectiveFall`.
Independent Anthropic review of the OpenAI-authored field agreed with its scope and checked the mutator frame, block frame and conjunction cases by elaboration.
Additional affected constructors include `SlashedFlags`, `LivenessVotes.FlagsBack` and `DirectSafety/Evidence.SlashedKept`; downstream instances have not all built.
At `7e22b8f1e` the same reviewer checked the exact expiry and booking laws and their three constructors.
The six declarations inspected in isolation used only `propext`, `Classical.choice` and `Quot.sound`.
The module still failed in parent transport and three deposit callers; this was not a `check-decls` pass.

`EpochBaseLaws.processRegistryUpdates` keeps its all-fork conclusion `R state after`.
Its input laws now also require `bookConsolidation` at PQ: a successful `computeActivationExitEpoch` and exact `churnQueue` booking above the refill threshold must relate the two states differing only in `earliestConsolidationEpoch` and `consolidationBalanceToConsume`.
This adds no pre-PQ obligation and assumes no upper bound on the entrant's effective balance.
The open-seat witness and full-seat control above distinguish the booking from the Electra per-index fold.
OpenAI authored the law and an Anthropic reviewer agreed with the exact implementation at `7e22b8f1e`.
Of the affected instances, `earliestLaws` and `consolidationLaws` require exact queue equality and cannot discharge the PQ obligation.
The `RunBounds` caller needs a bound on the sum of bookings across registry updates and pending deposits, not a bound for one successful booking.
The review does not cover the separate PQ deposit registration write or establish whole-epoch totality.
At `59e3335fa` the epoch transition does not implement `process_reserve_rewards`, which the pinned PQ specification places between ordinary rewards and registry updates.
Its genesis and leak exclusions, per-flag rounding and reserve payments require a separate implementation and parity check.

### Parent voluntary exit requests

At `cad976dda`, `processParentExecutionPayload_step_of` retains its conclusion `step state after` at every fork from Gloas onward.
Relative to `7e22b8f1e`, it adds one premise after `consolidation`:

```lean
(voluntary : ∀ {state after} {pq : .pq ≤ fork} {request : VoluntaryExitRequest},
  processVoluntaryExitRequest config state pq request = .ok after → step state after)
```

Before PQ the premise is vacuous.
At PQ, preregistration preserves the validator registry, so the existing `keep` premise suffices.
`processVoluntaryExitRequest_cases` instead gives three outcomes: no change, a reserve exit or an ordinary validator exit.
The two exits can change the registry without the execution credentials and matching source address needed to reproduce a withdrawal request.

OpenAI authored the change; the independent Anthropic reviewer agreed with its exact statement and proof at `cad976dda`.
The frame and registry-size callers in `Invariants` cover all three cases.
The reviewer found 13 other call sites: `LivenessVotes`, `DirectSafety/Evidence`, `DirectSafety/IntervalBounds`, `RegistryLifecycle`, `BlockCredits`, `EffectiveKept`, `PendingTail`, `ActivationExitOrder`, `DepartureQueue/Sites`, `Totality/FlagsActive` (two), `Totality/SupplyBlock` and `ValidatorStep`.
The review did not establish these callers' relations or a whole-tree build.
The six declarations inspected in isolation used only the standard axioms; the three module errors at that revision were in pending deposits.

Each public statement change requires a checked counterexample or a clear reason and agreement from an independent reviewer of the other model family.
Record the old and new statement, reason, replacement and affected callers; prefer retaining PQ coverage and using existing laws.

### Pending-balance totality at every fork

`processPendingBalances_total` (Totality/PendingBalancesPq) covers every fork, with the old premises and the guarded `pqInputs : .pq ≤ fork → PendingBalancesPqInputs config state`; its conclusion is the old one.
`processPendingBalances_total_of_beforePq` keeps its statement and is now its corollary.

- **Why PQ needs more:** at epoch 2, a new 1-Gwei XMSS deposit can require immediate exit.
  With withdrawal delay `2^64 - 1`, the plain deposit pass succeeds but the PQ pass overflows while setting the withdrawal epoch (a checked example, not a canonical configuration or a run from genesis).
  The field `delay` excludes it.
- **State fields:** `funded` (balances plus queue below `2^63`, which bounds each PQ bid), `summed` (effective balances plus queue below `2^64`), `delay` (current epoch plus withdrawal delay below `2^64`) and `reserve` (the consolidation cursor leaves one booking per deposit read).
  These are the inputs of `processPendingDepositsPq_total` that the old premises do not give.
- **Constants:** `PendingBalancesPqConstants` holds a consolidation quotient of at least 2, the seed lookahead plus one within the withdrawal delay, `MAX_EFFECTIVE_BALANCE_ELECTRA < 2^63` and the activation balance within it.
  `decide` proves them for mainnet and minimal (`PendingBalancesPqConstants.mainnet`, `.minimal`), and `PendingBalancesPqInputs.ofState` takes only the state fields when the constants decide.
- **Derived, not assumed:** the consolidation `rates` bound follows from the old `summed` and a quotient of at least 2, and the first activation epoch follows from `delay` and the lookahead constant.
- **Helpers:** `processPendingDeposits_pass_writes` (EpochPending) is public, and EpochElectra's `capped_increaseFrozenEffectiveBalance` and `capped_processPendingConsolidations` moved, public and unchanged, into the new module.

### Beacon API vote counts on arbitrary stores

`ptcCounts_le` no longer bounds counts by the committee size for every store.
It requires the two vote lists at the queried root, when present, to fit the fork's committee size.
That bound also prevents wraparound in the comparison `timelyYes <= recorded`.
`ptcCounts_le_size` needs no size premise: from Gloas onward each count is bounded by the length of the list it reads, after applying the missing-map default.
The two timeliness counts use the timeliness list; available yes uses the availability list.

Even before PQ a 17-entry list for a 16-member committee refutes the old arbitrary-store bound.
Before Gloas the counts are zero.
Anthropic authored the replacement; OpenAI approved exact revision `7351f7236549910f9d693cc4237239faccd077f6`.
The reviewer built `Debug` with `--wfail` (407 jobs), checked one and both maps missing, and checked a symbolic wrapped count tuple `(0,1,0)` with only standard axioms.
There are no direct callers; these controls do not establish which stores are reachable or certify `DebugReachable`.

### Reviewed committee and payload contracts

OpenAI approved the Anthropic committee transports and Beacon API contracts at `0ea674d094afb385cf24d1b455e46852cd615b7b`.
`ForkActiveAt` compares each state's actual membership at one epoch, treating an absent position as inactive.
Equal pointwise membership preserves ordered active indices, including checked overflow for an active index at or above `2^64`.
The reviewer checked nonempty Heze-to-PQ transport and registries agreeing at one epoch but not throughout the preceding interval.
Sync lookup success implies a pre-PQ fork; a PQ lookup returns 400.
The PTC response and serializers use the actual count; nonzero count and a size strictly below `2^32` are sufficient serializer hypotheses, not failure witnesses.
Both reviewed modules passed `--wfail`; `check-decls` reported zero findings across 24,544 declarations.
This does not check the `RunKept.active` producer or the sync guard in `Run.syncCommittee_keys`.

At `68f4a7181`, `processBlock_gloas_ok` keeps its premises and describes a successful sync step only in the production sync branch.
At PQ it describes the skipped step; requiring a successful sync operation there would exclude successful PQ blocks.
The old clause fails to elaborate at `4dd235ff0`.
Anthropic approved the OpenAI-authored repair and built `PayloadInputs`, `HonestBuilder`, `Engine.Proofs.PreparePayload` and the controls with `--wfail` and no declaration findings.
`BuilderDebtBlock` consumes the changed clause and must handle the skipped step by reflexivity; that caller was not checked.

### Rewards totality at a generic increment

The published `processRewardsAndPenalties_total` with the six old `RewardsFit` fields does not hold at PQ for all presets.
With increment `2^63`, no active stake and one reserve balance of `2^63`, the floored active balance plus reserve balance is `2^64`.
All old premises hold, but the PQ rewards step returns `.accessor (.arith .overflow)`; the Heze rewards step succeeds on the same registry.
On `d00de5ee` the independent OpenAI reviewer replayed the witness and checked by kernel reduction that its proposition negates the original statement from `354eebff1`, using only standard axioms.
This does not refute attestation totality.

At `c7e393f55`, `processRewardsAndPenalties_total` adds only `(pqRoom : .pq ≤ fork → BaseRewardRoom config state)` to that statement.
The six `RewardsFit` fields, successful after-state and per-balance reward ceiling are unchanged.
Before PQ the premise is vacuous; at PQ genesis the step skips the read and can succeed without room.
Three new declarations in `EthLib.Consensus` express the condition on the read:

- `BaseRewardRoom` means `max(I, A) + R < 2^64`, where `I` is the increment and `A` and `R` are current-epoch active and reserve effective-balance sums.
- `getBaseRewardTotal_ok_iff_room` proves at PQ, under `RegistryWithinLimit` and registry effective sum `E < 2^64`, that the read succeeds with a result at least `I` exactly when there is room.
- `BaseRewardRoom.of_deficit` derives room from `E + (I - A) < 2^64` using natural subtraction and PQ disjointness (`13a03f1ab`).
  The converse fails: changing the witness's reserve key to an exited key leaves `E` unchanged, but `R = 0`, and rewards succeed with the balance unchanged.

OpenAI approved the Anthropic-authored four contracts after checking the overflow, one-less-than-overflow, exited-key, Heze and skipped-genesis cases.
The identical rewards file built with `--wfail` on `d67e53046` (2127 jobs, standard axioms); the exact revision alone stops at `Invariants:1340`.
At `673f396ac`, `EpochAltair` discharges room from `fork < .pectra`; `EpochElectra` uses `of_deficit` and `tripled` on the rewards-input registry.
The author built `EpochAltair` on the joined dependencies; `RegistryLoad` blocked `EpochElectra`, and the reviewer did not build either caller.

`processReserveRewards_total` at `e4c2815c1` takes the original six-field fit, explicit sufficient curve `max(I, E) + E < 2^64` and balance headroom, not `BaseRewardRoom`.
It preserves the frame and balance count and bounds the output balance sum by the input sum plus registry size times `reserveRewardCeiling`.
The independent OpenAI review of the Anthropic proof built `ReserveRewards`, `Reserve` and `Rewards` on the exact revision (2129 jobs, standard axioms); no theorem caller or whole-library build is certified.

### Effective-balance cap during a leak

`balanceNotRaised_processEpochAltair` inserts `EpochStage.Edge config checks .reserveRewards rewarded reserved` and replaces `BalanceNotRaised index rewarded settled` with `BalanceNotRaised index reserved settled`.
On `b62c4125a`, with empty queues, index 12 at slot 23 goes from 32,000,000,000 to 32,002,173,441 Gwei across that edge.
This is a stage witness, not a whole-epoch refutation.
The edge is identity before PQ and in a leak at every fork.
OpenAI approved the Anthropic proof at `aee948022`, checked the identity in the kernel and built `BalanceNotRaised` with `--wfail` (1533 jobs, standard axioms).
`InactivityLeakTrace` consumes the new edge.

`leakEpoch_processEpoch` and `leakEpoch_advanceSlot` use fork-aware eligibility.
Their update equation replaces the initial validator's withdrawal cap with `sweepMaxEffectiveBalance preset fork { now with effectiveBalance := validator.effectiveBalance }`.
The indexed output record with its old effective balance restored is the actual input record to the sweep.
Before PQ the withdrawal-cap equation follows from preserved credentials.
The 40/35/32 control distinguishes the cap at the update, not at a whole epoch or run.
OpenAI approved the two Anthropic-authored epoch statements at `3ea4bcb17`, replayed the controls and built the same file with `--wfail` on the `f6561df7` dependency tree (1593 jobs).
The direct caller in `InactivityLeakRun` has no build or statement approval from this review.

`effectiveBalance_le_of_leak_of_caps` and `effectiveBalance_le_of_leakEpochs_of_caps` are additive upper bounds.
Each step may use `cap = largest` or `cap = effective t` instead of always using `largest`; the latter case covers a frozen validator.
The original fixed-cap theorems retain their statements and follow by choosing `largest` at every step, as happens before PQ.
OpenAI approved the Anthropic proof at `73bf6d595` after checking initial effective balance 40 above `largest = 32`, frozen cap 40 and a frozen decrease to 35.
`InactivityLeakBound` passed `--wfail` with standard axioms.
The `effectiveBalance_le_of_leakRun` and `twoThirds_of_leakRun` drafts change only the fork argument to eligibility in `absent`; `capped` and both conclusions retain their original text.
The voter caller mirrors `capped` at `b0d891d6c`.
The exact run build stopped in `Stake` and `Committees`; the combined dependency build stopped in `ActiveKept`, before reaching the run theorem.

### The near exit reserve bound holds from Electra, with one fork-schedule cut

`Run.exitReserveWithin_le` bounds the near exit reserve of a state from Electra at every fork, including PQ.
This widens its coverage: it took `early : fork < .pq` before, and so did its `RunBounded` corollary.
From PQ a seat holder that a handover replaces leaves at the epoch its replacer books in the consolidation queue.
Its effective balance is at most that booking (`processSeatUpdates_of_booked`), so the consolidation churn of `exitReserveBoundWithin` covers it.
The exits that PQ writes without the queue are at most the current epoch, so they are never in the window.
These are the upgrade's lowered exits and the unseated entrants.
A pending deposit appends a validator with no exit, since spec b002504af removes the PQ deposit path (`applyPendingDeposit_exits`).

The theorem takes `separated : ForkEpochsSeparated` in place of `early : fork < .pq`.
Its `order` premise is still `ExitChurnOrder`.
`separated` cuts a slot that upgrades a state both to Electra and to PQ.
`ForkEpochsOrdered` allows that slot when the two fork epochs are equal.
No planned network crosses both in one slot.
On the minimal configuration Electra never starts, so the theorem is already silent there.
It took `booked`, the end of the consolidation queue below `FAR` from PQ; the ring drops it (r936).
On the ring (r832) the PQ window counts exits only, so the handover argument below is historical; see the ring entry for `ExitReserveBound`.
Both theorems also took `risesHandover`, which the ring retires.
It reads only a replaced seat holder that is active at the source and whose first record ends after the source's current epoch (r504, r510).
Every holder that the window charges is both, by `mem_exitWindow`.
It says that such a holder's effective balance at the source is at most its effective balance at the handover plus `R`.
It extends `rises` from departure charges to handover charges and is open, like `rises`.

From PQ the overshoot of each queue is `capMaxAt preset fork`, read at the source's fork.
Spec [d296c473b](https://github.com/ethlabs-org/consensus-specs/blob/d296c473bcb44b6fff8602c6c92525db9d1bf926/specs/heze/beacon-chain.md) lets a compounding validator store a maximum of up to `MAX_EFFECTIVE_BALANCE_PQ`, 8192 ETH, so one charge can reach it.
So `exitReserveBoundWithin` takes the fork, and its overshoot is `2 * capMaxAt`.
Before PQ `capMaxAt` is `MAX_EFFECTIVE_BALANCE_ELECTRA`, and the bound is unchanged.
On mainnet, over three epochs at a total of 16384 × 2048 ETH, `exitReserveBoundWithin_mainnet_pq` gives 20992 ETH, and `exitReserveBoundWithin_mainnet` at `.glamsterdam` still gives 8704 ETH.
`charge_amount_le` bounds a charge by `capMaxAt` of the run's last fork.

`rises` is an open law, not a premise that a run discharges, and it fails on a reachable shape.
A consolidation target that has booked its exit at 32 ETH can receive 2016 ETH before its exit epoch.
`process_pending_consolidations` reads only the source, so the move happens when the source's withdrawable epoch ≤ the settling epoch < the target's exit epoch.
The effective balance update then raises the target to 2048 ETH while it is still active.
The kernel control is `review/pq-unit3-receiver/TargetExitControl.lean` (`target_books_32`, `source_settles_before_exit`, `target_active_at_2048`), on a Heze state with the Electra rules.
From PQ `increaseFrozenEffectiveBalance` also raises a reserve consolidation target without a seat, up to its maximum.
`review/pq-unit3-receiver/HandoverRaiseControl.lean` (`holder_reserve_seatless`, `handover_raised_to_8192`) raises a handed-over holder from 32 ETH to 8192 ETH in one pass.
That holder's first record ended at the current epoch, so it is not in the window, and the record guard of `risesHandover` leaves it out.
Without the guard the premise would need `R ≥ 8160 ETH` for it.
The activity guard is needed too: `withdrawn_holder_rises` in the same file has a handed-over holder that exited and is withdrawn before its record ends.
A deposit to it is credited outside the churn, and the update raises it from 0 ETH to 2048 ETH, since an inactive validator's update cap is its maximum.
That control checks the last epoch only; the run before it, with a consolidation backlog of more than 261 epochs at the handover, is reasoned from the rules.

A validator of the window is active at the source.
`mem_exitWindow` gives two ways for it to leave within the window.
Either its own exit epoch is in the window, or, from PQ, its first attester record ends in the window.
The first is a departure charge and the second a handover charge, so each window validator has one call.

### Fast confirmation uses activity at the balance source's fork

`ForkChoice/FastConfirmation.lean` uses `isActiveValidatorAtFork fork` at the balance source's current epoch for partial committee weight (line 187), support (227) and equivocation (247).
A covered weight range reads total active balance; an empty range contributes zero.
Support also requires an unslashed validator.
A failed store lookup is not evidence that a validator is inactive.

The six reviewed contracts are in `EthLib.Consensus`:

- `Store.activeMembers` replaces the `isActiveAt` filter with `(balanceSource.validators.data[v.toNat]?.map (isActiveValidatorAtFork fork · (getCurrentEpoch balanceSource))).getD false`.
  `equivocatorsOf` and `parentVotersOf` use it in `Sets`.
- `Store.mem_activeMembers` replaces plain `isActiveValidator` with `isActiveValidatorAtFork fork` in its membership equivalence, used in `Sets` (85, 296, 365).
- `Store.mem_parentVotersOf` makes the same replacement in the unslashed-and-active conjunct of its equivalence, used in `Sets`.
- `stake_le_computeCommitteeWeightBetweenSlots_of_reads` makes the replacement in `inside`, strengthening the premise used by `Indicators` (453, 558) and `SiblingCap` (134).
- `stake_le_computeCommitteeWeightBetweenSlots` strengthens `inside` the same way for `TargetCount` (564), `SourceWindowMargin` (582, 2274), `Sets` (292, 585) and `HistoricalTransport` (1334).
- `exists_stake_of_getNodeSupportBetweenSlots` makes the replacement in the conclusion's voter equivalence, used by `Sets` (504) and `Indicators` (556).

Before PQ fork-aware activity reduces to ordinary activity, with no extra premise or fork restriction.
At slot 160 (epoch 5), validator 0 activated at epoch 0 with handover at epoch 3 and far-future exit is plain-active but not PQ-active.
The author's kernel control compared plain, Heze and PQ activity; the reviewer also checked that `activeMembers` on singleton participants includes 0 at Heze and excludes it at PQ.
These are not full-store support, weight or confirmation witnesses.

OpenAI approved the six Anthropic-authored contracts at `9efd10d1e`, unchanged on composite `6ea4bbe17`.
The reviewer built `Basic`, `Indicators`, `Sets`, `Supporters`, `ConfirmedRoot` and `TargetVotes` with `--wfail` (5021 jobs); the five theorems use only standard axioms.
`ActiveKept` and `RegistryLoad` block the broader build; `SiblingCap`, `TargetCount`, `HistoricalTransport` and `SourceWindowMargin` still need caller verification.

### Eligibility and fork-choice readers

Seven reward conclusions now call `isEligibleValidator fork (getPreviousEpoch state) v` instead of omitting `fork`: `getEligibleValidatorIndices_ok`, `getFlagIndexDeltas_getD`, `getInactivityPenaltyDeltas_getD_of_altair`, `getAttestationComponentDeltas_getD`, `getInactivityPenaltyDeltas_getD_of_lt_altair`, `penaltyEntries_le` and `processRewardsAndPenalties_of_leak`.
The old call no longer elaborates; before PQ the activity test reduces to the old one, while at PQ a replaced validator past handover need not be active.
Consumers include Beacon API rewards, epoch participation, ceiling and issuance bounds, validator steps, epoch reads and the leak trace and voter proofs.

`ptcMajority_not_both`, both verified and unverified cases of `payloadTimeliness` and `payloadDataAvailability`, and `shouldExtendPayload_of_unknown_availability`, `shouldExtendPayload_of_votes` and `shouldExtendPayload_of_votes_or_no_boost` read arrays rather than fixed vectors.
The threshold uses the actual array length; at PQ the vote-based extension case also needs margin on both arrays, as in the empty-parent control above.
Before PQ the margin is not required; handlers allocate the legacy committee length, but an arbitrary store need not have that length.
`getForkchoiceStore_fields` initializes votes with `emptyPtcVotes preset fork`; `mem_unslashedActiveBalances_of_found` and `mem_unslashedActiveBalances_iff` use activity at the fork, which agrees with plain activity before PQ.
Consumers include `PayloadReveal`, store initialization and vote origins, `Ghost`, historical transport and margin bounds.
OpenAI approved these Anthropic-authored reader changes at `482d3152c` (reward edits `bba1a6b0d` and `f59ed72f8`).
Five targets passed `--wfail` (2241 jobs); the 31-caller build stopped in `Ghost`, `Handlers`, `Invariants`, `RegistryElectra` and `SyncCommittee`.

### Reserve membership and the epoch trace

At `cf8063ec4` the reserve predicate takes the configured PQ fork epoch; its indices and balance sum include replaced validators from handover until exit but exclude post-upgrade deposit entrants scheduled for activation.
This follows `is_reserve_validator` in consensus-specs `e50ac9695`.
`getBaseRewardTotal` adds reserve stake only at PQ; before PQ it returns the active total.
At `13a03f1ab`, `activeEffectiveSum` and `reserveEffectiveSum` give the unfloored components.
`isReserveValidator_eq_false_of_active` and `activeSum_add_reserveSum_le` establish disjointness at PQ, not before it.
For handover 2 and exit 4, the reviewer checked active only at 1, reserve only at 2, neither at 4; at Heze both tests can hold at 2.
That overlap describes the model at `13a03f1ab`.
At `12fb3f82f`, `reserveEntry` excludes marked attesting indices, and `activeSum_add_reserveSum_le` has no fork premise.
`getBaseRewardTotal_le_of_lt_pq` uses the active-only bound `max(I, registrySum)`; at PQ use `getBaseRewardTotal_le_deficit`, which adds the active-floor deficit to the registry bound and needs that sum to fit.
At PQ the active-only bound fails: with no attesting validator and one active reserve validator of effective balance `I`, the checked read is `I + I` against a bound of `I`.
`sumMarked_active_eq`, `getTotalActiveBalance_toNat_of_within`, `sum_getReserveValidatorIndices` and `getTotalReserveBalance_eq` connect the sums to checked reads.
`getReserveValidatorIndices_exists_ok`, `getTotalReserveBalance_le`, `getBaseRewardTotal_le_sum`, `getBaseRewardTotal_le`, `getBaseRewardTotal_le_deficit` and `getBaseRewardTotal_le_of_lt_pq` give sufficient room and bounds for those reads.
The asymmetric control has active 19, reserve 7 and registry sum 31; the checked totals are `max(I,19)` and 7.

`EpochStage.action`, `Edge`, `startsAt` and `epochBeforePayments` insert `reserveRewards` between rewards and registry, as in `process_reserve_rewards` at `e50ac9695`.
`EpochPrefix` and `EpochPaymentsRun` insert `reserved` and `reservedOk`; registry processing starts at `reserved`.
`EpochPrefix.trace`, `of_trace`, `depositTrace`, `EpochTrace.through_effectiveBalances`, `through_payments` and `processEpoch_registryCut` carry that stage; before PQ it contributes an equal state.
`processReserveRewards_rel` transports relations preserved by the balance writes.
Callers include funding and payment traces, registry load, effective-balance bounds and `Invariants`; the deposit and reward-frame changes meet in `d36e45f8a`.
OpenAI approved the Anthropic stage and reserve changes (`1338991d6`, documentation `0bf566ca8`, and `13a03f1ab` against `0561ee4cb`).
Four targets passed `--wfail` at `13a03f1ab` (2091 jobs); the checked trace and reserve theorems use only standard axioms, not a build of every caller.
The reserve-only review at `e4c2815c1` also covers the additive `Preset.reserveRewardCeiling`, `rewardsCeiling_eq`, `reserveRewardCeiling_le_rewardsCeiling` and `reserveFlagReward_le`.

### A paying reserve stage changes balances

- Declarations: `EpochStage.Edge.records`, `EpochTrace.records` and `EpochStage.records_other_of_mem`.
- Before: excluding six stages implies equality of validators, balances, pending consolidations, deposit carry and slot.
- After (approved scope): exclude `reserveRewards` as well for the five-field conjunction.
  The reserve stage still preserves the four fields other than balances.
  Before PQ, at genesis and during a leak its successful edge preserves the whole state.
- Counterexample: in the executable PQ replay at `b62c4125a`, slot 23, validator 12 goes from 32000000000 to 32002173441 Gwei across reserve rewards.
  This is not a kernel proof of that numeric payment.
- Callers: stages such as justification discharge the seventh exclusion by constructor disjointness, as does the ordinary stage in `DepositCarryCore`.
  `FundingEpoch.funding_stage` must account for the actual payment when its prefix contains reserve rewards.
- Checks: the four unchanged fields and the three identity cases were kernel-checked with standard axioms only.
  A full build of the repaired producer and its callers is outstanding.
- Review: Claude identified the missing exclusion at `d36e45f8a`; independent GPT source review approved the narrower records claim, not a weakening of `validators_eq`.

The invariant laws at `6ae9f3f17` and `d36e45f8a` compose with standard axioms only.
Neither consensus-specs pin `9b5bf5750` nor `2de2179fd` contains preregistration expiry.
The expiry law was checked against the Lean definition only, not for agreement with either pin.

### The folded PQ state includes preregistrations

The wire format follows `pq-fast/gloas-min` at `01c5c8943`, `specs/_features/pq/beacon-chain.md`, not the standalone EIP-8205 feature.
`BeaconState` ends with `validator_pq_registrations`, `builder_pq_registrations` and `validator_preregistrations`, in that order.
The last field is a `ProgressiveList[ValidatorPreregistration]`.
Each entry contains `pubkey: XMSSPubkey`, `withdrawal_credentials: Bytes32`, `vrf_root: Root` and `expiry_epoch: Epoch`, in that order.
The 43-versus-42 field mismatch from the older comparison does not justify removing the field on this pin.
Test the complete state in both decoding directions, including a nonempty entry, and compare the SSZ bytes and hash-tree root.

### No parent request lowers an assigned exit

`lives_processParentExecutionPayload` (`BlockLedger`) states `Lives s t` after every successful parent payload from Gloas onward, at every fork.
`livesLifecycle_processParentExecutionPayload` also gives `RegistryLifecycle s t`.
Unit 3 removes `PqDeposits.initiateReserveExit` (`86d9cd5fd`), so from PQ the exit and withdrawal requests of a parent payload start ordinary exits.
An ordinary exit sets an exit only from `FAR_FUTURE_EPOCH`, so no request lowers an assigned exit or withdrawable epoch.
`8329d35e8` removed the `fork < .pq` premise that Pari's `6e768fdbb` had added; the other premises and the conclusion are unchanged.
The earlier kernel witness, in which a request lowered validator 0's exit and withdrawable epochs from 10 to 6, ran the reserve-exit path that unit 3 removed, so it is no counterexample at this head.
`BlockCredits.block_balances` and `DirectSafety/Includable` read the theorem at every fork, with no premise on assigned reserve exits.

### The honest proposer opens a leaf of its registered VRF tree

**Old claim.** The two `stateBeforeOperations_honestBlock` success results do not limit the current slot.
Their BLS reveal argument and the `HonestBlock.syncBits` projection do not cover the PQ API at `eb2e09a34`.

**Rule.** The PQ case of `processRandao` checks the slot and the registered root.
The honest construction uses the same seed for `computeVrfProof` and `computeVrfRoot`.
`isValidVrfProof_computeVrfProof` proves the opening for indices below `2^VRF_TREE_DEPTH`.
Spec `f90eeb4c2` sets the depth to 32 and uses 36-byte SHAKE256 hashes.
`computeVrfNode_succ` takes 36-byte children, and `computeVrfNode_branch` covers all 32 heights.
`computeVrfSecret` reads a 36-byte slice of the SHAKE256 stream for its batch of 1024 leaves.

**Registration layout.** Heze requests carry 72 bytes of PQ data for validators and 36 for builders.
`pqKey` and `getValidatorVrfRoot` split the validator's data into a 36-byte key and a 36-byte root.
`isPqConsolidation` and `pqConsolidationTarget` split a consolidation at byte 24 instead.
`xmssPubkeyOf` reads a deposit key after its 12-byte prefix.
`depositPqData` and `preregistrationMatches` read the first 36 bytes of the signature field as the root.

**Control.** Slot `2^32 - 1` is the last index of the committed tree.
At slot `2^32`, a header at the preceding slot is fresh and adding 8192 still fits in 64 bits.
The path then ends at node `(32, 1)`, not the root position `(32, 0)`.
This separates the slot hypotheses; it proves neither hash inequality nor reachability.

**Replacement.** Give the two prefix success results `inTree : .pq ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat`.
Earlier forks discharge it by contradiction; PQ keeps every slot of the tree.

**Scope.** Do not put this premise in `HonestBlock` or `Step.Honest`.
Unrelated readers do not need a successful opening, and assuming the check succeeds would obscure what the construction proves.

**Callers.** The plain wrapper forwards `inTree` to the deposits result.
`processBlock_honestBlock_of_attested` passes it to the same result on the actual operations path.
Both public honest-block success callers pass it to that helper; the budget owner has prepared these edits locally.
The pre-Electra branch in `LivenessBlock` discharges it from its fork bound.
The Electra-or-later branch takes it locally at proposal success.
The caller in `PlausibleLiveness` already has `conditions.beforeGloas`, so neither the headline nor `ProposalConditions` needs a new slot limit.

**Review and verification.** Independent Claude source review agreed with the local premise and traced both liveness callers.
The same review distinguishes the pre-PQ BLS aggregation readers from the PQ XMSS path.
The pre-PQ witness goes to the BLS construction, and neither free-standing membership nor XMSS results are restricted.
The changed prefix and downstream calls still require a combined Lean build.

### Honest XMSS signing is an assumption about the votes supplied

**Old construction.** The BLS model signs the attestation data with each honest committee member's secret key.
Its correctness result concerns that computed signature, not a signature supplied by the caller.

**Fork rule.** Use the BLS constructors only before PQ.
For PQ the proposer takes `SingleAttestationPq` inputs and calls `computeBlockAttestations`.
Consensus has an XMSS verifier but no corresponding honest signing function with a correctness theorem.

**Signer assumption.** For each participating honest member of this duty, supply its single signature for these data.
Identify the member's registered key by the state's lookup, including its first-match rule.
Use the real `SignatureChecks.bls.xmssVerify` and the signing root computed with `DOMAIN_BEACON_ATTESTER` at `data.target.epoch`.
Require verification for this witness only; do not assume signing power for all keys, messages or slots.

**Control.** An absent registration reads as a zero key; lookup alone does not establish ownership.
Even a valid member signature need not appear when the block's signature budget has already been consumed.
These are local construction rules, not examples of reachable failures.

**Conclusion.** Conditional on signature availability, the PQ proof still has to derive which votes the proposer includes.
Check committee membership, duplicate removal, priority, group limits and signature capacity in the actual constructor.
It emits signature bytes in attester-index order; successful aggregate verification and block processing are not signer assumptions.

**Callers.** Keep BLS-only witnesses inside the BLS branch of honest attestation and slot-aggregate construction.
Their list, state-preservation and proposal-success readers need a PQ path wherever the old result covered PQ.
Do not treat the already pre-Gloas plausible-liveness instance as proof of liveness at PQ.

**Status.** This section specifies a model, not an implemented signer or a checked PQ liveness theorem.
An independent source review confirms the witness must refer to the intended inputs, not the aggregate already chosen.
The proof must transport the registered-key lookup to the attestation check and match the ordered signature slices to the indexed attesters.

For proposal construction, `applySignedBlock_of_processBlock` needs a different witness.
`getBlockSignature` constructs BLS signatures; neither that key nor an attestation signature supplies a PQ block signature.
At PQ, supply one signature on the block with its computed post-state root under the pre-state proposer's registered key and current-epoch proposer domain.
At the same slot a different state root gives a different signing input; availability for the unrooted template is insufficient.
The construction still has to prove `verifyBlockSignature` and `applySignedBlock` succeed.
`exists_signed_of_processBlock` consumes the result; before PQ keep the BLS corollary, and at its pre-Gloas caller discharge the PQ condition by fork order.
This proposal-success assumption is not evidence for signed safety or a new `Step.Honest` field.
The caller has not yet been checked on a combined build.

### From PQ the honest attestation budget counts the actual signers

From PQ an attester's flag reward is `max B (B * C / K)` for the target set's orbit `(C, K)`, which can exceed `B`, so a room of one `B` per validator of the registry no longer bounds the proposer's reward (r909).
Scaling the registry room by `scale` instead is vacuous at a realistic `scale` of about 512, so from PQ the room counts the actual signers.

- `foldlM_processAttestation_collected` (`HonestAttestationList`) is the PQ counterpart of the pre-PQ list theorems.
  It takes `AttestingSetsInRange`, the current and previous sets held, `AttestingSetsActive`, `OrbitScaleFitAt` at the previous and current epochs for `scale`, and `wide : B * 2^26 < 2^64`.
  With `S` the members of the groups and `c = B * max 1 scale`, its room is `budget + S * 64 * c / 448 + S * 64 * c < 2^64`.
  It also concludes that the steps keep the budget, raised by at most `S * 64 * c / 448`, and the flag sizes.
- `foldlM_processAttestation_honestAttestation` and `_honestSlotAggregate` keep their statements: from PQ no honest attestation or aggregate exists, so their lists are empty there.
  `foldlM_processAttestation_withinBudget` takes `early : fork < .pq`.
- `processBlock_honestBlock_collected` takes `sets : AttestingSetsWellFormed state`, both recent sets held, the two `OrbitScaleFitAt` premises and `wide`, and the same room over `S`, in place of the registry room; it carries them to the state before the operations.
  The private `processBlock_honestBlock_of_attested` reads its registry room only before PQ, and from PQ takes the budget from the attestation steps.
- Mainnet: with `S` at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` = 2^10, the room holds at zero budget for `scale` ≤ 16,939; the `S * 64 * c / 448` term costs about 37 below 16,976.
- `fit` stays a premise: `C < 2^26` does not bound the caller's `scale` from above. Owner: group 1's `OrbitScaleRun`.
- The readers take the same premises, with the room at the signature cap: `budget + MAX_ATTESTATION_SIGNATURES_PER_BLOCK * 64 * c / 448 + MAX_ATTESTATION_SIGNATURES_PER_BLOCK * 64 * c < 2^64` (r928).
  `processBlock_honestBlock_gathersTimely` (`HonestBlockAttestationOrder`) and `exists_honestBlock_gathersVotesPq` (`LivenessBlock`) take `sets : AttestingSetsWellFormed state`, both recent sets held, the two fits, `wide` and that room; the first drops its registry room.
  `computeBlockAttestations_covers_timely` and `_or_collision` take `AttestingSetsNodup` and `AttestingSetsInRange` in place of the retired `AttesterRecordsUnique`, as `computeBlockAttestations_covers` does.

### The signed honest block holds before PQ, a temporary cut

This section records the statement forms of the HonestBlock and LivenessBlock theorems.
The cut is temporary: it lifts once the model has an honest XMSS signer.

- **Cut:** `applySignedBlock_of_processBlock` takes `before : fork < .pq`.
  Its conclusion signs the block with `getBlockSignature`, which is BLS.
- **Obstruction (arbitrary state):** From PQ `verifyBlockSignature` reads only `xmssSignature`, and the model has no honest leanXMSS signer.
- **Scope of the cut:** The cut is justified for the existing premise, which gives the proposer only a BLS key.
  A different PQ theorem that takes a valid XMSS signature as a witness may still hold.
- **Control:** `pqBlockSignature_ignores_bls` in `review/pq-unit3-honest-block/BlockSignatureControl.lean` is kernel-checked, outside the library build.
  At fork `.pq`, for any checks, state and message, two BLS fields give the same `verifyBlockSignature` result.
- **Liveness callers:** `exists_signed_of_processBlock` and `exists_honestBlock_gathersVotes` take `beforePq`.
  From PQ the honest BLS attestations and slot aggregates also refuse, so no vote is gathered there.
  `PlausibleLiveness` discharges the bound from `conditions.beforeGloas` and keeps its statements.
- **Sync window:** `processBlock_honestBlock`, `processBlock_honestBlock_honestSlotAggregate` and `ProposalConditions.syncKeys` ask for the sync keys only when `.altair ≤ fork ∧ fork < .pq`.
  That is where a sync committee exists, so the guard weakens each premise.
- **VRF leaf:** The two block theorems take `inTree` from PQ: the slot is below `2^VRF_TREE_DEPTH`.
  That is the domain of the honest VRF tree: below it the honest reveal opens a committed leaf.
  It is not a range check of the header or of the verifier.
- **Removal:** `applySignedBlock_of_processBlock_pq` now covers PQ under the assumption of the next section, and `exists_signed_of_processBlock` no longer takes `beforePq`.
  The BLS theorem keeps its cut, and `exists_honestBlock_gathersVotes` keeps `beforePq` for the votes.

### The honest proposer's XMSS block signature verifies: an assumption

At ring spec `f90eeb4c2`, PQ checks a 36-byte key and a 1,894-byte signature.
`pqSigningMessage` appends four zero bytes to the SSZ root.
The BLS checks still read the unpadded root.
The PQ verifier recovers a leaf in a single height-32 tree.
The proof readers that name `xmssVerify` now pass the padded message.
`XmssVoteSoundOn` still authenticates the underlying SSZ root in the shared signature model.
The proposer and liveness signer witnesses now use a full-range single-tree seed and public key.
`validatorPqKeys` returns 36-byte keys, so its distinctness claims compare the whole key.
`PqRing.keyOf` and `PqRing.hezeKeyOf` carry all 72 registration bytes.
The ring deposit model reads the same 36-byte key and 36-byte root as the transition.
The Heze key control states its results for the 72-byte registration data.
The ring spec makes the VRF root 36 bytes and a `VRFProof` 33 × 36 bytes instead of 32 × 32.
It moves Heze validator and builder PQ data from 64 and 32 bytes to 72 and 36.
It also moves the deposit and consolidation prefix boundaries from 16 to 12 and 24.
The r985 form records the wire and signer statement changes.

Model B of the honest XMSS block signer states one named premise: the proposer's XMSS signature verifies, guarded from PQ.
A later model, Model A, replaces the premise with a theorem.
This is an assumption, not a proof, like the honest XMSS votes above.

- **Premise:** `HonestXmssBlockSignature config state pq block signature`, in `Proofs/HonestValidator`.
  The proposer domain of the current epoch and the signing root of the block exist.
  `leanXmssVerify` accepts the padded root under the proposer's registered key.
- **Use:** `verifyBlockSignature_of_honestXmss` turns it into the PQ check of `verifyBlockSignature`.
  `applySignedBlock_of_processBlock_pq` takes it, guarded by `.pq ≤ fork`.
  The PQ arm of `exists_signed_of_processBlock` instead takes the conditions of the translated `get_block_signature`, `getBlockXmssSignature`.
  The registered key is the encoding of the public key of the signer's seed and leaves, and the signer returns a signature.
  It derives the premise from them with `honestXmssBlockSignature_of_getBlockXmssSignature`.
  Before PQ nothing changes: the BLS signer still signs.
- **Against the spec:** `get_block_signature` ([validator.md:515–527](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#signature)) computes `get_domain(state, DOMAIN_BEACON_PROPOSER, compute_epoch_at_slot(block.slot))`, then `compute_signing_root(block, domain)`, then `xmss_sign(privkey, leaf_index, signing_root)`.
  Each clause of the premise follows from that, as below.
- **Domain:** the premise reads the domain of the current epoch of the state, as the verifier does.
  The honest signer reads the epoch of the block's slot.
  The block is applied to the state after `process_slots` to its slot, so the two epochs agree.
- **Signing root:** the premise signs `{ block with stateRoot := root }`, where `root` is the root of the state after the block.
  The honest proposer sets that state root before it signs, as the guide's proposal steps do, so it signs the same message that the verifier hashes.
- **Key:** the verifier reads the key of the proposer's first registration in `validator_pq_registrations`.
  An honest validator registers its own XMSS public key (EIP-8483, proof of possession at leaf 0).
  The PQ upgrade copies the Heze registrations unchanged (`upgradeToPq`, `validatorPqRegistrations := pre…`), so a key registered before the upgrade is the key that the state the upgrade produces reads.
  The `HezeKeyControl` review fixture ranks both cores at upgrade epoch 10 with balances of 8192 and 32 ETH; the same validator carries different keys on its two branches.
  With no matching registration the lookup returns zero.
  The premise requires verification under the returned key; interpreting it as an honest signature assumes the first match contains the proposer's own key.
- **Leaf:** `leanXmssVerify` checks the signature at the leaf it carries, whatever the leaf ([entry](#pq-accepts-a-signature-at-any-xmss-leaf)).
- **Cryptography:** that `xmss_sign` at a leaf yields a signature that leanXMSS verifies under the matching public key is assumed by the premise itself.
  `SingleTree.verify_sign` discharges it for the translated signer.
  `honestXmssBlockSignature_of_getBlockXmssSignature` in `Proofs/HonestXmssSigner` discharges the premise for a block that `getBlockXmssSignature` signs.
  That theorem still takes the registered key and the block's epoch as premises, and the signer fails when a randomizer search finds no codeword.
- **Translated: the PQ `get_block_signature`** ([entry](#ethlib-signs-with-leanxmss-from-pq-pq-orbit-swarm-task-336)).
  `getBlockXmssSignature` takes the spec's `privkey: Bytes32` and `leaf_index: Uint64`, and the leaves of the key.
  `xmssSign` rejects an index at or above `2^32` and does not wrap it, since a wrapped index would sign at another leaf.
  The signer keeps no record of spent leaves.
- **Not claimed:** leaf reuse.
  The guide forbids it, but consensus never checks it, so verification does not depend on it.
- **Scope:** only the block-signature cuts move.
  `exists_honestBlock_gathersVotes` keeps `beforePq`, because from PQ no honest XMSS attestation or aggregate is modelled.

### An honest PQ block cannot gather every vote of a long gap

- **Obstruction:** `GathersVotes` says that after one honest block every honest member of every committee of the gap holds the timely target flag.
  From PQ each vote is a single XMSS signature, and a block carries at most `MAX_ATTESTATIONS_PQ` attestations, one per data, and `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` signatures.
  The PQ validator guide says so ([validator.md:345–347](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#attestations)): "After missed slots, the single attestations of several slots wait for one block and can exceed these limits."
- **Evidence (kernel-checked):** `computeBlockAttestations_caps` in `Proofs/HonestBlockAttestationCap`.
  The attestations that `computeBlockAttestations` builds are at most `MAX_ATTESTATIONS_PQ`, and their signers, with the signatures of the block's attester slashings, sum to at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` ([the slashings' share](#honest-block-attestations-leave-room-for-attester-slashings)).
  With `MAX_ACTIVE_VALIDATORS = 2^14` and 32 slots, a mainnet slot's committees hold up to 512 attesters, so a gap of 3 slots holds up to 1536 > 1024 = `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` honest votes.
  Honest votes of one slot share one data, so a gap of more than 16 slots also exceeds `MAX_ATTESTATIONS_PQ`.
- **No state-level control:** a counterexample on a concrete `BeaconState` would need committees from `get_beacon_committee`, whose shuffle does not reduce in the kernel.
  So the evidence is the cap lemma and the arithmetic, not a state.
- **Scope:** `exists_honestBlock_gathersVotes` keeps `beforePq` and its statement.
- **PQ arm:** `exists_honestBlock_gathersVotesPq` in `Proofs/LivenessBlock`.
  It concludes the honest step with `GathersVotesPq`: after the block at least `min(MAX_ATTESTATION_SIGNATURES_PER_BLOCK, |gapVoters|)` honest voters of the gap hold the timely target flag.
  The PQ form states no priority order among the votes of its own.
- **Or a hash collision, as a disjunct of the conclusion, not a premise.**
  The other disjunct gives two slots of the current epoch before the state, with honest vote data (`IsVoteData`) that differ but have one `hash_tree_root`.
  The collector groups singles by data root (validator.md:281–347), so such a collision would merge two slots under one data.
  The library assumes no injectivity of `hash_tree_root`, so the theorem returns the collision instead of excluding it.
- **Not covered: a gap of more than `MAX_ATTESTATIONS_PQ` slots.**
  The arm holds only when the gap is at most `MAX_ATTESTATIONS_PQ` (16) slots, which `ProposalConditions.capacity` states at PQ.
  Then every data group fits, and any order of the singles admits them up to the signature cap.
  Over a longer gap the guide's own sentence applies, "the single attestations of several slots wait for one block and can exceed these limits" (validator.md:345–347).
  Which votes a block keeps then depends on its priority order (validator.md:348–361), which lane E's arm encodes.
- **Premises discharged by a named law:**
  - `committeeRoom`: `committeeRoom_of_within`, from `RegistryWithinLimit` and `mainnet_limitRoom` or `minimal_limitRoom`.
  - `signatureBudget`: `mainnet_signatureBudget` or `minimal_signatureBudget`.
  - `unique`: `Run.attesterRecordsUnique`, on every state of a run from a state that meets `Invariant`.
  - `pqRoom`: `BaseRewardRoom.of_deficit`, from a bound on the sum of the effective balances.
- **Premises assumed:**
  - `inTree`: the slot is below `2^VRF_TREE_DEPTH`, the bound that `processBlock_honestBlock` also takes, since the honest reveal of a later slot opens no leaf.
  - `xmssSigns` (Model A): the proposer holds the seed of the key that the state registers for it, and signs at a leaf of its own.
    `getBlockXmssSignature` returns its signature of each honest block.
    `honestXmssBlockSignature_of_getBlockXmssSignature` proves that the signature verifies.
  - `xmssVotes`: the leanXMSS signature of each honest voter of the gap on its vote root verifies under its registered key, the attester analogue of Model B.

### Spec functions not yet translated at PQ

The functions that sign with `xmss_sign` are translated ([entry](#ethlib-signs-with-leanxmss-from-pq-pq-orbit-swarm-task-336)).

#### Fork-choice rules across the upgrade

The specification pinned at `b002504af` adds two fork-choice rules at the upgrade ([fork-choice.md:34–45](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/fork-choice.md#L34-L45)).
The first is not translated, because the store is single-fork; the second is.

- **Owner:** lane D.
- **End state:** a store over either fork, translated with the port of that specification.
- **Upgrade on read.** Every state from before the upgrade that fork choice or fast confirmation reads is replaced by `upgrade_to_pq` of a copy of it.
  A checkpoint state of an epoch before the upgrade is upgraded in its own epoch.
  Any other state is first processed by Heze up to the upgrade epoch.
  Today: `Store preset fork` holds its blocks, block states and checkpoint states at one fork, and `computeCheckpointState` advances a block state with no upgrade.
- **Pre-PQ attestations ignored.** An attestation whose target epoch is before `PQ_FORK_EPOCH` is ignored.
  Today: from PQ `validateOnAttestation` rejects such a target with `targetBeforeUpgrade` (`Consensus/ForkChoice/Handlers.lean` :464–466), as `validate_on_attestation` asserts `target.epoch >= PQ_FORK_EPOCH`.
  A single-fork PQ store holds no Heze state.
- **Scope of the store theorems.** They hold for a single-fork store: its anchor and every block are of one fork, so none of them crosses the upgrade.
- **Fast confirmation across the upgrade.** The specification itself says fast confirmation should not confirm a block across the upgrade until the justified checkpoint is at or after the upgrade epoch ([fork.md:71–77](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/fork.md#L71-L77)).
  The fast-confirmation theorems state nothing across the upgrade either, so this cut matches the specification.

### A long gap is covered only in its source-timely slots

- **Scope of the liveness headline:** `exists_honestBlock_gathersVotesPq` covers gaps of at most `MAX_ATTESTATIONS_PQ` (16) slots, the bound that `ProposalConditions.capacity` states at PQ.
  A longer gap is covered only at block level, by `processBlock_honestBlock_gathersTimely` in `Proofs/HonestBlockAttestationOrder`, and only in its source-timely slots.
- **The block-level theorem:** `processBlock_honestBlock_gathersTimely` holds for a gap of any length, and concerns `processBlock` only, not a signed liveness step.
  Under the block-processing premises, for collector output on class-ordered singles with one data per slot and the stated epoch, delay, source and index conditions, the covered timely prefix contains at least min(signature cap, distinct collector-eligible timely (data root, attester) pairs).
  Each eligible prefix single with a matching target root has its target flag after processing, or two input data collide.
  The collision is an alternative to the whole success arm, and its two data need not be current-epoch votes.
  The count is of pairs, not of distinct newly flagged validators: the collector checks membership and signature and deduplicates pairs, but checks neither prior credit nor a matching target.
- **The guide's order** ([validator.md:348–361](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#attestations)) ranks singles by class: the previous slot, then those still timely for the source flag (inclusion delay at most `integer_squareroot(SLOTS_PER_EPOCH)`), then the rest, with a previous-epoch target first.
  It orders no slots within one class, so an honest proposer may break those ties any way.
  `GuideOrdered` is the guide's across-slot class order, including that previous-epoch priority among the remaining singles.
  The guide also omits singles that earn no new flag and puts denser data first within a slot (validator.md:350–358).
  The theorem does not check the former; the latter is vacuous under one data per slot.
- **Timely segment and covered prefix:** under `GuideOrdered`, `mem_timelySingles_of_guideOrdered` puts every timely single in the initial timely segment, and `timelySingles_eq_filter_of_guideOrdered` makes that segment the full timely filter.
  `computeBlockAttestations_covers_timely` covers a prefix of that segment, which may be shorter: ordering does not put every timely single in the covered prefix.
  The timely slots are at most `integer_squareroot(SLOTS_PER_EPOCH)`, 5 on mainnet and 2 on minimal, so with one data per slot their roots fit `MAX_ATTESTATIONS_PQ`.
- **The unordered remainder:** the other `MAX_ATTESTATIONS_PQ − integer_squareroot(SLOTS_PER_EPOCH)` groups go to slots of the later classes in an order the guide leaves open.
  So no bound that holds for every guide-respecting input covers them, and a gap longer than the timely window is only partly covered.
  The statement adds no tie-break premise that the guide does not state.
- **No hash injectivity:** the collector groups singles by data root, so `computeBlockAttestations_covers_timely_or_collision` concludes the cover or two singles of the input with different data and the same `hash_tree_root`.
  The collision is a disjunct of the conclusion, not an assumption.
  A reader that needs the clean form carries the disjunct or splits on it.

### Canonical PQ body wire and signature coverage

The independent wire review compares `e0a80393e` with pyspec `01c5c8943`.
Its direct Lean full transition matches the post-state bytes, including a signed bid and a two-header slashing.
PQ and Heze reject each other's block, slashing and bid encodings.
These are execution checks, not universal theorems or tests through the installed bindings.

For signed safety, require evidence of the registered key, domain and signing root for each slashing header from successful processing.
The signed wrappers still have to elaborate; an outer block signature is not a substitute for either header.
No headline result here claims bid authenticity, outer-block authenticity or a universal byte-layout correspondence to pyspec.
Do not treat the wire examples or the container descriptor proofs as those results.

### Backfill reports the signature check it executed

The old `backfillBlock_ok` concluded that a non-genesis block passed BLS verification even when the block fork selected XMSS.
The replacement at `3249de9a2a25` still assumes only that `backfillBlock` succeeded.
It keeps the decoded response, expected unsigned message root, strict slot decrease and genesis exception.

For non-genesis, the anchor supplies the proposer record and genesis validators root.
The block slot determines the fork version for the proposer domain; the block fork selects the signature scheme.
Before PQ, BLS verifies the packed signing root under the proposer's BLS key.
At PQ, XMSS verifies the raw signing root under the key returned by the anchor's index lookup.
A pre-Heze anchor rejects a non-genesis PQ block, so success implies the anchor is at least Heze without a new premise.
A missing registration returns a zero key; acceptance alone proves neither registration nor signer authenticity.

`backfillBlock_ok_of_lt_pq` recovers the old BLS conclusion for any anchor when the block is before PQ.
`mem_backfillBlocks` uses root equality; `chain_backfillBlocks` uses root equality and slot order.
Neither caller needs a new assumption.
The owner's targeted build passed with warnings as errors and only standard axioms across 22 theorems.
Independent GPT-6.2 Astra source review accepted the statement on `e0a80393e`; it did not rerun the build.

### Slashing protection uses the message pair at every fork

Four EIP-3076 signing-history theorems take `ProposerSlashing fork` at the fork of the state.
The fork index is required by `processProposerSlashing`; it adds no hypothesis.
The proofs use distinct header messages at the same slot and do not read either signature.
The two `signBlocks` wrappers call their `importAndSignBlocks` counterparts; no other Lean callers need migration.

The interchange history is keyed by `BLSPubkey` and takes an arbitrary `signingRootOf`.
Equal signing roots in that model do not establish a cryptographic hash collision, XMSS key identity or authorship.
Independent box GPT-6.2 Astra source review accepted `9f50a8043f78` on `e0a80393e`.
The owner's build checked the module with warnings as errors and the four declarations with only standard axioms.
Two importers stopped in `Containers.Misc`; this was not a full build.

### Gossip proofs use the verifier result, including rejection

The block and sidecar proofs at `31d6881914da` read the fork-aware check as `.ok valid`, not as an assumption that the signature passed.
They use the proposer domain at the message-slot epoch and the head state's genesis validators root.
Before PQ they read the BLS signature and the packed signing root; at PQ they read the XMSS signature and raw root under the head state's index lookup.
The Gloas block proof covers PQ; the pre-Gloas block proof keeps its restriction.
The partial-header outcome lemmas are fork-generic even though the partial sidecar dispatch is pre-Gloas.

No external Lean caller reads a changed signature premise, so the blob, column and partial lemmas have no extra BLS corollaries.
Independent box GPT-6.2 Astra source review accepted both modules on `58b7eedb6`.
The owner's targeted build passed with only standard axioms on the 22 audited declarations.
`SidecarInclusion` and `BlockHandler` stopped in other dependencies.

### Historical validator activity along a run

The reviewed RunKept proof replaces ordinary `ActiveKept` through `activityFixedEpoch state` with fork-aware activity.
At PQ the queried epoch must also lie between the previous epoch of the end state and the current epoch of the start state, inclusive.
Before PQ there is no extra epoch bound.
In the checked slot 39 to 40 control, refill moves activation from epoch 1 to 9 and changes membership at epoch 2, outside the shared window.
This is a successful slot step, not a run from genesis.

Use `RunKept.activeKept_of_beforePq run early` for the ordinary `ActiveKept` read in `ReceiverExits` when `early : fork < .pq`.
The bridge belongs in `RunKept` because activity at these forks agrees with the ordinary predicate.
It does not discharge the PQ cases of `ReceiverExits` or justify restricting its headline theorem.
`IncludedVotes` can use its existing `epochWNat` bound before the committee read.
`RootViability` and `CommitteeAgreement` read historical activity outside the guaranteed PQ window.
`HistoricalTransport`, `SourceWindowMargin` and `TargetCount` also read `CommitteeAgreement` through `committeesKept_of_voteOrigin`.
The named `RunKept` build passed on `eb76dc26f`; the bridge and these caller migrations are not covered by that check.

### Activity along a run reads a surviving ring slot

`active_of_run` keeps its two-epoch bound before PQ and excludes runs that cross the upgrade.
From PQ it requires `RingApart x.state w.state (getCurrentEpoch w.state)`: no epoch transition on the run overwrites the slot read at its end.
On mainnet the ring has three slots and the seed lookahead is one.
At PQ the proof covers `x` and `x + 1`.
The transition out of epoch `x` writes the slot for `x + 2`, so `high` alone does not imply `RingApart`.
Activity at `x + 2` remains unproved at PQ: rewriting the record need not change its members, and no execution has shown the activity conclusion false.
The reader `exists_counted_quorum` ends before Gloas and needs no ring premise.

### Honest BLS aggregates before PQ

The proofs separate two ways of including attestations.
`honestAttestation` builds a BLS aggregate before PQ; the PQ proposer collects signed singles with `computeBlockAttestations`.

- **Definition:** At PQ the BLS helper returns `noMessages data.slot data.beaconBlockRoot` instead of trying to build an aggregate.
- **Control:** The error branch precedes committee lookup, so even a committee with honest signers cannot make this helper succeed at PQ.
- **Existence:** `honestAttestation_exists_ok` takes `beforePq : fork < .pq` before its former arguments; its pre-PQ conclusion is unchanged.
- **Successful reads:** `lt_pq_of_honestAttestation built` derives the fork bound from success, so `honestAttestation_spec` needs no new premise and concludes equality with `attestation.signature.bls` at that bound.
- **Unchanged statements:** `honestAttestation_signers` and `processAttestation_honestAttestation` still take evidence of a successful build.
- **Callers:** `LivenessBlock` and `HonestSlotAggregate` must pass the bound on their BLS paths and use the collector at PQ; this is not a pre-PQ restriction on liveness.
- **Checks:** The checkpoint owner reports passing named targets and standard axioms on `6818efcf9`; independent review and caller builds are separate gates.

### Proposer signatures and slot aggregates

The proofs keep the state-root calculation separate from signature verification.

- **State root:** `computeNewStateRoot_eq_ok_iff` uses zero BLS and XMSS signature fields, runs the transition with `validateResult = false`, and hashes the resulting state.
- **Signed transition:** `stateTransition_of_computeNewStateRoot` covers every fork and requires verification of the block with its updated root, using BLS before PQ and XMSS from PQ.
  The theorem does not supply a signature.
- **Requests:** At checkpoint 9, PQ added `0x07` for validator preregistration and `0x09` for voluntary exit.
  The `bda788d40` mirror also adds builder preregistration at `0x08`.
  `mem_requestTypes` includes it, and the round-trip theorem covers all ten types.
- **On-chain BLS aggregation:** The `computeOnChainAggregate` lemmas cover Pectra through the last pre-PQ fork, including committee-bit order and the BLS point-at-infinity case.
- **Slot aggregate:** `honestSlotAggregate` refuses at PQ before committee lookup, so `lt_pq_of_honestSlotAggregate` derives the fork bound from success.
  `honestSlotAggregate_exists_ok` takes `beforePq`, while `honestSlotAggregate_spec` uses the successful build to project `.bls` without another premise.
- **Callers:** The pre-Electra branch at `LivenessBlock:712` implies `beforePq`.
  The Electra-and-later branch at `:532` must split by fork and use `computeBlockAttestations` at PQ.
- **Checks:** Independent GPT source review accepted these helper contracts and the two corresponding `SOUNDNESS.md` sentences on `aecb18f09`.
  The owner reports a strict named build of `HonestProposer` and `HonestSlotAggregate` with only standard axioms on the audited declarations.
  This does not establish whole-block PQ gathering or liveness.

The operations-prefix proof reuses `MarksKept` for activation and eligibility through the three successful folds.
Its epoch bound and conclusion are unchanged.

### Activity transport from an arbitrary anchor

Keep the canonical registry update unchanged.
For transport from an arbitrary anchor, require assigned activation to imply assigned eligibility (`Q`).
For a run from genesis, the proof must establish `Q` at genesis and preserve it across steps and fork boundaries.
Do not assume it again at each step.

The checked registry-step obstruction concerns an arbitrary state, not a run from genesis.
An active validator with unassigned eligibility can receive `current_epoch + 1` as its eligibility epoch.
The PQ activity test then reads this write as a handover.
The old eligibility epoch was `FAR_FUTURE_EPOCH`, so it cannot satisfy the exception for a handover before the current epoch.
`Q` excludes this case; it does not imply that every eligibility write lies beyond the anchor's fixed epoch.
Composition needs a fact about handovers of old indices, rather than a bound on every eligibility write.
If an old index is replaced at the end with eligibility at most the anchor's fixed epoch, it must already have been replaced at the anchor with the same eligibility.
Replacement writes the churn epoch to the outgoing signer's eligibility.
A queue already at `FAR_FUTURE_EPOCH` can book there without overflow if it has enough churn left.
Preservation therefore needs a finite booking epoch, derived from queue bounds or supplied by an anchor invariant.
The preservation and composition proofs are open.

### Historical departure charges

Keep the charge unchanged across Heze to PQ by proving that every registered Heze validator has an unassigned exit.
Heze removes registrations on exit and consolidation, and refuses registration after exit.
A kernel-checked control shows that the upgrade keeps the historical count exactly under this invariant.
Without it the count can fall at an arbitrary Heze state; the control does not start from genesis.
The proposed proof takes the invariant once at an arbitrary Heze anchor and derives it along runs from earlier anchors.
An independent review accepts the invariant design only.
`RunHolds.toChainHolds`, its single-slot callers and their multi-slot induction need a public statement audit before narrowing any anchor contract.
The remaining writer frames, run induction and checked production reader are open.

### Consolidation cursor headroom

Keep the pre-PQ consolidation cursor equality and bound the PQ cursor in natural numbers.
Each successful booking costs at most its amount divided by its own positive rate, plus one.
A winning top-up can bid the capped, rounded full credited balance, not just the deposit.
The review of the exit and registry fold accepts the exit results and the exact pre-PQ consolidation equality.
It also accepts the additive registry fold exit bound under the existing numerical hypotheses.
It does not establish the bound for a whole PQ epoch.

The pending deposit stage takes a local reserve from the refill input.
It does not prove that the epoch starts with this reserve.
Bound the cursor from the actual run anchor through the caller's horizon, including the next epoch and any intervening blocks.
For a PQ run, use the charged cursor bound with separate block and epoch charges.
Reserve the next epoch at its input, using the same epoch charge as the run proof.
For a crossing run the proof needs a finite starting bound at the upgrade.
The larger bound does not imply the old `RunBounded.consolidations` field.
Failure to dominate a conservative deposit reserve is not a counterexample to the old bound on an actual run.
The separating control and the public reader migration remain open.

### Supply potential across reserve rewards

Keep PQ in the epoch issuance theorem.
Charge ordinary and reserve rewards in one prefix ending at `reserveRewards`.
Prove nonincrease for the suffix after that prefix.

The reserve-credit obstruction follows from the definitions on the typed proof branch.
It is source-level reasoning on arbitrary states, not a kernel-checked run.
An unslashed, unscheduled reserve validator contributes `max balance effectiveBalance` to shared potential.
If its balance is at least its effective balance, a positive reserve credit raises its contribution by the credit.
The suffix after ordinary rewards includes that write; the suffix after reserve rewards excludes it.
This is a reason to change the proof boundary, not a counterexample to the whole-epoch issuance bound.
The previous epoch determines reserve payees, while the current epoch determines the reward curve.
The design confirms that this timing is intentional, as upstream: previous-epoch participants receive rewards at the current-epoch rate.
The steady-state issuance comparison is not a per-epoch cap across reserve exits.
A validator exiting at the current epoch can count as a payee without counting in the current reserve.
`SignersWithinActive` bounds flag signers, not those reserve payees.
In the minimal stage control, three departing reserves receive 26,081,508 Gwei.
The control is kernel-checked on a constructed state.
The state has PQ fork epoch 9, slot 80, one active 32 ETH validator and three 32 ETH reserve validators that exit at epoch 10.
The ordinary issuance bound at 128 ETH is 22,897,408 Gwei.
The independently reviewed reserve term at the current curve rate bounds the extra credit by 28,979,451 Gwei.
Charge it once per PQ reward prefix and zero times before PQ.
`reserveIssuanceAt` reads the curve and rate from the state, so the proposed epoch headline adds no premises.
The run budget must cover departures at the boundary; a uniform charge of about 2.5e14 Gwei per mainnet epoch is not accepted.
Neither a whole successful epoch nor a reached-run counterexample was checked.

### Deposit dispatch and exit bounds

The legacy applicator preserves `ExitFarFrom`; the PQ dispatcher need not.
A fresh losing applicant exits at the current epoch.
`Run.charge_of_exit` takes `y.fork < .pq`, for two writes from PQ.
Before b002504af the losing admission created a validator already exited, which no departure charge records; from b002504af the upgrade lowering alone breaks it.
The upgrade lowering rewrites an existing finite exit to a different finite epoch, and records no new charge at the new epoch (`upgrade_lowers_assigned_exit`, `review/pq-departure-queue/Controls.lean:35`); this needs a run that begins before the first assignment, as `unset` asks.
The unseated entrants do not break it: their move from `FAR` to a finite exit on an existing validator is a departure charge, even without queue churn; its readers end before Gloas.
For generic invariant transport, prove preservation for the selected applicator on successful calls.
The PQ case must cover insertion and identity registration; it cannot assume arbitrary writes preserve the relation.

In `PendingTail`, `epochPrefix_kept` covers justification, inactivity, ordinary rewards and reserve rewards.
Reserve credits change balances only, so the prefix still preserves validators and the slot.
`pendingTail_processEpoch` reads this prefix through `processEpoch_registryCut`.
The private epoch stage and trace proofs carry `finalized ≤ epoch`; they have no external callers.
A winning fresh PQ admission can schedule a newly appended validator.
The replacement for the FAR-activation suffix is recorded under "Fast confirmation registry transport is bounded at PQ".

### The epoch schedule gains the seat pass as its own stage

- From PQ the seat pass runs after the pending consolidations and before the builder payments ([b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#L1772-L1782), pq/beacon-chain.md:1772–1782), as `processEpochAltair` does since 83681aae8.
- `EpochStage` (`Proofs/Transition/EpochDecomposition`) gains `.seats` between `.pendingConsolidations` and `.payments`, and `prefixStages` ends with it. Its action and `Edge` are the prune, `processSeatUpdates` and `exitUnseatedEntrants` from PQ, and the identity before PQ (`startsAt` is PQ).
- `epochBeforePayments` runs the seat pass after `processPendingBalances`, so it is still the run of `prefixStages`, now ten stages.
- Statement changes:
  - `EpochPrefix.epochBeforePayments` takes `seatsOk : Edge … .seats consolidated seated` and ends at `seated`;
  - `EpochTrace.through_effectiveBalances` names `seated` with `action … .seats consolidated = .ok seated`, and the payments read `seated`;
  - `EpochPaymentsRun` gains the fields `seated` and `seatedOk`, and `paidOk` reads `seated`;
  - `processEpoch_registryCut` lists `.seats` after `.pendingConsolidations`.
- `processEpoch_trace`, `processEpoch_cut`, `processEpoch_eq_run` and `action_cases` keep their statements.
- Ruled at r475.

## Ring: K0 reads a ghost legacy set

`PqRing.Keys` restates K0 over a ghost set of legacy validators (r1097, r1105, r1107, r1108, r1111, r1113).
K0 stays, because it ties "a common signer is not a legacy-key validator that should have exited" to the specification's rule that the upgrade exits every unregistered validator.
The ghost set is proved state, so A3 gains no premise for it.
The upgrade fixes it to the unregistered cohort, legacy deposits extend it and `KStep` carries it.
Cross-family review pending.

- **Why.** The key-model lane moved `keyOf` to the record keys (r1095, r1096), so every validator of the registry has a key.
  The old K0 quantified over the validators without one, so it said nothing.
  The spec exits every validator that did not register at the upgrade, and gives it a key derived from its BLS key ([pq/fork.md introduction at 1747ff569](https://github.com/ethlabs-org/consensus-specs/blob/1747ff569/specs/_features/pq/fork.md#introduction)), and from PQ it exits the validator of a legacy deposit at once (beacon-chain.md `apply_pending_deposit`).
  The record holds the derived key in place of the BLS key, so the state does not tell those validators apart, and the steps carry them as a ghost set.
- **K0, before:** `Exited F s := ∀ i v, s.validators[i]? = some v → keyOf s i = none → v.exitEpoch ≤ cur ∧ (v.activationEpoch = FAR ∨ v.exitEpoch < v.activationEpoch ∨ v.exitEpoch ≤ F)`.
  `registered_of_active` and `KChain.registered_of_active`: under `Exited F`, a validator active at `e ≥ F` has a key.
- **K0, after:** `LegacyExited L F s := ∀ i, L i → i < |s.validators| ∧ ∀ v, s.validators[i]? = some v → v.exitEpoch ≤ cur ∧ (v.activationEpoch = FAR ∨ v.exitEpoch < v.activationEpoch ∨ v.exitEpoch ≤ F)`.
  `legacy_not_active` and `KChain.legacy_not_active (segment : KChain r s L₀ L) (exited : LegacyExited L₀ F r) (legacy : L i) (found) (active : isActiveValidator v e) (late : F ≤ e) : False`: every legacy validator has exited.
  A legacy index is in the registry, so a later deposit never creates a validator at one; a legacy top-up only raises an existing validator's balance.
- **The legacy set is fixed, not chosen (r1108).** Each step of a `KChain` sets the set after it by the exact law `legacyNext`:
  `L' i ↔ L i ∨ (i = n ∧ LegacyCreated before after)`, with `n = |before.validators|` and `LegacyCreated before after := n < |after.validators| ∧ ∃ v, after.validators[n]? = some v ∧ v.exitEpoch = get_current_epoch(before)`, the validator the step creates at `n` exiting at once.
  Frames and registry updates keep the size, so `L' = L` (`legacyNext_of_size`).
  At a deposit (1747ff569), `addValidatorPq_legacyCreated` proves `LegacyCreated s t ↔ depositIsLegacy deposit = true`, that is `is_legacy_pubkey(deposit.pubkey)`, on a preset with two slots an epoch (r1111).
  Each step of a `KChain` also adds at most one validator, `|b.validators| ≤ |a.validators| + 1` (r1113), so `legacyNext` sees every validator a step creates; the frames and registry updates add none and a deposit adds one (`addValidatorPq_size`).
  So the set at the end of a segment is determined by the set at its start and the states, and an index of the start's registry is legacy at the end exactly when at the start (`KChain.legacy_lt_size_iff`).
  Once `upgrade_legacy_not_active` fixes `L₀`, and readers such as A3 take that headline rather than the generic `KChain.legacy_not_active`, no caller can weaken K0, for example with `L₀ = ∅`.
- **Stamped steps (public statement change).** `KStep before after` becomes `KStep before after L L'` and `KChain x s` becomes `KChain x s L L'`.
  `KStep` replaces `exited : ∀ F, Exited F before → Exited F after` with `exited : ∀ F, LegacyExited L F before → LegacyExited L' F after`.
  A `KStep` of a whole segment composes (`KStep.trans`, `KChain.keeps`), so the exact law and the one-validator bound are on each `KChain.step`: `KStep a b L₁ (legacyNext a b L₁) → |b.validators| ≤ |a.validators| + 1 → KChain b c (legacyNext a b L₁) L₃ → KChain a c L₁ L₃`.
  `KChain.refl s : KChain s s` → `KChain.refl s L : KChain s s L L`.
  `KStep.refl`, `.trans`, `KChain.keeps`, `.append` and `.registrationsKept` take the sets; `KStep.of_frame`, `.of_processRegistryUpdates` and `.of_addValidatorPq` conclude `KStep before after L (legacyNext before after L)`.
  New: `LegacyCreated`, `legacyNext`, `legacyNext_of_size`, `KChain.legacy_lt_size_iff`, `addValidatorPq_size`, `addValidatorPq_legacyCreated` and `EpochsMoved.exited`, an exit or an activation keeps the K0 clause of one validator.
- **The base at the upgrade (`PqRing.Upgrade`).** `L₀ = upgradeLegacy merged := {i | i < |merged.validators| ∧ (pqRegisteredIndices merged).contains i = false}`, read from the registrations that `get_validator_pq_registrations` keeps on the merged Heze state.
  Completeness, `upgradeLegacy_complete`: `∀ i < |merged.validators|, ¬ L₀ i → (pqRegisteredIndices merged).contains i = true`.
  `upgradeToPqRing_exited (ok) (merge : mergeConsolidationRegistrations pre = .ok merged) : LegacyExited (upgradeLegacy merged) (get_current_epoch(pre)) r.beacon`, from `compute_validators`' exit `min(v.exit_epoch, epoch)`.
  The headline `upgrade_legacy_not_active (ok) (merge) (segment : KChain r.beacon s (upgradeLegacy merged) L) (legacy : L i) (found) (active) (late : epoch(pre) ≤ e) : False` takes no other premise; `merge` names the merge's result, which is a function of `pre`.
  `upgrade_registered_of_active` → `upgrade_legacy_not_active`: the old form took `segment : KChain r.beacon s` and concluded `(keyOf s i).isSome` for a validator active at `e ≥ epoch(pre)`.
  `upgradeToPqRing_exited`: the old form was `(ok) : Exited (getCurrentEpoch pre) r.beacon`, with no `merge`.
  `cohortKey_kept`, `carried_keys_agree_ring` and `upgrade_depositKey`: each `segment : KChain r.beacon s` becomes `segment : KChain r.beacon s L L'`, with `{L L' : ValidatorIndex → Prop}` implicit; their conclusions are unchanged.
  `upgradeLegacy_registeredKey` (reader corollary of `upgradeLegacy_complete`, r1124, r1125): `(ok) (merge) (inside : i < |r.beacon.validators|) (notLegacy : ¬ upgradeLegacy merged i) : ∃ reg ∈ upgradeValidatorRegistrations merged, reg.validatorIndex = i ∧ keyOf r.beacon i = some (pqKey reg.pqData ++ reg.pqData.extract 36 72)`: outside `L₀` the key is that of a registration `get_validator_pq_registrations` keeps on the merged Heze state, the last one naming `i`, from the public `pqRegisteredIndices_named`.
  It supersedes `upgradeLegacy_keyOf`, which gave only U4.2's `keyOf r.beacon i = hezeKeyOf pre i` and is removed.
- **A3 (`PqRing.AccountableSafety`).** `branch₁ : KChain x s₁.beacon L₀ L₁`, `branch₂ : KChain x s₂.beacon L₀ L₂` and `exited : LegacyExited L₀ F x` replace `Exited F x`; the key conjunct `(keyOf x i).isSome` becomes `(keyOf x i).isSome ∧ ¬ L₁ i ∧ ¬ L₂ i`.
  A common signer is active at `e₁ ≥ F`, so K0 holds it off `L₁`, and `KChain.legacy_lt_size_iff` gives the same on the second branch, since it is in the registry of `X`.
  `keyOf_eq_of_lt_size` takes the sets; `accountable_safety_next` and `no_conflict_of_byzantine` take no `KChain` since r1023.
- **The reader-facing headline is `accountable_safety_from_upgrade` (r1116).** Readers take it, not the generic A3.
  It takes `ok : upgradeToPqRing config rc pre = .ok r`, `merge : mergeConsolidationRegistrations pre = .ok merged` and branches `KChain r.beacon sᵢ.beacon (upgradeLegacy merged) Lᵢ`, discharges `LegacyExited` with `upgradeToPqRing_exited`, and concludes A3's conclusion at `X = r.beacon`, `L₀ = upgradeLegacy merged` and `F = get_current_epoch(pre)`.
  `merge` adds no assumption: `upgradeToPqRing_cases ok` supplies such a `merged`, and the merge is a function, so it is unique; the same holds for `upgrade_legacy_not_active`.
  A3's other premises, `late`, `inX` and `conflict`, are unchanged, read at `X = r.beacon`.
- **Builders.** The upgrade also gives every unregistered builder a derived key and exits it (pq/fork.md `compute_builders`); K0 has no analogue for legacy builders.

## Ring: accountable safety counts the core only

`PqRing.AccountableSafety` restates its vote certificate over the core of a ring epoch (r1008, r1019, r1019a; spec [613c2731b]).
The spec now justifies with the core's target votes against the core's stake, and orbit votes no longer count.
Cross-family review pending (a5f9).

- **Certificate (`Finalization`).**
  - Before: `counted : signers ⊆ (set.core ++ set.orbit).toFinset` and `supermajority : 2 · Σ_{core ++ orbit} w ≤ 3 · Σ_signers w`.
  - After: `counted : signers ⊆ set.core.toFinset` and `supermajority : 2 · max (Σ_core w) EFFECTIVE_BALANCE_INCREMENT ≤ 3 · Σ_signers w`, the floor of `get_total_core_balance`.
  - A signer is an attesting candidate at the state: active at the epoch and not slashed (`get_attesting_candidates`).
  - Counterexample to the old form (R4c2, r1008, arithmetic): core {A} at 32 ETH, orbit {B} at 64 ETH.
    A alone justifies under the spec (3·32 ≥ 2·32) and fails the full-set test (3·32 < 2·96).
    B alone met the old test but the spec justifies nothing (3·1 < 2·32); the new certificate excludes B, since every signer is a core member.
- **A3 and A4.** `accountable_safety` and `no_conflict_of_byzantine` bound the first core's weight by three times the common signers' weight, plus twice the weight only the first core holds and once the weight only the second holds.
  So a third of the core stake is slashable, less core turnover.
- **Keys (r1019a).** `checkpoint₁/₂`, a finalized checkpoint at most the epoch of `X`, become `inX : ∀ i ∈ common, i < |validators of X|`, and `RegChain` becomes `KChain`.
  The certificate no longer derives "the common signers existed at `X`" from a finalized checkpoint, so the caller supplies it.
  The ring model has no finality step, and its candidates carry no eligibility stamp, since `get_attesting_candidates` reads activity only.
  Key equality follows from `KStep.fresh`: a registration appended after `X` names a newer index.
  With record keys the key exists for every validator of `X`; K0 (`KChain.legacy_not_active`, from `LegacyExited L₀ F` at `X` and `F ≤ e₁`) makes a common signer legacy on neither branch (r1113, see the K0 entry).
  The checkpoint form would need an eligibility stamp in `KStep` and the monotone finalized epoch; it is an optional Keys row, open and unowned.
- **A2′ (`core_turnover`).** The core's turnover reads core-specific churn.
  - Before: one `updateCore` adds at most `core_entry_balance + rate/2`, with `rate` the consolidation churn.
  - After: it adds at most `core_entry_balance + get_core_entry_churn_limit + leftWeight`, and displaces at most what it adds.
  - `leftWeight` is the weight of the old core members that are no longer candidates, exited or slashed.
    Their seats refill outside the churn limits, funded by that weight (613c2731b `update_core`), so the old bound can fail when a member of a full core leaves.
  - The proof is ported onto `admitEntrants` inside the module; `PqRing.Entry` is not read.
- **`accountable_safety_next`.** The turnover across one update is `5 · leftWeight + 3 · (core_entry_balance + entry churn)`, replacing the two orbit terms, twice the non-candidates and three budgets.
  On mainnet, at the largest attesting set (8,192 seats of 8,192 ETH, 67.1M ETH), the entry churn is 1,024 / 2 = 512 ETH and the carried entry balance is at most 8,192 ETH.
  The budget term is then at most 3 · 8,704 = 26,112 ETH per update.
  `leftWeight` has no per-update cap from the exit booking rate, even with no slashing, though it is at most the previous core's stake: the exit churn, 2,048 ETH per epoch there, is the rate at which the queue books exits, not a cap on what leaves at one exit epoch.
  A single unslashed 8,192 ETH exit takes four epochs of that credit and still leaves at one exit epoch.
  For example, with `leftWeight` = 2,048 ETH, `5 · leftWeight` is 10,240 ETH, and the slack is 36,352 ETH, under 0.08% of the largest core stake (6,144 · 8,192 ETH, 50.3M ETH).
  A slashed member's weight is not bounded by churn either, but that validator is slashable already.
  These figures are arithmetic, not checked bounds.
- **Candidates repeat no index on the protocol path.** `core_turnover` and `accountable_safety_next` take `candidates.Nodup` for any list.
  `core_turnover_of_indexable` and `accountable_safety_next_of_indexable` take `RegistryIndexable` in its place, for the `getAttestingCandidates` list that `processAttestingSetUpdate` passes, through `getAttestingCandidates_nodup` (OrbitNodup).
  Without it a registry position wraps past `2^64` and two positions can name one index.
- **Across the upgrade.** The first PQ core is the upgrade's core filtered by the candidates (pq-orbit 0067c1d0b); the upgrade has no entry budget, so A2′ does not read the step from the fork epoch.
- **Unchanged.** A1 `quorum_overlap`, `double_vote`, the slashable-pair premise and the open bridge to FFG finality (r627, with 8a4e's r634 wording).
  The file reads only the PQ ring state, so there is no pre-PQ arm.

[613c2731b]: https://github.com/ethlabs-org/consensus-specs/blob/613c2731b1b628b2378683d36da1854f73db39fd/specs/_features/pq/beacon-chain.md

## The PQ registry totality splits at the seat stage

- Since the seat pass is its own epoch stage (`.seats`, after the pending consolidations), the PQ registry updates are the Electra pass alone ([b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#L1772-L1782), pq/beacon-chain.md:1772–1782).
- `processRegistryUpdates_total_of_pq` (`Totality/RegistryPq`) keeps the premises of that pass and drops the seat premises (`consolidation`, `held`, `matched`, `funded`, `start`, `headroom`).
  It concludes the slot, the balances and the effective balances, the consolidation cursor unchanged, and `RecordsFollowActivation state pq → RecordsFollowActivation after pq`.
- `seatPass_total_of_pq` is new: from the seat premises, with `delay` and `live` in place of the pass's `room`, the prune, `processSeatUpdates` and `exitUnseatedEntrants` succeed. It keeps the slot, the balances and the effective balances, and leaves the reserve on the cursor.
- `exitUnseatedEntrants` reads a position through `ofNatChecked` (83681aae8), so the seat pass also takes `RegistryWithinLimit`.

## The PQ deposit port of b002504af

- **Spec:** `apply_pending_deposit` (beacon-chain.md:2001–2039), `exit_unseated_entrants` (:1971–1984) and the order of `process_epoch` (:1766–1783), at ethlabs consensus-specs b002504af.
- **Deposits:** one `applyPendingDeposit` serves every fork. From PQ a new key needs no signature when it is an XMSS deposit, and its validator registers when `mayEnter` holds. A known key is credited at every fork.
  A new validator that does not register is no longer exited by the deposit.
- **Removed, as the spec removes them:** `applyPendingDepositPq`, `applyTopUp`, `replaceSmallestAttestingValidator` and `getReplaceableValidatorIndices`. A top-up no longer books a refill.
  `processPendingDepositsAtFork` is the pass over the queue at every fork, and `processPendingDepositsAtFork_of_before` holds by `rfl`.
- **Changed exit helper:** `exitUnseatedEntrants` takes `pq`. It skips a validator already exiting first, then exits an entrant that never activated and holds no registration, or one eligible for activation; it reads the index through `ofNatChecked` only for the never-activated case.
- **Order of the epoch:** from PQ `processRegistryUpdates` sets eligibility and ejects only. The seat pass (`pruneAttesterRecords`, `processSeatUpdates`, `exitUnseatedEntrants`) runs after the pending consolidations and before the builder payments and the effective-balance updates.
- **Historical proof forms (r439, r500, r502):** b002504af widened the third case of `applyPendingDeposit_cases` and `applyPendingDeposit_new_cases` to an XMSS deposit from PQ and to the registration that may follow.
  The `_of_lt_pq` corollaries kept the old forms.
  The PQ deposit and `DepositDroppable` forms are superseded by r1001.
  At PQ, `createsValidator_true` and its `_new_arms` are false.
  A fresh non-XMSS key with execution credentials and an invalid signature is created, then exited.
  The r1001 ruling states PQ acceptance by credential prefix and guards only the invalid-signature droppable branch with `fork < .pq`.
  It propagates the change through the case lemmas.
  `applyPendingDepositPq_prefix_fields`, `_effectiveBalance_lt` and `_effectiveBalance_at` become `applyPendingDeposit_prefix_fields` (from Altair), `applyPendingDeposit_effectiveBalance_lt` and `applyPendingDeposit_effectiveBalance_at`; `applyPendingDepositPq_history` goes for `applyPendingDeposit_history`.
  `processPendingDepositsPq_total` drops `consolidation`, `delay`, `start`, `order`, `reserve` and `rates` (r433): a deposit books no consolidation churn, so the pass is the Electra pass. Removed with the refill: `replaceSmallestAttestingValidator_total`, `applyTopUp_total_of_active`, `applyPendingDepositPq_total_of_bids`, `passPendingDepositsPq_total_of_bids` and their `_of_two` forms.
- **Older entries:** where this file names the losing admission or a top-up booking, it describes the code before b002504af. The statements those entries cut keep their binders until their owners revisit them.
- **Retired with their functions (r475):** `replaceSmallest_follow` and `applyTopUp_follow` in `Proofs/Transition/AttesterRecords` read `replaceSmallestAttestingValidator` and `applyTopUp`, so they are removed with them (b002504af :1840; r497).
  In the same file `ActivityStep.of_exitUnseatedEntrants` takes `pq`, and `processRegistryUpdates_follow` reads the registry pass alone, its index and epoch premises now unused (`_indexable`, `_live`; :1852).
- **Removed pre-PQ wrappers (r546, r550):** `activeKept_advanceSlot` and `activeKept_processEpoch` hold at every fork (0a45fc50f), so `activeKept_advanceSlot_of_beforePq` and `activeKept_processEpoch_of_beforePq`, whose `fork < .pq` premises were unused, are removed. `RunKept` and `EffectiveRise` read the all-fork lemmas.
- **Who attests across the epoch (`Proofs/Transition/AttestingKept`, r542):** `processEpoch_attesting` and `processEpoch_attesting_of` keep their statements.
  - `registry_recordAt` splits in two, since the registry stage no longer prunes: `registry_marks` (the pass keeps the records, the slot and each activation epoch) and `seatPass_recordAt` (from the prune state, the seat pass keeps each first record up to the fixed epoch).
  - `processEpoch_recordAt` names the seat pass input `m`. It drops `m.validators = state.validators`, which fails once a deposit appends or the registry pass ejects. In its place, a validator that exits after the epoch is still at its index in `m`, with its activation epoch, and still exits after the epoch. That clause is proved: before `.seats` an exit is assigned only through the exit queue, after the current epoch plus `MAX_SEED_LOOKAHEAD`.
  - `pendingStep_applyPendingDepositPq` becomes `pendingStep_applyPendingDeposit`, and `pendingDeposits_agree` keeps its form with `_far` now unused. `marks_exitUnseatedEntrants` takes `pq`. `EpochStage.Edge.attesterRecords` takes `seats : stage ≠ .seats`.
  - Removed with their functions: `agree_replaceSmallestAttestingValidator`, `agree_applyTopUp` and the private `mem_of_smallest`.
- **Balance sources (`Proofs/DirectSafety/BalanceSources`, r594):** `applyPendingDepositPq_cases_balances` is retired with `applyPendingDepositPq`; `pending_deposit_rises` covers the PQ deposit.
  The private `settledKept_applyPendingDepositPq` and `balancesFrame_replaceSmallest` go with it. `pending_deposit_rises_atFork`, `activeNotWithdrawable_processPendingDepositsAtFork` and `activeNotWithdrawable_processRegistryUpdates` keep their statements.
  In `Proofs/DirectSafety/IntervalFunding` the private PQ funding step (`fundingStep_applyPendingDepositPq`, with `PqKeep`, `PqTail` and `applyPendingDepositPq_steps`) is retired too; `funding_pending_funded` and `funding_pending_capacity_atFork` read the one deposit step at every fork.
  Their PQ delay premises are read again for the entrant that exits at once (see "IntervalFunding on the ring").

### Q across the seat pass needs a finalized epoch below FAR

- **Spec:** the D order (b002504af, beacon-chain.md:1776–1781) runs the seat pass after the pending deposits and consolidations, no longer right after the registry pass.
- **Why a premise appears:** before, the registry pass had just given every funded validator an eligibility epoch, so a seat candidate always had one. Now a deposit or a consolidation can fund a validator whose eligibility epoch is still `FAR_FUTURE_EPOCH` before `.seats` runs. A newcomer is a candidate only through `is_refill_candidate` or `is_eligible_for_activation`, and both need its eligibility epoch at most the finalized epoch. With the finalized epoch `FAR_FUTURE_EPOCH`, the seat updates give it an activation epoch, and Q (an activated validator has an eligibility epoch) fails. The kernel control is `review/pq-b002504-seats-q/SeatQControl.lean` (`seats_breaks_q`, `seats_keeps_q_of_finalized`).
- **Statements (r483):**
  - `eligibleKept_seatPass` takes `s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH`.
  - The epoch and slot primaries take the three old checkpoints below FAR: `bookedKept_processEpoch(_of_pq)`, `bookedKept_advanceSlot(_of_pq)`, `eligibleAppended_processEpoch`/`_advanceSlot`, `activatedEligible_processEpoch_pq`/`_advanceSlot_pq`, the `bookedEligible_*` and `activatedEligible_advanceSlot(_one_below)` wrappers, and `nearExitKept_processEpoch`/`_advanceSlot`/`_processSlots`/`_stateTransition(_pq)`.
  - Justification finalizes only an old checkpoint (`processEpoch_of_stages_finalized`), and a slot keeps the three below FAR (`checkpoints_advanceSlot`).
  - The deposit-stage forms stay premise-free. On a run from a state that meets `Invariant`, the premise holds (its old checkpoints are below FAR), so no run-level theorem carries it.

### Reserve and upgrade exits outside the queue

Two PQ writes set an exit epoch without the exit queue.
`exitUnseatedEntrants` exits each validator eligible for activation that won no seat: exit at the current epoch and withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later, with activation `FAR` (`EpochUpdates.lean`, spec b002504af :1971–1984).
From b002504af it also exits a validator that entered by deposit and did not register, again with activation `FAR`; the deposit itself no longer exits it.
`upgradePqValidator` lowers a non-signer's exit to the fork epoch `E`, also on validators not yet activated (`UpgradePq.lean:52–64`).
Unit 3 removed the earlier reserve exit, `initiateReserveExit` (`86d9cd5fd`), and b002504af removed the exit of a new deposit; the facts below fail through these two writes.
They break facts that every queued exit satisfies, so one exception covers them:

```text
PqUnqueuedExit config v :=
  v.activationEpoch = FAR                      -- losing admission, unseated entrant
  ∨ v.exitEpoch = config.PQ_FORK_EPOCH         -- upgrade lowering
```

The exception covers every never-activated validator at PQ; the properties it excuses all concern validators without an activation.
Control for the losing admission: `losing_admission_exit`.
It starts at epoch 10 with one active signer and applies a successful 1 ETH XMSS deposit that may not enter.
The new validator has activation `FAR`, exit 10 and withdrawable 266.

Each affected statement becomes `old ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v)`, so its content before PQ is unchanged.
The predicate lives in `ActiveKept` or a module below it, so `ActiveKept` and `ActivationExitOrder` read the same definition.

- `ChainStep.exit_assigned_activated` and the private `ExitsStart` take the same exception.
  Control: `control_reserveExit_unactivated`: at epoch 5 a reserve validator with every epoch `FAR` takes a reserve exit without being activated.

- `ActivationExitOrder`: `Kept.order`, `gap`, `activated` and `delay`, and `Run.activationExitOrder`, `Run.exit_activation_gap`, `Run.exit_activated`, `Run.exit_withdrawable_delay`, `Run.withdrawable_eq_exit_delay` and `Run.exitWithdrawableOrder`.
  Control: `activationExitOrder_obstruction`: validator 0 goes from `FAR`/`FAR`/`FAR` to exit 11, withdrawable 11 at epoch 10.
- At the upgrade, a non-signer whose exit stays below `E` can have its withdrawable epoch lowered to `E + UD`.
  Its `delay` then needs `MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≤ UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY + 1`.
  The bundle `Config.UpgradeDelayFits` states `MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≤ UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` and `0 < UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`, proved for mainnet and minimal (2^8 ≤ 2^14).
  The statements that read `delay` and the chain theorems that cross the upgrade take it as a parameter hypothesis, as `Config.CommitteeWindowsFit` is taken.
  Control: `upgrade_delay_escape` with `E = 9`, `UD = 1`, `D = 5`: exit 8 keeps, withdrawable goes from 13 to 10.
- `Kept.eligible` and `Run.eligibility_le_finalized` become `eligibility ≤ finalized ∨ (.pq ≤ fork ∧ PqScheduled v)`.
  `PqScheduled` holds for a replaced signer, whose eligibility marks the handover, and for an entrant scheduled through churn, whose activation is at least its eligibility plus `MAX_SEED_LOOKAHEAD`.
  Control: `eligible_obstruction`: a winning admission at epoch 10 with finalized 0 writes eligibility 11 and activation 15, and the replaced signer gets eligibility 15.
- `CapStep.frozen`: `old exit = new exit ∨ (.pq ≤ h ∧ new exit = PQ_FORK_EPOCH)`, where `h` is the destination fork, for the exit that the upgrade lowers.
  Control: `upgrade_lowers_assigned_exit` (`8fd8e28e0`).
  `CapStep.withdrawal` has no PQ exception (r409).
  A slashed validator with an assigned exit keeps its withdrawable epoch, and a newly slashed one gets the slashings-vector bound, at every fork.
  Both arms once excused an activation of `FAR`, for the reserve exit that unit 3 removed; no PQ step builds that case.
  On the ring `CapStep.unqueued` keeps only that an assigned exit stays assigned (r784); see the ring's ValidatorStep entry.
  The `withdrawal` and `frozen` proofs do not need its old PQ conjuncts.
  `Run.validatorCap_mono` keeps its statement here; `CapStep.run` takes the ring's guarded `registered` premise on its start (r673); r807 removed `slots`.
- `SlashedActivated state` states that every slashed validator has an exit and an activation other than `FAR`.
  `Run.newly_slashed_withdrawableEpoch`, `Run.slashed_withdrawableEpoch_mono_epoch` and `Run.slashed_withdrawable_eq` take `start : SlashedActivated x.state ∧ ∀ heze, x.fork < .pq → RegisteredValidatorsEligible x.state heze`.
  Since `CapStep.withdrawal` has no PQ exception, each has a primary form without `start`, on a run from any state (r413).
  They are `Run.newly_slashed_withdrawableEpoch_of_caps`, `Run.slashed_withdrawableEpoch_mono_epoch_of_assigned` and `Run.slashed_withdrawable_eq_of_assigned`.
  On the ring each primary form takes the guarded `registered : .pq ≤ y.fork → ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze` (r821): through the PQ merge a registered source with an exit would have its epochs set to the upgrade epoch.
  The forms with `start` read it from `start`.
  The latter two take the premise that the queried validator has an assigned exit.
  The forms with `start` stay as corollaries, so their callers keep their arguments; `start` supplies the exit there.
  `Run.slashedActivated_of` carries `start` along a run, and `Run.slashedActivated` proves `SlashedActivated` from genesis.
  Both need `CapOrder` and a positive `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, because a slashing assigns an exit only then.
  `upgradeNext_pq_assigned` states that the PQ upgrade keeps the activation of a validator with an assigned exit when the Heze registrations are eligible.
  The arbitrary-state control `booking_unactivates_slashed` (`1eeab4ce7`) books a slashed signer that has no exit; `SlashedActivated` excludes that state.
  Preservation: a slashing assigns the exit before it sets `slashed`, exits never return to `FAR`, and every activation write requires exit `FAR`.
  `CapStep.upgrade` takes `t.val.fork = .pq → currentEpoch = PQ_FORK_EPOCH`, since a bare `upgradeNext` does not check the epoch.
  `processUpgrades` calls `upgradeNext` only when `upgradeDue` holds, which fixes that epoch, so run-level readers prove the premise.
- `Run.departure_charge_exit`, `Run.departure_charge_of_assigned` and `Run.departure_baseline` take the same exception.
- `ChainStep.exit_assigned_activated` concludes `activation ≤ current ∨ (.pq ≤ fork ∧ (PqUnqueuedExit config w ∨ v.activationEpoch = FAR))`.
  The last case states that the validator before the reserve exit was never activated; proving the exception about the validator after the block needs a frame over the later block steps, which is open.
- The `CapStep` companions `AssignedPartials`, `UnassignedEligibleBalance` and `ScheduledFree` take `f < .pq`; every reader is before Gloas.
  The pre-key charge conjunct of `CapStep.registry` takes `f < .pq`.
  `UnassignedEligibleBalance` is forced, by `registry_exits_unseated` and `refund_breaks_unassignedEligibleBalance` (`review/pq-validator-caps/UnseatedRefundControl.lean`).
  There the registry stage exits an unseated entrant with no activation, and at its withdrawable epoch the sweep withdraws its whole balance.
  The old controls of the other three cuts ran `moveToActiveValidator`, which unit 3 removed.
  `moveToAttestingSet` writes an activation only when it is `FAR`.
  So the pre-key charge conjunct, `AssignedPartials` and `ScheduledFree` are not known to be forced on the current mechanism (reasoned and not kernel-checked).
- `processUpgrades_validators_of_electra` and `processUpgrades_retained_data` take `post.fork < .pq`, as `upgradeNext_validators_of_electra` does.
- `advanceSlotAcross_consolidationQueue`, `departure_charges_le_window_electra_cap` and `queueCarry_le_of_tail` take `fork < .pq`.
  At PQ, admissions book consolidation churn, and the losing admission, the unseated entrants and the upgrade lowering assign exits without spending exit churn.
  The PQ churn bounds are the charged cursor bound and RunCharged; every reader of these three ends before Gloas.
  Controls: `upgrade_lowers_assigned_exit`, `upgrade_assigns_exit_without_churn` and `admission_moves_consolidation_queue` (`8fd8e28e0`).
- `validatorStatus_unique_of_run` and `stateValidators_status_unique_of_run` (Beacon API) take `pqOrder : .pq ≤ fork ∧ PqUnqueuedExit config v → v.activationEpoch ≤ v.exitEpoch` for the queried validator.
  An exit outside the queue can come before the activation, and then two statuses hold; the exit to withdrawable order is the plain `Run.exitWithdrawableOrder`, so `fits` is not needed.
  Control: `validatorStatus_pqUnqueuedExit_overlap`: eligibility 9, activation `FAR`, exit 5 and withdrawable 300 are both pending queued and exited at epoch 7.
- Master's `advanceSlotAcross_new_validators_unassigned`, `Step.new_validators_unassigned_any_fork` and `UnassignedKept.upgradeNext` ([#5780](https://github.com/ethereum/EthLib/pull/5780), after the fork's merge base) take a guard on the destination fork.
  `advanceSlotAcross_new_validators_unassigned` takes `n.fork < .pq`, and `UnassignedKept.upgradeNext` takes `post.val.fork < .pq`.
  `Step.new_validators_unassigned_any_fork` takes `n.fork < .pq` for a slot step only; a block step needs nothing, since from Gloas a block appends no validator.
  The first two say that a step leaves every validator it appends with activation and exit `FAR`.
  In the pending deposits of an epoch step, the losing admission exits a new validator that is not registered.
  So a PQ slot can append a validator with an assigned exit.
  At the upgrade, `upgradePqValidator` exits a validator that is neither registered nor active.
  For the append-only theorems that matters only for a validator appended in the same slot, in the epoch step before the upgrade.
  `UnassignedKept.upgradeNext` says more: every unassigned suffix stays unassigned, so a validator appended in an earlier step and still unassigned breaks it too.
  Their content before PQ is master's.
  Controls (`review/pq-unit3-new-unassigned/NewUnassignedControl.lean`) separate the local writes, not successful whole steps:
  - `blsDeposit_exits` runs the PQ deposit applicator on a state with an empty registry and queue, and validator 0 gets exit 10;
  - `upgrade_exits_fresh` runs the per-validator upgrade on one validator, which goes to exit 10.
  No reachability claim follows from them.
  The epoch-deposits pin removes the deposit break: a new unregistered validator stays unassigned until the next registry update, so `blsDeposit_exits` no longer applies there.
  So the port tries the lift for slots that do not cross, to `n.fork < .pq ∨ .pq ≤ m.fork`.
  The upgrade still exits such a validator and `upgrade_exits_fresh` is unaffected, so the upgrade break and the cut of the crossing slot stay.
- All controls are constructed states.
  The reached path is the designed reserve exit of an unscheduled reserve validator.

### Flags at the upgrade and at refill

`FlagsActive` (flagged implies active) fails at the Heze to PQ upgrade.
Unregistered active validators with execution credentials become reserves and keep their participation flags.
That is the designed path, so a premise excluding flagged reserves would be false on mainnet runs.
The PQ statements conclude the existing `_except` forms instead.
An expiry lemma removes the exception after two epoch rotations of the participation lists, so the chain form holds except for upgrade positions until `E + 2`.
At refill, the proof first tries to show on runs that a handed-over signer carries no flag.
Both cases need kernel controls before any statement changes; the five pre-PQ restrictions in `8b7f09574` are not used.

### Effective-balance statements at PQ

- `DirectSafety.total_active_congr` is false at PQ under `ActiveKept`.
  `total_active_congr_atFork` takes `ForkActiveKept` at every fork; the old name takes `fork < .pq`.
  From PQ it also takes the equal attesting-set reads of the epoch and `AttestingSetsInRange` on both states.
  `ForkActiveKept` alone does not carry it across the upgrade boundary.
- **Superseded:** see [Effective-balance hysteresis at every fork](#effective-balance-hysteresis-at-every-fork).
  The frozen-cap failure and the six `fork < .pq` restrictions described here belong to the earlier seat-based model.
- Branch `work/caspar/pq-effective-kept` `57500f4da`; independent GPT review pending.

### Fork-aware totals in reward and churn readers

These follow the executed spec and are unchanged before PQ.

- `rewardPasses` and `attestationCredit` take the configuration and read `getBaseRewardTotal`, as `processAttestationAltair` does.
- `mem_keysAt_epoch_of_indexable` concludes `isAttestingAtFork`.
  A key of the epoch belongs to a validator that attests in it, and from PQ an active validator that its epoch's attesting set omits does not count.
- `activeBalanceTotal` sums over the active indices of the current epoch.
  From PQ those indices are the epoch's attesting set, so the attesting balance differs from the all-active total that `getBaseRewardTotal` reads.
  At epoch 5 a validator with activation 0 and exit `FAR` that its epoch's attesting set omits is active by `isActiveAt`.
  It is absent from the attesting balance and still counted in the base-reward total.
- `processRewardsAndPenalties_balance_le_of_inactivityUpdates` reads the base reward at `getBaseRewardTotal config`.
- Independent GPT review pending.

### Parent payload steps at PQ

`processParentExecutionPayload_step_of` takes one more per-request premise, `exit`, for `processVoluntaryExitRequest`, beside `withdrawal` and `consolidation`.
Before PQ it is vacuous; at PQ it is the step the payload runs, discharged by `frame_processVoluntaryExitRequest` and `sameSizes_processVoluntaryExitRequest`.
Preregistrations write only the preregistration list, so they pass through the existing frame premise.

### Registrations and deposit keys at PQ

At PQ, `removeValidatorPqRegistration` leaves the list unchanged, so an exiting registered validator keeps its registration.
So `RegisteredValidatorsEligible` (registered implies unexited, with execution credentials) is carried only before PQ: `Run.registeredEligible` and its step lemmas take `fork < .pq`.
These include `advanceSlot_registeredEligible`, whose epoch runs the registry stage of the `processRegistryUpdates_registeredEligible` counterexample, and `upgradeNext_registeredEligible`, which has no premise on the state before the upgrade.
From PQ, `exitUnseatedEntrants` also exits registered entrants that win no seat, and keeps their registrations.
`ChainHolds` and `RunHolds` gain the field `registrations : ∀ heze, fork < .pq → RegisteredValidatorsEligible state heze`, which the Heze to PQ upgrade reads.
`registryLifecycle_processParentExecutionPayload_atFork` keeps the registry lifecycle at every fork: a PQ voluntary exit request only runs `initiateValidatorExit`, which leaves an assigned exit unchanged; the old name keeps `fork < .pq`.
At PQ, a fresh deposit with non-BLS withdrawal credentials creates a validator without a signature check (`2f7a0fe35`).
`DepositsWitnessed.keys` retains the signed-deposit alternative for keys inherited from before PQ.
`Run.depositsWitnessed_of_before` recovers the old keys clause before PQ; its `.queued` clause comes from `Run.depositsWitnessed` itself.
The invalid-BLS successful-insertion kernel control that this change requires is `review/pq-unit3-f-controls/XmssDepositControl.lean` at `d5e3e857a` (it predates cut 3c, reads the removed `createsValidator` and `isXmssDeposit`, and is not built).
It calls `applyPendingDepositPq` once on a constructed PQ state with an empty registry; it is not a run from genesis.
A deposit with an XMSS-prefixed key, compounding credentials and a signature that every check rejects still inserts a validator with that key (`xmssDeposit_inserted`).
The insertion also holds for every `SignatureChecks`, `bls` included (`xmssDeposit_inserted_any`).
The same deposit with its first key byte changed to 1, so without the XMSS prefix, is not inserted (`blsDeposit_rejected`).
Both changes need operation-level controls before they land.
`PinDrift.Internal.charge_activated` takes `y.fork < .pq`, because from PQ `exitUnseatedEntrants` (`EpochUpdates.lean:173–182`) moves an existing validator from exit `FAR` to a finite exit while its activation is still `FAR`.
An unregistered pending validator can likewise get a finite exit at the upgrade.
A validator created already exited by the losing admission does not break it, since it has no input lookup for `site`; its readers end before Gloas.
`cappedNotLowered_processBlock` and `voterSteps_kept` read the cap `min W effectiveBalance`, because the PQ sweep may cap at the effective balance; their `_of_lt_pq` forms keep the old text.
`ChainReaches` is unchanged; the chain theorems take one premise over every reached state for the PQ epoch inputs.
Changing `ChainReaches` itself would change every constructor and user of it.
The premise is vacuous before PQ and on runs that cross no PQ upgrade.

### Signers within the active balance at PQ

`Run.balanceEvents_bounded_any_fork` bounds the reserve event with `SignersWithinActive` at each slot's cached state, required only for its PQ steps.
No run proves that condition; it can fail when a signer exits at the epoch boundary, and the run and chain theorems already take it at every fork in the same per-slot form.
So this reuses the chain headline's existing run hypothesis; cutting the theorem to before PQ was rejected, because it would lose PQ coverage.

### Funded stake at PQ

At PQ a rejected entrant exits at once, yet a later top-up outside the churn raised `fundedStake`: the control `RejectedTopUpControl` moves it from 1 to 10 Gwei against a bound of 2.
`fundedStake` now counts a future activation only while the validator has not exited.
Before PQ, `ActivationExitOrder` makes this the same value, so readers change by an equality or one conjunct.

### Window assignments at PQ

`Run.windowAssignments_le_initial_add_new` holds at every fork.
Its right side counts the initially active validators with the new `activePositionCount`: the registry positions whose validator is active in the current epoch.
From PQ, `activeCount` reads only the attesting set and leaves out the reserves.
The earlier form took `fork < .pq` on the start of the run; it was true, only narrower.
Dropping `fork < .pq` while keeping `activeCount` would make the bound false: in the kernel-checked control `WindowPqControl` (branch `work/caspar/pq-unit3-window-assignments-control`, 401532a34, a constructed state and not a run from genesis), two reserves at epoch 10 with no attester record are window assignments on the empty run, while the old right side is 0 and the new one is 2.
Before PQ the two counts agree by `activeCount_eq_activePositionCount`, so the only reader, `Ceiling.windowAssignments_le_budget`, keeps its statement.

### Departure queues across the PQ upgrade

`Run.departureCallTraces_seats` traces both departure queues of a run from Electra at every fork (R3, route (C), r837).
It is an addition: `Run.departureCallTraces_ofStepRates` keeps `y.fork < .pq` and its statement.

- **Unqueued exits:** A departure is matched to a call, or its exit is at most the current epoch at the end.
  The upgrade and the created-exited deposits write such exits.
- **Exit queue:** since `1747ff569` the PQ upgrade carries the exit queue (`upgradeToPq_departureQueues`).
  A run that stays on one side of the upgrade has one exit trace from `x` to `y`.
  A run that crosses it names the Heze state `pre` that one of its slots upgrades to the PQ state `post` (`Run.PqUpgrade`, through the slot's `UpgradeLinks`).
  The exit calls before the upgrade, those of the crossing slot's epoch included, trace the exit queue from `x` to `pre`; the calls after it trace the queue from `post` to `y`, and `post` holds the exit queue of `pre`.
  At `8044f5612` the upgrade restarted the exit queue, and this cut was needed; the [key-model entry](#the-upgrade-carries-the-departure-queues-and-rewrites-the-keys-of-pending-deposits) records the change.
- **Consolidation queue:** one trace from `x` to `y`, which the upgrade carries.
- **Retired:** the seat bookings (`Run.handoverCharges` and the handover clause), the `RecordsWellFormed` premise, and the `caps : CapOrder` argument, which only the seat pass read. The PQ epoch case comes from `epoch_departures`, with no consolidation call.
- **Callers:** `ExitReserveBound` (L7) reads the cut; see its entry above.

### Epoch totality at PQ

`processEpoch_total_of_electra` takes `fork < .pq`; at PQ its premises leave no room for the deposit cursor.
`processEpoch_total_of_pq` covers PQ with the same success conclusion.
Its remaining PQ premises are `holds` (the attester records are unique and follow activation), `ptcUnique` (unique records in the state the payload committees read), `raiseRoom` (the frozen raise of a target fits below `2^63`), `reserveQuotient` (the reserve rewards divide by a positive quotient) and `seatsReady` (`SeatsReady`: at the state after the pending consolidations, the effective balances fit and the consolidation cursor has room for the seat bookings; the deposits book no consolidation churn).
Before PQ it needs no reserve charge; the old exit-cursor bound does not bound the consolidation cursor that PQ books.
`ptcUnique` can be derived from `holds` instead.
The records-preservation proof, specialized to the successful epoch prefix that ends just before the payload committee draw, carries uniqueness to that state.
That is a recorded follow-up, a source-level derivation that is not yet compiled.
`processPendingDepositsPq_total` reads actual bids: its `room` premise becomes `rates`, and `funded` becomes `< 2^63`, with the conclusion unchanged.

### Pending deposit laws at PQ

Three `Invariants` theorems generic in a relation `R` take `pql : .pq ≤ fork → PqDepositLaws R`.
The bundle asks `R` to hold across the two PQ deposit writes, the churn booking and the registration of a new deposit's XMSS key, in the pattern of `EpochFrameLaws`.
It is proved for the mutator and block frames, so callers prove it for their relation rather than assume it on a run.

### Pending deposit totality at PQ

At PQ the pending deposits read one attesting set and may exit a new validator at once, so their totality takes three public premises (r720).
- `active : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state), i.toNat < state.validators.data.size` and `held : AttestingSetHeld state (getCurrentEpoch state)`, on `depositChurnLimit_exists_ok` and `processPendingDeposits_total` (`Totality/PendingDeposits`).
  The deposit churn reads `getTotalActiveBalance` once, at the input, and that read uses only the current set: it must exist, and its members must be registry positions.
  A held set can still contain an invalid index, and positions alone do not make the set exist, so both are needed.
  A malformed set at another epoch does not affect this read, so the whole-ring `AttestingSetsInRange` is not a premise; `processPendingDeposits_total_of_inRange` keeps it as a sufficient corollary.
- `exitRoom : .pq ≤ fork → (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64`, on `applyPendingDeposit_exists_ok` and `processPendingDeposits_total`.
  A new validator that the deposit does not register exits at once, even when a registration already names its index (838e0dff4); that exit computes its withdrawable epoch with a checked add.
  Fitting `epoch + 1` does not bound the epoch plus an arbitrary configured delay.
- Before PQ every caller discharges all three: `active` and `held` from `AttestingSetsInRange.of_lt` and `AttestingSetHeld.of_lt`, `exitRoom` by `absurd`.
- `processPendingDepositsPq_total` takes the same three after `finalized` and passes them straight through, with its conclusion unchanged (r739).
  It holds only from PQ, so its `exitRoom` has no `.pq ≤ fork →` guard; it needs no pre-PQ corollary, since before PQ the stage calls `processPendingDeposits_total`.
  Control, argued from the spec and not checked in Lean: if the current epoch plus `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` reaches `2^64`, a deposit of a new key that it does not register exits it at once, the checked add of the withdrawable epoch fails, and the stage errs.
- `PendingBalancesPqInputs` carries the same three, at the input state, into `processPendingDepositsPq_total`; `processPendingBalances_total` keeps its text, since its PQ bounds come through `pqInputs`.
  The ring retired `increaseFrozenEffectiveBalance`, so `capped_increaseFrozenEffectiveBalance` and the `raiseRoom` and `order` fields of `PendingBalancesPqConstants` are retired with it.

### Sync committee readers at PQ

The PQ state has no sync committees, so these readers take `fork < .pq`: `isAssignedToSyncCommittee`, `Exports.altairOf`, `syncRewardSeats`, `syncCommitteeRewards`, `LightClientError.specifiedFork` and `lightClientGindices_eq_of_glamsterdam_le`.
No PQ object exists for them to describe.
The same holds for the draw and payload-committee readers that compare two states only when both are on the same side of PQ: `getActiveValidatorIndices_eq_of_eq`, `SyncDrawEnds.of_eq`, `ProposersDrawEnd.of_eq`, `ProposersDrawable.of_eq`, the `of_atCap` forms, `EpochDraws.proposers` and the PTC readers at `cfa0f2cb7`.
These narrowings land on one independent Claude review; a GPT review is owed before any upstream use.
The Claude review accepts each narrowing; the light-client existence theorems and gindex equalities also take `fork < .pq`, and the straddling forms share one activity control.

### Run bounds across PQ

`RunBounded` stays at every fork.
Before PQ, `reserveIssuanceAt_of_lt_pq` discharges the reserve term; at PQ the arm stays open until the run charge is proved.
The run charge tracks departing reserve stake, not a count of departures times a maximum balance.
On mainnet it is about 832,603 ETH per year for the steady curve term at 35.2M ETH active, about 1.7M ETH at the budget 2^57 Gwei.
It adds 0.0017 ETH per ETH of departing reserve stake and 166 ETH of rounding per year (commit `5f4b4df48`).
The steady term matches the existing issuance bound, 54/64 of about 166 · sqrt(35.2M) ≈ 986,000 ETH; the rejected uniform charge was about 2e10 ETH per year.
Over two weeks the steady term is about 32,000 ETH, under 0.1% of active stake.
The epoch rewards and the reserve term each count the curve, so the charge is up to twice the joint issuance; this factor is accepted looseness.
Lifting `processBlock_reachedExitsKept` to runs and bounding the ghost total are open.
The PQ arm of `RunBounded.of_processEpoch` and `of_processEpoch_of_run` takes `consolidationRoom`: the cursor before the epoch plus one epoch's consolidation charge is at most `ceilingAt` of the next epoch.
RunCharged supplies it on runs; the run and chain theorems discharge it rather than assume it (commit `9e9504ec9`).
The run uses `epochConsolidationChargeAt`, which divides the budget by `MIN_ACTIVATION_BALANCE + 1` and reads `effectiveBalanceSum ≤ budget` from `RunBounded`.
On mainnet it is about 4.52e6 per epoch at a budget of 2^57 Gwei, so `FAR` is about 4.1e12 epochs away.
The budget-free `epochConsolidationCharge` is about 9.454e12 per epoch, reaching `FAR` after about 1.95e6 epochs, 23.7 years.
`Run.assignedProposers` and `Run.lookaheadActive` read `Run.earliestConsolidationEpoch_ne_far` at PQ, with no cursor premise.
Discharging `consolidationRoom` from RunCharged needs the block side capped at `blockChargeAt`, 2 · (bidCap / (MIN_ACTIVATION_BALANCE + 1) + 1) = 128 per block on mainnet, from the capped effective-balance law.
It also needs one block per slot along a run, and a per-epoch domination condition on the `RunStart` parameters: `epochConsolidationChargeAt budget + SLOTS_PER_EPOCH · blockChargeAt ≤ exitStep`.
That condition holds for a budget above about 22,196 ETH with load 0, and is proved for `RunStart.mainnet`.
Until the charge switch and the discharge land, the `consolidationRoom` input stays off this branch.
The budget-free charge of about 9.454e12 per epoch is far above the exit step of about 1.44e8 per epoch at budget 2^57 Gwei.
So it cannot discharge `consolidationRoom`.
From cursor-a, `processEpoch_consolidation_charged` reads `RecordsKept` at the state before the epoch, so `EpochCharged` and `EpochCharged.of_bound` take `(∀ pq, RecordsKept s pq) →` per state.
`RecordsKept` holds on every reached state but not on every state, so a premise for all states would make the law vacuous.
`Run.runCharged`, `Run.earliestConsolidationEpoch_ne_far`, `Run.horizon` and `Run.horizon_ne_far` take `Invariant` at the anchor and read the records along the run.
`Run.split_ne_far` reads the invariant from genesis, so its statement is unchanged; `NearExitKept.transport_of_pqRun` takes `Invariant` at its PQ anchor.

`RunConditions.loadRoom` bounds the committee load with `max PTC_SIZE PTC_SIZE_PQ`, so it covers the PQ committee size; mainnet and minimal are unchanged, checked by `decide`.
The same bundle requires `PTC_SIZE_PQ ≤ PTC_SIZE` for the Heze to PQ upgrade, so the max equals `PTC_SIZE` for every admissible `RunConditions`.

The ChainHolds route to PQ takes per-epoch inputs, `ChainEpochInputs`, vacuous before PQ.
The reserve input charges `reserveIssuanceAt` against lane B's stake-based charge in `potentialTop` and `ChainCharge`; an equality to zero was rejected, because the reserve earns at PQ.
The cursor input reads `epochConsolidationChargeAt` and is discharged from RunCharged under the domination condition.
Both stay open until wired, and the ChainHolds patch does not land while its PQ reserve arm is unproved.
The reserve input waits on lane B's charge interface, the run lift of `processBlock_reachedExitsKept` and the ghost-total bound.
**Open run assumption, to be removed.** The ghost total of `unexitedStake` rises is bounded by a `RunConditions` field, carried as a `raised`-style ghost in `ChainCharge`.
It cannot be derived from deposit inflow and issuance as stated: a consolidation re-adds exited stake to an unexited target, and hysteresis lets an effective balance rise faster than its rewards.
A per-epoch, per-validator hysteresis term would be true but vacuous, about 1.4M ETH of lift per epoch on today's registry.
A single band per validator is also too small: a frozen-cap reserve validator at 64 ETH rises 32 ETH in one update (`thaw_step`), and a repeatable cycle gains 1 ETH for 0.52 ETH of inflow (`oscillation_cycle`).
So the bound charges the start registry's gaps between balance and effective balance plus one band per validator, and a constant multiple of inflow.
The constant, 5 from reading the source, is the open item until a kernel check and the amortisation lemma prove it; on mainnet the charge is about 1.74M ETH a year, against a steady reserve term of 1.68M.
A consolidation-pairing invariant and that amortisation lemma, in progress, replace the field.
The cursor input waits on `blockChargeAt`: with the uncapped block charge, the left side of the domination condition is about 249 times the exit step at a budget of 2^57.
The witness theorems discharge both from their runs' fork bound.
The light client layout theorems take `HEZE_FORK_EPOCH ≤ PQ_FORK_EPOCH`, the last conjunct of `Config.ForkEpochsOrdered`; with PQ at epoch 0 the finalized-root gindex is 105, not 735.

**Run totality through the PQ upgrade, under the liveness the specification requires.** `RunConditions` no longer takes `beforePq`; it takes `ptcPq : PTC_SIZE_PQ ≤ PTC_SIZE` and `pqDelayRoom : lastEpoch + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY < 2^64`.
On mainnet `ptcPq` is 32 ≤ 512, and `pqDelayRoom` holds for a last epoch up to `2^40 + 2.25e6`, with a delay of 16,384 epochs.
`upgradeToPq_exists_ok` proves the Heze to PQ upgrade, and `UpgradeReady` has its PQ arm.
The upgrade fails on a state with no validator PQ registration (controls `upgradeToPq_fails_unregistered` and `upgradeNext_fails_unregistered`, arbitrary state, on `work/caspar/pq-unit3-upgrade-ready-control` at `721c237ac`).
So the run takes `PqUpgradeReady` at each Heze state where the upgrade is due.
It is the Heze arm of `UpgradeDrawsEnd`, next to the draws on the upgraded registry.
`PqUpgradeReady` is a liveness assumption: the upgrade needs at least one registered validator, as every later epoch does (fork.md:79 at `488ade24c`). Superseded at pq-orbit `196f71028`: the upgrade now needs `SLOTS_PER_EPOCH` registered, unslashed, active validators in each of `F` and `F + 1` (`PqUpgradeLiveAt`, [above](#) in this file's 196f71028 entry).
Each clause of the upgrade's conditions, against the specification at `488ade24c`:
- **Liveness, `PqUpgradeReady`:** for each offset from 0 to `MIN_SEED_LOOKAHEAD`, a registered, unslashed validator of the Heze state is active after the upgrade, at the upgrade epoch plus the offset.
  The clause reads the validator as the upgrade leaves it (`computeRegisteredValidator`): a registered validator whose eligibility epoch is finalized is activated at the upgrade epoch ([fork.md:43-54](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L43-L54), [fork.md:112-117](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L112-L117)).
  The lookahead draws from the upgraded state, for `i in range(MIN_SEED_LOOKAHEAD + 1)` ([fork.md:248-253](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L248-L253)).
  The proposer candidates exclude slashed validators: `and not validator.slashed` in `get_beacon_proposer_indices` ([beacon-chain.md:1179](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/beacon-chain.md#L1167-L1180)).
  The specification requires a registered validator for the upgrade: "The upgrade needs at least one registered validator, as every later epoch does" ([fork.md:78-79](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L74-L79)).
  That sentence states the requirement on the upgraded registry.
  It does not say that the validator is active before the upgrade, so the clause is a premise and no Heze invariant gives it.
  No registered validator is exiting or slashed ([fork.md:39-41](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L36-L43)), and `computeValidators_registered` gives the upgraded validator exactly, so a candidate in the clause is a candidate of the draw.
- **Registrations name validators:** proved, not assumed.
  `ChainHolds.registrations` gives `RegisteredValidatorsEligible` at every Heze state of a chain: each registration names a validator of the registry that does not exit.
- **Room:** the unregistered delay is the `pqDelayRoom` field above; `RunConditions.epochRoom` does not cover it for every config.
- **Payload committees:** `ptcPq` above; the upgrade keeps the first `PTC_SIZE_PQ` members of each committee ([fork.md:80-82](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L80-L82)).
- **Draws:** the draws on the upgraded registry end under `ProposersDrawEnd`, a hypothesis as at the other upgrades; `UpgradeDraws` gives it from a registered validator at the cap.

**Superseded (r841):** the ring retires the reserve; see [the PQ run supply bound](#the-pq-run-supply-bound-is-open).
`reserveFree` stays a real premise from PQ, and a run past the upgrade reads it at each PQ epoch.
So the PQ part of each chain theorem is vacuous whenever the reserve earns.
The reserve-allowance row (r347 item 4) removes it.
The narrowing of the sync committee readers to `fork < .pq` is accepted, because PQ has no sync committee and nothing is left to cover.
- **Declarations:** `processOperations_currentSyncCommittee`, `processOperations_syncCommittee_activation_assigned`, `processBlockExecution_currentSyncCommittee`, `processParentExecutionPayload_currentSyncCommittee`, `processBlock_currentSyncCommittee`, `Run.syncCommittee_activation_bounded`, `Run.syncCommittee_activation_assigned`, `Run.syncCommittee_keys`, `Run.currentSyncCommittee_eq_of_same_period` and `Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period`, in `Proofs/Transition/SyncCommitteeProvenance`.
- **Before:** each took `.altair ≤ fork`, or `.altair ≤ x.fork` and `.altair ≤ y.fork` for a run.
- **After:** each takes the guard of the sync committee fields, `.altair ≤ fork ∧ fork < .pq`, for every state it reads; the conclusions are unchanged.
  For the two run comparisons the guards at the two endpoints are not independent: fork monotonicity gives the inner halves from `.altair ≤ x.fork` and `y.fork < .pq`.
- **Reason:** the sync committee fields exist only from Altair to before PQ, so the old statements no longer type-check.
  Kernel-checked controls: the guard holds at Altair and Heze and has no proof at PQ; every lookup on a PQ state refuses with code 400; at Heze the epoch of the state selects the current committee.
- **Callers:** `SyncCommitteesReachable:34` passes the narrowed guard inside its keys callback, and `syncCommitteesResponse_error_code_of_run` keeps its all-fork statement.
  The code 400 is the implementation's lookup behaviour, not a status code that the PQ spec prescribes.
  Readers include `EffectiveKept`, `ValidatorStep`, `HonestBlock`, `BranchLedger`, `EpochReads` and the fast-confirmation `PinDriftBound` files; current callers already pass the guard.
- **Checks:** on `d7fc7e88c`, `lake build --wfail` passes for both modules with their real imports.
  `lake exe check-decls` on both reports 0 findings.
  `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for each public theorem.
  The proofs read the lifecycle of the registry only before PQ; from PQ the guard has no proof.
- **Review:** an independent review accepted all ten guards, since PQ removes the fields (beacon-chain.md:220–222 at `71f90794f`); it accepted the wording, applied here.

## Registration requires execution credentials; compounding is optional

- **Declarations:** in `Proofs/Transition/PqRegistrations`, `RegisteredValidatorsEligible`; in `Proofs/Transition/RegisteredValidators`, `Run.registeredValidator` and `Run.registeredValidator_afterSlot`; in `Proofs/Transition/PqRanking`, `Run.pqSigner_afterSlot`.
- **Before:** each registration names an unexited validator with compounding credentials, and the three theorems conclude `hasCompoundingWithdrawalCredential v = true`.
- **After:** each concludes `hasExecutionWithdrawalCredential v = true`, for `0x01` or `0x02` credentials.
  `Run.registeredValidator_afterSlot` and `Run.pqSigner_afterSlot` also conclude the exact cap, `v.effectiveBalance ≤ getMaxEffectiveBalance preset v`: `MIN_ACTIVATION_BALANCE` with `0x01` credentials and `MAX_EFFECTIVE_BALANCE_ELECTRA` with compounding ones.
  They keep `v.effectiveBalance ≤ MAX_EFFECTIVE_BALANCE_ELECTRA`, which follows from `CapOrder`.
  The step lemmas of `RegisteredEligible` and the readers of `RegisteredValidatorsEligible` keep their statements.
  `effectiveBalanceCapOf` and `withdrawalMaxEffectiveBalance` do not change.
- **Reason:** spec [43baf66f3](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/heze/beacon-chain.md#new-process_validator_pq_registration_request) (upstream #5975), heze/beacon-chain.md:622–624: a validator with any execution credentials can register.
  The invariant still holds along a run: registration needs execution credentials, a switch to compounding keeps them, and a BLS change applies only to `0x00` credentials.
- **Evidence:** arbitrary-state control `review/pq-unit3-registered-execution/RegisteredExecutionControl.lean`, kernel-checked on a constructed minimal Heze state that is not a run from genesis.
  Its one validator is active, unexited and has `0x01` credentials.
  `compoundingForm_fails`: its registration request succeeds, and after it the compounding form fails.
  `registered_eligible`: after any success the execution form holds.

## In Heze, registration keys are distinct only over entries that hold a key

- **Declarations:** in `Proofs/Transition/PqRegistrations`, new `validatorPqKeys`, the keys of the validator registrations that are not consolidation entries; `PqRegistrationsDistinct` and `processValidatorPqRegistrationRequest_keys_nodup` read it.
- **Before:** the first 32 bytes of every validator registration were distinct.
- **After:** they are distinct over the entries whose data does not open with `PQ_CONSOLIDATION_PREFIX`; the owners stay distinct over every entry.
  `processParentPqRegistrations_distinct` keeps its statement over the new definition.
- **Reason:** spec [d296c473b](https://github.com/ethlabs-org/consensus-specs/blob/d296c473bcb44b6fff8602c6c92525db9d1bf926/specs/heze/beacon-chain.md#new-process_validator_pq_registration_request), heze/beacon-chain.md:646–661: consolidation PQ data skips the key check, since many validators may consolidate into one (:617–622).
- **Evidence:** arbitrary-state control `review/pq-b002-registration-keys/RegistrationKeysControl.lean`, kernel-checked on a constructed minimal Heze state that is not a run from genesis.
  `target` has compounding credentials and a key registration; two validators with `0x01` credentials and `target`'s address each register consolidation data naming it.
  `keys_repeat`: both requests succeed and their entries repeat a key, so the old form fails.
  `distinct_before` and `distinct_after`: the new form holds before and after.
- **Reachability, argued and not checked:** each of the three validators is an ordinary deposit with execution credentials, and `target` registers a key by an ordinary request; nothing on a run stops two validators from sharing a withdrawal address.
- From PQ the upgrade's merge removes every consolidation entry, so every key is distinct again; that lemma lands with the merge.

## A validator's registration request keeps distinct keys only with distinct owners

- **Declaration:** `processValidatorPqRegistrationRequest_keys_nodup` in `Proofs/Transition/PqRegistrations`.
- **Before:** it took only that the registered keys are distinct.
- **After:** it also takes `indices`: the validator indices of the registrations are distinct.
  Its one reader, `processParentPqRegistrations_distinct`, has that premise from `PqRegistrationsDistinct`, and its statement does not change.
- **Reason:** spec 43baf66f3 (upstream #5956), heze/beacon-chain.md:630–641: the key check skips the entries of the requesting validator, which then overwrites its first entry.
  With two entries of one owner, `[(7, K1), (7, K2)]`, the request of validator 7 with `K2` leaves `[(7, K2), (7, K2)]` (checked by kernel reduction on a copy of the list logic).
- The builder request still compares the data against every builder entry, its own included (heze/beacon-chain.md:677–680), so the builder lemmas do not change.

## The PQ upgrade carries the bid's blob commitments by `cast`

- `upgradeToPq_builderFields` (`Proofs/Transition/UpgradePq`) now states the commitments as `(pre.latestExecutionPayloadBid _).blobKzgCommitments.cast .pq`, not `carryList`, since [43baf66f3](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md#executionpayloadbid) (upstream #5642) gives them a limit at every fork; same elements.

## A PQ switch request only accepts 0x01 credentials

Spec d1489dc92 restores the Electra check and switch (r963).
`SwitchAccepted` and `consolidationRequest_cases` keep their shapes.
An already compounding validator now fails the check and keeps its stored cap.
An accepted switch sets the prefix to `0x02` and queues balance above the activation balance.
`pq-reftests` includes `switch_from_compounding_is_ignored` at this pin.

`switchToCompoundingValidator_steps` and `switchToCompoundingValidator_eq_result` need no path premise.
Use `_steps` in place of `switchToCompoundingValidator_cases`, which is removed.
`switchToCompoundingValidator_run_or_credentials` proves its run disjunct for existing readers.
`switchToCompoundingValidator_compounding` keeps its statement.

`ValidatorStep` uses the first switch for the cap proof (r965).
The upgrade merge still uses `withdrawalMaxEffectiveBalance_setMax_pq`.
`switchToCompounding_potential` needs the activation balance bound for every direct switch.
Its request reader gets the bound from the required `0x01` credentials.
`switchToCompoundingValidator_lookup` keeps its disjunction for readers and proves its left arm.

## CUT: run totality covers the epoch rewards only before PQ

**What is cut.** The run and chain totality theorems no longer show that an epoch transition at PQ succeeds.
- `processEpoch_exists_ok_of_run` (`Totality/RunStep`) takes `early : fork < .pq`, and its PQ arm is gone.
- `ChainHolds.advanceSlotAcross_exists_ok` and `RunHolds.advanceSlotAcross_exists_ok` take `early : … → forked.fork < .pq` at an epoch boundary.
- The theorems of `Totality/Run` and `Totality/ChainRun` take `EpochsBeforePq` (`Totality/ChainHolds`): each epoch the advance ends is before PQ. They no longer take `ReserveFree`, which the ring retired with the reserve.
- `RunConditions.fit`, `horizon` and `half` hold for each fork `f < .pq`, at `capMaxAt preset f`.
- So `runConditions_mainnet` closes at the same figures as before the pin (2^57 Gwei, scores up to 2^23, 2.25 · 10^6 epochs), but only for runs whose epochs end before PQ.
- `processEpoch_total_of_pq` and `processEpoch_total_of_pq_records` (`Totality/EpochElectra`) keep their statements; no run theorem reads them now.

**Why.** From [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance) the largest effective balance is 8192 ETH.
At that cap and a 2^57 Gwei budget, the bound on a flag's numerator passes 2^64 unless the participating stake is near the total.
- `sumMarked_participating_le` and `participating_le_baseTotal_add_exitingStake` prove participating ≤ total + `exitingStake`, exactly and with no premise.
- That closes the fit only with `exitingStake ≤ 2 · 10^16` Gwei (about 21M ETH), and no proved law gives it:
  - by seat count alone, the bound is 2^14 attesters × 8192 ETH, 6.4 times too large;
  - the model has no floor on the curve total;
  - the exit queue bounds the effective balance booked per exit epoch, but not the effective balance at the exit.
- F2's counterexample: a consolidation into a validator that is already exiting raises its effective balance after its exit is booked, from 32 ETH to 2048 ETH, and to 8192 ETH at PQ.
  9762 confirmed it on mainline (r489), and F2's kernel control checks it on the standard axioms: `review/pq-unit3-receiver/TargetExitControl.lean` on `work/fradamt/pq-unit3-target-exit-control` at 1bd753116.
  Rewards also accrue over the exit-queue delay, which no constant bounds.

**Root form of the fit (r944; cross-family review pending).** `processRewardsAndPenalties_total_of_root` (`Totality/Rewards`) replaces `RewardsFit` by `RewardsFitRoot … slack`, whose numerator reads the square root of the total instead of the budget increments.
- It takes `ParticipatingWithin config state altair slack`: each flag's participating balance is at most the base reward total plus `slack`.
- `ParticipatingWithin.of_exitingStake` gives it from PQ under `exitingStake ≤ slack`. At the upgrade epoch the merge exits the unregistered validators, so `exitingStake` is large there while the previous attesting set is empty; `ParticipatingWithin` still holds with the slack of the other epochs.
- `rewardsFitRoot_mainnet` proves the fit at every fork's cap for `slack ≤ 4 · 10^16` Gwei, at a budget of 2^57 Gwei and scores up to 2^21. The largest slack that fits is about 4.278 · 10^16 Gwei.
- `processRewardsAndPenalties_total` keeps its statement; both are wrappers of one core over `RewardsFitBase`.
- The slack is still open, for the reason below.

**What closes it.** A proved bound `exitingStake ≤ 2 · 10^16` Gwei at each PQ epoch boundary of a run.
- `flagNumerator_mainnet_pq` (`Totality/Rewards`) is ready: from that bound it shows the numerator fits at 8192 ETH and 2^57 Gwei.
- The bound needs F2's open law `R` (the rise of an exiting validator's effective balance after its exit is booked), a floor on the effective balance an exit is booked at, or a floor on the curve total.
- With it, the fit at PQ becomes a decided preset fact, `RunConditions.fit` covers every fork, and `early` and `EpochsBeforePq` drop.
- Until then `R` is an open law, not a premise. Ruled at r486 and r488.
- Restoring the PQ arm also needs RunStep to discharge `seatsReady` (r544, r548), which reads the state after the consolidations, mid-epoch:
  - (a) a stage lemma: across `stagesBefore .seats`, `effectiveBalanceSum` rises at most by the pending deposits and the balances of the epoch start, since a new validator's effective balance is at most its deposit and the frozen raise at most the moved stake;
  - (b) `RunConditions.tripled` widened from `3 · (EFFECTIVE_BALANCE_INCREMENT + budget) < 2^64` to `3 · (EFFECTIVE_BALANCE_INCREMENT + 3 · budget) < 2^64`, which `decide` still closes on mainnet.
  Until then RunStep discharges `seatsReady` by `early`, the premise `fork < .pq`, so no headline gains a premise.

## The rewards fit reads the largest cap of the step's fork

- **Declarations:** in `Proofs/Transition/Totality/Rewards`, `Preset.baseRewardCeiling` and `Preset.rewardsCeiling` take a cap, by default `largestEffectiveBalance`; `RewardsFit` takes the cap as a parameter, with `RewardsFit.mono` down to any smaller cap.
  New: `capMaxAt_ge`, `capMaxAt_le_electra` and `capMaxAt_le_pq`.
  In `Totality/Horizon`, `Preset.horizon` takes the cap, with `Preset.horizon_anti`.
- **Before:** `rewardsFit_mainnet`, `rewardsFit_minimal`, `rewardsCeiling_mainnet`, `rewardsCeiling_minimal`, `horizon_mainnet` and `horizon_minimal` read `largestEffectiveBalance`, 2048 ETH before the pin.
- **After:** each reads `capMaxAt` of a fork `fork < .pq`, with the same figures: a budget of 2^57 Gwei, scores up to 2^23 and a horizon of 2.25 · 10^6 epochs.
  New `_pq` forms hold at every fork, PQ included, with weaker figures: a budget of 2^55 Gwei (about 3.6 · 10^7 ETH), scores up to 2^21 and a horizon of 562,949 epochs.
- **Reason:** spec [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance) (since d296c473b) lets a compounding validator store a cap up to `MAX_EFFECTIVE_BALANCE_PQ`, 8192 ETH, so `largestEffectiveBalance` is 8192 ETH.
  At that cap and 2^57 Gwei, the bound on a flag's numerator, `baseRewardCeiling · weight · budgetIncrements`, is 6.2 · 10^19 for weight 26, above 2^64.
  The bound reads the base reward at a total of one increment, since the step proof knows only that the total is at least one increment.
- **Why a run law and not a premise (r463, r468):** the spec's arithmetic fits because the participating balance is at most the active total, which gives about 5.2 · 10^15.
  That is not yet a run law in the model: a validator that exits at the current epoch is a participant of the previous one and not in the current total.
  The follow-up (A) proves `participating ≤ total + exiting stake` from the exit-queue laws; with it the PQ fit at 2^57 Gwei becomes a decided preset fact, and no headline takes a premise.
  A 2^55 budget, about 36.0M ETH, is near-vacuous next to today's 35.2M ETH staked, so it stays a lemma.
  (A) does not close without a bound on the exiting stake, so the run cuts PQ: see "CUT: run totality covers the epoch rewards only before PQ".
- **Spec limit, for the pin report:** at PQ the inactivity penalty multiplies an effective balance of up to 8192 ETH by the score.
  That product passes 2^64 once a score exceeds 2,251,799, which a validator leaking from score 0 reaches after 562,949 epochs, about 6.9 years.
  So `Preset.horizon_mainnet_pq` is the spec's own limit, not a loose bound.
- **Readers:** `processEpoch_total_of_altair_of_lt_electra`, `processEpoch_total_of_electra` and `processReserveRewards_total` take the cap, with `capFits`; `Preset.reserveCreditCeiling` takes it too. The PQ theorems of `EpochElectra` pass `largestEffectiveBalance`.

## A raised cap skips the re-queue, by design

- A compounding validator's EIP-7251 self-request has no effect at spec d1489dc92.
- A cap stored in Heze takes effect at the upgrade.
- The upgrade does not queue the balance above the old cap, unlike Electra's first switch.
- That balance becomes effective through the hysteresis updates without passing the churn again.
- The pq-cl author chose this; it is not a defect (r507).
- The funding proofs charge it with `capRiseExcess` (r479), and the Apriori reserved replay is cut for the PQ switch (r485).
- Control: `SwitchRaiseControl.lean` (a9c92b69b).

## The consolidation charges book up to the PQ stored cap

- From PQ a compounding validator's cap reaches `MAX_EFFECTIVE_BALANCE_PQ` (8192 ETH), so a seat, deposit or request booking can be up to it ([b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance), spec commit 8a8cf639f).
- `processEpoch_consolidationCursor_envelope` and `consolidationEnvelope_le_epochConsolidationCharge` (`Totality/EpochExits`) charge each booking at `bidCapAt preset fork`, in place of `bidCap preset`; before PQ the two agree.
- `epochConsolidationChargeAt`, `epochConsolidationChargeCapped` and `requestChargeCapped` (`ConsolidationMono`) have no fork, so they charge at `bidCapAt preset .pq`, the largest bid at any fork.
- On mainnet a booking then charges 256 epochs, not 64.
  `blockChargeCapped_mainnet` is 512, not 128, and `epochConsolidationChargeCapped_mainnet` is 4,198,400, not 1,049,600.
  `epochConsolidationChargeAt` at a budget of 2^57 Gwei is 8,701,999, still below `exitStep` 148,309,493, so `consolidationFits_mainnet` keeps its statement.
- Control (a) at commit 81f8fc855 is kernel-checked and raises a seated validator to 8192 ETH, which refutes the old 2048 ETH bound at PQ.
- Ruled at r444: `bidCapAt fork` is the larger of the cap at that fork and the minimum activation balance.
  A reader with no fork in scope uses `largestEffectiveBalance`, and pre-PQ bookings are unchanged.

## Honest aggregates fit the attestation bits at every fork

- **Type limit, every fork:** `maxAttesters preset fork` (`Containers/Attestation.lean:41–44`) is `MAX_VALIDATORS_PER_COMMITTEE` before Electra ([phase0/beacon-chain.md:204–210](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/phase0/beacon-chain.md#L204-L210)) and `MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT` from Electra ([electra/beacon-chain.md:147–153](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/electra/beacon-chain.md#L147-L153)); [43baf66f3](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md#attestation) (upstream #5642) keeps that limit from Gloas too, so the constructors check the fit at every fork.
- **Helper scope:** the honest aggregation helpers build BLS aggregates and take `beforePq`, which excludes PQ.
- `exists_constructAggregateOfSingleAttestations_eq_error_iff` and `aggregateAttestation_internal_iff_faults_of_electra` name the fault `maxAttesters preset fork < committee.size` without the old `fork < .glamsterdam` guard.
- `honestAttestation_exists_ok` takes `fits` without that guard.
- `honestSlotAggregate_exists_ok` takes `fits` over the committees with an honest member only, since only they contribute bits ([gloas/beacon-chain.md:193–199](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md#L193-L199)).
  `honestSlotAggregate_exists_ok_of_slot_fits` keeps the all-slot sum as a sufficient premise.
- Forms (r442): before, the fit check applied only before Gloas.
  From Gloas to Heze, a committee above the limit now fails, while the old statements said it succeeds or named no such fault.
  `honestSlotAggregate_exists_ok` was reworked at r453.
- Readers: `LivenessBlock` uses the all-slot corollary, which it already proves.

## The honest block collector needs each group's committees to fit

- `computeBlockAttestations_ok` takes `committeesFit`: for each group `(key, data, members)` of a successful collector loop, the sizes of the committees at `sortedSet (members.map (·.committeeIndex))` sum to at most `maxAttesters preset .pq`.
- Reason: upstream #5642 gives `aggregation_bits` its limit at every fork, so the emission of a group fails when its committees exceed it (`HonestProposer.lean:370–385`); the premise is that check, on the groups the loop actually forms.
- Form: 8a4e rejected an all-slot premise (r515) and a premise over any eligible same-data singles (r523), since the signature cap can stop the loop early.
- `collected_group_members` gives the eligible same-data members of such a group, so a stronger bound over all such members implies the premise.
- Readers: `LivenessBlock` proves the bound for any eligible same-data members, from the voters' seats (`seatOf`), `ProposalConditions.committeeSizes` and the count of committees, and applies it through `collected_group_members`; it has no new premise.

## Honest block attestations leave room for attester slashings

- **Spec:** ring `pq-orbit` `fcf6be687`, from its commit `d26e203ce` (ruling r1188), and the slashing limits of `55b1cd6c3` (ruling r1302), which leave `compute_block_attestations` unchanged.
  `compute_block_attestations` takes the attester slashings of the block ([validator.md:412–431](https://github.com/ethlabs-org/consensus-specs/blob/fcf6be6872e91266d3b3d73228f8ffb652668c17/specs/_features/pq/validator.md#L412-L431)).
  It sums the attesting indices of both attestations of each slashing, and passes `group_single_attestations` the signature budget `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` less that sum ([validator.md:347–377](https://github.com/ethlabs-org/consensus-specs/blob/fcf6be6872e91266d3b3d73228f8ffb652668c17/specs/_features/pq/validator.md#L347-L377)).
  The loop stops at the budget where it stopped at the cap; its order is unchanged: the budget, the checks of the single, then the attestation limit for a new data root.
- **What the library mirrors:** `slashingSignatureCount` (`Consensus/HonestProposer.lean`) is that sum, and `computeBlockAttestations config checks state singles attesterSlashings` stops its loop at the cap less it.
  With no slashing the budget is the cap, and every answer is the old one.
- **Failure:** the spec subtracts in `Uint64`, so it has no result when the slashings alone exceed the cap.
  The library fails there with `.arith (.underflow ..)`, and `computeBlockAttestations_eq_error_of_lt` (`Proofs/HonestBlockAttestations`) states it.
  The count is compared as a natural number; only the subtrahend that the error reports is reduced to 64 bits.
- **Statements that change, old → new** (`c` is `slashingSignatureCount attesterSlashings`, `cap` is `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`):
  - `CollectedGroups` takes `attesterSlashings`, and its signature clause is `(groups.map (·.2.length)).sum ≤ cap` → `(groups.map (·.2.length)).sum + c ≤ cap`.
    The sum form is the count that the block check reads, and each reader that needs `≤ cap` still has it.
  - `collectBody`, `collectBody_ok`, `collectBody_exists_ok`, `CollectInv` and its lemmas, `collect_loop`, `collected_group_members` and the private `collectedGroup_of_inv` take `signatureBudget : Nat` where they read `cap`.
  - `computeBlockAttestations_eq`: the loop then the emission → an underflow error when `cap < c`, else the loop at budget `cap - c` then the emission.
  - `computeBlockAttestations_ok`: no `attesterSlashings` and no premise on them, with `committeesFit` over the loop at `cap` → `attesterSlashings`, the new premise `slashingsFit : c ≤ cap`, and `committeesFit` over the loop at `cap - c`.
    `computeBlockAttestations_ok_of_processBlock` discharges only `slashingsFit`, for the slashings of a block that a state accepts; it keeps `reads`, `sameData`, `budget` and `committeesFit`.
  - `computeBlockAttestations_covers`: `signatures : (demandPairs … pre).length ≤ cap` → `(demandPairs … pre).length + c ≤ cap`.
    `computeBlockAttestations_groups` takes the slashings and keeps its premises.
  - `CollectedGroups.signers_le` and `computeBlockAttestations_caps`: the set bits `≤ cap` → the set bits `+ c ≤ cap`.
  - `CollectedGroups.counts` and `CollectedGroups.length_le` take the slashings of the `CollectedGroups` they read; their conclusions keep their text.
  - `computeBlockAttestations_covers_timely` and `computeBlockAttestations_covers_timely_or_collision`: the covered prefix holds `min cap …` → `min (cap - c) …` eligible pairs.
  - `foldlM_processAttestation_collected` (`HonestAttestationList`) reads `CollectedGroups` for any slashings.
    `processBlock_honestBlock_collected` (`HonestBlock`) and `processBlock_honestBlock_gathersTimely` (`HonestBlockAttestationOrder`) read it, and the collector, at no slashing: `HonestBlock` carries none.
    Their other premises and their conclusions keep their text.
- **The slashing premise of `computeBlockAttestations_ok` stays `slashingsFit : c ≤ cap`, and processing now discharges it.**
  Ruling r1193 accepted it as the slashings' share of block validity at `fcf6be687`, where `process_operations` bounded the slashings' signatures only through the shared total of 1,024.
  Spec layer `55b1cd6c3` (ruling r1302) adds `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK` = 128 (64 on minimal), and `process_operations` asserts `has_valid_signature_counts`: the total within 1,024 and the slashings' share within 128 ([beacon-chain.md:1541–1551](https://github.com/ethlabs-org/consensus-specs/blob/55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495/specs/_features/pq/beacon-chain.md#L1541-L1551), [:2400](https://github.com/ethlabs-org/consensus-specs/blob/55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495/specs/_features/pq/beacon-chain.md#L2400)).
  For the slashings of a block that a state accepts, `computeBlockAttestations_ok_of_processBlock` derives the premise from that assert and takes no slashing premise: the bound is proved, not assumed.
  `_ok` keeps the tight premise `c ≤ cap`: without it the theorem is false, by `computeBlockAttestations_eq_error_of_lt`, and for `128 < c ≤ 1,024` the collector still succeeds, so a premise of `c ≤ 128` would be a weakening of `_ok`.
- **The 128 bound is proved, not assumed:** `slashingSignatureCount_le_of_processBlock` (`Proofs/HonestBlockAttestationCap`) shows that from PQ every block that a state accepts has `c ≤ MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK`, its total within `cap`, and at most `MAX_ATTESTER_SLASHINGS_PQ` slashings.
  It reads the `hasValidSignatureCounts` check of `processOperationsGloas` through `OperationsGloasRun.signaturesBounded`, and the list bound from the type of `AttesterSlashings`, with no other premise.
  `slashingSignatureCount_le_min_of_processBlock` gives `c ≤ min MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK cap` for those slashings, and `computeBlockAttestations_ok_of_processBlock` is `computeBlockAttestations_ok` on the slashings of a PQ block that a state accepts, without `slashingsFit`.
  `getAttesterSlashingSignatureCount_eq` equates the block's count with `slashingSignatureCount` of its list.
- **Why an honest proposer meets the premise, at `55b1cd6c3`:** the guide keeps only the shared indices of a slashing, splits them into slashings of at most `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK // 2` = 64 indices, and includes at most `MAX_ATTESTER_SLASHINGS_PQ` slashings with at most `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK` signatures in all ([validator.md:446–459](https://github.com/ethlabs-org/consensus-specs/blob/55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495/specs/_features/pq/validator.md#L446-L459)).
  The list limit is `MAX_ATTESTER_SLASHINGS_PQ` = 64 (32 on minimal), not Electra's 1: `AttesterSlashings` takes `LIMIT = MAX_ATTESTER_SLASHINGS_PQ` at PQ ([beacon-chain.md:594–606](https://github.com/ethlabs-org/consensus-specs/blob/55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495/specs/_features/pq/beacon-chain.md#L594-L606)), and the library reads it in `parameters preset fork` (`Consensus/Preset.lean`, `MAX_ATTESTER_SLASHINGS` from `.pq`).
  So the argument rests on the 128-signature limit, not on a single slashing of at most `cap // 2` indices.
  It is prose for the guide; for the slashings of any accepted block it is the theorem above.
- **The attestation floor:** the budget that `computeBlockAttestations` gives its loop is `cap - c`, as before.
  `attestationBudget_floor_of_processBlock` shows `cap - MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK ≤ cap - c` for the slashings of every PQ block that a state accepts, with no premise on the slashings.
  - Mainnet, `attestationBudget_floor_mainnet`: `1,024 - 128 = 896 ≤ cap - c`, and two slots of the attesting set need `2 × (CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH = 2 × 8,192 / 32 = 512 ≤ 896`, so they fit beside any slashings that the block carries.
  - Minimal, `attestationBudget_floor_minimal`: `128 - 64 = 64 ≤ cap - c`.
    The two-slot statement does not hold there: `minimal_attestationFloor_lt_twoSlots` checks `64 < 2 × 8,192 / 8 = 2,048`, and that even the whole cap of 128 is below one slot, `8,192 / 8 = 1,024`.
    Measured against the baseline, this adds nothing: at `fcf6be687` the minimal cap of 128 was already below one slot of its configured attesting set, since the minimal preset lowers the cap for tests and keeps the mainnet `CORE_SIZE` and `ORBIT_SIZE`.
    The spec's note that the cap must exceed the slashing limit by two slots ([beacon-chain.md:500–504](https://github.com/ethlabs-org/consensus-specs/blob/55b1cd6c34f451bc3dd67c121ceb1e6bb2e34495/specs/_features/pq/beacon-chain.md#L500-L504)) holds on mainnet only; it is a statement about the mainnet values, and the library states it for them alone.
- **Merge of `55b1cd6c3`:** `getAttestationSignatureCount` now adds `getAttesterSlashingSignatureCount`, so `CollectedGroups.signatureCount_le` is re-proved through `getAttesterSlashingSignatureCount_eq`; its statement is unchanged.
- **Additions:** `CollectedGroups.signatureCount_le` (`Proofs/HonestBlockAttestationCap`): a body with the emitted groups and the slashings they were collected for has `getAttestationSignatureCount body ≤ cap`.
  `slashingSignatureCount_le_of_computeBlockAttestations`: a successful run has `c ≤ cap`.
- **Readers:** `exists_honestBlock_gathersVotesPq` (`LivenessBlock`) keeps its statement; its proof passes no slashing, so `slashingsFit` is `0 ≤ cap` there.
  `processAttestation_collectedGroup` and `CollectedGroup.reads` keep `few : members.length ≤ cap`, which the budget still gives.
- **Control:** the known answers `minimal/pq/validator/block_attestations`, run by `lake exe known-answers` as `pq-block-attestations`.
  The specification at `55b1cd6c3` wrote all eleven; `compute_block_attestations` and its unit tests are unchanged since `fcf6be687`, and the ten cases first written there come out with the same bytes.
  Seven are the calls of the specification's own unit tests, and four are scenarios that EthLib wrote; the executable specification gave every expected result.
  On the minimal preset the cap is 128 and the slashing limit 64.
  - `leave_room_for_attester_slashing_0`: one slashing of 2 signatures and 1,024 includable single attestations give attestations of 126 signatures.
  - `slashing_of_three_indices_0`: one slashing of three shared indices carries 6 signatures and leaves 122.
  - `slashings_at_the_slashing_limit_0`: two slashings of 16 shared indices each carry 64 signatures, the slashing limit; the attestations hold the other 64, the floor on minimal, and the block passes the state transition.
  - `slashings_at_the_limit_0`: one slashing of 128 signatures leaves no attestation.
  - `slashings_over_the_limit_0`: one slashing of 129 signatures makes the specification raise, and the collector must fail with the underflow.
  The last two carry more than the slashing limit, so no block holds their slashings; they pin only the collector's subtraction.
- **Wrong collectors that the control rejects** (each built in place of the collector and run on the eleven cases):
  - one that ignores the slashings disagrees on the five cases with slashings;
  - one that counts 2 signatures for each slashing, not one for each index, disagrees on the four cases whose slashings carry more than 2;
  - one that stops the budget at 0 where the specification raises disagrees on `slashings_over_the_limit_0`;
  - one that already fails when the slashings equal the cap disagrees on `slashings_at_the_limit_0`;
  - one that counts only the first slashing disagrees on `slashings_at_the_slashing_limit_0`, the one case with two;
  - one that reserves the slashing limit whatever the slashings carry disagrees on seven cases, `leave_room_for_attester_slashing_0` among them;
  - one that raises when the slashings exceed the slashing limit disagrees on `slashings_at_the_limit_0`, where the collector returns no attestation.
- **Review:** the cross-family review is pending.

## The column builder bounds its rows from Gloas

- `getDataColumnSidecars_exists_ok` and `getDataColumnSidecars_exists_ok_of_computed` take `within`: from Gloas and with `NUMBER_OF_COLUMNS ≠ 0`, at most `MAX_BLOB_COMMITMENTS_PER_BLOCK` rows (or blobs), the limit of a column ([gloas/p2p-interface.md:84–101](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/p2p-interface.md#L84-L101)).
- With no column the builder returns no sidecar (`Column.lean:332–352`), so the premise does not ask for the bound there (8a4e, r487).
- Reason: [43baf66f3](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md) (upstream #5642) gives the cells and proofs of a column that limit at every fork, so `getDataColumnSidecars` throws past it from Gloas (`DataAvailability/Column.lean:361`); before Gloas the bound follows from the commitment count.
- Control: `review/pq-unit3-column-limit/ColumnLimitControl.lean`, kernel-checked: at Gloas with a limit of one, two full rows fail and one row builds; with no column two empty rows build.
- Form accepted by the integrator; no outside readers.

## The base reward of a block reads the curve

- **Declarations:** `blockPerIncrement`, `blockRewardCap` and the theorems of `Proofs/Transition/Totality/SupplyBlock` that read them; `FlagsWithinActive` and its theorems in `Totality/FlagWeight` and `Totality/FlagsActive`; `processBlock_supplyPotential_le` and `processBlock_exits`.
  New: `getBaseRewardTotal_congr` in `Totality/Reserve`, and `getTotalReserveBalance_processBlock`, `getTotalReserveBalance_attestationsStart` and `getBaseRewardTotal_eq_of_totals` in `Proofs/Transition/ReserveKept`.
- **Before:** `blockPerIncrement preset state` read the base reward per increment at `getTotalActiveBalance state`.
  From PQ the attestations read it at the curve total, which bounded the reward from above only.
- **After:** `blockPerIncrement preset config state` reads it at `getBaseRewardTotal config state`, zero before Altair and on a read error.
  Before PQ it is the same value, errors included, by `getBaseRewardTotal_of_lt_pq`.
  A block keeps the curve total: the active total as before, and from PQ the reserve total through ReserveKept.
- **Reason:** the executed PQ attestation reward reads `getBaseRewardTotal`, the active plus the reserve total.
  At PQ a replaced signer past its handover is plain-active but outside `getTotalActiveBalance`, so `activeBalanceAt_le_total` is false as stated.
  The departures bound reads the same total: `activeBalanceAt state e ≤ getBaseRewardTotal` at every fork.
- **Callers:** `Departures`, `ChainHolds` and `ChainBlock` pass the configuration with lane E's change to `activeBalanceAt_le_total`.
- **Checks:** on the unit-2 base `94d530569`, `lake build --wfail` passes for ReserveKept, Totality/Reserve, SupplyBlock, FlagWeight, FlagsActive, PotentialBlock and ExitsBlock.

## The reward reads read the attester records

- **Declarations:** `rewardReads_congr` in `Proofs/Transition/Totality/Supply`.
- **Before:** two states with one registry, slot and pair of flag lists read the same total active balance, totals and participating indices.
- **After:** it also takes `records : ∀ pq : .pq ≤ fork, other.attesterRecords pq = state.attesterRecords pq`.
- **Reason:** from PQ the active set is the attesting set, which reads the records.
  Kernel-checked control: with one registry and epoch, a record for the one active validator gives a total active balance of 32 ETH, and no record gives the floor of 1 ETH.
- **Callers:** `Supply:425` passes the records of the states after justification and the inactivity updates, which keep them; `SupplyBeforeAltair:646` is before Altair, where the premise is vacuous.

## The retired fact of a cap step needs a positive delay at PQ

- **Declarations:** the `retired` field of `CapStep` in `Proofs/Transition/ValidatorStep`, `Run.retired_validator` and `processBlock_retired_validator` in `Proofs/Transition/RetiredValidator`, `Run.newly_slashed_initial_exited_unwithdrawable` in `Proofs/Transition/SlashedExit`, and `newly_slashed_unwithdrawable` in `Proofs/ForkChoice/FastConfirmation/PinDriftBound/ExitCharges`.
- **Before:** an unslashed validator whose exit and withdrawable epochs have passed keeps both epochs and its slashed flag, with no premise.
- **After:** each takes `delay : .pq ≤ fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat`, for the fork the step or run reaches.
- **Reason:** from PQ `exitUnseatedEntrants` sets the exit of an entrant with no exit to the current epoch and its withdrawable epoch to that plus the delay, outside the exit queue.
  At epoch `2^64 - 1` with no delay, the entrant keeps an exit of `FAR_FUTURE_EPOCH`, at most the current epoch, but its withdrawable epoch moves from 0 to `FAR_FUTURE_EPOCH`.
  Kernel-checked control: a preset with one slot per epoch, a configuration with no delay, slot `2^64 - 1`, and one unslashed entrant with eligibility and withdrawable epoch 0; the step succeeds and writes that withdrawable epoch.
  With the mainnet delay the same state fails, as the withdrawable epoch overflows.
- **Callers:** the PQ seat updates in `ValidatorStep` pass the guard only at PQ; `Apriori/Penalties` passes it from its guard or before Gloas, `Apriori/Ceiling` before Gloas, and the PinDriftBound callers from `Setting.delay`.
- **On the ring, two kinds of statement (r821):**
  - The retired-equality statements, `CapStep.retired` along `CapStep.run` and `Run.retired_validator`, keep both epochs exactly. Across the PQ merge they also take the guarded `registered` premise on their start: the merge sets a registered source's exit and withdrawable epochs to the upgrade epoch.
  - The flag-only reader `Run.newly_slashed_initial_exited_unwithdrawable` takes no registration premise. It reads `CapStep.run_retired_unslashed`, which carries "unslashed, and both epochs at most the current epoch" along any run: the merge keeps the slashing flag, and the upgrade epoch is the current one.

## The capped sweep reads the PQ cap

- **Declarations:** `getValidatorsSweepWithdrawals_loop_capped`, `getExpectedWithdrawals_capped` and `processWithdrawals_capped` in `Proofs/Transition/BalanceCappedWithdrawals`.
- **Before:** a validator that may not yet withdraw keeps `min balance (sweepMaxEffectiveBalance preset fork validator)`.
- **After:** it keeps `min balance cap` for any `cap` with `below : cap ≤ sweepMaxEffectiveBalance preset fork validator` and `frozen`: from PQ, if the validator is active and has no seat, `cap ≤ validator.effectiveBalance`.
- **Reason:** from PQ the sweep pays an active validator without a seat the excess above its effective balance, not above its largest one.
  Kernel-checked control: on mainnet at PQ, one active compounding validator without a seat, with 32 ETH effective and a 40 ETH balance, gets one sweep withdrawal of 8 ETH, though `sweepMaxEffectiveBalance` is 2048 ETH.
  So its balance falls to 32 ETH, below the 40 ETH that the old statement keeps; a control that expects 7.999999999 ETH fails.
- **Callers:** `ValidatorStep:623` and `ValidatorStep:1386` pass the largest cap, with `frozen` vacuous because the validator is not active; `BalanceCappedBlock:859` passes `voterCap`, which from PQ is at most the effective balance, and drops the former `mono` step.

## The epoch of a bounded run at PQ

- **Declarations:** `processEpoch_exists_ok_of_run` in `Proofs/Transition/Totality/RunStep`, and the new `Config.PqQuotientsFit` with `Config.pqQuotientsFit_mainnet` in `Proofs/Transition/Totality/Bound`.
- **Before:** the theorem read `processEpoch_total_of_electra` at every fork from Electra.
- **After:** before PQ it passes `beforePq` to `processEpoch_total_of_electra`.
  From PQ it reads `processEpoch_total_of_pq` and takes `quotients : config.PqQuotientsFit`, `reserveFree` and `consolidationRoom`.
  The cursor headroom follows from `consolidationRoom` and the exit room of the run.
- **Temporary, superseded (r841):** `reserveFree : .pq ≤ fork → preset.reserveIssuanceAt config state = 0` is false whenever the reserve earns. The ring retires the reserve; [the PQ run supply bound](#the-pq-run-supply-bound-is-open) replaces it.
  It stands in for the reserve charge of the run, and goes when lane B's run charge lands.
- **Callers:** `ChainHolds:1109` passes the same `reserveFree` and `consolidationRoom` as at `:825`, and the quotients of its configuration.
- **Checks:** `lake build --wfail` of `RunStep` passes on the unit-2 base with its real imports.

## The PQ run supply bound is open

- **Declarations:** `RunBounded.of_processEpoch` (`Proofs/Transition/Totality/RunBounds`), and `AttestingSetHeld.of_processEpoch` (`Proofs/Transition/ActiveTotal`, new).
- **Before:** it took `reserveFree : .pq ≤ fork → preset.reserveIssuanceAt config state = 0`, `capped`, `consolidationRoom` and `signers : SignersWithinActive state`.
- **After (r839–r841; historical, superseded by r972 §2 below):**
  - `reserveFree` goes, since the ring retires the reserve and `reserveIssuanceAt`.
  - **Open assumption, `pqSupply`:** from PQ, `balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget`. Before PQ, `processEpoch_supply_le_of_signers` proves it.
  - `signers` becomes `fork < .pq → SignersWithinActive state`: only the pre-PQ supply step reads it.
  - `inRange : AttestingSetsInRange state` is new; a run gives it from genesis (`Run.attestingSetsInRange`).
  - The attesting set of the current epoch is held by `AttestingSetHeld.of_processEpoch`: the slashings read the total active balance, which reads it, and the stages before keep the slot and the sets. It is not a premise.
  - `capped` and `consolidationRoom` go as proved: `processEpoch_consolidation_eq` shows that no epoch moves the consolidation queue end or balance, at every fork.
- **The supply half is proved on chains, with the orbit as its own term (R1, r972 §2, r979; cross-family review pending (r890)).**
  - `BlockStep.epochOrbit` is new: the rise of the supply in each PQ epoch from the orbit rewards the epoch pays. A chain's per-epoch supply and potential terms count `rewards + epochOrbit`; the block caps `448 · rewards` and `Covers.rewards` still read `rewards` alone. Pre-PQ steps set it to 0.
  - `pqSupply` and `pqRewards` read `epochIssuanceBeforeAltair budget + extra`. `RunBounded.of_processEpoch` takes `extra` and concludes at the start with its supply raised by `extra`.
  - `processEpoch_supply_le_pq` (ChainHolds, new) proves the supply half at PQ: the epoch raises the supply by at most `epochIssuanceBeforeAltair budget + min (orbitIssuance count bound) (orbitIssuanceRoot preset scale budget)`. It combines `processEpoch_supply_le` and `processEpoch_supply_le_root`, with the reads from the ring and the signers' bound.
  - `PqEpochSupplyOpenAt config checks budget extra` now asks `PqEpochSupplyInputs` in place of the supply bound: the signers, the head fits and `fits : min … ≤ extra`, and nothing else.
  - The potential half is proved too: `measure_le_of_head_pq` bounds any measure that the deltas raise and that reads the supply, over the first three stages, by the issuance plus the smaller orbit bound. `processEpoch_supply_le_pq` applies it to the supply (with `supply_le_of_tail`, now public), and `sharedPotential_le_of_head_pq` to the potential read at the next epoch.
  - `PqEpochSupplyInputs.head` asks only what the supply proof reads: `OrbitHeadFit` and, for the previous set, `C ≤ scale · K` (9762).
  - One source per input: `PqEpochOpen` keeps its full `signers` and `head` and gains `fits : min … ≤ step.epochOrbit`; `PqEpochOpen.supplyInputs` projects the supply inputs from them. `PqEpochsOpen` and `ChainHolds.advanceSlotAcross_exists_ok` ask `PqEpochOpenAt` alone, and `PqEpochOpenAt.supplyOpen` builds `PqEpochSupplyOpenAt` from it. `ChainReaches` blocks still ask `PqEpochSupplyOpen`, since no `PqEpochOpen` is at hand there.
  - `ChainReaches` gains the `epochOrbit` parameter, and `of_chainReaches` takes `epochOrbitLe : epochOrbit ≤ step.epochOrbit`.
- **A checked arithmetic obstruction for the open PQ run supply bound (task [#124](https://github.com/ethlabs-org/pq-orbit-swarm/issues/124); cross-family review pending).**
  `PqEpochSupplyOpenAt.counterexample_mainnet` (new, ChainHolds) takes three numerical bounds — a previous set of 20,971,520 candidates at the registry load of `RunStart.mainnet` with the `pqMainnet` step's load allowance, a base reward of `64 · 10^6` Gwei for a validator that holds the whole active stake of 10^12 Gwei, and 10,240 seats over the `min 2048` orbit — leaves `slack` unbounded, and checks that every witness with at least those bounds fails the arithmetic of `PqIssuanceFits`: the count form reaches 1,174,405,120,000,000 Gwei and the root form 217,692,196,700,160 Gwei, both past the epoch's allowance of `24,296,004,096 + 10,891,518,894,144` Gwei, and both only grow with each witness.
  The check runs on the numbers alone: it shows neither a state that satisfies the facts of a chain, nor that the bounds are attained or reachable from genesis.
  Derivability of `PqEpochSupplyOpenAt` from all chain-shape facts, and reachability, stay open; the scenario floors (r981, r1025a) remain the route that supplies the input.
- **Still open:** the head fits and the `fits` input of `PqEpochSupplyInputs`; `RunBounded.of_processEpoch` and `processEpoch_supplyPotential_le` keep `pqSupply`/`pqRewards` as premises, which chains discharge. Retiring the reserve does not prove that the orbit adds nothing; the epoch orbit term now carries it.
  The arithmetic obstruction of task [#124](https://github.com/ethlabs-org/pq-orbit-swarm/issues/124) above closes the `fits` input neither way.
  No reached counterexample is claimed.
- **Readers:** RunStep, ChainHolds, Run, ChainRun, ChainBlock and DirectSafety/Includable, where `ReserveFree` becomes `PqEpochSupplyOpen` (R1, r839). Run and ChainRun read neither, since their advances end each epoch before PQ.

## The upward band of hysteresis fails at PQ, and a per-validator band replaces it

**Superseded:** see [Effective-balance hysteresis at every fork](#effective-balance-hysteresis-at-every-fork).
This section records the earlier seat-based frozen cap and its controls, not the ring's current update cap or theorem statements.

- **Declarations:** in `Proofs/Transition/EffectiveKept`:
  - new `updateHysteresisAt_of_advanceSlot_of_exit`, `updateHysteresisAt_of_processSlots_of_exit` and `updateHysteresisAt_of_advanceSlotAcross_of_pq`;
  - new `Hysteresis.updateHysteresisAt`, the bridge from the old premise before PQ;
  - `updateHysteresisAt_of_advanceSlot` and `updateHysteresisAt_of_processSlots` keep their statements and follow from the `_of_exit` forms.
- **Before:** the boundary state of an epoch satisfied `Hysteresis`, whose `up` arm reads the largest effective balance as the cap.
- **After:** from PQ the boundary state satisfies `UpdateHysteresisAt` at every validator whose exit epoch is not the new epoch.
  That band reads the cap of the effective-balance update, which freezes an active validator without a seat at its effective balance.
- **Reason:** the `up` arm of `Hysteresis` is false at PQ.
  The update freezes a reserve validator's effective balance while its balance can grow, by a top-up or by reserve rewards.
- **Evidence:** control `review/pq-unit3-quorum-drift/HysteresisControl.lean` at `f6d3b5549`, kernel-checked on one constructed minimal PQ state that is not a run from genesis.
  - `hysteresis_up_fails`: a compounding reserve validator with a 32 ETH effective balance and a 132 ETH balance breaks the `up` arm.
  - `updateHysteresisAt_holds`: the band at the update cap holds there, because the cap is frozen.
  - `updateHysteresisAt_fails_at_exit`: with exit epoch at the current epoch the validator is inactive, its cap is the largest, and the band at the update cap fails.
    So the boundary lemmas leave out a validator that exits at the new epoch.
- **Why the split is by exit epoch:** between the update and the next slot the records and `hasSeat`'s record test do not change.
  So a frozen cap unfreezes only through an exit at exactly the new epoch.
  `OutsideReserve` at either end does not exclude that validator.
  At the new epoch it is inactive, and a replaced attester exiting at the new epoch is not in the reserve at the old one.
  Such a validator is active at no later epoch, so `effectiveRise_le` never reads its band.
- **Scope:** these lemmas cover slot steps that start and end at PQ.
  Until the upgrade slot (`middle.fork < .pq ≤ last.fork`) has its own form, the QuorumDrift PQ forms start at the first PQ epoch boundary.

## Within a PQ epoch a balance stays within the band plus the block credits

- **Declarations:** new in `Proofs/Transition/HysteresisBand`:
  - `Step.blockGain`, `Run.blockGain`, `Run.proposedCount`, `slashedEffectiveSum` and `whistleblowerShare`;
  - `Run.balance_le_band_of_epochStart`, `Run.blockGain_le_of_blockBound`, `Run.blockGain_le_creditBound` and `Run.balance_le_band_creditBound`.
- **Statement:** a run from genesis that stays in the epoch of its first state `e`, from PQ, at a validator below its update cap at `e` and with `UpdateHysteresisAt` there.
  At each later state its effective balance is unchanged, and its balance is at most the effective balance, plus `upwardBand`, plus `creditBound .pq budget leavers + uplift` for each block it proposes (`_of_fit`: `max 1 scale * creditBound .pq budget leavers`), plus `whistleblowerShare` of the last state.
- **Premises at each block step of the run (`run.Contains`):** the base reward total `T'` at the state before the block reads and lies between one increment and `budget`.
  The increments of the validators whose flags the block changes, times the increment, are at most `2 T' + leavers`, and the block's `orbitUpliftCredit` is at most `uplift` (`_of_fit`: both recent attesting sets meet `OrbitScaleFitAt` for `scale`) (`processBlock_balance_le_creditBound`, `Transition/BlockCreditBound`).
  `setterIncrements` counts a validator twice when the block changes its flags in both recent epochs.
  The premises bind only the steps of the given run, not other runs from `e` or blocks outside a signed step.
  There is no bound on the global total `T` and no `ExitsOrdered` premise; `BalancesMatch` comes from genesis.
- **Reason:** from PQ a block raises a balance only in these writes of spec dd4341ea7.
  - `process_attestation` pays the proposer of the slot (gloas/beacon-chain.md:2474).
  - `slash_validator` pays the proposer and the whistleblower, which is the proposer unless one is given (gloas/beacon-chain.md:1570–1576); no slashing operation of a block gives one.
  - PQ `process_block` runs no sync aggregate (_features/pq/beacon-chain.md:2007–2025).
  The per-block whistleblower shares add up to at most one share of the slashed effective balances at the last state: a block keeps the effective balances and the previously set slashed flags, and a slot step within the epoch keeps the registry.
- **Open:** `leavers` is a premise until the run corollary of `covered` lands; the mainnet figure per booking follows from it.

## The pending consolidations raise only reserve effective balances

- **Declarations:** in `Proofs/Transition/EffectiveKept`:
  - `ReserveRaised`, `effectiveKept_epochBeforePayments`, `balanceDrift_epoch`;
  - `balanceDrift_slot_upper`, `Run.effective_origin`, `Run.effectiveAt_eq_of_balanceBand`;
  - `Run.effectiveAt_ge_of_noEscape`, `effective_gain_from_balance`, `joining_growth_from_admission`;
  - `updateHysteresisAt_of_advanceSlot` and `updateHysteresisAt_of_processSlots`.
- **Before:** an epoch kept every existing effective balance until its update.
- **After:** it keeps them until the pending consolidations.
  From there to the update, `ReserveRaised` gives `min old cap ≤ new` at each position, where `cap` is the largest effective balance of the validator.
  A validator outside the reserve at the input of the pending consolidations keeps its value.
  Each run-level theorem takes `Invariant` of its first state and gains the disjunct `Run.ReserveOn`: the validator is in the reserve at some state of the run.
  Each has an `_of_lt` corollary with the old statement and no `Invariant`, for runs that end before PQ.
  The two `updateHysteresisAt` theorems took `fork < .pq` in this historical version.
  Superseded: see [Effective-balance hysteresis at every fork](#effective-balance-hysteresis-at-every-fork).
- **Reason:** from PQ, `increase_frozen_effective_balance` (spec dd4341ea7) raises a reserve target of a consolidation.
- **Evidence:**
  - Stage control `FrozenDriftControl`, kernel-checked on a constructed minimal PQ state that is not a run from genesis.
    One pending-consolidations pass and one update take a reserve target from 32 to 33 ETH effective while its balance goes from 31.9 to 32.9 ETH.
    The raise credits exactly the 1 ETH that the target gained.
    It refutes the old upper bounds of a stage, not the gain bound or the joining bound of a run.
  - Stage example for the hysteresis theorems, not a replayed slot and not kernel-checked.
    A reserve validator with compounding credentials and exit epoch `e + 1` is frozen at 32 ETH with a 42 ETH balance at the update of epoch `e`.
    At `e + 1` its cap is its compounding maximum, and 42 ETH exceeds 32 + 1.25 ETH.
  - Hypothesis, with no slot, admission or penalty witness: a debit and a raise in the same epoch break the gain bound and the escape bound.
    The rewards stage or the slashings stage would debit a reserve target before the pending consolidations raise it.
    For example, 32 ETH effective with a 31.9 ETH balance, a 1 ETH penalty and then 1 ETH moved in would give a 33 ETH raise and an update to 31 ETH.
    A control needs those stages, which read totals over a nonempty active list, and such totals do not reduce in the kernel.
- **Lower bounds kept:** `Run.effectiveAt_ge_of_balanceFloor` and `effective_loss_from_floor` keep their statements, since `min old cap ≤ new`.
- **Cap of the raise (r545):** `ReserveRaised` reads the cap as `withdrawalMaxEffectiveBalance preset f w`, not `getMaxEffectiveBalance preset w`.
  The frozen raise ends at `get_max_effective_balance(validator)` ([b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504af/specs/_features/pq/beacon-chain.md), `_features/pq/beacon-chain.md`:1715–1718), which from PQ reads the stored maximum of a compounding validator (:960–972).
  That maximum can be below 2048 ETH, so a target above it is lowered to it, and the bound at the Electra cap fails.
  From Electra to PQ the two caps are equal.
- **Floor against the smallest cap (r581):** `Run.effectiveAt_ge_of_balanceFloor` no longer takes a cap premise and concludes `reference ≤ effectiveAt y i ∨ ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i`.
  That is, the effective balance stays at least the smaller of the reference and the smallest cap on the balance path; `Run.effectiveAt_ge_min_capAt` states it as that minimum.
  `effective_loss_from_floor` gains the same disjunct and drops its genesis run.
  `Run.effectiveAt_ge_of_noEscape` drops its cap premise and gains the disjunct `∃ p ∈ tail.balancePath, capAt p i < effectiveAt x i`, a cap on the path below the value at `x`.
  The old statements stay as `Run.effectiveAt_ge_of_balanceFloor_of_lt_pq`, `effective_loss_from_floor_of_lt_pq` and `Run.effectiveAt_ge_of_noEscape_of_lt`, for runs that end before PQ, where no cap on the path falls below the cap at the start (`Run.capAt_balancePath_of_lt_pq`).
  Lemma-level obstruction: an update caps the effective balance at the stored maximum, which can be below the reference in a constructed state.
  It is argued reachable through non-normalized 0x02 credential bytes, the same mechanism as the effective balance above its cap: before PQ a deposit may carry any bytes 1 and 2, Heze reads only byte 0, the PQ upgrade keeps them except for consolidation targets above 2048 ETH (`_features/pq/fork.md`:188–197), and from PQ `get_max_effective_balance` reads them (`_features/pq/beacon-chain.md`:960–972).
  pq-cl's cap-floor candidate 671d9d0e1, which reads a stored cap below 2048 ETH as 2048 ETH, closes it if adopted.
  Control: `review/pq-unit3-receiver/FloorCapControl.lean` on `work/fradamt/pq-unit3-target-exit-control` at f8471421a (`floor_breaks`: 64 ETH against a 100 ETH reference with a 102 ETH balance).
  It runs the update and the switch directly on an arbitrary state whose stored maximum of 64 ETH is already below the reference, so it fails the old starting-cap premise and is not a run.
  In the same state, a cap read only at the last state does not bound the effective balance either: `cap_rises_after` raises the stored maximum to 8192 ETH after the update, and the effective balance stays at 64 ETH.
  FirstDrop and IntervalBounds read the `_of_lt_pq` forms (r604, temporary cut for the gate): `effective_loss_le_of_floor` and `effective_loss_le_of_unslashed_traces` in `Apriori/Contracts/FirstDrop` take `early : y.fork < .pq`, and their readers in FirstDrop, Cohorts and Penalties pass it from their Glamsterdam bound.
  The path-min restatement of the two FirstDrop theorems at every fork follows after the gate.
- **Seat pass (r540):** `balanceDrift_epoch_cut` is public, and also gives the traces to the input of the update and from its output.
  Between the pending consolidations and the update it reads the seat pass, which keeps each effective balance, each credential and the balances.
- **Callers:** not ported, and no reader is claimed green.
  FirstDrop, Whistleblower, Baseline and BalanceBounds are to move to `_of_lt`, and Keys:381 and Keys:472 to the new forms.
  Ceiling and IntervalBounds go to b306.

## The Apriori ledger reads the attesting set

- **Declarations:** in `Proofs/DirectSafety/Apriori`:
  - `initial_active_sum_le`, `initial_active_slack_le` and `initial_unslashed_debit_le` in `Contracts/Ledger`;
  - `NewCohortCuts.slack_penalty_bounds` in `Contracts/Cohorts`;
  - `initialOwnership_exists` and `initialOwnership_endpointCover` in `Reserved/Operations`, and `reservedFrame_initial` in `Common`;
  - `producer_le_cohort` in `Penalties`.
- **Before:** a carrier of keys active at `x` fits the sum over the active indices of `x`, with no premise on records.
- **After:** each takes the guarded `atPq : .pq ≤ x.fork → …`: from PQ each carried key attests, `isAttestingAtFork x.state (UInt64.ofNat i) v (getCurrentEpoch x.state) = true`.
  For `initialOwnership_exists` and `reservedFrame_initial` the guard covers every key active at `x` in the current or previous epoch: it attests at that epoch.
  `initialOwnership_endpointCover` reads only the current epoch, so its guard covers every key active at `x` in the current epoch.
  The initial ownership reads a supported key of the previous epoch through the previous active indices.
  `producer_le_cohort` also takes `records : x.state.AttesterRecordsUnique`, which is vacuous before PQ.
  The three Ledger theorems and `slack_penalty_bounds` need no `records`: a sum over the distinct active indices is at most the sum over the list.
- **Reason:** from PQ the active indices read the attester records, so their membership is attesting and their order needs unique records.
  A reserve validator is active by its epochs but does not attest, so it is in the carrier but not in the indices.
  This is read from the definitions; there is no kernel-checked control.
- **Callers:** every caller is before Gloas and passes `absurd` for `atPq`.
  These are `Contracts/Cohorts` `source_resource_budgets`, `Penalties` `anchor_floor_core`, `Producers:430` and `:494`, and `SlotReplay:962`.
  The callers of `producer_le_cohort` are `Common:641` and `Penalties:713`, which pass `records` before PQ by `attesterRecordsUnique_of_lt`, and `Penalties:1700`, which forwards it.

## Retained funding needs a pending activation to exit later

- **Declarations:** in `Proofs/DirectSafety/Apriori/Contracts/Producers`: `retainedFundingPotential`, and the `support` premises of `retainedFundingPotential_eligible_le` and `retainedFundingPotential_change`.
- **Before:** a key counts as retained when `getCurrentEpoch s < v.activationEpoch`.
- **After:** a pending activation counts only with a future exit, `getCurrentEpoch s < v.activationEpoch ∧ getCurrentEpoch s < v.exitEpoch`.
  So the support premises are stronger: they must show the exit is still ahead.
- **Reason:** from PQ the upgrade can exit a key that never activated, so a pending activation alone no longer keeps its funding.
- **Callers:** the `Producers` funding proofs, which read the support from the registry lifecycle.

## A departure charge needs a run that does not cross into PQ

- **Declarations:** `Stop.charge_cutoff` and `Stop.inactive_charge_cutoff` in `Proofs/DirectSafety/Apriori/Contracts/Ledger`.
- **Before:** the charged exit epoch of a stop is the exit epoch of its validator at the end of the run.
- **After:** each takes `noCrossing : y.fork < .pq ∨ .pq ≤ x.fork`.
  A run that stays before PQ keeps each assigned exit by `Run.registryLifecycle`, and a run inside PQ by `Run.registryLifecycle_of_pq`.
- **Reason:** the upgrade to PQ lowers an assigned exit after the fork epoch to the fork epoch (`upgradePqValidator`).
  For a charge at an exit `E` with `PQ_FORK_EPOCH < E` and cutoff `PQ_FORK_EPOCH`, the endpoint is within the cutoff but the charge is not.
  This is read from the definitions; there is no kernel-checked control.
- **Callers:** `Penalties:1805`, `Contracts/Cohorts:1596` and `Assembly:243` pass the left disjunct before Gloas.

## The epoch prefix keeps the exit delays up to an unqueued PQ exit

- **Declaration:** `deposit_prefix_facts` in `Proofs/DirectSafety/Apriori/Reserved/Operations`.
- **Before:** the `delay` premise and the last conclusion read `exitEpoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≤ withdrawableEpoch` for every assigned exit.
- **After:** both read `… ≤ withdrawableEpoch ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v)`, the form `EpochStage.Edge.exit_withdrawable_delay` keeps.
  Before PQ the disjunct is false, so the statement is the old one.
  Its trace also reads the seven stages of the epoch prefix, `.reserveRewards` after `.rewards`, as `EpochPrefix.trace` does.
- **Reason:** from PQ the upgrade exits a key with no queued exit at the fork epoch, and its withdrawable epoch need not be a full delay later.
- **Callers:** `Reserved/Epoch` `reservedReplay_epochPrefixDeposits_owned`.

## The registry and slashings frame reads a positive delay at PQ

- **Declaration:** `reservedReplay_registrySlashings_frame` in `Proofs/DirectSafety/Apriori/Reserved/Operations`.
- **Before:** no premise on the withdrawal delay.
- **After:** it takes `delay : .pq ≤ fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, vacuous before PQ.
- **Reason:** `processRegistryUpdates_withdrawableEpoch_of_unassigned` reads it from PQ.
- **Callers:** `Reserved/Epoch` passes it from its `delayTwo`.

## The Apriori branch reads the PQ attesting set and the reserve events

- **Declarations:** in `Proofs/DirectSafety/Apriori/Branch`: `epochReplay_events`, `pass_kept_of_effective` and `pass_kept`.
- **Before:** `epochReplay_events` held at every fork from Altair; `pass_kept_of_effective` and `pass_kept` returned `ActiveKept (activityFixedEpoch r.state) r.state pass`.
- **After:** `epochReplay_events` holds at every fork from Altair, and its later events may also be reserve events from PQ: `.pq ≤ f ∧ e.source = .reserve`.
  The new `epochReplay_events_of_lt_pq` keeps the old form before PQ.
  `pass_kept_of_effective` and `pass_kept` return `ForkActiveKept (getCurrentEpoch r.state) r.state pass`.
- **Reason:** from PQ the reserve stage appends one reserve event after the rewards, and none before PQ.
  From PQ the active indices read the attester records, so a run keeps them only within one epoch, through `Run.forkActiveKept_of_same_epoch`, and up to the current epoch.
- **Callers:** applied: `Penalties:195` reads `epochReplay_events_of_lt_pq` before Gloas, `Penalties:317` reads the new `pass_kept_of_effective`, `Ceiling:182` reads the general form and `Ceiling:375` the new `pass_kept`.
  `ForkChoice/FastConfirmation/PinDriftBound/Keys:847` reads `epochReplay_events_of_lt_pq` before Gloas, and `Keys:864` discards the `pass_kept_of_effective` component that changed.

## The reserved replay of an epoch stops before PQ

- **Declarations:** in `Proofs/DirectSafety/Apriori/Reserved/Epoch`: `reservedReplay_epochPrefixDeposits_facts`, `reservedReplay_epochNext` and `epochPrefix_slashedSpan`; and `reservedReplay_epochNext_lowered` in `Baseline`.
- **Before:** the replay facts of an epoch held at every fork; `epochPrefix_slashedSpan` read the run alone.
- **After:** `reservedReplay_epochPrefixDeposits_facts` and `reservedReplay_epochNext` take `beforePq : fork < .pq`, and `reservedReplay_epochNext` and `reservedReplay_epochNext_lowered` take `startBeforePq : x.fork < .pq`, as temporary cuts.
  `epochPrefix_slashedSpan` takes `start : SlashedActivated x.state ∧ ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze`, the premise of `Run.slashed_withdrawableEpoch_mono_epoch`.
  Before PQ the cuts leave each statement as it was.
  `start` is a new premise at every fork: it holds on a run from genesis, by `Run.slashedActivated` and `Run.registeredEligible`, but not on an arbitrary state before PQ.
- **Reason:** three PQ stages of the epoch are not ported to the reserved replay.
  - The pending deposits run the PQ arm of `applyPendingDeposit`: XMSS keys register, and other new keys stay unregistered until the seat pass exits them. The deposit frame of `Reserved/Operations` reads the pre-PQ arm only.
  - The pending consolidations raise the frozen effective balance of a seatless reserve target (`Requests:218–223`, `PqDeposits:113–123`). A successful raise adds at most the moved amount, rounded down to whole increments and capped at the largest effective balance. The pass facts of `Reserved/Epoch` read an unchanged registry.
    The raise does not break the reserve cut or the covers: `review/pq-unit3-epoch/FrozenRaiseCoverControl.lean` shows that it adds at most the moved amount, and the payment gives the target that many tokens at the endpoint.
  - The effective-balance updates cap a seatless active key at its own effective balance.
  The reserve rewards stage writes only balances and records one reserve event, so it is a frame step; the registry, slashings and eth1 reset stages keep the lifecycle through `EpochStage.Edge.registryLifecycle_atFork`.
  `startBeforePq` is needed because the pending-consolidation order at `x` bounds an unslashed source's withdrawable epoch only before PQ.
- **Callers:** applied in this row: `SlotReplay` passes the cuts before Glamsterdam and `start` from the run; `Baseline:159` takes `startBeforePq` and `Baseline:247` forwards both cuts.

## The reserved replay of a slot's upgrades stops before PQ

- **Declarations:** in `Proofs/DirectSafety/Apriori/Assembly`: `reservedReplay_upgrades`, `ReservedReplay.fresh_not_initial` and `ProposerSlashingReplay`.
- **Before:** `reservedReplay_upgrades` held for any upgrades from Electra; `fresh_not_initial` read the pending-consolidation invariant with no delay premise; `ProposerSlashingReplay` took a `ProposerSlashing`.
- **After:** `reservedReplay_upgrades` takes `beforePq : v.fork < .pq`, a restriction of the upgrade step.
  This cut is broader than forced and is being widened (r410 item 1; aea8 REJECT as forced): `upgrade_lowers_assigned_exit` breaks a registry equality the proof reads, not the replay conclusion, and a PQ to PQ `processUpgrades` is the identity.
  Only a run that crosses the upgrade may stay cut, with a real counterexample or a crossing proof.
  `fresh_not_initial` takes `delays : .pq ≤ x.fork → config.UpgradeDelayFits`, vacuous before PQ.
  `ProposerSlashingReplay` takes a `ProposerSlashing fork`.
- **Reason:** the upgrade to PQ rewrites the registry (`upgradePqValidator` lowers exits), so `processUpgrades_retained_data` keeps the registry, balances and queue only for upgrades that end before PQ.
  `Run.pendingConsolidation_invariant` reads `delays` from PQ.
  `ProposerSlashing` is indexed by the fork.
- **Callers:** applied in this row: `SlotReplay:256` and `:715` pass `absurd` before Glamsterdam, and `Assembly:2270` reads the new `ProposerSlashingReplay`.

## The consolidation transfer bound needs settled reserve targets

- **Declaration:** `consolidation_transfer_bound` in `Proofs/DirectSafety/BalanceSources`.
- **Before:** the pass credits and debits at most `consumedConsolidations`, the start effective balance of each consumed, unslashed source.
- **After:** the same conclusion, with the premise `.pq ≤ fork → ActiveNotWithdrawable s`.
  `ActiveNotWithdrawable s` says that every unslashed validator that is active in the current epoch has `getCurrentEpoch s + 1 < withdrawableEpoch`.
- **Reason:** from PQ the pass raises the frozen effective balance of a reserve target.
  A target raised earlier in the pass can then be read as a source, and it moves more than its start effective balance.
- **Evidence:** a kernel-checked control on a constructed minimal PQ state, not a run from genesis.
  The queue A→X, X→C, X→C, with X active, in the reserve and withdrawable in the next epoch, debits 22 ETH against 12 ETH consumed.

### Readers of the epoch replay take the premise (ruling A′)

- **Declarations:** in `Proofs/DirectSafety/IntervalFunding`, `FundingEpoch` and `FundingSlot`:
  - `epochBalanceReplay_eventsBounded` no longer takes `settled`: the ring retired the frozen raise that read it (see "IntervalFunding on the ring");
  - `funding_epoch` takes `settled : .pq ≤ fork → ActiveNotWithdrawable s`, and its delay of at least 2 gives the positive delay;
  - `funding_slot` takes `settled : .pq ≤ x.fork → ActiveNotWithdrawable x.state`;
  - `Run.balanceEvents_bounded` takes no configuration premise, for the same reason.
- **Carry inside the replay:** `activeNotWithdrawable_processRegistryUpdates` and `activeNotWithdrawable_processPendingDepositsAtFork` (BalanceSources) keep the premise from the epoch start to the pending consolidations.
  The other stages before them keep the registry and the slot.
  An ejected validator exits after the current epoch and withdraws a positive delay later.
  A seat booking activates after the current epoch, and an unseated entrant or a new validator was never activated.
- **Discharge from a run:** `Run.activeNotWithdrawable` (IntervalFunding) proves the premise at every state of a run from genesis at PQ.
  It uses `Run.exit_withdrawable_delay`, `Run.withdrawable_far_of_exit_far` and the new `Run.pqForkEpoch_le` (ActivationExitOrder).
  An exit outside the queue is of a validator never activated, or is the upgrade exit at the PQ fork epoch, which the run has reached.
- **The configuration premises:** `pqConfig` bundles the three facts that the discharge uses, for reuse; it is not claimed to be minimal.
  The mainnet and minimal configurations satisfy it, with a delay of 256 epochs and 32 and 8 slots an epoch.
  - A positive delay: with a delay of 0, a validator whose assigned exit is at `e + 1` can withdraw at `e + 1`.
    At `e`, its last active epoch, it can then withdraw in the next epoch.
  - Two slots an epoch: with one slot an epoch, a slot value has the current epoch `2^64 - 2`, and the next epoch is then the far future epoch.
    A validator with no exit can withdraw at that epoch.
    No successful run that reaches such a slot is shown.
  - `UpgradeDelayFits` is a sufficient existing law that `Run.exit_withdrawable_delay` uses, not a fact with its own counterexample.
    The shortened exit of the upgrade is at or before the upgrade epoch, so that validator is not active afterwards.
  The callers before PQ discharge the bundle at once.
- **Callers not in this row:** `IntervalBounds.funding_step_of_run` and `Apriori/Branch` pass the new argument of `funding_slot` and `funding_epoch`; they are on b306's IntervalBounds row.

## The scheduled state of a new key on one side of PQ

- **Declaration:** `Run.start_state` in `Proofs/ForkChoice/FastConfirmation/PinDriftBound/Keys`.
- **Before:** at every fork, a key that a run activates is scheduled two epochs before its activation.
- **After:** the run does not cross the upgrade to PQ, through `noCrossing : y.fork < .pq ∨ .pq ≤ x.fork`.
- **Reason:** the proof keeps activity and assigned epochs along the run, and both laws hold on each side of the upgrade.
  Before PQ it reads `activeKept_of_chainSteps_of_beforePq` and `Run.registryLifecycle`, and from PQ it reads `activeKept_of_chainSteps_of_pq` and `Run.registryLifecycle_of_pq`.
  The crossing itself lowers the activation of an eligible registered validator to `min old epoch`, the upgrade epoch at the latest (`upgradePqValidator`).
  It never sends an activation to `FAR`, but a key can then become active at the upgrade without the schedule that the statement reads.
- **Callers:** Keys:4574 and CreditBudgets:2096 run before Gloas and pass the first disjunct.

## Pin drift setting reads at PQ

- **Sync availability, a change of the PQ state:** the PQ state has no sync committee, so the accessors of the specification changed and the old binders no longer type-check.
  In `Proofs/ForkChoice/FastConfirmation/PinDriftBound/Setting`, `Internal.block_gross_keys`, `Internal.block_step_gross_keys`, `Internal.credited_piece`, `Internal.credited_pieces_seated` and `Internal.seat_union_card` take `.altair ≤ f ∧ f < .pq` where they took `.altair ≤ f`.
  `Setting.beforePq` gives the second conjunct from `Setting.early`.
- **No other guards:** the voter, exit, proposer and compounding readers keep their statements at every fork.
  `Internal.active_of_activeVoters`, `Internal.activated_of_activeVoters` and `Internal.activated_of_quorum` read ordinary activity through `isActiveValidator_of_isAttestingAtFork`.
  `Internal.inactive_from_exit`, `Internal.inactive_of_exited` and `Internal.exited_not_proposer` read `Run.registryLifecycleTo` on a run that reaches PQ, and `Run.registryLifecycleTo_of_lt` on one that ends before it; neither raises an assigned exit.
  `Internal.step_flip_not_slot` reads the withdrawal credentials, which a slot keeps through the epoch and through the upgrades, including the one to PQ (`computeValidators_kept`).
- **Start invariant:** `Run.newly_slashed_withdrawableEpoch` takes the start invariant of slashed and registered keys, and `Internal.slashedStart` gives it from a run from genesis.
  So `Internal.slashed_withdrawable_of_clean` takes a run from genesis to its start state.
- **Review:** with the Keys row.

## The reserved epoch replay admits an unqueued PQ exit in the activation order

- **Declarations:** `reservedReplay_epochPrefixDeposits_facts` and `reservedReplay_epochNext` in `Proofs/DirectSafety/Apriori/Reserved/Epoch`, and `reservedReplay_epochNext_lowered` in `Baseline`.
- **Before:** the order conclusion of `reservedReplay_epochPrefixDeposits_facts` and the `activationOrder` premise of the other two read `v.activationEpoch ≤ v.exitEpoch` for every validator.
- **After:** each reads `v.activationEpoch ≤ v.exitEpoch ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v)`, the form `EpochStage.Edge.activationExitOrder` keeps.
  Before PQ the disjunct is false, so the statement is the old one; the replay still takes its `beforePq` cut.
- **Reason:** from PQ a pending deposit with a new key that may not enter creates a validator exited at the current epoch, with activation `FAR_FUTURE_EPOCH` (`EpochPending:56–67`).
  The spec does this by design (beacon-chain.md:1928–1931 at 71f90794f).
- **Callers:** applied in this row: `SlotReplay` passes the run's order as the left disjunct and discards the conclusion; `Baseline:254` forwards the premise.

## The future cover asks that the exit is still ahead

- **Declarations:** `FutureEffectiveCover` and the `lookup` premise of `futureCover_mono` in `Proofs/DirectSafety/Apriori/Reserved/Operations`.
- **Before:** the cover bounded the effective balance of every unslashed key with `getCurrentEpoch u.state < v.activationEpoch` and an exit after the window start.
- **After:** its guard also asks `getCurrentEpoch u.state < v.exitEpoch`. `futureCover_mono`'s `lookup` takes that guard and returns it for the earlier key.
  Before PQ it follows from `activationEpoch ≤ exitEpoch`, so the cover is the same.
  The private `futureCover_effective` no longer reads the activation order; it reads the new guard.
- **Reason:** from PQ a pending deposit with a key that may not enter creates a key `K` exited at once, with activation `FAR_FUTURE_EPOCH`.
  Once `K` is withdrawable, a top-up is credited outside the churn and mints no endpoint token, and the effective-balance update raises `K`'s effective balance to the top-up.
  So the old cover fails at `K`.
  This is a guard of the proof, not a spec issue: `K` never activates or gets a seat, since refill and seat candidates need `exitEpoch = FAR_FUTURE_EPOCH` (`Reserve:67–91`).
  Every reader of an effective balance reads an active set, and before PQ an exited, withdrawable validator's top-up behaves the same way.
  `review/pq-unit3-reserved/CreatedExitedControl.lean` checks each stage of the witness: the created key (`createdExited_written`, `createdExited_order`), the unfunded top-up (`fundingDeposit_withdrawn`) and the raise (`raise_unfunded`).
  Only these stage witnesses are kernel-checked: the branch-conditional writes and their order, the zero-funding calculation and one scalar update of the effective balance.
  The control does not cover a joined pass, nor a run from genesis to the failing bound.
- **Callers:** applied in this row: `futureCover_records`, `futureCover_of_kept`, `futureCover_credit`, `initialOwnership_futureCover` (Operations), `futureCover_transfer` and the next-epoch cut (Epoch), `futureCover_queueConsolidation` (Common), and two SlotReplay readers.

## The pending-consolidation pass reads the frozen raise

- **Declarations:** `PaymentPass.paid`, `TaggedPass.paid` and `ReservedPayments.paid` in `Proofs/DirectSafety/Apriori/Ownership`; `TaggedPass.pass_shape` and `TaggedPass.suffix_drop` in `Proofs/DirectSafety/Apriori/Reserved/Operations`.
- **Before:** each `paid` step continued from the state after the credit, `u`. `pass_shape` and `suffix_drop` stated `t.validators = s.validators`, and `pass_shape` stated `w.validators = s.validators` for the state `w` before each payment.
- **After:** each `paid` step takes `raised : (if pq : .pq ≤ fork then liftAccessor (increaseFrozenEffectiveBalance u pq target moved) else pure u) = .ok u'` and continues from `u'`.
  The payment record keeps `after := ⟨fork, u⟩`, because the raise moves no balance.
  `pass_shape` and `suffix_drop` state `∀ i, (t.validators.data[i]?).map withoutEffective = (s.validators.data[i]?).map withoutEffective`, upstream's `PassRegistry` form, and `pass_shape` states the same for each `w`.
  Before PQ `u' = u`, and the old equalities follow from `(passPendingConsolidations_kept ok).1.1 beforePq`.
- **Reason:** from PQ the pass raises the frozen effective balance of a seatless reserve target after each credit (`Requests:218–223`, `PqDeposits:113–123`), so the next step starts from the raised state and the registry changes in that effective balance.
- **Proof:** the private `TaggedPass.reserved_of_pass` no longer takes `beforePq`.
  `pendingRaise_kept` gives the raise's effect: balances, slot and each field other than an effective balance stay, and only an active target rises, by at most the moved amount, within its largest effective balance.
  `reserveCut_pendingPaid` carries the reserve cut through the payment and the raise together.
  The raise adds at most the moved amount to the target's effective balance, and `OwnedTransfer` gives the target that many held and endpoint tokens.
  Each clause that reads an effective balance is a private lemma: `reserveCut_transfer_reference`, `_scheduled`, `_idle`, `_activePending` and `_endpoint`.
  The endpoint cover reads no effective balance, and the future cover guards no active key, so `endpointCover_pendingRaise` and `futureCover_pendingRaise` carry them across the raise.
  The private `processPendingConsolidations_reserved` and `reservedEvent_consolidations` no longer take `beforePq`.
  The step writes only the remaining queue after its pass (`Requests:229–241`), so its registry equals the pass's at every fork, raises included; the proof reads this from the step's definition, as `PotentialEpochSteps:583–605` does.
- **Callers:** applied in this row: `TaggedPass.unique` (Common) and `ReservedPayments.paired_rounds` and `paired_releases` (Ownership) take the new field; `SlotReplay` reads the payment's withdrawal epoch through the `withoutEffective` view; Epoch's erasure reads only the `dropWhile` part of `suffix_drop`.

## The FFG chain theorems read the justifying sets

- **Declarations:** `JustifyingAt`, `justifyingSet`, `justifyingNextSet`, `JustifyingSetsAgree`, `JustifyingSetsAgree.of_beforePq`, `SlackStepHypotheses.of_justifyingSet` and `slackJustifiedCheckpoints_justifyingSet_of_chainSteps` in `Proofs/Transition/FfgSlackActive`, and `slackFinalized_justifyingSet_of_chainSteps` in `FfgFinalityChain`.
- **Before:** the chain theorems took the validator set of a checkpoint from the last state of the run (`activeSetAt`), and held only before PQ.
- **After:** the set of a checkpoint is the set its justifying steps read (`justifyingSet`), and the theorems hold at every fork.
  They are additive; the six theorems on the last state's sets keep their statements and their `beforePq` cut.
- **Reason:** from PQ the active indices of an epoch are its attesting records, and the epoch transition prunes them.
  So the last state of a run no longer shows the attesting set of an old epoch.
- **First root-binding assumption: `agree : JustifyingSetsAgree`.** The justifying steps of one checkpoint read one set.
  Before PQ it holds by `JustifyingSetsAgree.of_beforePq`.
  From PQ it is a premise, and it is the first premise of the FFG theorems that binds a checkpoint root to a validator set.
  The multi-branch theorems retain `agree`; chain runs carry no Store collision evidence.
  A chain run does not go through a Store, so the model has no fact that one block root gives one state.
  It is a root-binding hypothesis over paths, recorded for history only (r415 item 3).
  The three path-based theorems that take it, `SlackStepHypotheses.of_justifyingSet`, `slackJustifiedCheckpoints_justifyingSet_of_chainSteps` and `slackFinalized_justifyingSet_of_chainSteps`, stay public and say in their docstrings that the run-indexed `_on` forms supersede them.
- **Crossing excluded: one chain across the upgrade breaks `agree`**.
  The step at the end of the last Heze epoch reads every validator active then.
  The first PQ step reads the same epoch as its previous epoch, through the attester records, which `computeAttesterRecords` makes only for the selected registered validators.
  So the two reads differ when a validator active at that epoch is not selected.
  This was reasoned from the definitions and is not kernel-checked.
  So the single-chain corollary excludes the crossing.
- **Single-chain corollary: `JustifyingSetsAgreeOn.of_noCrossing`.** `JustifyingSetsAgreeOn block tail` is `agree` restricted to the justifying steps of one run `tail`, through `JustifyingAtOn`.
  It holds from `Invariant first.state` on a run that does not cross the upgrade: `sides : last.fork < .pq ∨ .pq ≤ first.fork`.
  Before PQ it is `JustifyingSetsAgree.of_beforePq`.
  From a PQ start the two justifying steps are ordered on the run, and `RunKept.activeIndices` keeps the set of the checkpoint's epoch between them.
  A path-based form is not a corollary: one run orders its own steps; the model supplies no ordering or root-binding evidence across different paths.
- **Run-indexed core, the form readers use**.
  On one run from the Phase 0 genesis, readers use `slackJustifiedCheckpoints_justifyingSet_on` and `slackFinalized_justifyingSet_on`.
  Their sets are `justifyingSetOn` and `justifyingNextSetOn`, read at the justifying steps of the run; the weights and votes stay path-based.
  They take `separated : config.ForkEpochsSeparated` and `boundary`, the agreement at the epoch `e` with `e + 1 = PQ_FORK_EPOCH` only.
  `JustifyingSetsAgreeOnAt.of_genesis` discharges every other epoch through `JustifyingSetsAgreeOnAt.of_ne_upgrade`.
  If `e + 1 < PQ_FORK_EPOCH`, both justifying states are before PQ; from `PQ_FORK_EPOCH` on both are PQ states, by the schedule.
  So `e = PQ_FORK_EPOCH - 1` is the one epoch where the crossing still costs coverage: there one justifying step can be Heze and the other PQ.
- **`boundary` is forced by the specification: at `e = PQ_FORK_EPOCH - 1` the PQ FFG theorems, and so PQ fast confirmation, assume FFG agreement.**
  `JustifyingAtOn` counts every epoch-ending step, so a run past the end of `e + 1` has two justifying steps for the checkpoint of `e`.
  The Heze step at the end of `e` reads every validator active at `e`.
  The PQ step at the end of `e + 1` reads `e` through the attester records.
  The upgrade gives records only to its signers: registered validators active at the upgrade, at most `MAX_ACTIVE_VALIDATORS` of them (`computeAttesterRecords`, UpgradePq:82; [fork.md:36-38](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L36-L38)).
  Records that later steps add start after `e`.
  When the two epoch-ending steps on the same run read the same checkpoint of `e`, an active-at-`e` validator omitted from the upgrade signers prevents agreement.
  The specification keeps an unregistered validator that is active, not exiting, with execution credentials in the reserve ([fork.md:42-44](https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#L42-L44)), and `PqUpgradeReady` asks for only one registered validator per drawn epoch.
  So a run from genesis where one validator never registers crosses the upgrade and breaks `boundary`; that run is argued from the definitions.
  - **Control (constructed state, not a run from genesis):** `boundary_sets_differ` in `review/pq-unit3-ffg-boundary/BoundaryControl.lean`, on `work/caspar/pq-unit3-ffg-boundary-control` at `f17197249`, checked with `lake env lean`, standard axioms only.
    A Heze state at the first slot of epoch 10, with `PQ_FORK_EPOCH = 10`, has a registered validator at the draw cap and an unregistered active one.
    The upgrade succeeds there (`upgradeToPq_heze_ok`), and after it the PQ read at epoch 9 omits the unregistered validator, while the Heze read has it.
    The control demonstrates the two accessor reads on a constructed successful upgrade; it does not construct those steps or a run from genesis.
    No run from genesis and no pair of states at slots 79 and 87 is kernel-checked.
  An earlier constructed example, argued from the definitions and not kernel-checked, describes the same split.
  - **Removal:** it is not a temporary cut; lifting it would change the model at the boundary, so that a checkpoint before the upgrade reads only the Heze step.
  The path-based theorems keep their statements, for readers with an `agree` of their own.
- **Headline FFG theorems at PQ**.
  Three theorems now hold on a run from the Phase 0 genesis through the upgrade, with `separated` and `boundary` as the only fork premises.
  `boundary` is forced by the specification at `PQ_FORK_EPOCH - 1`, as the previous bullet shows.
  They are `slackJustifiedCheckpoints_justifyingSet_on`, `slackFinalized_justifyingSet_on`, and `slackFinalized_justifyingSet_on_of_subset` (`FfgFinalityMonotonicity.lean`), which puts the finalized checkpoint in larger vote and weight sets.
  The path-based `slackFinalized_activeSetAt_of_chainSteps_of_subset` keeps `beforePq`.
- **Callers:** `slackFinalized_justifyingSet_on_of_subset` is the only reader of the cores.
  It was also the only Lean reader of the path-based slack theorems outside their own modules.
  Fast confirmation and direct safety do not read the slack theorems, so this row does not change their PQ status.
  Their PQ guards come from `activeKept_of_chainSteps_of_beforePq` and the registry lemmas.
  The accountable-safety model takes `SlackFinalized` as a hypothesis; no Lean theorem feeds it a chain.

## The reserve potential pays the reserve issuance of a run

- **Declarations:** new in `Proofs/Transition/Totality/ReservePotential`: `reserveCharge`, `pendingDepositCharge`, `chainRises`, `ReserveAllowance`, `Preset.reserveAllowance`, `Preset.leaverBound`, `Preset.blockIssuance`, `blocksLeft`, `Preset.reservePotential`, `Preset.reserveStart` and `reservePotential_le_start`; in `Totality/ReserveCredits`: `Preset.reserveWave` and `reserveIssuanceAt_le_wave`; in `Totality/Reserve`: `reserveDepartingSum`.
- **Reason:** a reserve allowance that each step preserves replaces the run premise `ReserveFree`. The follow-up rulings r364, r376, r379, r380, r393, r395, r403, r407, r408, r409, r413, r444 and r454 refine it.
  From PQ the reserve issuance of an epoch is at most the steady bound of its curve plus a wave, the issuance at the largest rate of the reserve that leaves the curve.
  The potential pays both, one state at a time, with the issuance rate κ of departing stake scaled by `1 / (1 − κ)`.
  On mainnet κ is about 0.0017077.
- **Protocol property: chained consolidations.** A validator that is the target of a pending consolidation can book its own consolidation before the first one is processed.
  The stake that arrives later departs again with it, so chained consolidations let stake depart faster than the consolidation churn suggests.
  The main bound (`chained = true`) charges each such booking up to the largest effective balance.
  The proposed corollary (`chained = false`) assumes no booking whose source has a consolidation pending into it.
  That premise is a behaviour assumption, not a fact of the protocol.
- **With chains the 12-year bound is vacuous at the 8192 ETH cap, and the protocol allows it.**
  A booking spends consolidation churn for the source's effective balance at booking, but the stake that arrives later leaves with it, up to its cap.
  So the churn does not bound a chained hop, and the bound charges each booking at `capMaxAt preset .pq` instead.
  The same stake can leave again only once per `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, 256 epochs, which allows about 563k ETH an epoch at `2^57`.
  The request limit of 64 bookings an epoch allows about 524k ETH, so neither limit tightens the other.
  An adversary with nearly all the stake can relay it at that rate, so over 12 years at `2^57` no bound with chains stays below the budget (sketch, not checked in Lean).
  The no-chain corollary, 3.3% for one year at `2^58` and 21.8% for 12 years at `2^57`, is the bound that stays useful.
- **Headline (static start bound only; the per-step payment is unproved until the slot, block and upgrade steps exist):** at a budget of `2^58`, one year costs 83.19M ETH (28.9% of the budget) with chains, and 9.45M ETH (3.3%) under the proposed no-chain corollary.
  Over 12 years at `2^57` the bound with chains is 916M ETH, above the budget of 144M ETH, so it is vacuous there; under the proposed corollary it is 31.37M ETH (21.8%).
  Most of the bound without chains is the steady curve term.
  The figures take `registry = budget / 32 ETH`, a bound on the size of the registry along the run.
  It enters the cohort term of `Preset.leaverBound` and the rounding of the epoch rewards.
  The run supplies it from its load bound, and a larger bound raises the figures.
  At the mainnet load, `registry = 2^22`, the corollary costs 9.44M ETH for one year at `2^58`, and 31.36M ETH (21.8%) for 12 years at `2^57`.
  At `VALIDATOR_REGISTRY_LIMIT` the bound is vacuous.
  The start reads the stake and pending deposits at twice the budget, from the supply law of the run.
  That costs about 0.99M ETH once at `2^58`, and 0.49M ETH at `2^57`.
  The leavers of a boundary read their churn at booking, from a total of at most the budget, not from the curve now.
  So `Preset.blockIssuance` divides the budget over each churn quotient by the square root of one increment.
  Chains already pending at the start of a run cost at most `PENDING_CONSOLIDATIONS_LIMIT` times the largest cap, about 3.68M ETH after κ.
- **Cap (spec d296c473b, r444):** from PQ a compounding validator stores its cap, up to `MAX_EFFECTIVE_BALANCE_PQ`, 8192 ETH.
  So the pending lift and the chain rise read `withdrawalMaxEffectiveBalance`, and the allowance reads `capMaxAt preset .pq` for the booking share and the chained term.
  The potential is zero before PQ, so its sources are always at PQ, and a source pending from Heze arrives with its stored cap.
  Control (a) of `review/pq-b002-cap/CapAboveControl.lean` reaches a PQ validator with an effective balance of 8192 ETH, above `MAX_EFFECTIVE_BALANCE_ELECTRA`.
  The cap raises the chained term about fourfold, and the chains pending at the start from 0.92M to 3.68M ETH after κ.
- **No upgrade term (spec 0c2ecc651, r454):** the attesting set starts at the upgrade epoch, so the votes of the epoch before it are neither included nor paid after the upgrade.
  So the upgrade adds no flag reward for the validators it exits, and the start bound has no term for it.
  Deposits made during a run add 1,713 ETH per 1M ETH, with the shares they bring when they land.
- **Callers:** none yet; the run wiring of group 1 replaces `reserveFree` with the potential.

## IntervalFunding on the ring

- **Declarations:** `Proofs/DirectSafety/IntervalFunding`; rulings r873 and r875.
- **Review:** cross-family review pending (r890); a5f9 accepted it with changes in r875.
- `DirectSafety.LeakFloor` and `PinDriftBound.SeatDebits` **elaborate** (R4b, r976, proof-only, no statement change; cross-family review pending): LeakFloor drops the retired `reserveRewards` case and restores the pre-PQ rewrite of the cap bound (`capBoundAt_of_lt_pq`) after `validatorCap_mono`; SeatDebits drops the retired reserve stage from its stage list and bounds `effectiveAt_le_capMax` by `Run.effectiveBalance_capped`.
- `PinDriftBound` (Setting, ExitCharges, BalanceBounds, CreditBudgets, HeaderSupplies, Whistleblower, ActiveRise, PreviousEpochRise) follows the ring (r976; **cross-family review pending**): the retired reserve stage and the seats case leave Setting and SeatDebits, and `applyPendingDeposit_cases` and `upgradeNext_validators_of_pq` have the ring's shapes. Seven statements, all in `Internal`, take one premise each, with conclusions unchanged. Every caller sits in a `Setting`, which is before PQ (`h.beforePq`), so no public statement changes.
  - `sets : AttestingSetsWellFormed s` on `active_of_activeVoters`, `activated_of_activeVoters` and `activated_of_quorum`: from PQ an index of an attesting set is a registry position and active only through `AttestingSetsInRange` and `AttestingSetsActive`, and the proofs use only those two. A `Setting` passes `.of_lt h.beforePq _`, so valid PQ sets keep the coverage.
  - `range : y.fork < .pq ∨ .pq ≤ z.fork` on `cap_le_cap_of_run` (it took `early : y.fork < .pq`; [The DirectSafety recheck drops unneeded premises](#the-directsafety-recheck-drops-unneeded-premises)): the cap `withdrawalMaxEffectiveBalance` can fall at the upgrade to PQ. The kernel-checked control: a Fulu 0x02 validator with padded cap 100 and effective balance 2048 is capped at 100 at the first PQ update (lane D's first-drop form).
  Lane D's proposed fallback charges a one-time term at the Heze to PQ crossing.
  That term is the sum over validators of the excess of effective balance over the cap. The ring proves only that `capBoundAt` does not fall (r619).
  - `early : z.fork < .pq` on `effective_le_cap_at`: the same control gives, at a PQ state, an effective balance of 2048 above the cap 100.
  - `capCeil_path` takes no `early` and is **proved** at every fork (R4b, r989a follow-up): `back : e.fork ≤ c.fork` keeps the run at one fork. Before PQ it is `cap_le_cap_of_run`. From PQ an induction on the suffix run, with `withdrawalMaxEffectiveBalance_advanceSlot`, `withdrawalMaxEffectiveBalance_processBlock` and `processUpgrades_eq_of_pq` (no upgrade is due), keeps the key's own cap; a key absent at the start has cap zero. `CapStep` gains no field.
  - `registered : .pq ≤ y.fork → …` (the Heze-window form of `Run.registryLifecycleTo`, guarded by reaching PQ) on `inactive_from_exit` and `inactive_of_exited`: callers pass `fun _ => toFin.registeredEligible h.genesis`, since the run starts at the finalized state.
- **Unbuilt readers on pq-ring f0ec28a7e** (r940): `DirectSafety.LeakFloor` and `PinDriftBound` (Band, CreditBudgets, EventsKept, ExitCharges, HeaderSupplies, Keys, Whistleblower) are blocked by `DirectSafety.IntervalBounds`; all but Band also by `Transition.RegistryKept`.
- **No seat or reserve stage:** the ring retired `.seats` and `.reserveRewards`.
  `funding_epoch_site` holds at every fork and states its events with `epoch.recorded`; `funding_epoch_site_seats`, `EpochStage.Edge.seats_sameSizes`, `EpochStage.Edge.seats_balances` and `reserveReplay_events` retire.
  No replay records `.reserve`, so `Step.balanceEvents_no_reserve` holds at every fork; `BalanceSource.reserve` retires once its readers drop their reserve cases.
- **No frozen raise:** the pending consolidations move balances only.
  `epochBalanceReplay_eventsBounded` drops `signers` and `settled`, and `Run.balanceEvents_bounded` holds at every fork with no fork or configuration premise.
- **The merge at the upgrade to PQ is a crossing:** `upgradeBalanceReplay` records one `.crossing` event at Heze → PQ, with limit `mergeLimit`.
  `mergeLimit` sums the Heze balances of the distinct sources that consolidation entries name.
  It is a worst-case budget on the pre-state, not the exact credit: an entry whose target is missing or ineligible moves nothing (UpgradeMerge:33–47).
  The merge lowers only sources and raises no total, so its credits and debits are each at most that budget.
  Duplicate registration owners only separate arbitrary Heze states; runs from genesis have distinct owners (`Run.validatorPqOwnersDistinct`).
- **Funded stake from PQ:** `funding_active_le` reads the current active indices, which from PQ are the members of an attesting set.
  It keeps the present members, since a missing position has no key, and takes `attesting`: each current, present member is active.
  Before PQ the caller derives `attesting` from the registry; from PQ the attesting-set laws are sufficient discharges.
- **Positive delay:** `funding_pending_funded_extra` takes `positive : .pq ≤ fork → 0 < MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.
  From PQ a rejected entrant exits at once and withdraws the delay later.
  With a delay of 0, a second top-up to it in the same pass is withdrawn and outside the churn, yet `extra` counts its balance.
  `Config.withdrawabilityDelay_pos_mainnet` and `Config.withdrawabilityDelay_pos_minimal` discharge it (256 epochs).

## The upgrade-slot band skips a validator whose cap rises at PQ

- **Declarations:** `Hysteresis.upgrade` (`Proofs/Transition/Upgrade`), `hysteresis_of_run_slot` and `updateHysteresisAt_of_run_slot` (`Proofs/Transition/EffectiveKept`).
- **New:** `HysteresisUnraised` with `Hysteresis.unraised`, `HysteresisUnraised.hysteresis` and `HysteresisUnraised.updateHysteresisAt` (`Proofs/Transition/EpochUpdates`), and `hysteresisUnraised_of_run_slot`.
  They read `capRaised` from `Proofs/Accessors` (efb91e612).
- **Before:** `Hysteresis.upgrade` concluded `Hysteresis after.state`, and `hysteresis_of_run_slot` concluded `Hysteresis last.state` for every slot from before PQ.
  `updateHysteresisAt_of_run_slot` concluded `UpdateHysteresisAt last.state i` at every position.
- **After:** `Hysteresis.upgrade` concludes `HysteresisUnraised after.state`, whose upward band skips, from PQ, a validator with `capRaised`.
  `hysteresis_of_run_slot` took `unraised : .pq ≤ last.fork → ∀ v ∈ last.state.validators.data, ¬ capRaised preset v` and concluded `Hysteresis last.state`.
  Superseded: `unraised` is now guarded by `middle.fork < .pq →`; see [Effective-balance hysteresis at every fork](#effective-balance-hysteresis-at-every-fork).
  `updateHysteresisAt_of_run_slot` gives the band at each position whose validator has not had its cap raised, and the downward band at every position.
  Before PQ nothing changes, and the two readers (QuorumDrift, PreviousEpochRise) discharge `unraised` from their own `fork < .pq`.
- **Reason:** spec [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance) reads the cap from bytes 1 and 2 of compounding credentials from PQ.
  A stored cap above `MAX_EFFECTIVE_BALANCE_ELECTRA` rises at the upgrade, which keeps the effective balance and the balance, so the upward band can fail at once.
  A cap that falls keeps the band, since the band is then read against a smaller cap (r450; the falling-cap step is L2's `banded_keep_fall`, r452).
- **Evidence:** arbitrary-state control `review/pq-b002-upgrade-band/CapCrossingControl.lean`, kernel-checked on a constructed minimal Heze state at slot 80 that is not a run from genesis.
  Validator 0 stores 8192 ETH, with effective balance 2048 ETH and balance 2100 ETH; the Heze bands hold (`pre_bands`).
  After the upgrade its band fails (`raised_band_fails`, `raised_hysteresis_fails`); validator 1 stores 100 ETH, which the current pin reads as a 2048 ETH cap, and its band holds (`fallen_band_holds`).
  The control was ported to the attesting-set state and the current validator and registration records in EthLib PR 69; `upgrade_keeps` replaces the attester-record check.

## Gossip count checks and size caps removed (#5642)

Spec [43baf66f3](https://github.com/ethlabs-org/consensus-specs/tree/43baf66f35721c603706efe226dca56092f65ce4) carries upstream #5642 (2465d6cdb).
Each progressive list has a LIMIT, enforced when SSZ decodes it, and the model holds that limit in the type of the list (715f4e75d).
So gossip drops `verify_block_body_operation_limits`, `verify_execution_requests_limits` and the type-specific size presets (990f1a0be); the rows below follow.

What the validators accept now:
- **Block gossip rejects a PQ block with more than `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` attestation signatures.**
  This check is restored: the old PQ spec made it inside `verify_block_body_operation_limits`, which the model did not check at gossip.
- **The attester slashing and bid topics decode up to their type bounds, within `MAX_PAYLOAD_SIZE`** (10 MiB on mainnet).
  Before PQ their types have the sizes of the removed caps, so nothing changes: 2097616 and 196932 bytes on mainnet, and 16829 for the aggregate topic.
  From PQ an attester slashing carries one XMSS signature for each index, so its type allows 632291608 bytes on mainnet, and the decoder accepts up to `MAX_PAYLOAD_SIZE`.
  The attester slashing topic still rejects a slashing whose two index lists hold more than `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` in total (`Gossip/Operations.lean:100`).
  A PQ bid decodes up to its type size, 199240 bytes, where the model kept the Gloas cap of 196932.
- **The aggregate topic has no PQ form in the spec.** pq/p2p-interface.md removes `beacon_aggregate_and_proof` at PQ, but the model still lists it at every fork (`Config.gossipTopics`).
  So its PQ bound, 315113825 bytes for the type on mainnet, is model-only and states nothing about the spec.
- **From PQ an attestation subnet carries the XMSS `SingleAttestation`** (pq/beacon-chain.md, `SingleAttestation`): `GossipTopic.messageDesc` now reads `SingleAttestationPq` from PQ, where it read the BLS `SingleAttestation` of Electra.
- **The removed count checks accepted every decoded message**, since no list of a decoded message exceeds its limit.
  An over-limit list now fails at decoding instead of at a REJECT, so the envelope and block topics accept no message that they rejected before.

| Theorem | Change | Reason |
|---|---|---|
| `checkExecutionRequestsLimits_eq_accept` | removed | the spec removes `verify_execution_requests_limits`; the type bounds each list of requests |
| `checkExecutionRequestsLimits_ne_ignore` | removed | as the row above |
| `checkExecutionRequestsLimits_of_onBlock` | removed | as the row above |
| `checkBlockBodyLimits_of_onBlock` | removed; `attestationSignatureCount_le_of_onBlock` states the one count check that remains | the spec removes `verify_block_body_operation_limits` |
| `validateExecutionPayloadEnvelope_eq`, `validateExecutionPayloadEnvelope_eq_accept` | the request-count and withdrawal-count links leave the chain and the conjunction | the envelope topic checks neither count |
| `validateGloasBeaconBlock_eq`, `validateGloasBeaconBlock_eq_accept` | the two count links become one: from PQ, at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` attestation signatures | pq/p2p-interface.md, `validate_beacon_block_gossip` |
| `sizeLimit_ne_none_iff` | only the data column sidecar topics have a size limit | the four size presets are removed |
| `topicBound_eq_pectra` | takes `before : fork < .pq` | from PQ the attester slashing type is larger than at Electra, and an attestation subnet carries the XMSS single attestation (above) |

`validateExecutionPayloadEnvelope_ignored`, `isPayloadVerified_of_validateGloasBeaconBlock` and `validateGloasBeaconBlock_reject_of_onBlock` keep their statements.
The type sizes come from `Desc.maxSize` evaluated with `lake env lean` at b40235f83, for the mainnet and minimal presets.
Before PQ the Gloas and Heze types keep the Electra largest sizes, so the removed caps equalled the type bound.
At PQ the largest mainnet sizes are 315113825 bytes for an aggregate and 632291608 bytes for an attester slashing.
The decoder bound there is the type size capped by `MAX_PAYLOAD_SIZE`, 10 MiB on mainnet, where the caps were 16829 and 2097616 bytes.
The bid bound becomes 199240 bytes instead of 196932.
The model has no per-topic signature check for the attester slashing topic, so it accepts a PQ attester slashing up to that bound.

## Pre-PQ statements with no other entry, by file

Each public theorem below takes `early`, `beforePq` or `before` of a `… < .pq` type and had no entry.
Forced means the statement is false or meaningless at PQ, or states a fact that holds only before PQ by design.
Covered means a PQ, at-fork or all-fork form exists at this head, or the theorem unfolds the pre-PQ branch of a definition that branches on PQ.
The classes come from an audit of the public binders named `early`, `beforePq` or `before` whose type ends in `< .pq`; paths are under `Proofs/`.

`BeaconApi/Duties`
- `dutiesResponse_sync_unknown`: forced, since PQ removes the sync committees.

`BeaconApi/LightClientBootstrapReachable`
- `bootstrapFor_ok_of_reachable` and `bootstrapFor_error_iff_of_reachable`: forced, since PQ removes the light client protocol.

`DirectSafety/Includable`
- `singleAttesterSlashing`: forced, since it builds a slashing from two BLS signatures, and each PQ indexed attestation carries one XMSS signature per attesting index (beacon-chain.md:495 at `71f90794f`).
- `processAttesterSlashing_single_eq_slashValidator` and its `_run` form: covered by `_of_pq` and `_run_of_pq`.

`DirectSafety/IntervalFunding`
- `Step.balanceEvents_no_reserve`: forced, since reserve events start at PQ.

`DirectSafety/Signatures`
- `xmssVoteCalls_before` and `xmssHeaderCalls_before`: forced, since no XMSS call happens before PQ.

`ForkChoice/Handlers`
- `onPayloadAttestationMessage_from_block` and `notifyPtcMessages_of_zero`: forced, since PQ blocks carry no payload attestation.

`ForkSchedule`
- `forkVersion_of_lt_pq`: covered by `forkVersion_pq`.

`Gossip/SyncCommittee`
- `syncCommitteeAtSlot_of_period`: forced, since PQ removes the sync committees.

`HonestAggregateIndex`, `HonestAggregateSignatures` and `HonestAggregation`
- `lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations`, `isValidIndexedAttestation_of_fastAggregateVerify`, `isValidIndexedAttestation_constructAggregateOfSingleAttestations`, `validateAggregateInCommittee_constructAggregateOfSingleAttestations_eq_accept`, `AttestationSignature.bls_ofBls`, `mapM_sign_eq_of_forall₂`, `fastAggregateVerify_getAggregateSignature` and `constructAggregateOfSingleAttestations_spec`: forced, since they read BLS signatures or BLS aggregates, which PQ replaces.

`HonestBuilder` and `HonestValidator`
- `verifyExecutionPayloadBidSignature_of_sign`, `verifyExecutionPayloadEnvelopeSignature_of_sign`, `verifyBlockSignature_of_getBlockSignature`, `validatePtcMessage_getPayloadAttestationMessageSignature` and `isValidProposerPreferencesSignature_of_sign`: forced, since each reads a BLS signature, and from PQ the object carries a leanXMSS signature.
- `processRandao_ne_invalidRandaoReveal`: forced, since the PQ RANDAO reveal is a VRF proof verified for the proposer and slot, not a BLS signature of the epoch (beacon-chain.md:520, 2052–2060 at `71f90794f`).
- `getSignedProposerPreferences_ok`: the BLS duty before PQ, rather than forced.
  The PQ duty signs with `xmss_sign(privkey, leaf_index, signing_root)` (validator.md:269–300 at `196f71028`), and `getSignedProposerPreferencesXmss` translates it (pq-orbit-swarm task 336); the BLS function still throws `.noXmssSigner` at PQ.
  Its `before` premise is implied by `made`, so it costs no coverage.

`LightClient/Authenticate`, `LightClient/Execution` and `LightClient/Upgrade`
- `stateForkAtSlot_gindices`, `getLcExecutionRoot_rebuild`, `LightClientHeader.isValidLightClientHeader_toGloas` and `LightClientHeader.isValidLightClientHeader_upgrade`: forced, since PQ removes the light client protocol.

`Transition/ActiveKept`
- `stepKeeps_processRegistryUpdates_of_beforePq`: covered by `stepKeeps_processRegistryUpdates`, which holds at every fork, and by `stepKeeps_processRegistryUpdates_of_pq`.
- `activeKept_upgradeNext`: forced, since the upgrade to PQ assigns new epochs (`upgradeNext_validators_of_pq`).
- `ChainStep.activeKept_of_beforePq`: covered by `ChainStep.activeKept_of_pq`.

`Transition/AttestationAccepted`
- `isValidIndexedAttestation_lt_size`: forced, since from PQ the indexed check reads the registrations with a zero-key fallback and never indexes `state.validators` (beacon-chain.md:878–904, 1042–1049 at `71f90794f`), so success does not bound the indices by the registry.

`Transition/AttesterRecords`
- `RecordsKept.of_lt`: forced, since a state has no attester records before PQ.

`Transition/BalanceCappedBlock`
- `voterSteps_kept_of_lt_pq`: covered by `voterSteps_kept`, which holds at every fork with the effective balance in the minimum.

`Transition/Block`
- `randaoRevealValid_of_lt_pq`: forced, since it unfolds the BLS branch of `randaoRevealValid`.

`Transition/ConsolidationSplit`
- `Run.split_firstPq`: forced, since it splits a run at its first PQ state by design.

`Transition/EffectiveKept`
- `ReserveRaised.eq_of_lt`, `OutsideReserve.of_lt` and `Run.outsideAll_of_lt`: forced, since there is no reserve before PQ.
- `Run.effectiveAt_eq_of_balanceBand_of_lt`, `Run.effectiveAt_ge_of_noEscape_of_lt` and `effective_gain_from_balance_of_lt`: covered by the forms without `_of_lt`, which hold at every fork and add the reserve case.
- `Run.effective_origin_of_lt`: `Run.effective_origin` keeps `stable`, takes the initial `Invariant` instead of `early`, and concludes the old unchanged-value or funded-origin alternative, or `tail.ReserveOn i`.

`Transition/EligibilityPrePq`
- `activatedEligible_processRegistryUpdates_prePq`, `activatedEligible_processEpoch_prePq`, `activatedEligible_advanceSlot_prePq`, `Step.activatedEligible_of_prePq`, `Run.activatedEligible_prePq` and `Run.activatedEligible_firstPq` were added as new pre-PQ lemmas (`b925babe6`); they narrow no all-fork theorem.
  - Registry updates: at PQ the same Q holds given a finalized epoch below FAR, by `eligibleKept_processRegistryUpdates` with `EligibleKept.activatedEligible` and size preservation.
  - Epoch and slot: on the head, the PQ siblings `bookedEligible_processEpoch` with `BookedEligible.activatedEligible`, and `activatedEligible_advanceSlot`, are conditional on a finite PQ fork epoch and a finite output cursor. Lane D's `activatedEligible_processEpoch_pq`, `activatedEligible_advanceSlot_pq`, `activatedEligible_processRegistryUpdates_pq` and `Step.activatedEligible_of_pq` drop both premises, pending 0a6b63448.
- `updateRegistryEntryElectra_breaks_of_finalized_far`: forced, since it is a control for the forks from Electra to Heze.

`Transition/EpochReads`
- `getTotalActiveBalance_toNat_of_lt_pq`: covered by `getTotalActiveBalance_toNat`, which holds at every fork.

`Transition/EpochRewards`
- `eligibleAtPosition_of_lt`: covered, since it unfolds the pre-PQ branch of `eligibleAtPosition`.

`Transition/EpochUpdates`
- `hysteresis_of_updateHysteresisAt`: forced, since from PQ the update cap differs from the withdrawal cap that `Hysteresis` reads.

`Transition/FfgJustification`
- `exists_exitEpoch_eq_of_mem_sdiff_active_of_beforePq`: covered by `exists_exitEpoch_eq_of_mem_sdiff_active`, which adds the PQ record case.

`Transition/NearExitRun`
- `NearExitKept.transport_of_split`: forced, since it starts before PQ and splits at the first PQ state by design.

`Transition/RegistryLifecycle`
- `registryLifecycle_processBlock`, `registryLifecycle_processEpoch` and `registryLifecycle_advanceSlot`: covered by their public `_atFork` forms.
- `EpochStage.Edge.registryLifecycle` takes `fork < .pq`; `EpochStage.Edge.registryLifecycle_atFork` gives the same lifecycle for every epoch stage at every fork.
- `registryLifecycle_processRegistryUpdates` and `RegistryLifecycle.chainStep`: covered by their `_of_pq` forms.
- `registryLifecycle_upgradeNext`: forced, since the upgrade to PQ lowers exits.
- `Run.registryLifecycleTo_of_lt` gives exact preservation when the run ends before PQ; `Run.registryLifecycle_of_pq` gives the same when it starts at PQ.
  Across the upgrade, `Run.registryLifecycleTo` allows an assigned activation or exit later than `PQ_FORK_EPOCH` to be lowered to that epoch.

`Transition/Totality/EpochExits`
- `processEpoch_earliestConsolidationEpoch`: forced, since from PQ refill and deposit admission book consolidation churn.

`Transition/Totality/FlagsAttesting`
- `FlagsAttesting.of_lt_pq`: forced, since the flags attest vacuously before PQ.
- `flagsAttesting_of_chainSteps_of_lt_pq`: covered by `flagsAttesting_of_chainSteps`, which holds at every fork.

## Covered pre-PQ statements: landing and review record

Each theorem below takes a `… < .pq` binder, and a public sibling covers PQ, except the two forced rows.
The landing commit is the commit that wrote the binder line, read by `git blame` at 12fb3f82f.
A verdict cited for an all-fork sibling covers that sibling, not the guarded corollary.

Twenty-nine of these rows had no cross-family review on record until the r384 batch.
That batch gives 18 ACCEPT and 11 ACCEPT-WITH-CHANGE, all documentation only; the changes are applied in this file.
The five rows that carried only a ruling now have a cross-family review: 3 ACCEPT, 2 ACCEPT-WITH-CHANGE, documentation only.
The two changes concern `depositsWitnessed_of_before` and `processEpoch_total_of_electra`.
`FlagsAttesting.of_lt_pq` and `ReserveRaised.eq_of_lt` are confirmed forced rather than covered.
`Run.activatedEligible_prePq` has no PQ sibling past the first PQ state on the head, so the row is T?; lane D's `Run.activatedEligible`, at every fork with no premise, makes it C, pending 0a6b63448.
That leaves 36 covered rows.
The 9762 table names `activatedEligible_processRegistryUpdates_prePq` and `activatedEligible_processEpoch_prePq` in place of `Step.activatedEligible_of_prePq` and `Run.activatedEligible_prePq`; the last two compose the reviewed step lemmas, and the named all-fork `Step.activatedEligible` and `Run.activatedEligible` do not exist on the head.

| Theorem | Covered by | Landed | Review |
|---|---|---|---|
| `isAttestingAtFork_of_lt` | the PQ branch of `isAttestingAtFork` | 75c7db9d2 | aea8 ACCEPT |
| `BeaconState.attesterRecordsUnique_of_lt` | `RecordsWellFormed.attesterRecordsUnique` | 75c7db9d2 | 9762 ACCEPT; the ruling accepts the `unique` premise, discharged by this lemma before PQ and by `RecordsWellFormed.unique` from PQ |
| `mem_getActiveValidatorIndices_of_isActiveAt` | `mem_getActiveValidatorIndices_of_attesting`, `mem_getActiveValidatorIndices_pq` | f749e444e | aea8 ACCEPT-WITH-CHANGE |
| `epochReplay_events_of_lt_pq` | `epochReplay_events` | 32d0ac8ac | aea8 ACCEPT |
| `processAttesterSlashing_single_eq_slashValidator` | `processAttesterSlashing_single_eq_slashValidator_of_pq` | 29229a911 | 9762 ACCEPT-WITH-CHANGE |
| `processAttesterSlashing_single_eq_slashValidator_run` | `processAttesterSlashing_single_eq_slashValidator_run_of_pq` | 29229a911 | 9762 ACCEPT-WITH-CHANGE |
| `forkVersion_of_lt_pq` | `forkVersion_pq` | dc4b5c9fd | 9762 ACCEPT |
| `backfillBlock_ok_of_lt_pq` | `backfillBlock_ok` | 21723b0c1 | 9762 ACCEPT |
| `stepKeeps_processRegistryUpdates_of_beforePq` | `stepKeeps_processRegistryUpdates`, `stepKeeps_processRegistryUpdates_of_pq` | 3db7afcbe | 8a4e ACCEPT |
| `ChainStep.activeKept_of_beforePq` | `ChainStep.activeKept_of_pq` | 20f04ebfc | aea8 ACCEPT |
| `activeKept_of_chainSteps_of_beforePq` | `activeKept_of_chainSteps_of_pq` | 20f04ebfc | aea8 ACCEPT |
| `voterSteps_kept_of_lt_pq` | `voterSteps_kept` | 14a1920fc | aea8 ACCEPT |
| `ReserveRaised.eq_of_lt` | forced: the outside-reserve test is vacuous before PQ | 09036f696 | a5f9 ACCEPT (F) |
| `Run.effectiveAt_eq_of_balanceBand_of_lt` | `Run.effectiveAt_eq_of_balanceBand`, which takes the first state's `Invariant` and adds a `tail.ReserveOn i` disjunct | 09036f696 | 9762 ACCEPT |
| `Run.effectiveAt_ge_of_noEscape_of_lt` | `Run.effectiveAt_ge_of_noEscape` | 957301af3 | a5f9 ACCEPT |
| `effective_gain_from_balance_of_lt` | `effective_gain_from_balance` | 09036f696 | a5f9 ACCEPT |
| `Run.effective_origin_of_lt` | `Run.effective_origin`, with the `tail.ReserveOn i` disjunct | 09036f696 | a5f9 ACCEPT-WITH-CHANGE |
| `activatedEligible_advanceSlot_prePq` | `activatedEligible_advanceSlot`, conditional on two FAR premises; `activatedEligible_advanceSlot_pq` without them, pending 0a6b63448 | b925babe6 | 9762 ACCEPT-WITH-CHANGE |
| `Step.activatedEligible_of_prePq` | the PQ steps `activatedEligible_advanceSlot` and `activatedEligible_processBlock`, conditional on two FAR premises; `Step.activatedEligible_of_pq` without them, pending 0a6b63448 | b925babe6 | 9762, through the reviewed step lemmas |
| `Run.activatedEligible_prePq` | T? on the head: `Run.activatedEligible_firstPq` covers the first PQ state only; C with `Run.activatedEligible`, pending 0a6b63448 | b925babe6 | 9762, through the reviewed step lemmas |
| `getTotalActiveBalance_toNat_of_lt_pq` | `getTotalActiveBalance_toNat` | abb15616b | GPT ACCEPT |
| `eligibleAtPosition_of_lt` | the PQ branch of `eligibleAtPosition` | 4320281cb | 9762 ACCEPT |
| `exists_exitEpoch_eq_of_mem_sdiff_active_of_beforePq` | `exists_exitEpoch_eq_of_mem_sdiff_active` | 12175143a | a5f9 ACCEPT of the all-fork form |
| `getBaseRewardTotal_of_lt_pq` | the PQ branch of `getBaseRewardTotal` | d734d7051 | a5f9 ACCEPT |
| `Run.depositsWitnessed_of_before` | `Run.depositsWitnessed`, whose last conjunct allows a valid BLS signature or, from PQ, an XMSS-prefixed key | beee9951e | 9762 ACCEPT-WITH-CHANGE |
| `registryLifecycle_processBlock` | `registryLifecycle_processBlock_atFork` | b72c4bbb6 | 8a4e ACCEPT |
| `registryLifecycle_processRegistryUpdates` | `registryLifecycle_processRegistryUpdates_of_pq` | b72c4bbb6 | 8a4e ACCEPT |
| `EpochStage.Edge.registryLifecycle` | `EpochStage.Edge.registryLifecycle_atFork` | b72c4bbb6 | 8a4e ACCEPT-WITH-CHANGE |
| `registryLifecycle_processEpoch` | `registryLifecycle_processEpoch_atFork` | b72c4bbb6 | 8a4e ACCEPT |
| `registryLifecycle_advanceSlot` | `registryLifecycle_advanceSlot_atFork` | b72c4bbb6 | 8a4e ACCEPT |
| `RegistryLifecycle.chainStep` | `RegistryLifecycle.chainStep_of_pq` | b72c4bbb6 | aea8, guard sufficient |
| `Run.registryLifecycle` | `Run.registryLifecycle_of_pq`; across the upgrade `Run.registryLifecycleTo` | b72c4bbb6 | aea8, guard sufficient |
| `Run.registryLifecycleTo_of_lt` | `Run.registryLifecycleTo`, which allows lowering to `PQ_FORK_EPOCH` | d93d1815c | 8a4e ACCEPT-WITH-CHANGE |
| `processEpoch_total_of_electra` | `processEpoch_total_of_pq` | 30d93af5f | 9762 ACCEPT-WITH-CHANGE |
| `FlagsAttesting.of_lt_pq` | forced: the first quantifier needs `.pq ≤ fork` | 2be4c338c | aea8 ACCEPT (F) |
| `flagsAttesting_of_chainSteps_of_lt_pq` | `flagsAttesting_of_chainSteps`, which keeps `Invariant` | 2be4c338c | aea8 ACCEPT |
| `processRegistryUpdates_total_of_electra` | `processRegistryUpdates_total_of_pq` | 352c4ac1e | 8a4e ACCEPT-WITH-CHANGE |
| `getBaseRewardTotal_le_of_lt_pq` | `getBaseRewardTotal_le_deficit` | 13a03f1ab | a5f9 ACCEPT-WITH-CHANGE |
| `reserveIssuanceAt_of_lt_pq` | `reserveIssuanceAt_eq`; the PQ arm of `RunBounded` waits for the run charge | 24125eaa2 | a5f9 ACCEPT |

The siblings `stepKeeps_processRegistryUpdates_of_pq`, `registryLifecycle_processBlock_atFork` and `registryLifecycle_advanceSlot_atFork` are public from this audit (r382).


## Forced rows: the evidence for each (r394 audit)

Each public theorem below takes a `… < .pq` binder because its statement is false at PQ, is about an object PQ removes, or is a pre-PQ fact by design.
Spec lines are in `specs/_features/pq/` of ethlabs consensus-specs `pq-fast/gloas-min` at `71f90794f`.
The landing commit is the one that added the binder.
A row marked "no kernel control yet" rests on the cited reason only.
The review column links the verdict for each row.

| Theorem | Evidence | Landed | Review |
|---|---|---|---|
| `getActiveValidatorIndicesChecked_eq_error` | broken: from PQ the checked read returns the record indices unconverted (`Accessors.lean:213–214`), so it never overflows; control `eq_error_fails` (`3bbb83988`) | `75c7db9d2` | aea8 ACCEPT |
| `lt_of_getActiveValidatorIndicesChecked_ok` | broken: as the row above; success bounds no position; control `lt_ok_fails` (`3bbb83988`) | `75c7db9d2` | aea8 ACCEPT |
| `dutiesResponse_sync_unknown` | removed: no sync committees (beacon-chain.md:220) | `d47bd19c4` | aea8 ACCEPT |
| `bootstrapFor_ok_of_reachable` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | aea8 ACCEPT |
| `bootstrapFor_error_iff_of_reachable` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | aea8 ACCEPT |
| `reservedReplay_upgrades` | cut broader than forced, being widened (r410 item 1): `upgrade_lowers_assigned_exit` breaks a registry equality the proof reads, not the replay conclusion, and a PQ to PQ `processUpgrades` is the identity | `1905b7c8c` | aea8 REJECT as forced |
| `singleAttesterSlashing` | removed: PQ indexed attestations carry `XMSSSignatures` (beacon-chain.md:495) | `29229a911` | aea8 ACCEPT |
| `Step.balanceEvents_no_reserve` | by design: reserve events start at PQ | `8af1dc0ca` | aea8 ACCEPT |
| `xmssVoteCalls_before` | by design: no XMSS call before PQ | `0785096f4` | aea8 ACCEPT |
| `xmssHeaderCalls_before` | by design: no XMSS call before PQ | `2fe5b7e35` | aea8 ACCEPT |
| `charge_activated` | broken: `exitUnseatedEntrants` gives an existing validator a finite exit while its activation is `FAR` (`EpochUpdates.lean:173–182`), and an unregistered pending validator can likewise get one at the upgrade; a validator created already exited has no input lookup for `site`; no kernel control yet | `33b496ab5` | aea8 ACCEPT-WITH-CHANGE |
| `Run.charge_of_exit` | broken: the losing admission creates a validator already exited with no charge (`EpochPending.lean:63–69`), and the upgrade rewrites a finite exit with no new charge at the new epoch (control `upgrade_lowers_assigned_exit`) | `88c373f90` | aea8 ACCEPT-WITH-CHANGE |
| `onPayloadAttestationMessage_from_block` | removed: blocks carry no payload attestations (beacon-chain.md:222–225) | `909674fcb` | aea8 ACCEPT |
| `notifyPtcMessages_of_zero` | removed: blocks carry no payload attestations (beacon-chain.md:222–225) | `5d37b687b` | aea8 ACCEPT |
| `syncCommitteeAtSlot_of_period` | removed: no sync committees (beacon-chain.md:220) | `646cf9943` | aea8 ACCEPT |
| `lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | aea8 ACCEPT |
| `isValidIndexedAttestation_of_fastAggregateVerify` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | aea8 ACCEPT |
| `isValidIndexedAttestation_constructAggregateOfSingleAttestations` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | aea8 ACCEPT |
| `validateAggregateInCommittee_constructAggregateOfSingleAttestations_eq_accept` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | 8a4e ACCEPT |
| `AttestationSignature.bls_ofBls` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT |
| `mapM_sign_eq_of_forall₂` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT |
| `fastAggregateVerify_getAggregateSignature` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT |
| `constructAggregateOfSingleAttestations_spec` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT |
| `honestAttestation_exists_ok` | removed: the BLS aggregate (beacon-chain.md:133–134); the helper refuses at PQ before committee lookup | `6818efcf9` | 8a4e ACCEPT |
| `verifyExecutionPayloadBidSignature_of_sign` | removed: the bid is checked with the builder's registered XMSS key, not its BLS key (beacon-chain.md:679–682, 2332–2340) | `59163810e` | 8a4e ACCEPT-WITH-CHANGE |
| `verifyExecutionPayloadEnvelopeSignature_of_sign` | removed: the envelope uses the proposer's XMSS key for a self-build and the builder's XMSS key otherwise (beacon-chain.md:690–693, 2307–2322) | `57e7b6f59` | 8a4e ACCEPT-WITH-CHANGE |
| `honestSlotAggregate_exists_ok` | removed: the BLS aggregate (beacon-chain.md:133–134); the helper refuses at PQ before committee lookup | `aecb18f09` | GPT ACCEPT, `aecb18f09` |
| `verifyBlockSignature_of_getBlockSignature` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | 8a4e ACCEPT |
| `processRandao_ne_invalidRandaoReveal` | removed: the RANDAO reveal is a VRF proof (beacon-chain.md:520) | `bca743201` | 8a4e ACCEPT-WITH-CHANGE |
| `validatePtcMessage_getPayloadAttestationMessageSignature` | removed: PTC votes stay but carry leanXMSS signatures (beacon-chain.md:133–134, 222–225) | `909674fcb` | 8a4e ACCEPT |
| `isValidProposerPreferencesSignature_of_sign` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `8d49521ae` | 8a4e ACCEPT |
| `getSignedProposerPreferences_ok` | the BLS duty; the PQ duty is `getSignedProposerPreferencesXmss` (pq-orbit-swarm task 336), and the BLS function throws `.noXmssSigner` at PQ | `8d49521ae` | 9762 REJECT as forced; the PQ translation awaits review |
| `stateForkAtSlot_gindices` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT |
| `lightClientGindices_eq_of_glamsterdam_le` | removed: no sync committees (beacon-chain.md:220) | `fcd9b4289` | Claude only; GPT owed |
| `getLcExecutionRoot_rebuild` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT |
| `LightClientHeader.isValidLightClientHeader_toGloas` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT |
| `LightClientHeader.isValidLightClientHeader_upgrade` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT |
| `activeKept_upgradeNext` | broken: the upgrade reassigns epochs; see `upgradeNext_validators_of_electra` and control `upgrade_lowers_assigned_exit` (`8fd8e28e0`) | `20f04ebfc` | 9762 ACCEPT |
| `upgradeNext_validators_of_electra` | broken: the upgrade lowers the assigned exit 14 to 10 (control `upgrade_lowers_assigned_exit`) | `5039fb50a` | 9762 ACCEPT-WITH-CHANGE |
| `isValidIndexedAttestation_lt_size` | broken, not removed: the PQ check reads the registrations with a zero-key fallback and never indexes `state.validators` (beacon-chain.md:878–904, 1042–1049; `Transition/Block.lean:181–206`, `Xmss.lean:20–25`), so success does not bound the indices by the registry; no kernel control yet | `343763a6a` | 9762 ACCEPT-WITH-CHANGE |
| `RecordsKept.of_lt` | by design: no attester records before PQ | `96b18c81c` | 9762 ACCEPT |
| `randaoRevealValid_of_lt_pq` | removed: the RANDAO reveal is a VRF proof (beacon-chain.md:520) | `eb2e09a34` | 9762 ACCEPT |
| `Run.split_firstPq` | by design: the split at the first PQ state | `d3b694f82` | 9762 ACCEPT |
| `Run.split_ne_far` | by design: the crossing-to-endpoint corollary of the first-PQ split; it consumes the crossing and the PQ suffix and bounds the PQ endpoint cursor | `d3b694f82` | 9762 ACCEPT-WITH-CHANGE |
| `processUpgrades_validators_of_electra` | broken: controls `upgrade_lowers_assigned_exit`, `upgrade_assigns_exit_without_churn` (`8fd8e28e0`) | `07f6a344a` | GPT pending |
| `processUpgrades_retained_data` | broken: as the row above | `07f6a344a` | GPT pending |
| `advanceSlotAcross_consolidationQueue` | broken: control `admission_moves_consolidation_queue` (`8fd8e28e0`) | `07f6a344a` | GPT pending |
| `departure_charges_le_window_electra_cap` | broken: controls `upgrade_assigns_exit_without_churn`, `admission_moves_consolidation_queue` (`8fd8e28e0`) | `07f6a344a` | GPT pending |
| `queueCarry_le_of_tail` | broken: as the row above | `07f6a344a` | GPT pending |
| `ReserveRaised.eq_of_lt` | by design: no reserve before PQ | `09036f696` | a5f9 ACCEPT (F) |
| `OutsideReserve.of_lt` | by design: no reserve before PQ | `09036f696` | 9762 ACCEPT |
| `Run.outsideAll_of_lt` | by design: no reserve before PQ | `09036f696` | 9762 ACCEPT |
| `activatedEligible_processRegistryUpdates_prePq` | by design: the pre-PQ half of Q | `b925babe6` | 9762 |
| `activatedEligible_processEpoch_prePq` | by design: the pre-PQ half of Q | `b925babe6` | 9762 |
| `Run.activatedEligible_firstPq` | by design: the step into PQ | `b925babe6` | 9762, through the reviewed step lemmas |
| `updateRegistryEntryElectra_breaks_of_finalized_far` | by design: a control for the forks from Electra to Heze | `b925babe6` | a5f9 ACCEPT |
| `processRegistryUpdates_ok_of_electra` | broken: an expired attester record with no validators and no seat candidates; PQ prunes it before the empty fold (`Transition/EpochUpdates.lean:129–136,144–181`); reason, no kernel control yet | `6e6936b5c` | a5f9 ACCEPT-WITH-CHANGE |
| `processRegistryUpdates_invariant_of_electra` | broken: P = "attester records equal the input records" holds for every per-entry write, but PQ prunes an expired record; no kernel control yet | `6e6936b5c` | a5f9 ACCEPT-WITH-CHANGE |
| `hysteresis_of_updateHysteresisAt` | broken: an active, seatless compounding validator at 32 ETH effective and 40 ETH actual stays at 32 ETH; no kernel control yet | `6e6936b5c` | a5f9 ACCEPT |
| `processEffectiveBalanceUpdates_hysteresis` | broken: the same seatless validator; `Hysteresis.up` would demand 40 ≤ 33.25 ETH; no kernel control yet | `6e6936b5c` | a5f9 ACCEPT |
| `NearExitKept.transport_of_split` | by design: starts before PQ and splits at the first PQ state | `3d3501c02` | a5f9 ACCEPT |
| `processDepositRequest_of_fusaka` | broken: a mismatching XMSS request leaves the state unchanged; no kernel control yet | `75ab0a830` | a5f9 ACCEPT |
| `processDepositRequest_ok` | broken: the slot-7 request, checked by Lean reduction | `57ae316d2` | a5f9 ACCEPT |
| `parentRequestsRoot_of_before` | broken: a pre-Heze parent with a PQ child and one voluntary exit; the PQ branch returns `tooManyOperations 1 0` (historical prefix check at `41ec304f`) | `646cf9943` | a5f9 ACCEPT-WITH-CHANGE |
| `parentRequestsRoot_of_not_before` | broken: for a Heze parent before PQ, one preregistration makes the root return `tooManyOperations 1 0`; no kernel control yet | `646cf9943` | a5f9 ACCEPT-WITH-CHANGE |
| `applyParentExecutionPayload_ok` | broken: a successful application with one fresh preregistration grows the array from 0 to 1; no kernel control yet | `0ac4f881e` | a5f9 ACCEPT-WITH-CHANGE |
| `initiateValidatorExit_registeredEligible` | broken: the `slashValidator` witness at `263eb5fe` runs through it | `8f8d23e78` | reviewed, family not stated |
| `queueConsolidation_registeredEligible` | broken: the source keeps its registration with a finite exit; no kernel control yet | `b72c4bbb6` | a5f9 ACCEPT |
| `slashValidator_registeredEligible` | broken: executable witness at `263eb5fe` | `b72c4bbb6` | reviewed, family not stated |
| `processBlock_registeredEligible` | broken: a block slashing; control `blockSlashing_not_registeredEligible` (`3bbb83988`) | `b72c4bbb6` | reviewed, family not stated |
| `processRegistryUpdates_registeredEligible` | broken: executable witness at `263eb5fe` | `b72c4bbb6` | reviewed, family not stated |
| `registryLifecycle_upgradeNext` | broken: the upgrade lowers an assigned exit 14 to 10; record-level control `upgrade_lowers_assigned_exit` (`8fd8e28e0`), not a whole `upgradeNext` run | `b72c4bbb6` | a5f9 ACCEPT-WITH-CHANGE |
| `writesRegistry_processDepositRequest` | broken: the slot-7 request, checked by Lean reduction | `20ca840a8` | OpenAI ACCEPT, `3dc3d9cbd` |
| `processEffectiveBalanceUpdates_effectiveBalance_eq` | broken: owner kernel check, 35 versus 32 ETH | `db6010b0e` | OpenAI ACCEPT |
| `processEffectiveBalanceUpdates_effectiveBalance` | broken: the same kernel check | `db6010b0e` | OpenAI ACCEPT |
| `processEpoch_earliestConsolidationEpoch` | broken: a newcomer taking a free seat books consolidation churn (`Transition/EpochUpdates.lean:144–169`, `Transition/PqDeposits.lean:40–51`), and the rest of the epoch cannot undo it; no kernel control yet | `9084ac0a5` | a5f9 ACCEPT-WITH-CHANGE |
| `topicBound_eq_pectra` | broken: without the removed size cap, a PQ attester slashing has a larger type, 632291608 bytes on mainnet against 2097616 at Electra, and a PQ subnet attestation is the XMSS `SingleAttestationPq` ([entry](#gossip-count-checks-and-size-caps-removed-5642)); evaluated, no kernel control yet | `work/caspar/pq-pin-gossip` | GPT pending |
| `FlagsAttesting.of_lt_pq` | by design: vacuous before PQ | `2be4c338c` | aea8 ACCEPT (F) |

## The consolidation bounds of an epoch read the seat pass at `.seats`

From [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md) the seat pass runs as its own stage, after the pending deposits and consolidations. A pending deposit books no consolidation churn.
- `EpochStage.Edge.earliestConsolidationEpoch_eq` and `EpochStage.Edge.consolidationBalanceToConsume_eq` (`Totality/EpochExits`) take the auto-param `seats : .pq ≤ fork → stage ≠ .seats`, because the seat bookings write both fields. Every concrete stage discharges it by `decide`.
- `replaceSmallestAttestingValidator_consolidationCursor`, `applyPendingDepositPq_consolidationCursor` and `processPendingDepositsPq_consolidationCursor` are retired with their functions.
- `processEpoch_consolidationCursor_le` keeps its statement. The seat bookings fill both lists:
  - `refill` holds the first `min MAX_ACTIVE_VALIDATORS size` bookings;
  - `deposits` holds the rest, at most `MAX_PENDING_DEPOSITS_PER_EPOCH` of them, since the seat input has at most that many new validators.
- Accepted at r557.

## The mainnet block step reads the 8192 ETH cap

- **Declarations:** `BlockStep.mainnet` and `blockStep_covers_mainnet` (`Totality/ChainRun`).
- **Before:** the step assumed `Preset.mainnet.largestEffectiveBalance = 2048 ETH`. A departing validator cost 0.5 ETH, the departure bound was 19 million ETH, and the chain's allowance raised the load by `2^24`.
- At the 8,192 ETH cap, a departure costs 1,998,463,598 Gwei before PQ and 2,072,480,768 Gwei from PQ.
  At a top load of 21,004,288, the PQ chain allowance is 43,530,982,925,533,184 Gwei.
  The pre-PQ chain keeps its 42 million ETH allowance.
  On a mixed run, the legacy 6,500-epoch theorem charges rewards by fork: 6 ETH an epoch before PQ and 6,074,254,013 Gwei from PQ.
- **Slashing reader:** `Includable.processAttesterSlashing_single_slashed_or_accepted_at`
  takes `BlockStep.Covers` at `x.fork`, the fork of the block that carries the slashing.
  It keeps its `x.fork < .pq` premise.
- **Reason:** at the old load, 37,781,504 departures at 2 ETH need 75.5 million ETH. Then the supply at the top of the chain is 1.14 x 10^17 Gwei, above the 0.75 x 2^57 = 1.08 x 10^17 that the hysteresis ratio allows at a budget of `2^57`. Halving the allowance load gives 80.1 x 10^15 Gwei, 74% of that room.
- **Narrowing:** a mainnet chain may raise the load by at most `2^23` (8.4 million validators and pending deposits), where it could by `2^24`. Its deposits stay at most a million ETH, so this is eight times what the deposits can add.
- `ExitCarry` uses the Electra cap only before PQ in its private `charge_amount_le`: 4,096 ETH fits the 8,192 ETH PQ cap but exceeds 2,048 ETH; the sole caller already ends before Gloas, so public coverage is unchanged (r987l).

## One slot's committees hold at most the ceiling of the attesting set over the slots of an epoch

- **New:** `size_slotCommitteeMembers_le_ceil`, `size_slotCommitteeMembers_le_of_attestingSet` and `size_slotCommitteeMembers_le_mainnet` (`Proofs/Transition/Totality/PtcWindow`). No existing statement changes.
- From PQ the core and the orbit are shuffled together and cut by position, so the members of one slot's committees number at most `⌈(|core| + |orbit|) / SLOTS_PER_EPOCH⌉`, for any committee count.
- On mainnet that is 256, from `CORE_SIZE + ORBIT_SIZE = 8192` over 32 slots.
- **Premise:** the mainnet statement takes `|core| ≤ CORE_SIZE` and `|orbit| ≤ ORBIT_SIZE` as premises. They are a run fact: `AttestingSetsSized` and `Run.attestingSetsSized` (`Proofs/Transition/AttestingSetsSized`), proved by induction from the upgrade, and `size_slotCommitteeMembers_le_of_sized` gives 256 from them.
  - The upgrade writes a core of at most `CORE_SIZE` entrants and an orbit of `min ORBIT_SIZE (pool size)`.
  - An update keeps the core of the set before it, less the validators that left, and each entrant takes a free seat or replaces a member, so the new core is at most `max CORE_SIZE (core before)`. The orbit is redrawn at `ORBIT_SIZE` at most.
  - Every other step keeps each set that it reads.
- `AttestingSetUpdateTotal` and `AttestingSetsSized` elaborate. The import root `EthLib.Consensus.Proofs` is **unbuilt on pq-ring 9fd41f501**: LeakFloor, StakeMovement, MarginFall, ConfirmedCalls, HonestProposalHead and SeatDebits block it.

## The ring counts core stake for justification

Ring spec `bc90a2e25` counts only the core of each target's epoch toward justification.
It compares both votes with the current epoch's core balance, floored at one effective balance increment.
Weak subjectivity and the fast confirmation rule's estimate of justification also use core stake.
Committees and rewards still include the orbit.

A core that empties during a leak can take entrants within its budget.
Before justification reaches PQ, fork choice counts only the core of the justified state.
PQ puts attestations on subnet zero and leaves the wire width of `Attnets` unchanged.

The r991 form covers these rules.

## PQ deposits do not verify a BLS signature

Ring spec `2f7a0fe35` applies a pending deposit for a fresh validator without a signature check.
It still exits a new validator that does not register an XMSS key.
`DepositsWitnessed.keys` therefore records a non-BLS withdrawal prefix as the PQ alternative to a valid signature; it requires no XMSS key on that path.
A new BLS-named builder also receives the deposit without a signature check and starts its exit.
This applies whether the builder takes a fresh slot or reuses one.
`BuilderDebtSettled` covers this immediate exit (`06c2a0676`): a fresh slot had no builder, a reusable slot had zero balance, and registration preserves both pending queues.

`processBuilderDepositRequest_of_invalid` takes `fork < .pq`.
The conclusion fails from PQ because an invalid signature no longer prevents a new builder deposit.
The sum, registry frame and size theorems keep their statements.
No Lean caller reads this theorem.

`createsValidator_true` and `createsValidator_false` distinguish non-BLS and BLS withdrawal prefixes.
`applyPendingDeposit_new_arms`, `applyPendingDeposit_new_cases` and `applyPendingDeposit_cases` carry that distinction at PQ.
Only the invalid-signature arm of `DepositDroppable` needs `fork < .pq`; the BLS-credential arm still applies from Heze.
A fresh non-XMSS key with execution credentials and an invalid signature is created and exited at PQ, not dropped.

## The ring breaks core entry ties with the epoch seed

Ring spec `a8b0e5ed6` ranks higher balances first.
It breaks ties by the first eight bytes of SHA-256 over the orbit seed and validator index.
Both the index and the eight hash bytes use little-endian order.
It breaks any remaining tie by the validator index.

An equal-balance entrant can take an occupied seat if it outranks the holder.
The budget still pays the full balance of that entrant.
The upgrade uses its own epoch to rank both cores and each set's epoch to draw its orbit.

The functions `getCoreEntrants`, `getLowestBalanceCoreValidator`, `canEnterCore`, `enterCore`
and `admitEntrants` now take the epoch.
The ranking reads `getSeed state epoch DOMAIN_ORBIT`.

r1001 supersedes the strict balance comparison in the core-displacement proof.
The rank readers take the ranking epoch and derive a non-strict balance comparison from strict rank.
The public displacement budget bound keeps its statement.
The proof readers are unbuilt on this executable mirror.

## The ring keeps upstream's execution request positions

Ring spec `6484e9597` places validator preregistrations at position 7 and voluntary exits at 9.
Position 8 reserves a place for builder preregistrations.
The SSZ field order, root and generalized indices follow this layout.
The EIP-7685 encoding and request processing order stay the same.
`getExecutionRequestsList_exists_ok` now reads the SSZ fields in their new order.

Ring spec `fe547060b` names the limit `PREREGISTRATIONS_LIMIT`.
The preset and Beacon API use that name with the same values.

Ring spec `c2c712dc8` removes `syncnets` from PQ MetaData and the ENR.
GetMetaData v4 uses the PQ layout, and v1 through v3 keep their layouts.
`MetaData.names_nodup` describes the field only from Altair until PQ.
`keysAt_mono` requires that the later fork keeps the key.
The writer and reader round-trip returns `syncnets` only from Altair until PQ.
`MetaData.names_nodup` uses `duringNames .altair .pq fork ["syncnets"]` in place of `sinceNames .altair fork ["syncnets"]`.
`keysAt_mono` gains the condition `k ≠ .syncnets ∨ g < .pq`, since the Altair key does not persist in a PQ ENR.
`metadataFork_eq_some_iff` keeps its statement, because version 4 identifies PQ.

The fixtures use ring spec `a8195ff42`.
The seeded-rank controls check how many seats refill without assuming the lowest index wins a tie.

### PQ uses one attestation subnet

Ring spec `bc90a2e25` drops the aggregate, voluntary exit and BLS change topics.
It also drops the sync committee and light client topics.
The attestation topic is `beacon_attestation_0`.
The subnet calculation still checks the committee product and sum before taking the modulus.
Subscriptions produce one zero per subscription index, so two indices give `[0, 0]`.

`gossipTopics_beaconAttestation`, `computeSubnetForAttestation_lt` and
`computeSubscribedSubnets_ok` give subnet zero at PQ and the configured bound before PQ.
`gossipTopics_gloas` describes the topic list only before PQ.

`validateSingleAttestationPq_eq`, `_eq_accept` and `_ignored` no longer assume a successful subnet calculation.
The PQ validator compares the message's topic with subnet zero directly.

### PQ caps a block at 16 attestations and subscribes to one subnet

Ring spec `a76ac920d` adds `MAX_ATTESTATIONS_PQ` (16, in both presets) and uses it from PQ in place of `MAX_ATTESTATIONS_ELECTRA` (8).
`parameters` gives `MAX_ATTESTATIONS_PQ` as `MAX_ATTESTATIONS` from PQ, so the progressive list `body.attestations` is bounded by 16, and `computeBlockAttestations` stops opening groups at 16 (`maxAttestations_of_pq`, `maxAttestations_presets`).
`Attestations` is a progressive list, so the root of a block with at most 8 attestations does not change.
The preset and the Beacon API config name `MAX_ATTESTATIONS_PQ`.

Ring spec `2536cc1d6` adds `SUBNETS_PER_NODE_PQ` (1) to the config.
From PQ `computeSubscribedSubnets` takes it in place of `SUBNETS_PER_NODE`, so mainnet PQ returns `[0]`, not `[0, 0]` (`computeSubscribedSubnets_mainnet_pq`).
`Attnets` keeps its `ATTESTATION_SUBNET_COUNT` bits, so the ENR and `MetaData` readers do not change.

Statement changes (**cross-family (GPT) review pending**):

- `OperationsGloasRun.attestationsBounded` reads `≤ (parameters preset fork).MAX_ATTESTATIONS` in place of `≤ MAX_ATTESTATIONS_ELECTRA`.
  The old bound is false at PQ: by `maxAttestations_presets` the type of `body.attestations` admits 16 attestations, and a block with 9 passes the type and breaks the bound.
  Before PQ the two bounds are equal.
- The `counted` premises of the honest-block theorems in `Proofs/HonestBlock` read the same parameter.
  They are premises, so at PQ they now ask for 16, not 8.
- `CollectedGroups`, `computeBlockAttestations_caps` and the other collector theorems of `HonestBlockAttestations`, `HonestBlockAttestationCap` and `HonestBlockAttestationOrder` read `MAX_ATTESTATIONS_PQ`.
  The collector of validator.md opens a group only below that cap, so the old conclusion `≤ MAX_ATTESTATIONS_ELECTRA` does not follow from the new spec.
  `timelyFit` now asks `integer_squareroot(SLOTS_PER_EPOCH) ≤ MAX_ATTESTATIONS_PQ`.
  It reads the fork's own attestation cap.
  On mainnet and minimal that cap grows from 8 to 16, so the premise is weaker there.
  For a preset whose PQ cap is below its Electra cap, it is stronger.
- `exists_honestBlock_gathersVotesPq` keeps its statement, and `ProposalConditions.capacity` already reads `parameters`, so its gap bound is now 16 slots at PQ, not 8.
- `computeSubscribedSubnets_ok` reads `SUBNETS_PER_NODE_PQ` at PQ, in its length and in the `2^63` premise.
  The old length `SUBNETS_PER_NODE` is wrong at PQ with the mainnet value 2.
- `parameters_of_fusaka` (`ExitCharges.lean:307`) gains the premise `early : fork < .pq`.
  The old statement is false at PQ: by `maxAttestations_presets`, `MAX_ATTESTATIONS` is 16 at PQ and 8 at Fusaka.
  Nothing reads it.

`ATTESTATION_SUBNET_COUNT_PQ` (1) is in the configs of the spec at `7122a2a9d`, and Lean does not read it: `computeSubscribedSubnets` and `computeSubnetForAttestation` hard-code 1 for it (`Gossip/Topics.lean:189`, `:238`).
It stays implicit as 1, and this change adds no `Config` field for it.

### PQ sizes the mainnet payload committee at 32

Ring spec `50b6e6f2f` sets `PTC_SIZE_PQ` to 32 on mainnet (it was 128), and keeps 8 on minimal.
`ptcPq` (`PTC_SIZE_PQ ≤ PTC_SIZE`) and the load room `max PTC_SIZE PTC_SIZE_PQ * load < 2^64` of `RunConditions` keep their statements, and the mainnet witnesses hold with the new value.
`ptcRoom_presets`, `computePtc_ok`, `processPtcWindow_ok`, `initializePtcWindow_ok`, `ptcCounts_le_size` and the `UpgradeNext` bound are parametric in the size, so no statement changes.
No claim or control reads exactly 128 PQ seats any more.

The live payload thresholds read the length of the stored vote list, as Gloas does and as the spec inherits it at `1747ff569`.
`payloadThresholds_follow_votes_size` checks this with lists of 5 and 8 votes, where the preset threshold would give no winner, and where 4 of 8 votes sit on the boundary of the data availability threshold.
The only readers of `ptcThreshold`, a fixed half of `PTC_SIZE`, are `payloadTimeliness_of_verified_of_size` and `payloadDataAvailability_of_verified_of_size`.
Both require `votes.size = PTC_SIZE`, so they apply before PQ and nowhere else, and `ptcMajority_not_both` keeps its statement.

### PQ accepts a signature at any XMSS leaf

Ring spec `f7f5bf997` drops `XMSS_RESERVED_LEAVES`, so `xmss_verify` accepts a signature at any leaf that its key verifies.
`leanXmssVerify` decodes the key and the signature and returns `SingleTree.verify`, with no test of the leaf.
The `XMSSLeafCounter` example in validator.md is guidance for a signer, so it is not an apply-time rule and Lean does not model it.
The guide's leaf 0 for the proof of possession of EIP-8483 stays a signer convention, not a check.

Statement changes (**cross-family (GPT) review pending**):

- `honestXmssBlockSignature_of_honestSigner` drops its premise `XMSS_RESERVED_LEAVES.toNat ≤ leaf.toNat`.
  The premise was needed while the verifier rejected leaves below `2^15`: a block signed at leaf 0 did not verify.
  The theorem now holds at every leaf, as `verify_sign` gives, and the proof reads no leaf.
- The `xmssSigns` premises of `exists_signed_of_processBlock`'s PQ arm and of `exists_honestBlock_gathersVotesPq` drop the same conjunct.
  Both premises are weaker, so the theorems cover more signers.
- The known-answer cases `general/pq/xmss/verify/verify_leaf_32256` and `verify_leaf_32767` now expect `true`.
  So do the three signature cases at leaf 32,767, renamed `self_build_high_leaf`, `high_leaf` (PTC message) and `high_leaf` (proposer preferences).
  The generator writes them from `bda788d40` with the lines of `f7f5bf997` that drop the leaf test, pinned as consensus-specs `2a84dcf61`.
  The state layout of the fixtures is that of `bda788d40`, which `f7f5bf997` does not descend from, so the cases are not generated at `f7f5bf997` itself.
  The four `xmss_verify` cases have the same bytes at `f7f5bf997`, and no other file of the fixtures changes.
  `2a84dcf61` is an interim pin, kept on consensus-specs branch `work/fradamt/ring-any-leaf-bda788d40`.
  The key-model landing regenerates these cases at the final ring pin and removes it.
  The test key starts at leaf 32,256, so no fixture signs below that leaf.

### PQ checks attester slashing ranges before signatures

Ring spec `eff870613` checks both index ranges and finds a slashable validator before validating either indexed attestation.
`validateAttesterSlashing_eq` gives that order at PQ and keeps the pre-PQ order.
Its `_eq_accept` and `_ignored` readers keep their statements.
The proof-side comparison `validateAttesterSlashingCheapFirst_withoutReason` still compares outcomes without reasons.

### The payload window refuses a drawn epoch that ends at slot 2^64 - 1

Spec `3d396fa7a` `process_ptc_window` (gloas/beacon-chain.md, which PQ inherits) draws `range(start_slot, start_slot + SLOTS_PER_EPOCH)`.
Its end is a 64-bit sum, so the epoch two after the current one (with `MIN_SEED_LOOKAHEAD = 1`) is refused when its last slot is 2^64 - 1.
`processPtcWindow` checked each slot alone and accepted it; it now fails with an overflow, and `processPtcWindow_eq_error_of_end` states this.
`processPtcWindow_minimal_last_slot` (minimal, current epoch `2^61 - 3`) and `processPtcWindow_mainnet_last_slot` (mainnet, 32 slots, current epoch `2^59 - 3`) are new theorems for the two edges.
`initialize_ptc_window` adds an index below `SLOTS_PER_EPOCH` to the first slot and has no such end, so `initializePtcWindow` keeps its check.
At minimal (8 slots, lookahead 1), the current epoch `2^61 - 3` fails and `2^61 - 4` runs; the Python test `test_ptc_window_needs_the_end_of_the_drawn_epoch` runs both.
`processPtcWindow_ok` and `processEpoch_total_of_pq` take `slotRoom` strictly below 2^64.
`processEpoch_total_of_electra` keeps `slotRoom` at most 2^64 and adds `gloasRoom`, which asks the strict bound from Gloas on, so Electra and Fulu keep their earlier hypothesis.
The run conditions (`RunConditions.slotRoom`) already were strict.
Cross-family (GPT) review clean at `77e741673` (r1172).

### PQ checks attester slashing structure before the slashable validator

Ring spec `536d5326b` adds a loop to `validate_attester_slashing_gossip`, between the index ranges and the slashable validator.
For each indexed attestation, first one and then two, it rejects an attestation with no indices, with indices that are not sorted and unique, and with a signature whose length is not one `XMSS_SIGNATURE_SIZE` for each index.
`indexedAttestationStructure` states the three checks, and `validateAttesterSlashing` runs it from PQ.
No signature is verified before it, and none changes.

Statement changes (cross-family (GPT) review by 9762; its findings are fixed, and its recheck of `2e1abaf3e` is clean, r1185):

- `validateAttesterSlashing_eq` has the two structure checks in its PQ chain, after the second range and before the slashable validator.
  The old chain is false at PQ: for a first attestation with unsorted indices and no slashable validator in the intersection, the old chain rejects with "no slashable validators in intersection", and the new rule rejects for the order of the indices (`validateAttesterSlashing_structure_first`).
- `validateAttesterSlashingCheapFirst` takes its shape checks from `attestationShapes`: the structure checks from PQ, `indicesWellShaped` before.
  `validateAttesterSlashingCheapFirst_eq` states that chain.
  At PQ the cheapest order is now the topic itself, reasons included (`validateAttesterSlashingCheapFirst_eq_of_pq`).
  Before PQ the old reasons stay, so `validateAttesterSlashingCheapFirst_withoutReason` is the comparison there, and it keeps its statement for every fork.
  `validateAttesterSlashingCheapFirst_eq_accept_iff`, `validateAttesterSlashing_ignored` and `validateAttesterSlashing_eq_accept` keep their statements: an attestation that checks as valid passes the structure checks (`structure_of_valid`).

Competing failures (kernel-checked, `Proofs/Gossip/AttesterSlashingFailures`):

- Within one attestation the first failing check names the reason: no indices, then order, then signature length.
- An index out of range in the second attestation beats a structure failure of the first, since both ranges are checked before any structure (`validateAttesterSlashing_range2_before_structure`).
- A structure failure of the first attestation beats one of the second, and either beats a missing slashable validator and an invalid signature.
- An attestation with no indices is never rejected for it: the slashing names no common validator.
  So the topic ignores it first when the combined signature count fits (`validateAttesterSlashing_of_empty`).
  When the count does not fit, the topic rejects for too many signatures before it ignores.
  The reject for no indices is unreachable in the topic.
- The four lemmas that stop at a failure before any signature is verified take no validity premise.
  `validateAttesterSlashing_structure_first`, `validateAttesterSlashing_structure_second`, `validateAttesterSlashing_structure_both` and `validateAttesterSlashing_range2_before_structure` no longer assume `isValidIndexedAttestation … = .ok valid1` and `… = .ok valid2`: the topic returns before it calls either one.
  Each holds for more slashings than a statement with those two premises.

## The orbit v2 control reads the 144-bit wire

`OrbitV2Control` uses 36-byte preregistered keys and 72-byte validator registration data.
It still shows the two different late registrations at eligibility epoch 13 with finality at epoch 10.
The change adapts the historical control to the current carrier and changes only the widths.

## Direct accountable safety bounds core stake at PQ

At ring spec `613c2731b` a quorum counts the core of its target epoch, so direct accountable safety at PQ bounds the unslashed core stake at `x`, not the active stake.
The Lean bound subtracts the observed drift of the two tails (`derivedDrift`), measured on those sets.
The target conclusion of r1015, a third of the core stake slashable less core churn including refills, waits for the a priori bound `AccountableDriftBoundPq`.
The r1009 form and its addendum give the changes, and r1008 gives the FFG readers that it reads.

- `refKeys` is the unslashed keys of `justificationVoters` at the current epoch, and `recentRefKeys` adds the previous epoch's. At PQ these are the current core and the current and previous cores. `refKeys_of_lt` and `recentRefKeys_of_lt` give `unslashedKeys` and `recentKeys` before PQ.
- `quorum_voters_recent` and `view_voters_recent` conclude `⊆ recentRefKeys`.
- `accountableKeys`, `AccountableOrHashEvidence`, `stateDriftOn` and the reference subset of `accountable_safety_at_calls_reference` read `refKeys` and `recentRefKeys`. The weights are still effective balances.
- `ReducedIdentity` requires `c ⊆ refKeys x` and `c ∩ recentRefKeys y = ∅`, and `reducedDrift` measures `refKeys x \ c`. Neither has a fork guard.
- `ReducedTransferProducer` bounds the stake of `refKeys x \ c`. It has no fork guard (r1020 item 2).
- `signedConflictKeys` filters `refKeys x`, and `accountable_safety_signed` and `accountable_safety_signed_third` bound `stake (refKeys x)`. They have no fork guard. The `_of_beforePq` variants keep `unslashedKeys` through `refKeys_of_lt` (r1020 item 3).
- `StakeMovement.stake_le_add_referenceLoss` takes its honest validators among the current FFG voters (`justificationVoters`) at `x` and at `w`, in place of the active validators. It has no fork guard (r1020 item 1). From PQ an orbit-only honest validator can lose balance with the core unchanged, so a bound over the active validators fails against the core `referenceLoss`. Its reader `quorum_of_stakeMargin` is before Gloas, where the voters are the active validators. The private `MarginFall.fall_le_loss_add_boundary` takes `fork < .pq`, which its caller has.

An arithmetic counterexample, not a checked trace, shows that a bound on the active stake fails at PQ.
Take a core {A} of 32 ETH and an orbit {B} of 2048 ETH, where A double-votes and the core is stable.
The active-stake form of `AccountableOrHashEvidence` then states 2080 ≤ 96.
A window that crosses the upgrade stays true, because its drift charges the keys that leave the reference set.

## The checkpoint pin counts the current core at PQ

`JustifiedPinned` reads the same total and eligible voters as the call's FFG count in the pulled-up head state.
At PQ it uses the current core; before PQ it uses all active validators.

Take active stake 96, core stake 48, and eligible voter stake 24, with zero margin and reserve.
The core threshold holds because 48 < 3 * 24, but the active threshold would require 96 < 72.
This arithmetic example shows why the old threshold cannot follow from a PQ count.
The r1039 change replaces `getTotalActiveBalance` with `getTotalCoreBalance` at PQ, and `activeVoters` with `justificationVoters`.
Before PQ the statement is unchanged.

## PQ root viability is conditional on bounded core drift

The caller supplies `QuorumDriftWithin` for the current core totals and the same target voters at both endpoints.
[CoreDrift](EthLib/Consensus/Proofs/ForkChoice/FastConfirmation/CoreDrift.lean) prices removals under three run assumptions; retained balance gains remain unbounded by those assumptions.
`TargetIncluded` uses two thirds of the current core at PQ and requires target-core signers.
With active stake 96, core stake 48 and signed stake 32, the core threshold holds at equality while the active threshold fails.
Before PQ the inclusion condition is unchanged.

`removed_carry_le` bounds removed stake plus the closing entry budget by the opening budget plus churn, twice departed stake, and balance fall.
Summing consecutive updates charges the opening budget once, provided each closing budget is the next opening budget.
At the mainnet seat cap the opening is at most 8,192 ETH and churn is at most 512 ETH per update (67,108,864 / 65,536 / 2).
The 19,456 ETH departure allowance per update is an explicit, unproved `RunCoreDepartedUpTo` assumption: (2,048 + 8,192) for exits plus (1,024 + 8,192) for consolidations.
Thus one update allows up to 47,616 ETH plus fall for removed stake, ignoring the nonnegative closing budget.
That number does not bound the increase in effective balance of validators that stay in the core.
If one retained nonvoter gains `x` and all other balances and the core stay fixed, removals and forward fall are zero, but the drift inequality needs `2*x` of reserve.
This separates the two inequalities; it does not establish a reachable violation of `pinReserve` or a mainnet margin.

For specified endpoint states and voters the minimum reserve in the drift inequality is `max(0, 2*C_W + 3*V_pulled - 2*C_pulled - 3*V_W)` in signed arithmetic.
With active totals 96 and 96, core totals 48 and 80, and unchanged signed stake 32, it is 64.
This is an arithmetic example, not a reachable trace or an evaluation of `pinReserve`.

## The PQ proposer score counts the unslashed current core

The fast-confirmation assumption `RunScoreRiseWithin` bounds the rise in the stake that the proposer score counts.
From PQ, `scoreBalances` reads the current core with `getForkChoiceIndices` and excludes slashed validators, as [`calculate_committee_fraction`](https://github.com/ethlabs-org/consensus-specs/blob/b9cc5af44/specs/_features/pq/fork-choice.md#modified-calculate_committee_fraction) requires.
Membership in the next epoch's attesting set does not enter the score.
Before PQ the score counts unslashed active validators.
The rise inequality and reserve are unchanged; the PQ rise is still a caller assumption.

## The split core's scheduled exits

- No cap persistence law → `Run.scheduledCap_kept` proves that an assigned exit keeps its credential cap along a PQ run.
  A validator with an assigned exit cannot switch to compounding.
- No split cohort → `nearExitCore` selects the supplied core's members whose assigned exit falls in `(epoch(S), epoch(S) + d]` at S.
  The state read requires no minimum booking weight.
- No cohort weight bound → `Run.splitCore_exitWeights_le` charges distinct departing members of the current split core at their caps at S for `d <= 4`.
  Each member may be weighed in a different reached state, so a later consolidation credit needs no growth allowance.
  Applying the bound to a branch ledger still requires proving membership and counting each departure only once.

No producer of `PinExitEnvelopeLaw` → `pinExitEnvelopeLaw_of_run` proves the unchanged law for runs from genesis with the headline's preset bounds.
Unlike the split-core lemma, the law uses a set of distinct indices and reads the entire pulled registry's cohort.
Membership in a held core gives an epoch of activity strictly before the exit.
At depth at most four, the exit is at most three epochs after the split, so activity before and at the exit is fixed at the split.
The validator already has an assigned exit at the split, and that epoch persists on both branches.
Its effective balance at the split cannot exceed its cap on the pulled branch, since validator caps do not fall along the run.
Each departing index therefore contributes at most its own summand in the pulled cohort.

`Execution.confirmedWalk_end_on_honest_heads_pq`, `_pq_mainnet` and `_pq_minimal`: caller supplies `exits : PinExitEnvelopeLaw …` → remove that argument.
The generic theorem constructs it from genesis, the cap order, the seed lookahead and the epoch length already in scope.
