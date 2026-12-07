# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## Signed accountable safety

`accountable_safety_signed` and `accountable_safety_signed_third` keep their stake bounds,
collision alternatives and fork domains. Write `L = shared.append left` and `R = shared.append right`.
Their signature premises change as follows:

```text
Old: checks.AggregateSoundOn (· ∈ aggregateCalls L ∪ aggregateCalls R) signed
     checks.VerifySoundOn (· ∈ verifyCalls L ∪ verifyCalls R) signed
New: checks.AggregateSoundOn (· ∈ aggregateCalls L ∪ aggregateCalls R) signed
     XmssVoteSoundOn checks (xmssVoteCalls L ∪ xmssVoteCalls R) signed
     checks.VerifySoundOn (· ∈ verifyCalls L ∪ verifyCalls R) signed
```

`aggregateCalls` now records only pre-PQ aggregate checks. The new premise covers every signer
position at an accepted PQ vote site, even when the lookup returns the zero key. If the check accepts
that position's signature bytes, its registry identity must exist and must have signed that root.
This is an assumption on actual calls, not a proof of registration or of XMSS unforgeability.
`AttestationCheck.signedIn` needs this premise on one run; `signedConflict_of_accountable` and
`accountableKeys_subset_signedConflictKeys` need it on both. When both runs end before PQ,
`accountable_safety_signed_of_beforePq` gives the old BLS interface: `xmssVoteSoundOn_before`
discharges the XMSS premise from the empty call sets. Unsigned accountable safety and
header verification do not change.

A caller discharging `XmssVoteSoundOn` from registered keys must show that each registered XMSS key
belongs to at most one validator index in each checked state. This is not lifetime uniqueness:
re-registering an index frees its old key. Uniqueness among registrations does not distinguish an
index registered with the all-zero key from an unregistered index: `getValidatorXmssPubkey` returns
the same bytes for both. If either call succeeds, the caller must establish that the identity at
that call's own index signed its root. Neither zero-key rejection nor BLS proof of possession
follows from registration.

`verifyCalls` includes accepted slashed-header checks after PQ as well as before it. To discharge
the header signature premise from key origin, a caller needs origin evidence that authenticates
the key at the executed check, including keys admitted under PQ rules, or another proof of
signature soundness for that call. Restricting `verifyCalls` to pre-PQ sites would omit real checks.

## Committee transports at PQ

From PQ, `getActiveValidatorIndices` and `getActiveValidatorIndicesChecked` use `isActiveValidatorAtFork`, which also excludes a replaced signer.
`ActiveKept` compares only `isActiveAt`, the ordinary activity, so it cannot fix the PQ index list; its meaning is unchanged.

- **Declarations:** new `isActiveAtFork`, `ForkActiveAt`, `ForkActiveKept` (with `refl`, `trans`, `mono`) and `ActiveKept.toForkActiveKept`.
  New transports: `ForkActiveAt.getActiveValidatorIndices_eq`, `ForkActiveAt.getActiveValidatorIndicesChecked_eq`, their `ForkActiveKept` forms, `CommitteesKept.of_forkActiveAt` and `getAttestingIndices_eq_of_forkActiveAt`.
  Changed: `ActiveKept.getActiveValidatorIndices_eq`, `ActiveKept.getActiveValidatorIndicesChecked_eq`, `CommitteesKept.of_activeKept`, `getAttestingIndices_eq_of_activeKept` and `CommitteesKept.of_eq`, in `Proofs/Transition/Committees`.
- **Before:** the four `ActiveKept` transports and `CommitteesKept.of_eq` held for any forks of the two states.
- **After:** `ForkActiveAt` asks that at one epoch each position gives the same answer to each state's own active-index test, with an absent position inactive.
  Its transports hold at every fork, including the overflow error of the checked list, and keep the existing mix and seed hypotheses.
  The four `ActiveKept` transports are compatibility corollaries for callers known to be before PQ.
  They take `fork < .pq`, and for two states also `post < .pq`, each defaulting to `by decide`.
  `CommitteesKept.of_eq` takes `.pq ≤ post ↔ .pq ≤ fork`, defaulting to `Iff.rfl` for one fork.
- **Counterexample:** at epoch 5 a validator with activation 0, eligibility 5 and exit `FAR` is active by `isActiveAt` but not by `isActiveValidatorAtFork .pq`.
  Kernel-checked controls: for any two PQ states whose registries are that validator and its unreplaced copy, `ActiveKept` holds, `ForkActiveKept` fails and the active indices differ.
  The same holds for a Heze and a PQ state with the replaced registry.
  With the unreplaced registry, `ForkActiveKept` holds across Heze to PQ and the indices agree.
- **Callers:** a reader at a generic fork should derive `ForkActiveAt` from its own evidence, not take the `fork < .pq` premises.
  Readers include `RunKept`, `MixesKept`, `TargetPending`, `PendingBlock`, `HonestBlockInput`, `ActiveKept:1150`, the fast-confirmation readers and `DirectSafety`; none builds on this base yet.
- **Checks:** `lake build --wfail` passes for `Proofs.Transition.Committees` and `Proofs.BeaconApi.Committees`, `check-decls` on both reports no findings, and the changed and new theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- **Review:** the OpenAI and Astra reviews of fb4aedba5 approve `CommitteesKept.of_eq` and accept the four `ActiveKept` transports as compatibility corollaries only; the fork-aware transports await review.

## Beacon API sync and PTC answers at PQ

- **Declarations:** `syncCommitteeOf_ok`, `syncCommitteesResponse_error_code_of_keys`, `statePtc_ok_iff`, the `LawfulSszType (PtcResponse preset fork)` instance, `ptcResponse_eq_error_iff`, `ptcResponse_error_code`, `ptcSsz_eq_error_iff` and `ptcSsz_error_code`, in `Proofs/BeaconApi/Committees`.
- **Before:** `syncCommitteeOf_ok` named `state.currentSyncCommittee altair`, and the PTC answer had one type for every fork, sized by `PTC_SIZE`.
- **After:** `syncCommitteeOf_ok` also gives `fork < .pq`, since only then does the state hold sync committees; the key hypothesis of `syncCommitteesResponse_error_code_of_keys` ranges over `.altair ≤ fork ∧ fork < .pq`.
  The PTC theorems take `PtcResponse preset fork`, `NeZero (ptcSize preset fork).toNat` and `8 + (ptcSize preset fork).toNat * 8 < 2 ^ 32`.
- **Reason:** the sync committee fields now exist only from Altair to before PQ, and the committee type has `ptcSize preset fork` members, which is `PTC_SIZE_PQ` from PQ.
  A PQ lookup refuses with code 400, so the error-code conclusion still holds there.
- **Callers:** `SyncCommitteesReachable:34` passes the key hypothesis and must state it for the narrowed guard.
- **Checks:** as above.
- **Review:** pending an independent review.

## PQ blocks and proposer slashings

The block wire format follows [the PQ beacon chain at 01c5c8943](https://github.com/ethlabs-org/consensus-specs/blob/01c5c89433cd1c4602b5d08104ece6adb996987a/specs/_features/pq/beacon-chain.md).
The PQ body has 13 positions, with gaps at 1, 6, 7, 8, 9 and 11. Its RANDAO reveal contains 32 nodes of 32 bytes each. A PQ body carries no voluntary exits, credential changes or payload attestations. Their body checks and processing stop at PQ. Requests in the parent payload still run separately.

At PQ the signatures on the block, each slashed header and the execution payload bid are 2,404-byte XMSS signatures. A proposer slashing encodes two signed headers in 5,032 bytes. Earlier forks retain BLS signatures; a Heze proposer slashing is 416 bytes. Signed envelopes are outside this change.

Lean callers supply the fork to `SignedBeaconBlockHeader` and `ProposerSlashing`. On signed blocks, headers and bids, `signature` takes a pre-PQ proof and `xmssSignature` takes a PQ proof. Both encode under the same wire name, `signature`. A derived header retains the signature of its block. Each slashed header is checked under its own signing root and slot epoch, with the key registered for the common proposer index in the checked state.

## The signature limit of a successful operations run

`OperationsGloasRun` previously bounded the number of attestations but not their signatures. It now also requires, from PQ, that `getAttestationSignatureCount body ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat`. The count includes every set aggregation bit and both lists of indices in each attester slashing. On the minimal preset, five attestations with no slashings and 129 set bits pass the eight-attestation limit but fail the 128-signature limit. With 128 set bits they pass both count checks; the operations must still succeed.

`processOperationsGloas_steps` extracts the bound from a successful computation. `processOperationsGloas_eq_result` uses it to reconstruct success. Before PQ there is no signature-count check, so a pre-PQ run needs no bound on signatures. The honest operations caller needs the PQ bound alongside its attestation-count bound; header checks do not read either premise.
