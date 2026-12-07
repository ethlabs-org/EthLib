# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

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

## Epoch funding: reserve payments and dispatched pending deposits (under review)

- **Declarations:** `reservePaymentEvent`, `funding_reserve_balance`, `epochReplay_ordered_events`,
  `epochReplay_events`, `epochReplay_rewards`, `funding_pending_balances` and `funding_before_of`.
- **Before:** the replay logged reserve payments as `.rewards`. The eight-stage decomposition did
  not include the reserve pass. Pending-deposit accounting named the default admission function.
- **After:** `.rewards` excludes reserve payments. The nine-stage trace records the ordinary list,
  then the ordered `.reserve` list from `reservePayments`, then the remaining events.
  `reserveCredits_cover` bounds the actual balance gain by that reserve list. Ordinary issuance
  excludes it; `otherCredit_split_reserve` separates it from the remaining credits without changing
  total funding. Pending-deposit replay and the funding statement name `processPendingDepositsAtFork`.
  Before PQ the reserve list is empty and `processPendingDepositsAtFork_of_before` recovers the
  default endpoint. No bound on funded stake, carry, churn or withdrawn-source credit is relaxed.
- **Reason:** at slot 23 of the ordered PQ replay on `b62c4125a`, ordinary rewards left validator
  12 at 32,000,000,000 Gwei and reserve rewards raised it to 32,002,173,441 Gwei. Counting the
  latter as ordinary issuance changes the ordinary projection by 2,173,441 Gwei. At PQ a new
  deposit can enter through replacement or take a fast exit; default admission is not the endpoint.
- **Callers:** `Apriori.Branch` reads both lists. `Apriori.Ceiling` projects only ordinary rewards
  for its ordinary bound. `funding_before_of` and its private stage proof both name the dispatched
  endpoint. `Apriori.Penalties` uses the public wrapper before Gloas. The producer migration spans
  the replay, action correspondence, event bound, chain and numerical proofs (`IntervalFunding`
  at `649037f3d`: lines 136, 764–767, 1566, 2815 and 3971–4640).
- **Checks:** `ReservePayments` and the admission-independent `EpochPending` pass lemmas build.
  Isolated checks cover the reserve source of the actual paid list, the positive event projection,
  and empty lists before PQ, at genesis and during a leak. The PQ numerical proof is incomplete:
  the old induction propagates activation ≤ exit even to newly rejected validators. The full caller
  build stops in `Totality.RegistryLoad` and `ActiveKept` before reaching these modules.
- **Review:** [Claude requested changes](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7495092612)
  to the original accounting. The replacement needs genuine-import replay and independent review.
