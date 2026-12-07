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

## Epoch records without the reserve rewards

- **Declarations:** `EpochStage.Edge.records`, `EpochStage.records_other_of_mem` and `EpochTrace.records`, in `Proofs/Transition/RegistryLifecycle`.
- **Before:** the three excluded six stages: the rewards, the registry, slashings, both pending stages and effective balances.
- **After:** they also exclude `.reserveRewards`, as the seventh stage. The conclusion is unchanged: the validators, balances, pending consolidations, deposit carry and slot are kept.
- **Reason:** at PQ the reserve rewards raise balances, so a stage claim that keeps the balances is false for that stage. The other four fields are still kept by the reserve rewards at every fork.
- **Callers:** each caller now proves a seventh `stage ≠ .reserveRewards` conjunct. The private `retained_stage` in `Apriori/Penalties` keeps its six-conjunct premise, which `funding_before_of` and `funding_epoch_of` require; it takes `fork < .pq` and reads the reserve rewards as the identity before PQ. The other external callers of the three declarations are not yet migrated.
- **Checks:** the three declarations elaborate; `RegistryLifecycle` still fails later at its PQ lifecycle sites, so no importer is checked.
- **Review:** box review approved the seventh exclusion for the five-field records only; this commit awaits review.

## Registry lifecycle before PQ

- **Declarations:** `registryLifecycle_processWithdrawalRequest`, `registryLifecycle_processParentExecutionPayload`, `registryLifecycle_processBlock`, `registryLifecycle_processRegistryUpdates`, `EpochStage.Edge.registryLifecycle`, `registryLifecycle_processEpoch`, `registryLifecycle_advanceSlot`, `registryLifecycle_upgradeNext`, `RegistryLifecycle.chainStep`, `Run.registryLifecycle` and `processWithdrawalRequest_epochs_unassigned`, in `Proofs/Transition/RegistryLifecycle`.
- **Before:** each held at every fork, and `registryLifecycle_upgradeNext` covered every upgrade.
- **After:** each takes `fork < .pq`; the upgrade, chain step and run forms take it of their last state. `EpochStage.Edge.exitQueue` keeps its statement at every fork.
- **Counterexample:** at PQ the registry refill and a top-up readmit a replaced validator, whose assigned activation `moveToActiveValidator` overwrites; a reserve exit rewrites an exit equal to its withdrawable epoch; and `upgradePqValidator` clears an assigned activation or moves an assigned exit. The kernel controls are in workbench#2 comment 7495618102.
- **Callers:** a caller before PQ passes its `fork < .pq`, for example from `fork < .glamsterdam`. A caller at PQ needs a PQ relation; for the epoch stages it is the finite-exit relation, which is not part of this entry.
- **Checks:** `lake build EthLib.Consensus.Proofs.Transition.RegistryLifecycle` passes; the callers in other modules are not migrated.
- **Review:** pending.

## Validators with an assigned exit at every fork

- **Declarations:** new `FiniteExitLifecycle` (with `refl` and `trans`), `RegistryLifecycle.finiteExit` and `EpochStage.Edge.finiteExitLifecycle`, in `Proofs/Transition/RegistryLifecycle`.
- **Before:** an epoch stage kept the assigned epochs of every validator through `EpochStage.Edge.registryLifecycle`, which now holds only before PQ.
- **After:** every epoch stage, at every fork, keeps the registry size and both assigned epochs of each validator whose exit is assigned.
- **Reason:** at PQ the refill and the admissions of the pending deposits write activations only of validators with no exit: a refill candidate has no exit, and an admission writes the activation of its entrant, which is a new validator or such a candidate, and only the eligibility of the outgoing signer.
- **Callers:** an epoch reader that needs only validators with an assigned exit, such as the sources of the pending consolidations, can read this relation at PQ.
- **Checks:** `lake build --wfail EthLib.Consensus.Proofs.Transition.RegistryLifecycle` passes.
- **Review:** pending.

## Pending consolidations across the PQ upgrade (blocked)

- **Declarations:** `PendingConsolidationsSound.processUpgrades`, `Run.pendingConsolidationsOrdered` and `Run.pendingConsolidation_invariant`, in `Proofs/Transition/PendingConsolidations`.
- **Before:** each held at every fork. The upgrade form had premises `holds` and `ok`, and the run forms had `run`, `genesis` and `delay`, with `electra` also for the invariant.
- **After (proposed, blocked):** each takes `fork < .pq` of its last state. Review blocked this cut, and the existing public statements stay the contract.
- **Mechanism:** `upgradeToPq` rewrites each validator through `upgradePqValidator`. A registered validator that does not sign gets `activationEpoch := FAR_FUTURE_EPOCH`. An unregistered, unslashed validator that does not sign gets its exit and withdrawable epochs lowered to the upgrade epoch and to the upgrade epoch plus `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`. This is a mechanism, not a counterexample: no kernel control is built, and no genesis state and run reach either case.
- **Plan:** split the upgrade form by endpoint. One form covers `post.fork < .pq`. The other covers `.pq ≤ pre.fork`, where `processUpgrades` is the identity. Then state the crossing from the role map of a successful, complete upgrade, kept apart from the role map itself. For the run forms, claim falsity only with a checked genesis-and-run control. The ordered form additionally needs the pairwise exit order, the cap on the earliest consolidation epoch, and the upper delay and current-epoch bounds.
- **Callers:** none migrated. `PendingConsolidationsSound.processUpgrades` has no caller outside its file. The run forms are read in `DirectSafety/IntervalBounds`, `Apriori/{Assembly,SlotReplay,Penalties,Branch,Whistleblower}`, `PinDriftBound/Keys`, `EffectiveRise` and `EffectiveFall`. The `Apriori/Penalties` reader (`retained_run_bound`, funding head 07bbb79b3) reads `Run.pendingConsolidation_invariant` only at an endpoint before Gloas and needs no PQ form. `Run.pendingConsolidations_apart`, `Run.pendingConsolidation_targets` and `Run.pendingConsolidation_sources` keep their statements at every fork.
- **Checks:** `lake build --wfail EthLib.Consensus.Proofs.Transition.PendingConsolidations` passes on the proposed cut (job pq-pc-19); no importer is rebuilt.
- **Review:** blocked from landing.

## Consolidation queue rise before PQ (blocked)

- **Declarations:** `ConsolidationQueueRise.appendStep_processBlock` and `ConsolidationQueueRise.riseStep_processBlock`, in `Proofs/Transition/PendingConsolidations`.
- **Before:** `(altair : .altair ≤ f) (delay) (ok : processBlock …)`, with the conclusion `Frame s t ∧ RegistryLifecycle s t ∧ Appends s t`, or `RiseStep s t`.
- **After (proposed, blocked):** `(altair) (beforePq : f < .pq) (delay) (ok)`. Review keeps these bundles only as pre-PQ compatibility forms.
- **Mechanism:** both bundles contain `RegistryLifecycle`. At PQ a block can make a reserve exit, which writes `exitEpoch := withdrawableEpoch := epoch + 1`, and the full lifecycle can fail at such a step. This is the same mechanism as in "Registry lifecycle before PQ"; no reachable control is built.
- **Plan:** add all-fork `Appends` and `Grows` for a block. Add the per-source preservation that the real callers read. `PinDriftBound/Keys` (Shape, at line 2405) needs the assigned exit of each source through `carry_source_exit` on the enclosing path before Gloas. `Transition/EffectiveRise` (at line 65) reads `holds`, which supplies the activation and the assigned exit. `ActivatedLifecycle` does not replace the lifecycle conjunct for Shape.
- **Callers:** none migrated, and none moves to a blanket `fork < .pq`.
- **Checks:** as above, job pq-pc-19.
- **Review:** blocked from landing.
