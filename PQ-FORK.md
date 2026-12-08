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

## Proposer lookahead across the upgrade to PQ

- **Declarations:** `upgradeNext_proposerLookahead`, `Run.proposerLookahead_getElem?` and `Run.getBeaconProposerIndex_of_proposerLookahead`; new `upgradeNext_proposerLookahead_redraw` and `Run.exists_redraw`, in `Proofs/Transition/ProposerLookahead`.
- **Before:** `upgradeNext_proposerLookahead (computed) (early)` gave `post.val.state.proposerLookahead _ = pre.state.proposerLookahead early` for every upgrade from Fulu. The two Run forms took `run` and `fulu : .fusaka ≤ x.fork`, then the slot, the found entry and the bound on the last slot.
- **After:** `upgradeNext_proposerLookahead` adds `below : post.val.fork ≠ .pq`. `upgradeNext_proposerLookahead_redraw (computed) (reached : post.val.fork = .pq) (late)` gives `initializeProposerLookahead post.val.state = .ok (post.val.state.proposerLookahead late)`. The two Run forms add `stays : y.fork = .pq → x.fork = .pq` after `fulu`, so they cover runs that stay before PQ and runs that start at PQ. `Run.exists_redraw (run) (before : x.fork ≠ .pq) (reached : y.fork = .pq)` gives a state `z` with runs from `x` to `z` and from `z` to `y`, `z.fork = .pq`, and the redraw equation for `z`. Its run to `y` satisfies `stays`, so the Run forms give callers the proposers of the redrawn lookahead.
- **Reason:** `upgradeToPq` builds the PQ state with a zero lookahead, then sets it to `initializeProposerLookahead` of that state. It never reads the Heze lookahead, so the old equality is false at Heze to PQ, and `ProposerLookahead:200` did not build.
- **Counterexample:** lane C's kernel-checked control (#2 7505695667), `upgradeToPq_ignores_lookahead` and `upgradeToPq_lookahead_not_kept`: for an arbitrary Heze state with a successful upgrade and a nonempty lookahead, some other Heze state gives the same PQ state with a different lookahead. This is an arbitrary-state control. No reached run has been checked to redraw a different lookahead.
- **Callers:** the private `proposerLookaheadShifted_upgradeNext` and `ChainStep.proposerLookaheadShifted` take the same guards. `assignedProposers_upgradeNext` (`AssignedProposers`) and `LookaheadActive.upgradeNext` read the redraw equation at PQ and the old equality before it. Both modules still fail at sites that do not read the lookahead: `AssignedProposers:101`, `:172` and `:211`, and `LookaheadActive:120` and `:245`. `RelayApi` reads only the state-level lemmas, which are unchanged. No Lean caller of the two Run forms exists.
- **Runtime:** `upgradeToPq` is unchanged.
- **Checks:** in a local merge with `385d6b0e4` and `c1b4d5a87`, `lake build --wfail` passes for `ProposerLookahead`. `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for the five declarations and the control.
- **Review:** awaits cross-family review.

## Review extraction: registry lifecycle, registration eligibility and the pending queue

This section records the review-only extraction on `review/fradamt/pq-ordered-minimal`, based on `12175143ab9`.
It is not a landed change, and no downstream consumer is replayed against it.
The controls in `review/pq-ordered-controls/Controls.lean` and `BlockControl.lean` are kernel checks about arbitrary states or one constructed state; none of them exhibits a run reached from genesis. The mainnet and minimal corollaries in `Controls.lean` are a different kind: they are universal over every run from genesis, and exhibit none.

### Epoch records without the reserve rewards

- **Declarations:** `EpochStage.Edge.records`, `EpochStage.records_other_of_mem` and `EpochTrace.records`, in `Proofs/Transition/RegistryLifecycle`.
- **Before:** the three excluded six stages: the rewards, the registry, slashings, both pending stages and effective balances.
- **After:** they also exclude `.reserveRewards`. The conclusion is unchanged: the validators, balances, pending consolidations, deposit carry and slot are kept.
- **Reason:** at PQ the reserve rewards raise balances, so a stage claim that keeps the balances is false for that stage.
- **Callers:** each caller must prove a seventh `stage ≠ .reserveRewards` conjunct. `samePendingQueue` in `PendingConsolidations` does; no other caller is migrated, so these sites at `12175143ab9` no longer typecheck:
  - 59 six-`nofun` tuples in 16 modules: `Apriori/Branch` (3), `Apriori/Ceiling` (2), `Apriori/Reserved/Epoch` (3), `Apriori/Reserved/Operations` (1), `Apriori/Whistleblower` (6), `FundingEpoch` (10), `IntervalFunding` (4), `PinDriftBound/Band` (2), `PinDriftBound/Keys` (5), `DepositCarryCore` (1), `EffectiveFall` (4), `EffectiveKept` (3), `EffectiveRise` (5), `PendingTail` (1), `Totality/PotentialEpochSteps` (3) and `ValidatorStep` (6).
  - 12 explicit six-conjunct sites: `Apriori/Penalties:1036`, `Apriori/Reserved/Epoch:782` and `:960`, `FundingEpoch:167`, `:185`, `:301` and `:323`, `PinDriftBound/Keys:2813`, `EffectiveKept:839`, `ValidatorStep:4183`, and `Totality/EpochExits:305` and `:403`.
  - Callers that pass a stage list with `by decide` keep working.
- **Checks:** `RegistryLifecycle` builds with `--wfail` as part of the checks below.
- **Review:** box review approved the seventh exclusion for the five-field records; this extraction awaits review.

### Registry lifecycle before PQ

- **Declarations:** `registryLifecycle_processWithdrawalRequest`, `registryLifecycle_processParentExecutionPayload`, `registryLifecycle_processBlock`, `registryLifecycle_processRegistryUpdates`, `EpochStage.Edge.registryLifecycle`, `registryLifecycle_processEpoch`, `registryLifecycle_advanceSlot`, `registryLifecycle_upgradeNext`, `RegistryLifecycle.chainStep`, `Run.registryLifecycle` and `processWithdrawalRequest_epochs_unassigned`.
- **Before:** each held at every fork.
- **After:** each takes `fork < .pq`, of the last state for the upgrade, chain step and run forms.
- **Reason:** `RegistryLifecycle` at `12175143ab9` does not build at 16 sites, which are these statements at PQ. Three mechanisms make them false at PQ: refill and top-up readmission overwrite a replaced validator's assigned activation, a reserve exit rewrites an assigned exit, and the upgrade clears or moves assigned epochs.
- **Counterexample:** checked at the request level only. `initiateReserveExit_not_registryLifecycle` and `processWithdrawalRequest_not_registryLifecycle` show that a successful reserve exit, reached by a PQ full withdrawal request, breaks `RegistryLifecycle` when the old exit is finite and not the next epoch. `reserveScenario` instantiates it: at PQ epoch 10, exit = withdrawable = 14 becomes 11/11. For the whole block, `blockControl_not_registryLifecycle` gives a constructed minimal-preset PQ state `s0` (with `PQ_FORK_EPOCH := 9`, `SHARD_COMMITTEE_PERIOD := 0`) and block for which `processBlock` with `SignatureChecks.acceptAll` succeeds, derived step by step, and `¬ RegistryLifecycle s0 t`. This validates the restriction on that constructed state; it is not a reached run.
- **Callers:** in this extraction, `EpochStage.Edge.finiteExitLifecycle` reads the pre-PQ branch, and the queue rise wrappers read `registryLifecycle_processBlock` under `f < .pq`. About 60 sites elsewhere need migration and are not replayed.
- **Checks:** below.
- **Review:** review-only; not approved for integration.

### Validators with an assigned exit or activation

- **Declarations:** new `FiniteExitLifecycle` (with `refl`, `trans`), `RegistryLifecycle.finiteExit`, `EpochStage.Edge.finiteExitLifecycle`; new `ActivatedLifecycle` (with `refl`, `trans`), `RegistryLifecycle.activated`, `PqDeposits.activationEpoch_of_reserveExit`, `activatedLifecycle_initiateReserveExit`, `activatedLifecycle_processWithdrawalRequest`, `activatedLifecycle_processVoluntaryExitRequest`, `activatedLifecycle_processParentExecutionPayload` and `activatedLifecycle_processBlock`.
- **Before:** none.
- **After:** every epoch stage keeps the size and both assigned epochs of each validator whose exit is assigned; every block keeps those of each validator whose activation is assigned. Both hold at every fork.
- **Reason:** refill and admission write activations only of validators with no exit, and the reserve exit guard admits only a validator with activation `FAR`.
- **Callers:** `PendingConsolidations`. The both-assigned relation (`AssignedLifecycle` and its chain and run forms) is not in this extraction. Its only known reader is `EffectiveKept.lean:918` on `work/fradamt/pq-effective-signed` (`8560f6bcd`), which reads only `(assignedLifecycle_advanceSlot ok).size_le`. `advanceSlot_registryGrows` (`ActiveKept:1192`) already gives that size bound, so that reader does not need the relation. No other reader of the relation is known.
- **Checks:** below.
- **Review:** pending.

### Registration eligibility before PQ

- **Declarations:** `slashValidator_registeredEligible`, `processBlock_registeredEligible`, `processRegistryUpdates_registeredEligible` and `Run.registeredEligible`, moved to the new `Proofs/Transition/RegisteredEligible`, which imports no slashing or queue proof and is re-exported by `RegisteredValidators`. New public `advanceSlot_registeredEligible` and `upgradeNext_registeredEligible`.
- **Before:** each preservation lemma held for any fork from Heze; `Run.registeredEligible` gave `RegisteredValidatorsEligible x.state heze` for every `heze : .hegota ≤ x.fork`.
- **After:** each lemma takes `fork < .pq`; `Run.registeredEligible` gives `∀ heze, x.fork < .pq → RegisteredValidatorsEligible x.state heze`.
- **Counterexample:** at PQ `removeValidatorPqRegistration` is the identity, so an exit keeps the registration. Checked for single writers, as conditional arbitrary-state results under `.pq ≤ fork`, `0 < D`, a present registration of a validator with exit `FAR`, and success: `initiateValidatorExit_not_eligible`, `slashValidator_not_eligible`, `processRegistryUpdates_not_eligible` (with the ejection hypotheses: not eligible for the queue, fork-active, effective balance at most `EJECTION_BALANCE`) and `processProposerSlashing_not_eligible`. For the whole block, `blockControl_not_registeredEligible` shows the same constructed `s0` is eligible and the successful block leaves it ineligible: the parent payload's full withdrawal request exits the registered signer, and its registration stays. This is a constructed state, not a reached run. The earlier notes at `403f61eb36b` list these three helpers as unchecked.
- **Callers:** `Run.registeredValidator` and `Run.registeredValidator_afterSlot` read a Heze run and pass `x.fork < .pq` by `decide`; `RegisteredValidators` does not build on this base yet, because `DepositCarryCore`, `SlashedFlags`, `RootLinks` and `SyncCommitteeProvenance` fail first. `PendingConsolidations` reads `Run.registeredEligible` inside its run induction.
- **Checks:** below.
- **Review:** the cross-family review (Astra, T-01a25311) judges all three restrictions necessary; the block control is new and awaits review.

### Ordered pending consolidations across PQ

- **Declarations:** the definition `PendingConsolidationsOrdered`; new `PendingWithdrawOrdered`; `Run.pendingConsolidationsOrdered`, `Run.pendingConsolidation_invariant` and `PendingConsolidationsSound.processUpgrades`.
- **Before:** `PendingConsolidationsOrdered` asked, for each unslashed source, `wd ≤ exit + D`, at every fork. The Run forms took `run`, `genesis` and `delay : 0 < D` (and `electra` for the invariant). `processUpgrades` took `holds` and `ok`.
- **After:** the exact bound holds only under `fork < .pq`, and `PendingWithdrawOrdered` holds at every fork: in queue order an unslashed source withdraws no later than any later one, and an unslashed source withdraws no later than `earliestConsolidationEpoch + D` (natural numbers). The Run forms add `delays : .pq ≤ x.fork → D ≤ UD`. `Run.pendingConsolidation_invariant` instead takes `delays : config.UpgradeDelayFits`, with no fork guard (#2 7509435377). `processUpgrades` adds eligibility and `D ≤ UD ∧ 0 < UD`, both only when `forked.fork < .pq` and `.pq ≤ upgraded.fork`. The Run projections `pendingConsolidations_apart`, `_targets` and `_sources` are unchanged.
- **Counterexample:** the upgrade maps an unslashed pending source to exit `min exit E` and withdrawable `min (E + UD) wd`. `crossing_lowerBound_fails` (D = 2, UD = 1: 12/14 to 10/11) breaks the lower bound; `crossing_strictBound_fails` (D = UD = 0: 12/12 to 10/10) breaks the strict bound; `crossing_bounds_hold` (D = 2, UD = 5) keeps both. These are role-map controls, not reached runs. The exact upper bound is also read by the epoch pass, which now uses `PendingWithdrawOrdered` instead.
- **Callers:** `Keys.old_entry_bound` and `Reserved/Epoch.reserveCut_next_of_provenance` read the exact bound with pre-Gloas evidence. Mainnet and minimal discharge both delay premises (`mainnet_delays`, `minimal_delays`, and the corollaries `pendingConsolidationsOrdered_mainnet` and friends). `mixedQueue_ordered` checks the whole property on a constructed PQ state with an inherited and a new source. No downstream reader is replayed.
- **Checks:** below.
- **Review:** the cross-family review found no soundness blocker; its three fixes (eligibility only at a crossing, the activated lifecycle kept in the wrappers, a docstring) are applied.

### Queue rise across a block

- **Declarations:** new `ConsolidationQueueRise.appends_processBlock` and `grows_processBlock`; `ConsolidationQueueRise.appendStep_processBlock`, `riseStep_processBlock` and the definition `RiseStep`.
- **Before:** `appendStep_processBlock (altair) (delay) (ok) : Frame s t ∧ RegistryLifecycle s t ∧ Appends s t`, and `RiseStep` was `Frame ∧ RegistryLifecycle ∧ Grows`.
- **After:** the new producers give `Frame ∧ ActivatedLifecycle ∧ Appends` (or `Grows`) at every fork. The wrapper gives `Frame ∧ ActivatedLifecycle ∧ (f < .pq → RegistryLifecycle) ∧ Appends`, and `RiseStep` the same with `Grows`.
- **Counterexample:** `blockControl_not_registryLifecycle` shows the unconditional `RegistryLifecycle` conjunct fails for one successful PQ block on a constructed state, where a reserve exit writes 14/14 to 11/11.
- **Callers:** `Keys` and `EffectiveRise` read the new producers on `check/fradamt/pq-ordered-callers`; they do not elaborate yet because of unrelated modules.
- **Checks:** below.
- **Review:** pending.

### Checks for this section

`lake build --wfail` passes for `Proofs.Transition.RegisteredEligible` and `Proofs.Transition.PendingConsolidations` on the extraction, `lake lean` passes with no warnings on `Controls.lean` and `BlockControl.lean`, and every changed or new theorem and control uses only `propext`, `Classical.choice` and `Quot.sound`.

## Sync committee provenance at PQ

- **Declarations:** `processOperations_currentSyncCommittee`, `processOperations_syncCommittee_activation_assigned`, `processBlockExecution_currentSyncCommittee`, `processParentExecutionPayload_currentSyncCommittee`, `processBlock_currentSyncCommittee`, `Run.syncCommittee_activation_bounded`, `Run.syncCommittee_activation_assigned`, `Run.syncCommittee_keys`, `Run.currentSyncCommittee_eq_of_same_period` and `Run.currentSyncCommittee_eq_nextSyncCommittee_of_next_period`, in `Proofs/Transition/SyncCommitteeProvenance`.
- **Before:** each took `.altair ≤ fork`, or `.altair ≤ x.fork` and `.altair ≤ y.fork` for a run.
- **After:** each takes the guard of the sync committee fields, `.altair ≤ fork ∧ fork < .pq`, for every state it reads; the conclusions are unchanged.
- **Reason:** the sync committee fields exist only from Altair to before PQ, so the old statements no longer type-check.
  Kernel-checked controls: the guard holds at Altair and Heze and has no proof at PQ; every lookup on a PQ state refuses with code 400; at Heze the epoch of the state selects the current committee.
- **Callers:** `SyncCommitteesReachable:34` passes the narrowed guard, and `syncCommitteesResponse_error_code_of_run` keeps its statement.
  Readers to migrate are in `EffectiveKept`, `ValidatorStep`, `HonestBlock`, `BranchLedger`, `EpochReads` and the fast-confirmation `PinDriftBound` files.
- **Checks:** on `d7fc7e88c`, `lake build --wfail` passes for both modules with their real imports.
  `lake exe check-decls` on both reports 0 findings.
  `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for each public theorem.
  The proofs read the lifecycle of the registry only before PQ; from PQ the guard has no proof.
- **Review:** pending an independent review.

## Validator cap steps at PQ

These entries cover `Internal.CapStep` in `Proofs/Transition/ValidatorStep`, its readers in `ValidatorCaps` and `SlashedExit`, and the controls in `review/pq-validator-caps/`.

### Exits outside the queue

- **Declarations:** the fields `frozen` and `withdrawal` of `CapStep`, and the new field `unqueued`.
- **Before:**
  - `frozen`: an assigned exit stays exactly the same.
  - `withdrawal`: a slashed validator with an assigned exit keeps its withdrawable epoch, and a newly slashed one withdraws at least `EPOCHS_PER_SLASHINGS_VECTOR` after the start epoch.
- **After:** each keeps its conclusion or, from PQ, `PqUnqueuedExit config w` (`Proofs/Transition/PqUnqueuedExit`).
  - `unqueued`: an assigned exit stays assigned, and from PQ such an exception stays one. `trans` needs it to compose.
- **Reason:**
  - A PQ reserve exit writes exit = withdrawable = the next epoch.
  - The upgrade lowers an exit to the PQ fork epoch.
- **Counterexample:** `reserveExit_breaks_capStep` (`ReserveExitControl.lean`). One successful PQ withdrawal request moves a slashed reserve validator from 14/14 to 11/11. This is a constructed state, not a reached run.
- **Callers:**
  - `CapStep.run`, `Run.validatorCap_mono` and their readers keep their statements.
  - `Run.newly_slashed_withdrawableEpoch`, `Run.slashed_withdrawableEpoch_mono_epoch` and `Run.slashed_withdrawable_eq` keep theirs. Ruling out the exception for slashed validators is open, from `Run.registeredEligible` and `Run.slashed_activation_assigned` (#2 7507939159).
- **Ruling:** #2 7507041001, 7507727653.

### The upgrade to PQ at its epoch

- **Declarations:** `CapStep.upgrade`; new `CapStep.upgrade_capped`.
- **Before:** `CapStep.upgrade` read any successful `upgradeNext`.
- **After:** it takes `t.val.fork = .pq → getCurrentEpoch s.state = config.PQ_FORK_EPOCH`. `CapStep.processUpgrades` and `CapStep.run` discharge it from `upgradeDue`.
  - `upgradeNext_capped` keeps its statement through `CapStep.upgrade_capped`, which needs no epoch.
- **Reason:** `upgradeNext` does not check the epoch. At another epoch, the upgrade lowers an exit to that epoch, which is neither exception.
- **Ruling:** #2 7507448020.

### Companions refuted by a PQ booking

- **Declarations:**
  - `CapStep.registry`: the `UnassignedEligibleBalance`, `AssignedPartials` and pre-key charge conjuncts.
  - `CapStep.epoch` and `CapStep.slot`: the `AssignedPartials` conjunct.
- **Before:** each held at every fork.
- **After:** each takes `f < .pq`.
- **Reason:** from PQ, the refill and the admissions book a replaced signer's activation through the consolidation churn queue.
- **Counterexample:** in `BookingControl.lean`, each at one `moveToActiveValidator` step on a constructed PQ state:
  - `booking_unassigns_partial`, at a cursor of `FAR_FUTURE_EPOCH`;
  - `booking_unassigns_underfunded`, at the same cursor;
  - `booking_raises_preKeyCharge`, at the same cursor;
  - `booking_schedules_underfunded`, at an ordinary cursor, refuting `ScheduledFree`, which is internal.
  
  None is a reached run.
- **Callers:** every reader outside `ValidatorStep` is before Gloas or reads only `.1`.
- **Ruling:** #2 7507727653.

## The epoch of a bounded run at PQ

- **Declarations:** `processEpoch_exists_ok_of_run`, `RunBounded.of_processEpoch_of_run` and `RunConditions` in `Proofs/Transition/Totality/RunStep`; `RunBounded`, `RunStart.supplyAt`, `RunStart.supplyCap`, `RunStart.reserveStart`, `reserveEpochs` and `RunBounded.of_processEpoch` in `Proofs/Transition/Totality/RunBounds`; `Config.PqQuotientsFit` with its mainnet and minimal instances in `Proofs/Transition/Totality/Bound`.
- **Before:** the theorem read `processEpoch_total_of_electra` at every fork from Electra, and the supply of a run grew by the issuance of the budget only.
- **After:** before PQ it passes `beforePq` to `processEpoch_total_of_electra`.
  From PQ it reads `processEpoch_total_of_pq` and takes `quotients : config.PqQuotientsFit`, `reserveRoom` and `consolidationRoom`.
  The cursor headroom follows from `consolidationRoom` and the exit room of the run.
  `RunBounded` takes the start epoch of the run.
  Its supply bound adds, for each epoch from `max startEpoch PQ_FORK_EPOCH` on, the steady reserve issuance `preset.reserveSteady (max inc budget + budget)`, and the start reserve `reserveIssuance (unexited + gaps + bands) rateCeiling` once.
  `reserveRoom` bounds the reserve issuance of each epoch by that steady term from the PQ fork epoch on, and by zero before it.
- **Horizon:** the reserve counts only from the PQ fork epoch, so `runConditions_mainnet`, where the PQ fork epoch is `FAR_FUTURE_EPOCH`, keeps its 2.25 million epochs at a budget of `2^57` Gwei.
  A configuration that schedules PQ fits about 1,445,646 epochs after PQ at that budget.
- **Callers:** `ChainHolds`, `ChainBlock`, `Run` and `RunUpgrades` pass the start epoch to `RunBounded`, `startEpoch + elapsed ≤ lastEpoch` to the run lemmas, and `reserveRoom` in place of `reserveFree`.
- **Checks:** a real build of `RunBounds` and `RunStep` is blocked upstream by `Shape` and `RegistryLoadBlock`.
  The arithmetic of the step, the cap and the mainnet bounds elaborates in scratch files against `ReserveCredits` and `SupplyBeforeAltair`.
