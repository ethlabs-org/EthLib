# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
The parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## State and parent requests

Port [A1 through A8, P1 and P4](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7505661121) onto the reviewed fork schedule.
Keep P2 and P3 separate until each narrowed public theorem has a statement record and an independent review.
The [consumer manifest](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7506193822) covers all readers broken by sync removal or PTC sizing, including exports.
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

This record targets the [canonical transition](https://github.com/ethlabs-org/consensus-specs/tree/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq) (`pq-fast/gloas-min` at `71f90794f`; earlier entries cite the commit they were checked against) and distinguishes checked component proofs from changes not yet integrated.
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
  Control: `freshAdmission_leaves_pendingTail` (Pari's [09c14861a](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7506574298)), a constructed minimal PQ state; the bound is met with equality, 15 = 10 + 1 + 4.
- `active_registry_of_pendingTail`, `registered_of_shared_checkpoint` and the committee-window readers take `.pq ≤ fork → epoch < C + 1 + MAX_SEED_LOOKAHEAD`, carried up to their public consumers.
  The window readers take it only when the head is not the justified root; the same-root case reads exactly, with no epoch limit.
  The `_of_beforePq` forms keep the old statements.
  Lane 2's [reader analysis and tail controls](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7506394611) show containment holds at 16 and fails at 17 and 40 for `C = 12`, lookahead 4.
- Later work: a conclusion about keys rather than indices could recover coverage under non-finality.
- At spec `f4264c2c4` every PQ activation has its eligibility at or below finality ("Activation requires finality again at PQ" below).
  That alone does not remove this recency premise.
  It bounds an epoch number in one run's final state, which does not place an index in the registry of the common finalized root of two branches. That would need a fact tying the append to that prefix ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7519871332)).
  The bounded transport statements stand.
- Fast confirmation's receiver weight-existence theorem drops the premise by a local PQ argument instead.
  In the cached balance source, split on the window index's attester record.
  An absent record makes `attestsIn` false without reading the registry.
  A present record is inside the cached registry by the record invariant.
  So the accepted indices are a subset of the source's own attesting set, and its total bounds their sum.
- [Ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507072996); [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510736000).

Committee agreement at PQ reads attesting membership from the attester records, which pruning keeps only from the epoch before the previous one: a state at epoch C keeps every record that attests at C − 2 or later.
So `committeesKept_of_voteOrigin` and `active_or_newlyActive_of_voteOrigin` take, from PQ, `headRecent`: the head's current epoch is at most E + 2. The bound is tight, since at E + 3 the prune drops a validator replaced at E + 1 that attested at E. The earlier `blockRecent` premise is gone, because records, attester exits and activations are written only for later epochs.
`active_or_newlyActive_of_voteOrigin` gains a disjunct for a voter whose attester record starts at the target.
`RunKept`'s PQ arm needs, at the anchor, record uniqueness and `RecordsFollowActivation`: a validator with activation `FAR` has only records whose start and end are `FAR`. Uniqueness alone does not carry a run, since a stale record pruned before the end can corrupt a replacement in between; and without the end clause, an entrant whose only record has a finite end can win a free seat and gain a second record ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7517729000), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7517962635)).

Head totality does not break this way on one chain.
`isHeadWeak` (`is_head_weak`) reads the justified registry only for indices in `equivocatingIndices`.
`onAttesterSlashing` validates the slashing against the justified state, and at PQ an index with no registration there has the zero XMSS key, so a late entrant does not become an equivocator while its index has no registration in the validating state.
The target PQ proof of `ActiveEquivocatorsRegistered` uses that store invariant instead of the registry transport above, keeping the statements at every fork; the store-history induction and the honest-head readers are open.
The invariant needs a cryptographic assumption, `SignatureChecks.XmssZeroKeyRejectsOn`, restricted to the zero-key checks of the PQ slashings the store inserts: none of them accepts a signature.
It also needs a proved run invariant: at PQ every registration names an index inside the registry.

A justified switch is a PQ-specific break.
Take a late entrant registered on branch A whose slashing was validated against A's justified state, then a switch of the justified checkpoint to branch B with a shorter registry.
A boosted block whose parent is on A, at an epoch at or after the entrant's activation, makes `isHeadWeak` read an index outside the justified registry.
Before PQ this cannot happen, because `isHeadWeak` reads only committee members, which are active and so inside the finalized registry.
At PQ, after such a switch, head totality is proved only while the read epoch is less than `F + 1 + MAX_SEED_LOOKAHEAD`, with `F` the common finalized checkpoint.
Control: the conditional kernel lemma `isHeadWeak_error_of_late_equivocator`; reachability of the switch is a spec trace.
[Rulings](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507531515); the question of a guard in `is_head_weak` went to the pq-cl Space.

Revision guide: `6f16c01c` contains the upgrade role and field proofs.
Candidate `77aec851` contains the registry split, legacy hysteresis bound, guarded eligibility, successful deposit outcomes and independent start-index proof.
The append cutoff was checked separately at `75ab0a83` and the actual-cap transports at `68f7aa3a`.
These revisions are not a single passing build.

### Upgrade, lookahead and registration

- `upgradeNext_validators_of_electra`: full validator-array equality after every successful upgrade starting at Electra or later is valid only outside Heze to PQ.
  A registered validator with activation epoch 0 outside the signer cut becomes a reserve with activation epoch `FAR`.
  The checked PQ replacements are `computeValidators_spec`, `upgradePqValidator_eq` and `computeValidators_kept`: length and indices survive, the four roles determine the epochs, and pubkey, credentials, effective balance and slashing flag are unchanged.
  The proposed equality premise is `post.val.fork < .pq`, on the **output** of the upgrade; it is not present at `77aec851`.
  Readers include `ActiveKept`, `LookaheadActive`, `RegistryKept`, `RegistryLifecycle` and `PinDriftBound.Keys`; the replacement proofs alone do not repair those readers.
- `Run.lookaheadActive`: retain `LookaheadActive x.state` for every fork; do not introduce a PQ exception for the upgrade.
  At `01c5c8943` the specification draws the upgrade lookahead from the post-upgrade signers with the same seeds instead of copying the Heze lookahead.
  This requires a nonempty signer draw and does not change the PTC window rule.
  The all-fork run proof and upgrade parity have not yet been checked on a combined implementation.
  Of the two `CreditBudgets` readers, one already implies pre-PQ; `exited_not_proposer` needs exclusion of an already exited validator, not activity of every cached proposer.
- `Run.registeredEligible`: the old result gives `RegisteredValidatorsEligible x.state heze` whenever `.hegota ≤ x.fork`; the approved result also requires `x.fork < .pq`.
  A registered validator with compounding credentials that exits at PQ can remain in the registration list with a finite exit epoch, contradicting the required `exitEpoch = FAR`.
  The direct callers `Run.registeredValidator` and `Run.registeredValidator_afterSlot` read a Heze run and still meet the new bound.
  The approved bound is in the return type of the draft, before `∀ heze`; it is not a checked combined proof or a concrete run witness.
- `slashValidator_registeredEligible`: the draft adds `fork < .pq` to the unchanged preservation conclusion; slashing registered validator 0 assigned exit epoch 70 without removing its registration.
- `processBlock_registeredEligible`: the draft adds the same bound; a successful PQ block with a self-build bid and a voluntary exit for validator 0 assigned exit epoch 70 and retained the registration.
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

### Epoch and deposit transitions

- `processRegistryUpdates_ok_of_electra`: from Electra onward, success used to imply exactly the Electra per-index fold; now that equation also requires `fork < .pq`.
  PQ first folds `updateRegistryEntryElectra config 0`, then reads consolidation churn from the resulting state and runs refill.
  On proof candidate `35659128482`, Lean execution of the full registry stage at minimal PQ slot 80 with one active and one reserve validator of 64 ETH each and consolidation quotient 1 advanced the earliest consolidation epoch from 0 to 15 with two seats.
  With one seat and otherwise identical inputs the stage succeeded and kept 0.
  These are executable stage checks, not kernel-certified equalities or whole-epoch witnesses.
  `processRegistryUpdates_ok_of_pq` describes the PQ branch and `sameSizes_processRegistryUpdates` retains its cross-fork conclusion.
- `processRegistryUpdates_invariant_of_electra`: the same new bound restricts the old implication from preservation by each Electra step to `P after`.
  For example, take `P` to say the consolidation booking fields retain their input values: the Electra fold preserves them, but a successful refill can consume available churn.
  Readers of the two registry lemmas include `PartialFunding` (already pre-PQ), `ActiveKept`, `ActivationExitOrder`, `BalanceNotRaised`, `Invariants`, `PendingConsolidations`, `PendingTail`, `RegistryLifecycle`, `SyncCommitteeProvenance`, `ValidatorStep`, `DepartureQueue.Frames`, `DepartureQueue.Sites` and `RegisteredValidators`.
  The latter twelve require analysis of what each reads, not a common pre-PQ premise.
- `processEffectiveBalanceUpdates_hysteresis`: success under `IncrementWithinUpwardBand` implies the same `Hysteresis after` only with the added `fork < .pq` premise.
  A compounding reserve at 32 ETH effective and 40 ETH actual stays at 32 ETH; the old upper bound would require `40 <= 33.25` ETH.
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
  At minimal PQ with parent slot 0, Heze epoch 2, PQ epoch 3 and just one XMSS exit, the old equation predicts `preForkParentPqRegistrations 1`.
  Production checks the exit count before hashing and returns `tooManyOperations 1 0` instead.
  `parentRequestsRoot_of_pq` describes the PQ branch: a pre-PQ parent requires empty voluntary-exit and preregistration lists and uses the Heze root; a PQ parent uses the full root.
  Both theorems and the counterexample passed a prefix check at `41ec304f`; this does not establish a full `ParentPayload` build.
  No direct Lean caller of the restricted theorem was found at that revision.

### Parent payload and registry writes

At `c86c9c342`, `ParentPayload` builds with `--wfail` on the checked `Requests` dependency `ca846275d`.
The legacy `parentRequestsRoot_of_not_before`, `applyParentExecutionPayload_ok` and `processParentExecutionPayload_ok` gain `fork < .pq`; their conclusions stay unchanged.
They have 0, 1 and 29 external matching lines, respectively, on that base.
One validator preregistration on an otherwise empty request changes its count from 0 to 1 in both successful PQ parent transitions, but the old record updates preserve 0.
With Heze at epoch 0, PQ at epoch 1 and parent slot 0, the full request hash succeeds, but `parentRequestsRoot` returns `tooManyOperations 1 0`.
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

### Registry totality for generic configurations

`processRegistryUpdates_total_of_electra` gains `fork < .pq` after its Electra lower bound; its success and post-state conclusions stay unchanged.
The old premises require a nonzero exit churn quotient, not a nonzero consolidation churn quotient.
At slot 0 with an empty mainnet-preset PQ registry and ceiling 5, every old premise holds when only `CONSOLIDATION_CHURN_LIMIT_QUOTIENT` is changed to zero.
The PQ update cannot return a state because computing consolidation churn divides by zero.
The [Lean witness](https://ampcode.com/artifacts/pq-registryelectra-totality-concrete-counterexample-lean-d228ccee-cff1-4358-9ea5-14bd9b00effd) also proves the same state succeeds under the unmodified mainnet configuration.
Both standard configurations have nonzero consolidation quotients; no PQ totality theorem for them follows from this control.
No replacement PQ refill theorem is checked.
The callers are `Totality/EpochElectra:310` and `Totality/EpochExits:345`; the restriction does not establish that either caller must change its statement.

An independent OpenAI reviewer approved the Anthropic-authored pre-PQ corollary at `352c4ac1e` and reproduced a second counterexample with a positive quotient.
A full consolidation queue with two seats fails where the one-seat control succeeds; with an open queue the successful booking advances the earliest epoch from 0 to 15.
The slot-80 fixture checks a registry step, not a whole epoch.
The owner built `Totality.RegistryElectra` on `4f6b9227a` with only the standard axioms for the corollary.
No epoch budget or carried premise follows without a proof that the booking fold fits and preserves its budget.

### Active indices and fork-indexed data

`isActiveValidator` checks the activation and exit epochs; the PQ index list also excludes a replaced signer from its replacement epoch onward.
For example, at epoch 5 a validator with activation 0, eligibility 5 and exit `FAR` passes the old test but not `isActiveValidatorAtFork .pq`.
This example explains each predicate substitution below in `Proofs.Accessors`.

- `mem_getActiveValidatorIndices_of_isActiveAt`: ordinary activity implies membership only with the added `fork < .pq` premise; `mem_getActiveValidatorIndices_of_atFork` takes fork-aware activity instead.
  Readers to migrate include fast-confirmation indicators, sets, receiver exits, historical transport, margin drift, balance bounds, whistleblower and exit charges; also committee agreement, head totality, sibling cap and the inactivity-leak voter.
- `getActiveValidatorIndicesChecked_eq_ok_iff`: success with the pure list is equivalent to every fork-active position fitting in 64 bits, instead of every ordinarily active position.
- `getActiveValidatorIndicesChecked_error`: the statement is unchanged (the only error is overflow); its proof filters by fork-aware activity.
- `getActiveValidatorIndicesChecked_eq_error`: an out-of-range fork-active position now implies overflow, in place of an out-of-range ordinarily active position.
- `lt_of_getActiveValidatorIndicesChecked_ok`: proving an active position fits the index now takes fork-aware activity.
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

### Properties retained and limits of the checks

- `depositRequestsStartIndex_processDepositRequest_of_fusaka` still covers PQ without a new premise: from Heze onward the state has no start-index field.
- `getBeaconProposerIndices_active` still establishes ordinary activity for a freshly drawn proposer; it is not a statement about every entry in an inherited lookahead.
- `refill_candidate_at_visit` preserves the selected input record through earlier refill visits; successful moves keep registry size and all exit epochs.
- The `DepartureCoverage` conjunct of `epochStage_coverage` concerns original indices, so a failed admission appending an immediately exited validator is not a counterexample.
  Its separate `RegistryLifecycle` conjunct cannot assume assigned activation is immutable: re-entry at an original index can move activation from 0 to 16 while its exit stays `FAR`.
  The original-index exit claim is retained, but a checked refill or top-up step is not a full deposit-batch or whole-stage proof.
  Successful re-entry can also change the consolidation queue; it refutes the unchanged-queue frame, not exit coverage.

### Fork choice across the upgrade is not stated

`Store preset fork` types its blocks, states and messages by one fork, so `on_block` for the first PQ block on a Heze parent cannot be stated.
Upstream has the same limit (ethereum/consensus-specs#5566) and plans a store that spans every fork as a separate project.
The fork does not build its own; the fork-choice row across the upgrade waits for that store, and the reuse covers both the fork and the ring when it reaches upstream `pq`.

### Fork-aware draw contracts

The [sync witnesses](https://ampcode.com/artifacts/pq-synccommittee-totality-unconditional-counterexamples-lean-968c9f13-26e1-44de-bda0-f2359105e8eb) and [proposer and PTC witnesses](https://ampcode.com/artifacts/pq-lookahead-ptc-totality-decision-record-lean-witnesses-16a02612-9329-4584-b4d6-aa3ebf435a4d) distinguish empty candidates from arithmetic room.
An unslashed validator at the draw cap, activated at 0 and replaced at 3, passes ordinary activity at epoch 5 but cannot sign at PQ.
The Opus proof owners and independent Astra reviewer agree on these changes; agreement does not imply a downstream build.

- `SyncDrawEnds.of_atCap` asks for an attesting index at the draw cap (`isAttestingAtFork`), not an active validator: at PQ, equal registries can have an empty and a nonempty attesting list.
  Record uniqueness bounds the candidate list by the registry size, separately from that witness.
  `ProposersDrawEnd.of_atCap` reads the drawn PQ candidates and needs a registration ("Proposers and duties at the attester-record design").
  `mem_getEligibleValidatorIndices_of_active` became `_of_attesting`.
- `getActiveValidatorIndices_eq_of_eq`, `SyncDrawEnds.of_eq`, `ProposersDrawEnd.of_eq`, `ProposersDrawable.of_eq`, `slotCommitteeMembers_eq_of_eq`, `PtcDrawsEnd.of_eq` and `PtcDrawable.of_eq`: the comparison requires `.pq ≤ fork' ↔ .pq ≤ fork`, and from PQ equal attester records as well as equal registries.
  Two PQ states with the same registry and different records need not select the same indices; exact record equality is enough, with no uniqueness premise.
- `PtcDrawable` and the PTC window take record uniqueness of the source state, to bound sizes and committees; it concerns the records, not distinct PTC members, which the spec allows to repeat.
  At the PTC draw's intermediate epoch-stage state it is the temporary run hypothesis `EpochDraws.ptcUnique`; `PtcDrawsEnd` alone does not give it, so the epoch totality reader needs uniqueness transported to that state.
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

`RunConditions.loadRoom` replaces `preset.PTC_SIZE.toNat * start.load < 2 ^ 64` with a bound on `max PTC_SIZE PTC_SIZE_PQ`, equivalent to `∀ fork, (ptcSize preset fork).toNat * start.load < 2 ^ 64`.
Its sync and geometry conditions do not change.
This certificate covers every fork, so it strengthens the old generic starting condition even for a run that ends before PQ.
Mainnet and minimal recover it from the registry load bound of `2^40`.
For a PQ count of `2^63`, load 2 exhausts the arithmetic room despite the old bound; load 1 fits even when `ptcSmall` fails.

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

### Pending-balance totality before PQ

The reviewed producer at `c9c3e1a55` renames `processPendingBalances_total` to `processPendingBalances_total_of_beforePq`.
Callers supply `beforePq : fork < .pq` after `state`; all other arguments and postconditions are unchanged.
There are no in-repository callers of the old name.
`EpochElectra` calls the distinct theorem `processPendingDeposits_total`.

At epoch 2, a new 1-Gwei XMSS deposit can require immediate exit.
With withdrawal delay `2^64 - 1`, the plain deposit pass succeeds but the PQ pass overflows while setting the withdrawal epoch.
The [checked example](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7499984750) satisfies every old premise; it is not a canonical configuration or a run from genesis.
No all-fork replacement is established: it still needs input bounds for the arithmetic of immediate exits and successive refill bookings.

OpenAI authored the change and [Claude Opus approved it](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7500096047).
The producer passed its strict module build (1769 jobs) using only the standard three axioms for the renamed theorem.
Applications at minimal Heze and mainnet Electra typechecked; this does not establish PQ totality or a downstream build.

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
`sumMarked_active_eq`, `getTotalActiveBalance_toNat`, `sum_getReserveValidatorIndices` and `getTotalReserveBalance_eq` connect the sums to checked reads.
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

### A parent request can shorten an assigned reserve exit

`lives_processParentExecutionPayload` claims `Lives s t` after every successful parent payload from Gloas onward.
In Pari's `6e768fdbb`, it also requires `fork < .pq`.
Independent OpenAI review rejected this restriction: one index can violate monotonicity without invalidating the ordinary guarantee for the others.

The kernel witness runs `processParentExecutionPayload` with the mainnet preset, at PQ epoch 5 with the fork configured at epoch 0.
A matching parent bid and registered XMSS key authorize a request for validator 0; the payload succeeds through settlement and the final availability update.
Its assigned exit and withdrawable epochs both change from 10 to 6.
A full withdrawal request with matching credentials and address makes the same write.
Both controls use only standard axioms; neither establishes genesis reachability, a successful whole block or an invariant of every reserve validator.

The replacement must keep the ordinary per-index `Later` and fresh cases at every fork and identify the exceptional index by the successful authorized request and its two checked next-epoch writes.
It must compose across requests; before PQ only the ordinary cases apply.
`BlockCredits.block_balances` passes `Lives` and `RegistryLifecycle` to `BranchLedger`; `DirectSafety/Includable` uses `Ages` to reason about slashability of assigned active validators.
Neither caller supplies a global invariant about assigned reserve exits.
On unit 2, Pari's `dff011f0a` keeps `fork < .pq` on this theorem as a temporary cut, so `BlockLedger` builds; its docstring must say the cut is temporary.
b306's `livesBut_processParentExecutionPayload` replaces the cut: it holds at every fork from Gloas with the reserve-exit shape as its exception and no new premise. A write of `FAR` forces the old exit and withdrawable epochs to be `FAR` already, so that write changes nothing and takes the ordinary clause ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7513176802), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7513286200)). `LivesBut.lives` gives exactly the old `Lives` conclusion before PQ. Composition uses the second segment's validated frame and slashed persistence, which the endpoint shape alone does not give; the public exception carries no `E + 1 < FAR` field (Pari `eb560e7b9`, [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514184815)).
The replacement above stays required and open, owned by Pari's b306.

`BlockCredits.block_balances` concludes `Lives s t ∧ RegistryLifecycle s t`, so the same reserve exit falsifies it at PQ.
A successful block keeps the lifecycle from the parent result through the remaining operations (`EffectiveFall.lean:1121–1129`), so the assigned exit stays 6 and the lifecycle conjunct fails.
The exited index has activation `FAR`, so it cannot be slashed in that block, and its shortened withdrawable epoch also breaks `Later.withdrawable`.
The parent control does not supply a successful header, bid and rest of block: a whole-block `processBlock = .ok` witness is still open.
On unit 2 (Pari `06c5e4e75`, `c2941ba62`), these take `fork < .pq` as temporary cuts:
- `block_balances`, refuted at PQ as above.
- `Run.withdrawableKept_of_same_epoch`: the reserve-exit control turns an assigned withdrawable epoch 10 into 6 on a closed record, but no reachable state has it (below).
- `Run.balanceCorrections_of_same_epoch`: a proof-route guard. The reserve-exit control does not contradict the numbers. The proof needs the PQ curve or a proved dominating reward bound, zero sync reward without a sync read, and exception-aware eligibility transport.
  `BlockCredits.Reads` now reads `getBaseRewardTotal`, `Kept` and `Steady` carry `ReserveShapeKept`, and `block_balances` gives zero sync reward and share at PQ (Pari `22c3c79c7`, [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514459746)); the guard stays until the tally also uses the reserve-exit exception and prices its budget from that total.
- `Credited.potential` (internal to `BlockCredits`) holds only under `fork < .pq`, as a proof-route guard: it reads the active total through `Kept.reads`. `processOperations_floor` keeps its statement at every fork, since it never reads that field (Pari `c2941ba62`).

Their readers:
- `effectiveRise_le`, `Run.registryKept` and `quorumDrift_le_quorumReserve` take the temporary guard and lose PQ coverage until the end state lands.
  `quorumDrift_le_quorumReserve` reads only numerical projections, but they come from `Run.balanceCorrections_of_same_epoch`, whose proof builds its tally from `block_balances` at every block.
- `effectiveFall_le` takes no guard: its only link, `processOperations_floor`, has none.

The 10/10 → 6/6 fall is not reachable.
Write U for: every validator with activation `FAR` whose exit equals its withdrawable epoch and is not `FAR` has exit at most the current epoch plus one.
Before PQ every set exit is below its withdrawable epoch (`MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≥ 1`), so the upgrade's registered non-signers, which keep their exits with activation `FAR`, lie outside U and no later write can touch them; the upgrade gives a pending unregistered validator exit `E` and withdrawable `E + UD`, and at PQ the unseated exit writes `current`/`current + MIN` and a reserve exit `E + 1`/`E + 1`.
So a reachable reserve exit takes exit from `FAR`, where `Later.withdrawable` holds vacuously, or rewrites the same `E + 1`.
U is not preserved from an arbitrary Heze state: the run lemma crosses the upgrade with the existing `Run.registeredEligible`, and the reserve-exit case is proved at the operation, since U and the endpoint shape alone allow 6/10 → 6/6 ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514601164)).
`block_balances_but` concludes `LivesBut` and `UnactivatedKept` at every fork on arbitrary states (Pari `7514757565`); `block_balances` derives the old conclusion from it under U.
U is proved on runs from genesis (`Run.unactivatedExitsNear`, owned by b306), and `block_balances`, the two run theorems and their readers keep their old conclusions at every fork under U as an anchor premise; the parent-payload control shows U is needed ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514467797), [corrected form](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514509892)).

The required end state is an all-fork `block_balances` with these parts:
- activity through `forkActiveKept_of_marks` and `forkActiveKept_processBlock`;
- sizes, activation, fresh keys and the per-index guarantees at every fork, with the witnessed reserve-exit indices carried through request, block and run composition, keeping their two next-epoch writes and activation `FAR`;
- `SyncRewardRead` restricted to the sync era, with zero sync reward at PQ;
- the reward read tied to the PQ curve (active plus reserve stake, `Reserve.lean:60–67`), not the active-only total.
- `Credited.potential`, `Run.withdrawableKept_of_same_epoch` and `Run.balanceCorrections_of_same_epoch` without their guards.

The reserve-exit exception is one endpoint shape, `ReserveExitWrote epoch old new` in `PqReserveExit`: old and new activation `FAR`, and new exit and withdrawable both `epoch + 1` in natural numbers.
It records the shape a successful reserve exit leaves; it does not prove that a request took place.
Activation `FAR` follows from the exit's guard: outside the replaced arm, `is_reserve_validator` requires `epoch < exit`, and then holding no seat means activation `FAR` (`initiate_reserve_exit` at `4eacf6f86`). The write sets exit and withdrawable to the same `epoch + 1`.
The per-index clauses of `Lives` and `RegistryLifecycle` both read `old clause ∨ (.pq ≤ fork ∧ ∃ e, start ≤ e ≤ end ∧ ReserveExitWrote e old new)`.
Composition does not follow from the two contracts alone.
For example, at epoch 5, with activation `FAR` throughout, 10/10 becomes 6/6, and a later pair 6/6 → 6/7 with the validator slashed satisfies both `Later` and `ValidatorLifecycle`; the composite is neither ordinary nor the shape.
So composition carries a frame for validated operations: an ordinary validated operation on a reserve-written record keeps its activation and both written epochs.
An ordinary step followed by a reserve exit composes through activation equality; two reserve exits use the later write.
Epoch processing and the upgrade keep their own lifecycle exceptions unless their frames are proved.
On a run the witness epoch stays in the result after it expires: 10/10 → 6/6 never becomes ordinary again.
Readers that know activation, such as eligibility and activated withdrawability, exclude the shape through their activation bounds; `Lives.withdrawableKept` and `RegistryKept.withdrawable` are not exported unconditionally, and arbitrary readers take the disjunction.
A same-epoch block keeps reserve membership and effective balances at old indices; the frames come from the operations' guards, not from `MarksKept` alone (`ReserveKept`, owned by b306).
So `getTotalReserveBalance` is equal across a same-epoch run with `.pq ≤ x.fork`; before Electra a deposit can append a `FAR`/`FAR` pending validator that the bare sum counts.
`getBaseRewardTotal` is equal across a same-epoch run at every fork ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7513182039)).
It is owned by Pari's b306, with the `marksKept_*` lemmas made public by the `ActiveKept` owner ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7511821862), [follow-up](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7512114106), [`c2941ba62` review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7512253092)).

### The honest proposer opens a leaf of its registered VRF tree

**Old claim.** The two `stateBeforeOperations_honestBlock` success results do not limit the current slot.
Their BLS reveal argument and the `HonestBlock.syncBits` projection do not cover the PQ API at `eb2e09a34`.

**Rule.** The PQ case of `processRandao` checks the slot and the registered root.
The honest construction uses the same seed for `computeVrfProof` and `computeVrfRoot`.
`isValidVrfProof_computeVrfProof` proves the opening for indices below `2^VRF_TREE_DEPTH`.

**Control.** Slot `2^31 - 1` is the last index of the committed tree.
At slot `2^31`, a header at the preceding slot is fresh and adding 8192 still fits in 64 bits.
The path then ends at node `(31, 1)`, not the root position `(31, 0)`.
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
The [owner ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7497464461) also distinguishes the pre-PQ BLS aggregation readers from the PQ XMSS path.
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
At spec `71f90794f`, `xmss_verify` rejects a signature whose leaf index (its first four bytes, little-endian) is below `XMSS_RESERVED_LEAVES` = 2^15; those leaves sign the messages system contracts verify, such as the proof of possession at leaf 0, preregistrations and exits. So the honest-signing witness is for a leaf of at least 2^15. With verification off (`acceptAll`), as with XMSS inactive in pyspec, no leaf is rejected ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7526439703)).

**Control.** An absent registration reads as a zero key; lookup alone does not establish ownership.
Even a valid member signature need not appear when the block's signature budget has already been consumed.
These are local construction rules, not examples of reachable failures.

**Conclusion.** Conditional on signature availability, the PQ proof still has to derive which votes the proposer includes.
Check committee membership, duplicate removal, priority, group limits and signature capacity in the actual constructor.
It emits signature bytes in attester-index order; successful aggregate verification and block processing are not signer assumptions.

**Callers.** Keep BLS-only witnesses inside the BLS branch of honest attestation and slot-aggregate construction.
Their list, state-preservation and proposal-success readers need a PQ path wherever the old result covered PQ.
Do not treat the already pre-Gloas plausible-liveness instance as proof of liveness at PQ.

**Status.** The [owner ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7497544123) specifies a model, not an implemented signer or a checked PQ liveness theorem.
Independent [source review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7497593582) confirms the witness must refer to the intended inputs, not the aggregate already chosen.
The proof must transport the registered-key lookup to the attestation check and match the ordered signature slices to the indexed attesters.

For proposal construction, `applySignedBlock_of_processBlock` needs a different witness.
`getBlockSignature` constructs BLS signatures; neither that key nor an attestation signature supplies a PQ block signature.
At PQ, supply one signature on the block with its computed post-state root under the pre-state proposer's registered key and current-epoch proposer domain.
At the same slot a different state root gives a different signing input; availability for the unrooted template is insufficient.
The construction still has to prove `verifyBlockSignature` and `applySignedBlock` succeed.
`exists_signed_of_processBlock` consumes the result; before PQ keep the BLS corollary, and at its pre-Gloas caller discharge the PQ condition by fork order.
This proposal-success assumption is not evidence for signed safety or a new `Step.Honest` field.
The caller has not yet been checked on a combined build.

### Canonical PQ body wire and signature coverage

The [independent wire review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7497376996) compares `e0a80393e` with pyspec `01c5c8943`.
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
The [owner's targeted build](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7497960522) passed with warnings as errors and only standard axioms across 22 theorems.
Independent GPT-6.2 Astra source review accepted the statement on `e0a80393e`; it did not rerun the build.

### Slashing protection uses the message pair at every fork

Four EIP-3076 signing-history theorems take `ProposerSlashing fork` at the fork of the state.
The fork index is required by `processProposerSlashing`; it adds no hypothesis.
The proofs use distinct header messages at the same slot and do not read either signature.
The two `signBlocks` wrappers call their `importAndSignBlocks` counterparts; no other Lean callers need migration.

The interchange history is keyed by `BLSPubkey` and takes an arbitrary `signingRootOf`.
Equal signing roots in that model do not establish a cryptographic hash collision, XMSS key identity or authorship.
Independent box GPT-6.2 Astra source review accepted `9f50a8043f78` on `e0a80393e`.
The [owner's build](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7498172383) checked the module with warnings as errors and the four declarations with only standard axioms.
Two importers stopped in `Containers.Misc`; this was not a full build.

### Gossip proofs use the verifier result, including rejection

The block and sidecar proofs at `31d6881914da` read the fork-aware check as `.ok valid`, not as an assumption that the signature passed.
They use the proposer domain at the message-slot epoch and the head state's genesis validators root.
Before PQ they read the BLS signature and the packed signing root; at PQ they read the XMSS signature and raw root under the head state's index lookup.
The Gloas block proof covers PQ; the pre-Gloas block proof keeps its restriction.
The partial-header outcome lemmas are fork-generic even though the partial sidecar dispatch is pre-Gloas.

No external Lean caller reads a changed signature premise, so the blob, column and partial lemmas have no extra BLS corollaries.
Independent box GPT-6.2 Astra source review accepted both modules on `58b7eedb6`.
The [owner's targeted build](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7498186338) passed with only standard axioms on the 22 audited declarations.
`SidecarInclusion` and `BlockHandler` stopped in other dependencies.

### Historical validator activity along a run

The [reviewed RunKept proof](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7501221973) replaces ordinary `ActiveKept` through `activityFixedEpoch state` with fork-aware activity.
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

### Honest BLS aggregates before PQ

The [checkpoint 8 proof branch](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7501889633) separates two ways of including attestations.
`honestAttestation` builds a BLS aggregate before PQ; the PQ proposer collects signed singles with `computeBlockAttestations`.

- **Definition:** At PQ the BLS helper returns `noMessages data.slot data.beaconBlockRoot` instead of trying to build an aggregate.
- **Control:** The error branch precedes committee lookup, so even a committee with honest signers cannot make this helper succeed at PQ.
- **Existence:** `honestAttestation_exists_ok` takes `beforePq : fork < .pq` before its former arguments; its pre-PQ conclusion is unchanged.
- **Successful reads:** `lt_pq_of_honestAttestation built` derives the fork bound from success, so `honestAttestation_spec` needs no new premise and concludes equality with `attestation.signature.bls` at that bound.
- **Unchanged statements:** `honestAttestation_signers` and `processAttestation_honestAttestation` still take evidence of a successful build.
- **Callers:** `LivenessBlock` and `HonestSlotAggregate` must pass the bound on their BLS paths and use the collector at PQ; this is not a pre-PQ restriction on liveness.
- **Checks:** The checkpoint owner reports passing named targets and standard axioms on `6818efcf9`; independent review and caller builds are separate gates.

### Proposer signatures and slot aggregates

The [checkpoint 9 proof branch](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7502819262) keeps the state-root calculation separate from signature verification.

- **State root:** `computeNewStateRoot_eq_ok_iff` uses zero BLS and XMSS signature fields, runs the transition with `validateResult = false`, and hashes the resulting state.
- **Signed transition:** `stateTransition_of_computeNewStateRoot` covers every fork and requires verification of the block with its updated root, using BLS before PQ and XMSS from PQ.
  The theorem does not supply a signature.
- **Requests:** At PQ, `mem_requestTypes` adds `0x07` for preregistration and `0x09` for voluntary exit; it does not add `0x08`.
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

The [checked registry-step obstruction](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7502751177) concerns an arbitrary state, not a run from genesis.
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
The [upgrade control](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7505899074) keeps the historical count under this invariant.
Without it the count can fall at an arbitrary Heze state; the control does not start from genesis.
The proposed proof takes the invariant once at an arbitrary Heze anchor and derives it along runs from earlier anchors.
The [independent review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7505972009) accepts the invariant design only.
`RunHolds.toChainHolds`, its single-slot callers and their multi-slot induction need a public statement audit before narrowing any anchor contract.
The remaining writer frames, run induction and checked production reader are open.

### Consolidation cursor headroom

Keep the pre-PQ consolidation cursor equality and bound the PQ cursor in natural numbers.
Each successful booking costs at most its amount divided by its own positive rate, plus one.
A winning top-up can bid the capped, rounded full credited balance, not just the deposit.
The [exit and registry fold review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7505864698) does not establish the bound for a whole PQ epoch.

The pending deposit stage takes a local reserve from the refill input.
It does not prove that the epoch starts with this reserve.
Bound the cursor from the actual run anchor through the caller's horizon, including the next epoch and any intervening blocks.
For a PQ run, [use the charged cursor bound](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7506059497) with separate block and epoch charges.
Reserve the next epoch at its input, using the same epoch charge as the run proof.
For a crossing run the proof needs a finite starting bound at the upgrade.
The larger bound does not imply the old `RunBounded.consolidations` field.
Failure to dominate a conservative deposit reserve is not a counterexample to the old bound on an actual run.
The separating control and the public reader migration remain open.

### Supply potential across reserve rewards

Keep PQ in the epoch issuance theorem.
Charge ordinary and reserve rewards in one prefix ending at `reserveRewards`.
Prove nonincrease for the suffix after that prefix.

The [reserve-credit obstruction](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7504814835) follows from the definitions on the typed proof branch.
An unslashed, unscheduled reserve validator contributes `max balance effectiveBalance` to shared potential.
If its balance is at least its effective balance, a positive reserve credit raises its contribution by the credit.
The suffix after ordinary rewards includes that write; the suffix after reserve rewards excludes it.
This is a reason to change the proof boundary, not a counterexample to the whole-epoch issuance bound.
The previous epoch determines reserve payees, while the current epoch determines the reward curve.
The [design clarification](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7506094067) confirms that this timing is intentional.
The steady-state issuance comparison is not a per-epoch cap across reserve exits.
A validator exiting at the current epoch can count as a payee without counting in the current reserve.
`SignersWithinActive` bounds flag signers, not those reserve payees.
In the [minimal stage control](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7505988441), three departing reserves receive 26,081,508 Gwei.
The ordinary issuance bound at 128 ETH is 22,897,408 Gwei.
The independently reviewed reserve term at the current curve rate bounds the extra credit by 28,979,451 Gwei.
Charge it once per PQ reward prefix and zero times before PQ.
`reserveIssuanceAt` reads the curve and rate from the state, so the proposed epoch headline adds no premises.
The run budget must cover departures at the boundary; a uniform charge of about 2.5e14 Gwei per mainnet epoch is not accepted.
Neither a whole successful epoch nor a reached-run counterexample was checked.

### Deposit dispatch and exit bounds

The legacy applicator preserves `ExitFarFrom`; the PQ dispatcher need not.
A fresh losing applicant exits at the current epoch.
The public `charge_of_exit` reader already ends before Gloas and needs no new restriction.
For generic invariant transport, prove preservation for the selected applicator on successful calls.
The PQ case must cover booking, insertion, refund and identity registration; it cannot assume arbitrary writes preserve the relation.

In `PendingTail`, `epochPrefix_kept` covers justification, inactivity, ordinary rewards and reserve rewards.
Reserve credits change balances only, so the prefix still preserves validators and the slot.
`pendingTail_processEpoch` reads this prefix through `processEpoch_registryCut`.
The private epoch stage and trace proofs carry `finalized ≤ epoch`; they have no external callers.
A winning fresh PQ admission can schedule a newly appended validator.
The replacement for the FAR-activation suffix is recorded under "Fast confirmation registry transport is bounded at PQ".

### Reserve and upgrade exits outside the queue

Three PQ writes set an exit epoch without the exit queue.
`initiateReserveExit` sets exit and withdrawable to `epoch + 1` on a validator with activation `FAR`.
A losing PQ admission sets exit to the current epoch and withdrawable to the current epoch plus `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, with activation `FAR`.
`upgradePqValidator` lowers a non-signer's exit to the fork epoch `E`, also on validators not yet activated.
They break facts that every queued exit satisfies, so one exception covers them:

```text
PqUnqueuedExit config v :=
  v.activationEpoch = FAR                      -- reserve exit, losing admission
  ∨ v.exitEpoch = config.PQ_FORK_EPOCH         -- upgrade lowering
```

Neither arm records where an exit came from: an untouched pending validator meets the first, and a queued exit can fall on `E`; the predicate marks exits that may have been assigned outside the queue.
Control for the losing admission: `losing_admission_exit` ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508034756)).

Each affected statement becomes `old ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v)`, so its content before PQ is unchanged.
The predicate lives in `ActiveKept` or a module below it, so `ActiveKept` and `ActivationExitOrder` read the same definition.

- Control for `ChainStep.exit_assigned_activated`: `control_reserveExit_unactivated`: at epoch 5 a reserve validator with every epoch `FAR` takes a reserve exit without being activated.

- `ActivationExitOrder`: `Kept.order`, `gap`, `activated` and `delay`, and `Run.activationExitOrder`, `Run.exit_activation_gap`, `Run.exit_activated`, `Run.exit_withdrawable_delay`, `Run.withdrawable_eq_exit_delay` `Run.withdrawable_eq_exit_delay`, and the stage forms `EpochStage.Edge.activationExitOrder` and `Edge.exit_withdrawable_delay`; the losing admission separates the order inside an epoch.
  Control: `activationExitOrder_obstruction` (workbench `a3dba80a6`): validator 0 goes from `FAR`/`FAR`/`FAR` to exit 11, withdrawable 11 at epoch 10.
- At the upgrade, a non-signer whose exit stays below `E` can have its withdrawable epoch lowered to `E + UD`.
  Its `delay` then needs `MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≤ UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY + 1`.
  The bundle `Config.UpgradeDelayFits` states `MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≤ UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` and `0 < UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`, proved for mainnet and minimal (2^8 ≤ 2^14).
  The statements that read `delay` and the chain theorems that cross the upgrade take it as a parameter hypothesis, as `Config.CommitteeWindowsFit` is taken.
  Control: `upgrade_delay_escape` with `E = 9`, `UD = 1`, `D = 5`: exit 8 keeps, withdrawable goes from 13 to 10.
- `Kept.eligible` and `Run.eligibility_le_finalized` keep their pre-PQ statement at every fork; see "Activation requires finality again at PQ".
- `CapStep.frozen`: `old exit = new exit ∨ (.pq ≤ f ∧ PqUnqueuedExit config new)`.
  `CapStep.withdrawal.1` concludes `w.withdrawableEpoch = v.withdrawableEpoch ∨ (.pq ≤ h ∧ w.activationEpoch = FAR)` for slashed validators with an assigned exit, since the upgrade keeps a slashed validator's withdrawable epoch.
  `CapStep.run` and `Run.validatorCap_mono` keep their statements.
  `Run.newly_slashed_withdrawableEpoch`, `Run.slashed_withdrawableEpoch_mono_epoch` and `Run.slashed_withdrawable_eq` take `SlashedActivated` (a slashed validator has an assigned exit and an assigned activation) of the run's first state, with `RegisteredValidatorsEligible` when that state is between Heze and PQ; the target is that `Run.slashedActivated` proves both from genesis, under `CapOrder` and a positive withdrawability delay, and is open until it lands; the latter two lemmas drop their queried-key `assigned` premise, which the anchor supplies ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510332545)).
  Control: `reserveExit_breaks_capStep` (`44e608fbb`): a slashed reserve validator goes from 14/14 to 11/11.
  `CapStep.upgrade` takes `t.val.fork = .pq → currentEpoch = PQ_FORK_EPOCH`, since a bare `upgradeNext` does not check the epoch.
  `processUpgrades` calls `upgradeNext` only when `upgradeDue` holds, which fixes that epoch, so run-level readers prove the premise.
- `Run.departure_charge_exit`, `Run.departure_charge_of_assigned` and `Run.departure_baseline` take the same exception.
- `Run.exitWithdrawableOrder` keeps its statement at every fork: each PQ exit write keeps exit ≤ withdrawable.
  `ChainHolds.invariant` already carries it at every fork; the top-up bypass argument reads it there.
- `ChainStep.exit_assigned_activated` concludes `activation ≤ current ∨ (.pq ≤ fork ∧ (PqUnqueuedExit config w ∨ v.activationEpoch = FAR))`.
  The last case states that the validator before the reserve exit was never activated; proving the exception about the validator after the block needs a frame over the later block steps, which is open.
- The `CapStep` companions `AssignedPartials`, `UnassignedEligibleBalance` and `ScheduledFree` take `f < .pq`; every reader is before Gloas.
  Controls: `booking_unassigns_partial`, `booking_unassigns_underfunded` (both with a `FAR` consolidation cursor) and `booking_schedules_underfunded` (an ordinary cursor).
- `preKeyCharge` also takes `f < .pq`: a booking at a `FAR` cursor takes the charge from 32 to 64 ETH (`BookingControl.lean`).
- `processUpgrades_validators_of_electra` and `processUpgrades_retained_data` take `post.fork < .pq`, as `upgradeNext_validators_of_electra` does.
- `advanceSlotAcross_consolidationQueue`, `departure_charges_le_window_electra_cap` and `queueCarry_le_of_tail` take `fork < .pq`.
  At PQ, admissions book consolidation churn and reserve exits spend none.
  The PQ churn bounds are the charged cursor bound and RunCharged; every reader of these three ends before Gloas.
  Controls: `upgrade_lowers_assigned_exit`, `upgrade_assigns_exit_without_churn` and `admission_moves_consolidation_queue` (`8fd8e28e0`).
- All controls are constructed states.
  The reached path is the designed reserve exit of an unscheduled reserve validator.
- [Ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507041001); [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510572524).

### Flags at the upgrade and at refill

`FlagsActive` (flagged implies active) fails at the Heze to PQ upgrade.
Unregistered active validators with execution credentials become reserves and keep their participation flags.
That is the designed path, so a premise excluding flagged reserves would be false on mainnet runs.
The PQ statements conclude the existing `_except` forms instead.
The target chain form carries the exceptions from the preceding state and expires inherited flags by rotation: on a fork crossing the slot rotates before upgrading, so inherited previous-epoch flags expire at the next rotation, and two rotations bound a bare upgrade; this chain form is open.
At refill the exception stays for chains from arbitrary starts; it can be dropped only for genesis runs, once a reached invariant shows a handed-over signer carries no flag.
Controls: `UpgradeControl.lean` and `SlotControl.lean` (`c88c982d`), constructed states; the five pre-PQ restrictions in `8b7f09574` are not used.
[Ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507072996).

### Effective-balance statements at PQ

- `EpochStage.Edge.balances_eq` also excludes `reserveRewards`; control `balances_eq_six_fails`.
- `DirectSafety.total_active_congr` is false at PQ under `ActiveKept`.
  `total_active_congr_atFork` takes `ForkActiveKept` at every fork; the old name needs both endpoint forks before PQ.
- The hysteresis theorems fail at PQ under a frozen cap.
  `updateHysteresisAt_of_advanceSlot` and `_of_processSlots` take `fork < .pq` ("The pending consolidations raise only reserve effective balances"); the run and crossing forms `_of_run_slot` and `_of_crossing_slot` keep `fork < .pq` legacy conclusions, and their `UpdateHysteresisAt` corollaries are being added.
- Branch `work/caspar/pq-effective-kept` `12b5d3516`; [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510769850).

### Fork-aware totals in reward and churn readers

These follow the executed spec and are unchanged before PQ.

- `rewardPasses` and `attestationCredit` take the configuration and read `getBaseRewardTotal`, as `processAttestationAltair` does.
- `mem_keysAt_epoch_of_indexable` concludes `isActiveValidatorAtFork`, because replaced signers are not active at PQ.
- `Store.ForwardReachableWith.weight_add_weight_add_stake_le_withBoost` (SiblingCap) asks its voters to be active at the fork: committee weight counts only fork-active validators, so a replaced signer past its handover would count in the stake but add no weight. Its only caller already supplies the fork-aware test (Pari `73dab6f51`). At PQ epoch 2 a replaced signer (activation 0, eligibility 1, exit `FAR`, 32 increments) adds 32 to the stake while the whole-epoch maximum is the one-increment floor ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7513974446)).
- `activeBalanceTotal` sums over `isActiveAtFork`.
- `Totality/Departures.activeBalanceAt_le_total` bounds plain activity by `getBaseRewardTotal` instead of the active total, at every fork, and `SupplyBlock.blockPerIncrement` reads the same total, as the executed PQ attestation reward does. A replaced signer past its handover is plain-active but outside the active total, so the old bound is false at PQ; it is inside the reserve sum. The departure budget bound itself is unchanged: with plain stake `A ≤ T`, the reward's `sqrt T` denominator is compared with `sqrt A`, and `A` is at most the budget; `T` itself can exceed the budget (32 ETH handed over, no fork-active stake, 1 ETH floor: `T = 33`). Flag weight keeps plain activity; at PQ the run gives only `FlagsActiveExcept`, since the upgrade copies flags while deactivating or exit-capping some non-signers, so `ChainBlock`'s flag-weight reader needs the exceptions' expiry or a term for surviving flagged exceptions ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514734492), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514784867)).
- `activeBalanceTotal_eq` takes `ForkActiveAt (getCurrentEpoch a) a s` instead of `ActiveKept (activityFixedEpoch a) a s`, at every fork.
  `ActiveKept` compares plain activity, which a replacement mark leaves unchanged while the fork-aware total drops the replaced validator: at epoch 1, eligibility 0 against 1 with activation 0 and exit `FAR`.
  A pre-PQ caller derives the new premise from `ActiveKept` (Pari `dff011f0a`).
  At epoch 5 a validator with activation 0, eligibility 5 and exit `FAR` is active by `isActiveAt` but not at PQ.
- `processRewardsAndPenalties_balance_le_of_inactivityUpdates` reads the base reward at `getBaseRewardTotal config`.
- [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510672163).


### The base reward of a block reads the curve

- **Declarations:** `blockPerIncrement`, `blockRewardCap` and the theorems of `Proofs/Transition/Totality/SupplyBlock` that read them; `FlagsWithinActive` and its theorems in `Totality/FlagWeight` and `Totality/FlagsActive`; `processBlock_supplyPotential_le` and `processBlock_exits`.
  New: `getBaseRewardTotal_congr` in `Totality/Reserve`, and `getTotalReserveBalance_processBlock`, `getTotalReserveBalance_attestationsStart` and `getBaseRewardTotal_eq_of_totals` in `Proofs/Transition/ReserveKept`.
- **Before:** `blockPerIncrement preset state` read the base reward per increment at `getTotalActiveBalance state`.
  From PQ the attestations read it at the curve total, which bounded the reward from above only.
- **After:** `blockPerIncrement preset config state` reads it at `getBaseRewardTotal config state`, zero before Altair and on a read error.
  Before PQ it is the same value, errors included, by `getBaseRewardTotal_of_lt_pq`.
  A block keeps the curve total: the active total as before, and from PQ the reserve total through ReserveKept.
- **Reason:** [ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514734492); the departures bound of lane E reads the same total.
- **Callers:** `Departures`, `ChainHolds` and `ChainBlock` pass the configuration with lane E's change to `activeBalanceAt_le_total`.
- **Checks:** on the unit-2 base `94d530569`, `lake build --wfail` passes for ReserveKept, Totality/Reserve, SupplyBlock, FlagWeight, FlagsActive, PotentialBlock and ExitsBlock.

### Attester-record design: reserve exits are charged

At spec `f4264c2c4` a reserve validator's exits and partial withdrawals go through exit churn like an attesting validator's, and its consolidations through consolidation churn, although it casts no votes.
This is conservative for the weak subjectivity period, so the exit-queue facts and the departure-charge bounds keep their pre-PQ form with no split; an earlier spec head that let seatless reserve exits skip the churn was reverted by fradamt ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7517365756)).

### Attester record bounds

At spec `51b805b4b` the attester records satisfy, on runs whose consolidation bookings stay below `FAR` (a run ceiling of `PqRunCeiling` shape): one record per validator, at most N seat holders, at most N records attesting at any epoch, and at most 4N records, proved through monotone consolidation bookings.
The spec note's original three-class argument missed a scheduled seat record whose validator exits exactly at the current epoch; pq-cl's corrected note (`139d09efa`, not yet on the canonical line) splits the kept records into those attesting at the previous epoch, current holders, and holders at the end of the previous epoch's processing whose validator exits now, each at most N. 3N is the target on that split ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7516826009)).

### Cuts that the attester-record re-pin removes

These cuts exist only because of the old PQ encoding: replaced signers, refill rewriting activation, and the reserve-exit arm of `withdrawalRequest_cases`. Each sits under a pre-Gloas `early` in SlotReplay or BlockFold, so no top-level coverage is lost, and each is removed at the attester-record re-pin, with the existing control cited instead of a new one ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7515230127)).

- `WithdrawalRequestsReplay` and `QuietStep.withdrawalRequest` take `fork < .pq` (control: the 10/10 → 6/6 reserve exit).
- `reservedReplay_registrySlashings_frame` takes `fork < .pq` (refill rewrites activation and eligibility).
- `reservedReplay_epochPrefixDeposits_facts` takes `fork < .pq`, inherited from the frame above.
- `initialOwnership_exists` and `initialOwnership_endpointCover` take `fork < .pq`; at the re-pin they are re-checked rather than removed, since a reserve validator is active but outside the attesting total.
- `reservedReplay_upgrades` takes `fork < .pq` because the upgrade still writes exits and activations in both designs; its end state is an across-upgrade form that names those writes, owed when SlotReplay's guard lifts.
- `reservedReplay_epochNext` takes `fork < .pq` at both ends because the effective-balance freeze and the guarded delay conjunct of `PendingConsolidationsOrdered` hold only before PQ; at the re-pin the freeze moves to validators without a seat, and the end state reads that cap and `PendingWithdrawOrdered`, owed when the slot replay's guard lifts ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7515556245)).

### Activation requires finality again at PQ

At spec `f4264c2c4`, `Run.eligibility_le_finalized` and `Kept.eligible` hold at every fork, PQ included: an activated validator has its activation eligibility at or below the finalized epoch.
This is fradamt's "activation requires finality", which the old PQ encoding broke.
It holds because each PQ activation is gated on finalized eligibility.
- Newcomers take seats only once eligible for activation.
- Refill candidates are already active.
- The upgrade activates a registered validator only when its eligibility is at or below finality.
- A queue write of eligibility on a validator with an assigned activation would need finalized = `FAR`, which the induction rules out.

The old disjunct `.pq ≤ fork ∧ PqScheduled v` is gone, and so is `PqScheduled`. Its readers (ExitCharges, BalanceBounds) used only the left disjunct.
`PqUnqueuedExit` (activation `FAR` or exit at the PQ fork epoch) keeps its statement and still covers the exits written outside the queue: `exitUnseatedEntrants` and the immediate exit of a new deposit without an XMSS key.

It does not by itself close the PQ recency premise on fast confirmation's registry transport, or head totality's justified-switch case.
Both compare registries across branches, and this fact bounds an epoch in one run; it does not say the index was present at the common prefix.
It does not close `headRecent`, which comes from the attester-record prune, not from activation.

Lane L3 (Pari), `work/pari/pq-unit3-exit-queue` `9bfbff730` and `f4096eab2` ([records](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7519371493), [ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7519445124), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7519661652), source-only; the module's closure is not yet green).

### Proposers and duties at the attester-record design

From PQ, the proposer draw takes keys that are active, registered and unslashed, while `getActiveValidatorIndices` is the attesting set.
A registered reserve key is active with no attester record, so it can be drawn from outside the attesting set.
- `getBeaconProposerIndices_spec` concludes membership in the active indices only before PQ.
  `pqProposerCandidates_spec` keeps the PQ coverage: each candidate is found, active, unslashed and registered.
  `getBeaconProposerIndices_active` (plain activity) holds at every fork.
  Control: one active, registered, unslashed key with no attester record is a candidate while the attesting set is empty (kernel-checked); the draw succeeding is checked with `#eval` only.
- `dutiesResponse_sync_unknown` takes `fork < .pq`.
  From PQ the state holds no sync committee, and `dutiesResponse_sync_of_pq` gives the PQ answer, the outside-period error, for every PQ state.
- `Run.lookaheadActive` drops its `PqRunCeiling` premise, a widening.
- `ProposersDrawEnd.of_atCap` needs a PQ registration conjunct: a key at the draw cap with no registration leaves no candidate, and the draw fails (kernel-checked control).
  This is a debt on the run hypotheses: `RunHypotheses.draws.proposers` carries it until a run lemma proves that a registered key exists at PQ.
- `EpochDraws.ptcUnique` is a temporary run hypothesis: record uniqueness at the intermediate epoch-stage state the PTC draw reads.
  L1's record lemmas give uniqueness at whole-step boundaries; the field goes once they reach the epoch stages.
- `getCommitteeAssignment_unique`, `_exists` and `Duties.dutiesResponse_attester_error[_code]` take `AttesterRecordsUnique`, which `attesterRecordsUnique_of_lt` proves before PQ and `RecordsWellFormed.unique` from PQ.
  Duplicate records make the attesting list longer than the registry, which the shuffle and committee arithmetic read.

Lane L8, `work/caspar/pq-unit3-proposers-2` `7a7fedd3f` ([forms](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7520593163), [ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521228833), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521341386)).

### Effective-balance updates read the PQ cap

`updateEffectiveBalance` reads the PQ cap on the validator it already holds, `effectiveBalanceCapOf`, equal to `getEffectiveBalanceCap` at every index below 2^64 (`effectiveBalanceCapOf_eq`); runs get that bound from `RegistryIndexable`, since the progressive registry list carries no 2^40 bound in its type ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521038425)).
`UpdateHysteresisAt` reads that cap from PQ and the withdrawal maximum before, with no new premise; `processRegistryUpdates_ok_of_pq` states the PQ registry update as prune, Electra pass, seat updates and exits of unseated entrants ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521341384)).
The epoch base laws gain the three record writes (`recordsPush`, `recordsPrune`, `recordsSet`), so every frame instance states what it does to the attester records ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521341357)).

### The pending-consolidation pass raises effective balances at PQ

From PQ, `process_pending_consolidations` runs `increase_frozen_effective_balance` on a target without a seat (spec `42111688b`), a real write.
- `passPendingConsolidations_kept` and `processPendingConsolidations_fields` keep the registry only before PQ; from PQ they give `PassRegistry`: every untargeted validator and every field but a target's effective balance kept.
  Readers that threaded whole-registry equality read the fields they use through `PassRegistry.lookup` or `.size_eq`.
- `processPendingConsolidations_effectiveSupply_eq` keeps the effective-sum equality before PQ.
  From PQ the target is to state, for a successful pass, effective sum after ≤ before + the balance actually moved, summed over the transfers made; the bound is attained.
  It does not give the epoch's `effectiveBalanceSum < 2^64` headroom or the per-validator cap: a balance can be credited and moved again, so the moved sum is not bounded by the starting supply.
  Epoch totality at PQ needs a separate budget argument and, per validator, "unchanged or at most the target's credential cap" from the write; both are open.
- `processPendingConsolidations_total` takes, from PQ, `room`: every effective balance at most its credential cap, and one cap of headroom beside the balance sum below 2^64; the raise can overflow without it (sufficient, not necessary).
- `withdrawalRequest_cases` has three cases at every fork; the reserve fast exit is gone from the spec.
Controls: `review/pq-unit3-requests/FrozenRaiseControl.lean`, constructed states: a target goes from 32 to 33 ETH and the effective sum from 33 to 34 ETH; a target at `2^64 − 1` overflows.
[Rulings](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521767818); [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521850096).

### Flags across the PQ upgrade

The five temporary `fork < .pq` cuts on the flags theorems are gone: `FlagsActive.of_advanceSlot`, `of_upgradeNext`, `of_processUpgrades`, `ChainStep.flagsActive` and `flagsActive_of_chainSteps` hold at every fork.
The two upgrade lemmas take, from PQ only, `fresh`: no current flag is set and the epoch is at least 1. Each part has a case where the upgrade breaks the statement without it, on a non-reserve validator (with BLS credentials): an exit capped at `E` while a current flag stays set, and at epoch 0, where the previous epoch is `E` and a previous flag stays set. These cases are source-level.
`ChainStep` proves `fresh` itself, since a due upgrade sits at the first slot of an epoch of at least 1, so the chain theorems take no new premise.
`FlagsAttesting`'s chain forms take `Invariant`, because follow-activation alone does not carry along a run; `processEpoch_attesting` keeps the attesting set over the epochs a run reads, under record uniqueness and follow-activation.
The arbitrary-state partial-upgrade API (`FlagsActiveExcept`, `HandedOver`, `SlotExcepted`, `PqDeactivated`, `PqExitCapped`) is retired; the upgrade still caps exits.
Lane L8 (Pari), `work/pari/pq-unit3-flags` `812f68810` ([forms](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7519236845), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7523148070)).

### Attester records in the run invariant

`Invariant` carries `records : ∀ pq, RecordsKept state pq`: the attester records are unique, and follow activation (a validator with activation `FAR` has only records whose start and end are `FAR`, and each record names an index inside the registry).
Uniqueness alone does not carry along a run (a state that follows activation but holds duplicate records), and without the end clause an entrant whose only record has a finite end can win a seat and gain a second record.
The field is vacuous before PQ, proved across the upgrade (`RecordsKept.of_upgradeToPq`), and kept by every epoch, slot and block step under `RegistryIndexable`; `Frame.invariant` and `UpgradeFrame.invariant` take the step's records fact, and `ChainStep.invariant` lives in `Chain`.
Statements that read records from an arbitrary state, such as `computeBlockAttestations_covers` and the committee and shuffle bounds, take `AttesterRecordsUnique` as a well-formedness premise like `within`; every invariant-carrying state supplies it, so no run-level theorem gains an assumption.
`Run.recordsWellFormed` (one record per validator, at most N seat holders, N attesting at any covered epoch, 3N stored) takes `booked`, a consolidation booking below `FAR` at the last state; on runs that start at PQ, `Run.earliestConsolidationEpoch_ne_far` discharges it under `EpochCharged` and a strict run ceiling, and the booking never moves back along PQ, so the one fact carries backwards. Runs that cross into PQ wait on the `PqRunCeiling` wrapper ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7524850413)).
`committeesKept_advanceSlot` takes a records equality only for a slot that crosses an epoch; a slot within an epoch keeps the records, so PQ slots stay covered ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7524628437)).
Lane L1, `work/pari/pq-unit3-attester-records-2` `cf3564049` and `work/pari/pq-unit3-records-wellformed` `b93615401` ([forms](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7520057721), [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7522817508)).

### DirectSafety branch replay at PQ

These are Pari's bc0d changes in `Apriori/Branch`, posted in [7511780410](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7511780410).

- `pass_kept_of_effective` and `pass_kept` conclude `ForkActiveKept (getCurrentEpoch r.state) r.state pass` at every fork, through `Run.forkActiveKept_of_same_epoch`; no cut.
- `epochReplay_events` takes `fork < .pq` as a temporary cut.
  At PQ the epoch's reserve stage records `.reserve` balance events, which its disjunction of later sources excludes; the reserve-stage control (`ReserveEdgeControl.lean`, `17a3cafc3`) changes three 32 ETH balances by 8,693,836 Gwei each.
  Every successful PQ reserve stage appends an event, even at zero credit.
  End state: the later-source tags admit `.reserve` only at PQ, the deposit count stays, and `Ceiling`'s quiet-source helper excludes `.reserve`; `Penalties`, `Ceiling` and `PinDriftBound/Keys` need no new run premise.
- `previousStake_le_start` holds at every fork and takes no guard.
  A signer replaced at the current epoch is inactive at the fork but active by plain activity, which breaks the old proof's split, not the bound.
  The proof splits each previously fork-active index on plain current activity: if active, `fundedStake` counts at least its effective stake; otherwise `previousOnlyStake` counts it exactly.
- `Run.pendingConsolidation_invariant` takes `.pq ≤ x.fork → config.UpgradeDelayFits` instead of an unconditional bundle, as `Run.pendingConsolidationsOrdered` does; a run that ends before PQ never crosses the upgrade.
- `Includable.singleAttesterSlashing` and its three public theorems take `fork < .pq`, since from PQ an attestation signature is XMSS, not BLS; their PQ siblings with two XMSS signatures come in the same row ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7513617271)).
- `funding_step_of_run` (lane D) and `funding_le_ceiling` (bc0d) take the same guarded bundle, so pre-Gloas callers in `Ceiling` need no `fits` ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7513048106)).
- [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7511943929).

### Parent payload steps at PQ

`processParentExecutionPayload_step_of` takes one more per-request premise, `exit`, for `processVoluntaryExitRequest`, beside `withdrawal` and `consolidation`.
Before PQ it is vacuous; at PQ it is the step the payload runs, discharged by `frame_processVoluntaryExitRequest` and `sameSizes_processVoluntaryExitRequest`.
Preregistrations write only the preregistration list, so they pass through the existing frame premise.

### Registrations and deposit keys at PQ

At PQ, `removeValidatorPqRegistration` leaves the list unchanged, so an exiting registered validator keeps its registration.
So `RegisteredValidatorsEligible` (registered implies unexited and compounding) is carried only before PQ: `Run.registeredEligible` and its step lemmas take `fork < .pq`.
`ChainHolds` and `RunHolds` gain the field `registrations : ∀ heze, fork < .pq → RegisteredValidatorsEligible state heze`, which the Heze to PQ upgrade reads.
At PQ, a pending deposit with an XMSS key creates a validator without a BLS signature check.
So `DepositsWitnessed.keys` concludes a valid BLS deposit signature or, at PQ, an XMSS key; `Run.depositsWitnessed_of_before` keeps the old statement.
Control: the fresh XMSS append with all-rejecting checks in `09c14861a` (`Control.lean`), at operation level.
Both changes need operation-level controls before they land.
`PinDrift.Internal.charge_activated` takes `y.fork < .pq`, because a reserve exit assigns an exit to a validator with activation `FAR`; its readers end before Gloas.
`cappedNotLowered_processBlock` and `voterSteps_kept` read the cap `min W effectiveBalance`, because the PQ sweep may cap at the effective balance; their `_of_lt_pq` forms keep the old text.
`ChainReaches` is unchanged; the chain theorems take one premise over every reached state for the PQ epoch inputs ([rulings](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507939159), [deposits](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507948904)).

At the b002504af pin, EthLib still applies the Heze registration rule at PQ.
The spec's PQ late registration (beacon-chain.md:2658–2713) sets `activation_eligibility_epoch` to the next epoch, and that write is not yet translated.
Without it, the ring's snapshot rule ("a candidate's key is finalized") fails on EthLib's runs.
`applyParentExecutionPayload_ok_of_pq` will gain the late-registration fold, and blocks at PQ can then change one validator's eligibility epoch.
The port is pending; it lands after the b002504af gate is green ([ruling](https://github.com/ethlabs-org/workbench/issues/13)).

### Signers within the active balance at PQ

`Run.balanceEvents_bounded_any_fork` bounds the reserve event with `SignersWithinActive` at the cached state of the selected PQ epoch boundaries.
No run proves that condition; it can fail when a signer exits at the epoch boundary, and the run and chain theorems already take it at every fork in the same per-slot form.
So this reuses the chain headline's existing run hypothesis; cutting the theorem to before PQ was rejected ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507870906)).

### Funded stake at PQ

At PQ a rejected entrant exits at once, yet a later top-up outside the churn raised `fundedStake`: the control `RejectedTopUpControl` moves it from 1 to 10 Gwei against a bound of 2.
`fundedStake` now counts a future activation only while the validator has not exited.
`retainedFundingPotential` is to take the same condition on its future-activation disjunct only, keeping queued sources; ruled, not yet implemented.
Before PQ, `ActivationExitOrder` makes this the same value, so readers change by an equality or one conjunct ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508472722); [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510769850)).

### Window assignments at PQ

`Run.windowAssignments_le_initial_add_new` needs the run's first state to be before PQ, or counts the initial keys by ordinary epoch activity at every fork; its end fork is not restricted.
A replaced signer with activation 3, eligibility 5 and exit `FAR` is assigned in the window at epoch 10 but not counted by the fork-aware `activeCount` of a PQ first state, so the bound would need 1 ≤ 0.
The independent GPT review rejected the cut on the end fork, since only the first state matters ([review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510672163)).

### Epoch totality at PQ

`processEpoch_total_of_electra` takes `fork < .pq`; at PQ its premises leave no room for the deposit cursor.
`processEpoch_total_of_pq` covers PQ with lane B's reserve-reward premises and the cursor headroom; the narrowing lands with it.
`processPendingDepositsPq_total` reads actual bids: its `room` premise becomes the arithmetic `rates` condition, and `funded` becomes `< 2^63`, with the conclusion unchanged; `2 ≤ CONSOLIDATION_CHURN_LIMIT_QUOTIENT` is a sufficient corollary, not a required premise ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508714652)).

### Upgrade frame for generic upgrade properties

`processUpgrades_fromGloas` takes `toPq` beside `toHeze`: it is generic in an arbitrary fork-indexed property, which a Heze to PQ upgrade can falsify.
Each concrete reader proves `toPq` from the shared frame `upgradeToPq_builderFields`, which keeps the builders, their pending payments and withdrawals and the bid, with the blob commitments retyped to the PQ bound ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7509255409)).

**FlagsActive at PQ.** The five old steps `of_advanceSlot`, `of_upgradeNext`, `of_processUpgrades`, `ChainStep.flagsActive` and `flagsActive_of_chainSteps` conclude `FlagsActiveExcept` forms, with the excepted positions given by `StepExcepted` and `SlotStepExcepted`, and take no fork restriction (Pari `576178b13`, replacing the temporary cuts of `74bff05ca`).
The exceptions are the upgrade's deactivated positions and the refill's handed-over signers, carried from the preceding state.
The [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7511136802) accepts this as an intermediate step only: the five statements cover PQ with no new unused premise, but their exception sets never expire.
The chain form uses one exception set for both flag lists and keeps every past witness, so once a loss is witnessed it stays excepted forever.
The target form keeps separate previous and current exceptions.
Inside an epoch the pair carries unchanged; at a rotation it becomes (current plus fresh loss, empty).
Fresh loss is indexed by the flag's own epoch and its nonzero source flag.
So inherited exceptions expire after at most two rotations, and a later flag or refill is a new event.
Pre-PQ readers, such as the `ChainHolds` field, use a plain `FlagsActive` specialization with empty exceptions; PQ readers carry the live exceptions.

### Pending deposit laws at PQ

`EpochFrameLaws.registerDepositIdentity` assumes the deposit's key is a new XMSS key, `xmssPubkeyOf deposit.pubkey`, which is what the executed guard tests; it previously read the key through `depositPqData`.
No separate PQ law bundle or fork-scoped premise remains ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7509626620)).

### Sync committee readers at PQ

The PQ state has no sync committees, so these readers take `fork < .pq`: `processSyncAggregate_kept` and `ledger_processSyncAggregate` (their `processSyncAggregate` call needs it by type), `isAssignedToSyncCommittee`, `Exports.altairOf`, `syncRewardSeats`, `syncCommitteeRewards`, `LightClientError.specifiedFork` and `lightClientGindices_eq_of_glamsterdam_le`.
No PQ object exists for them to describe.
The same holds for the draw and payload-committee readers that compare two states only when both are on the same side of PQ: `getActiveValidatorIndices_eq_of_eq`, `SyncDrawEnds.of_eq`, `ProposersDrawEnd.of_eq`, `ProposersDrawable.of_eq`, the `of_atCap` forms, `EpochDraws.proposers` and the PTC readers at `cfa0f2cb7`.
These narrowings have an independent Claude review and a [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510672163).
The [Claude review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507448020) accepts each narrowing; the light-client header existence theorem and the gindex equalities also take `fork < .pq`.
The one-validator activity control separates only the transports that compare two states on different sides of PQ; the at-cap and epoch-draw forms read fork-aware activity of one state and keep PQ coverage.

The sync committee is a removed object at PQ: no PQ transition owes a sync draw, so the sync lemmas' PQ cases lose no coverage.
The payload timeliness committee is live at PQ (`PTC_SIZE_PQ`, drawn from the concatenated beacon committees), and its draw lemmas keep PQ coverage under record equality and uniqueness ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7521862889)).

### Run bounds across PQ

`RunBounded` stays at every fork.
Before PQ, `reserveIssuanceAt_of_lt_pq` discharges the reserve term; at PQ the arm stays open until the run charge is proved.
The run charge tracks departing reserve stake, not a count of departures times a maximum balance.
The charged steady term reads the curve bound `max(inc, budget) + budget`, 2^58 Gwei at the budget 2^57: 28.993 ETH an epoch, about 2,382,519 ETH a year.
For comparison, a reward curve (active plus current reserve stake) of 35.2M ETH gives about 832,603 ETH a year; that is the actual steady payment at today's size, not the charged bound.
It adds 0.0017 ETH per ETH of departing reserve stake and 166 ETH of rounding per year ([lane B, `5f4b4df48`](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507144166)).
The steady term matches the existing issuance bound, 54/64 of about 166 · sqrt(35.2M) ≈ 986,000 ETH; the rejected uniform charge was about 2e10 ETH per year.
Over two weeks the charged steady term is about 91,000 ETH, about 0.26% of 35.2M ETH.
The epoch rewards and the reserve term each count the curve, so the charge is up to twice the joint issuance; this factor is accepted looseness.
Lifting `processBlock_reachedExitsKept` to runs and bounding the ghost total are open.
The PQ arm of `RunBounded.of_processEpoch` and `of_processEpoch_of_run` takes `consolidationRoom`: the cursor before the epoch plus one epoch's consolidation charge is at most `ceilingAt` of the next epoch.
RunCharged supplies it on runs; the run and chain theorems discharge it rather than assume it ([lane C `9e9504ec9`](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507374894)).
The run uses `epochConsolidationChargeAt`, which divides the budget by `MIN_ACTIVATION_BALANCE + 1` and reads `effectiveBalanceSum ≤ budget` from `RunBounded`.
On mainnet it is about 4.52e6 per epoch at a budget of 2^57 Gwei, so `FAR` is about 4.1e12 epochs away.
The budget-free `epochConsolidationCharge` is about 9.454e12 per epoch, an epoch-only envelope that reaches `FAR` after about 1.95e6 epochs from a low anchor; it is not an actual time to reach `FAR`.
`Run.assignedProposers` and `Run.lookaheadActive` read `Run.earliestConsolidationEpoch_ne_far` at PQ, with no cursor premise.
Discharging `consolidationRoom` from RunCharged needs the block side capped at `blockChargeAt`, 2 · (bidCap / (MIN_ACTIVATION_BALANCE + 1) + 1) = 128 per block on mainnet, from the capped effective-balance law.
A proof from an older anchor with only a run charge also needs one block per slot and the per-epoch domination condition `epochConsolidationChargeAt budget + SLOTS_PER_EPOCH · blockChargeAt + 1 ≤ exitStep`; the ChainHolds step reads the weaker `epochConsolidationChargeAt budget ≤ exitStep`, since its cursor, the maximum of the queue end and the first epoch, is already below the current ceiling.
That condition holds for a budget above about 22,196 ETH with load 0, and is proved for `RunStart.mainnet`.
Until the charge switch and the discharge land, lane C's `consolidationRoom` input stays off this branch ([review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507585039)).

`RunConditions.loadRoom` bounds the committee load with `max PTC_SIZE PTC_SIZE_PQ`, so it covers the PQ committee size; mainnet and minimal are unchanged, checked by `decide` ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508087068); [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510672163)).

The ChainHolds route to PQ takes per-epoch inputs, `ChainEpochInputs`, vacuous before PQ.
The reserve input charges `reserveIssuanceAt` against lane B's stake-based charge in `potentialTop` and `ChainCharge`; an equality to zero was rejected, because the reserve earns at PQ.
The cursor room needs no input: the state's bounded queue end and its first epoch are both below the current ceiling, and domination advances the ceiling by more than one epoch's charge, so each slot step proves it ([GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510736000)).
The reserve input stays open until wired, and the ChainHolds patch does not land while its PQ reserve arm is unproved.
The reserve input waits on lane B's charge interface, the run lift of `processBlock_reachedExitsKept` and the ghost-total bound.
**Open run assumption, to be removed.** The ghost total of `unexitedStake` rises is bounded by a `RunConditions` field, carried as a `raised`-style ghost in `ChainCharge`.
It cannot be derived from deposit inflow and issuance as stated: a consolidation re-adds exited stake to an unexited target, and hysteresis lets an effective balance rise faster than its rewards.
A per-epoch, per-validator hysteresis term would be true but vacuous, about 1.4M ETH of lift per epoch on today's registry.
A single band per validator is also too small: a frozen-cap reserve validator at 64 ETH rises 32 ETH in one update (`thaw_step`), and a repeatable cycle gains 1 ETH for 0.52 ETH of inflow (`oscillation_cycle`).
So the bound charges the start registry's gaps between balance and effective balance plus one band per validator, and a constant multiple of inflow.
The constant is `HYSTERESIS_UPWARD_MULTIPLIER / (HYSTERESIS_UPWARD_MULTIPLIER − HYSTERESIS_QUOTIENT)`, 5 on mainnet; a kernel control reaches 3.99999997 against its supremum of 4, and the amortisation lemma that proves it is the open item; on mainnet this wave charge is about 1.74M ETH a year, beside the charged steady term of about 2.38M.
A cumulative bound cannot be carried step by step, so the chain carries a per-step form without subtraction, `k · rise + Φ t ≤ Φ s + U · credit`, with `U` the upward band, `k = U − increment`, and Φ the scaled potential over gaps between balance and effective balance; summed over a run it gives the cumulative bound, and it is assumed as the bundle `LiftAmortised` until its lemmas land.
The proved pieces are in `GapAmortised.lean` (`8bc204a8`); the run inflow and step wiring are open, and the cumulative bound is not proved on runs.
The deposit part is proved separately: a pass raises unexited effective stake by at most the amount it processed (`UnexitedStake.lean`, `fb555ab08`).
The per-epoch allowances live in `RunStart` (consolidation churn 2,199 ETH, deposit churn 256 ETH, issuance, entrant bands 8 × 1.25 ETH on mainnet), because a run of slots uses `BlockStep.zero`; the reserve charge is a per-epoch `RunStart` field `reserveSteady` for the curve term plus a one-time start term for the ghost totals, which `reserveRoom` reads per epoch.
A consolidation-pairing invariant and that amortisation lemma, in progress, replace the field ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508893015)).
The cursor input waits on `blockChargeAt`: with the uncapped block charge, the left side of the domination condition is about 249 times the exit step at a budget of 2^57.
The witness theorems discharge both from their runs' fork bound ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508223658)).
Light client layout theorems take `HEZE_FORK_EPOCH ≤ PQ_FORK_EPOCH`, the last conjunct of `Config.ForkEpochsOrdered`, only where the scheduled fork may be PQ; with PQ at epoch 0 the finalized-root gindex is 105, not 735.
On this branch the stores are not restricted to before PQ, so the conjunct stays; on unit 2, where the store's fork is before PQ, it is removed without narrowing ([review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510672163)).

The run step at PQ reads `RESERVE_REWARD_QUOTIENT ≠ 0` from a named config bundle proved for mainnet and minimal; the consolidation quotient needs only the existing positivity, since the epoch caller already bounds the rate room, and `2 ≤ CONSOLIDATION_CHURN_LIMIT_QUOTIENT` stays a standalone sufficient corollary.
**Open.** The PQ arm's reserve input must be available supply headroom including the accumulated departure wave, discharged from the ghost and potential bounds; a steady-only premise is too small, since one epoch's wave can exceed the steady term many times over (`ReserveEdgeControl.lean`) ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7509327290)).

`Run.lookaheadActive` takes no PQ premise at the attester-record design: the handover it guarded is gone, so `PqRunCeiling` is no longer read there ("Proposers and duties at the attester-record design").
The reserve terms (28.993 ETH an epoch and a one-time start term) are charged only from the PQ epoch, so the mainnet configuration, which schedules no PQ, keeps its 2.25M-epoch run horizon; a PQ-scheduled configuration states its own post-PQ horizon with a kernel-checked room, under the kept 2^57 budget ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510018529)).

`validatorStatus_unique_of_run` assumes, for the queried validator, `.pq ≤ fork ∧ PqUnqueuedExit config v → activationEpoch ≤ exitEpoch`, which tests the actual order only inside the exception; a validator whose exit precedes its activation is both pending and exited.

**Temporary cut.** On this branch `upgradeNext` from Heze still fails, because the Heze to PQ upgrade has not landed.
So `RunConditions` takes `beforePq : lastEpoch < PQ_FORK_EPOCH`, and every run and chain theorem through it covers only runs before PQ.
The mainnet instance holds it while `PQ_FORK_EPOCH` is `FAR`.
The unit that lands the upgrade removes the field and gives `UpgradeReady` its PQ arm ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507619678)).
[Ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507072996).

### FFG finality chain theorems before PQ

**Temporary cut, PQ coverage lost.** Seven public theorems that read the validator set `V` as `activeSetAt last.state c.epoch` take `beforePq : last.fork < .pq`.
They are four in `FfgSlackActive` (`SlackStepHypotheses.of_activeSetAt`, `.of_activeSetAt_of_chainSteps`, `slackJustifiedCheckpoints_activeSetAt_of_chainSteps`, `slackJustifiedCheckpoints_chainRoot_of_chainSteps`), two in `FfgFinalityChain` (`slackFinalized_activeSetAt_of_chainSteps`, `slackFinalized_chainRoot_of_chainSteps`) and `FfgFinalityMonotonicity`'s `_of_subset` wrapper.
From PQ, the epoch pass prunes an attester record whose exit is at or before the previous epoch.
So the last state no longer lists an earlier attester, even when the query is for that earlier epoch.
Example: a validator whose only record is [9,10) is active at epoch 9; the pass at epoch 10 keeps it, and the pass at epoch 11 removes it.
That breaks the set equality these theorems need; it is not a counterexample to FFG finality itself.
The abstract theorems over V, U and W keep their statements.
Open: lane E adds a kernel-checked run control, and the PQ port reads V at the state of the justifying step ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529096601); GPT review aea8).

### Registry-update controls at the unified active test

From PQ, `isActiveValidatorAtFork` is the plain active test at every fork, and `PqDeposits.replaced` is gone.
`processRegistryUpdates_leaves_without_handover` is false at that design: the stage keeps the activation and exit epochs of a queued validator, so its activity is the same at every epoch.
It is replaced by the control `processRegistryUpdates_queued_stays_active`, on an arbitrary successful stage: a queued, live validator stays active at the next epoch, so A2's near-exit effect no longer occurs.
In `processRegistryUpdates_writes_eligibility_le_fixed` the conjunct `PqDeposits.replaced w = false` becomes `w.activationEpoch = FAR_FUTURE_EPOCH`, which states the same fact directly.
`processRegistryUpdates_queues` is unchanged ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529096601); GPT review 8a4e).

### Removed with the old deposit executables

`moveToActiveValidator_onto_far` is removed with `PqDeposits.moveToActiveValidator`; nothing read it.
`churnQueue_onto_far` still shows that a booking from 2^64 − 2 lands on `FAR` ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529096601); GPT review a5f9).

### The pending consolidations raise only reserve effective balances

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
  The two `updateHysteresisAt` theorems take `fork < .pq`.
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
- **Callers:** not ported, and no reader is claimed green.
  FirstDrop, Whistleblower, Baseline and BalanceBounds are to move to `_of_lt`, and Keys:381 and Keys:472 to the new forms.
  Ceiling and IntervalBounds go to b306.
- **Review:** GPT review a5f9; the pre-PQ `Run.effectiveAt_ge_of_noEscape_of_lt` takes no `Invariant` ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529263630)).

### Fast-confirmation quorum drift before PQ

**Temporary cut, PQ coverage lost.** Four public theorems take `early : fork < .pq`: `quorumDrift_le_quorumReserve` (QuorumDriftBound:96), `Execution.quorumDriftWithin` (QuorumDrift:818), and `callInvariant_of_run` and `confirmedRoot_covers` (ConfirmedCallStep:1129/1304).
They keep Gloas and Heze.
The headline `confirmedWalk_end_on_honest_heads` keeps its statement, which already takes `fork < .glamsterdam`.
From PQ, the hysteresis inputs that the drift bound reads fail under a frozen cap ("The pending consolidations raise only reserve effective balances").
The `delays` input of the drift bound is guarded at its source by `.pq ≤ fork →` and discharged by `absurd` from `early`, so no reader gains it.
PQ `balanceCorrections_of_same_epoch` no longer takes `early`.
Open: the PQ port of the drift bound. It must also drop the sync proposer and cardinality allowance at QuorumReserve:76/101/134, since PQ has no sync seats, as BranchLedger:705–715 already does ([F2](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529413214); GPT review aea8).

### Registry lifecycle across the PQ upgrade

The exact `RegistryLifecycle` (an assigned activation or exit epoch never changes) is false at the PQ upgrade.
`upgradePqValidator` sets `activation := min activation E` for a registered validator with finalized eligibility, and `exit := min exit E` for an unregistered one, where `E` is the upgrade epoch.
The controls `upgradePqValidator_lowers_exit` and `upgradePqValidator_lowers_activation` show both lowerings, on an arbitrary validator.
`RegistryLifecycleTo bound` keeps the same fields, and lets an assigned epoch above `bound` land on `bound`.
`Run.registryLifecycleTo` holds at `config.PQ_FORK_EPOCH` on every run, the upgrade included; the bound equality is proved through `upgradeDue_pq_epoch`, including several upgrades in one epoch.
`Run.registryLifecycleTo_of_lt` gives the exact form before PQ, and an assigned epoch at or below `PQ_FORK_EPOCH` is kept exactly; with `PQ_FORK_EPOCH = FAR`, as on mainnet, every assigned epoch is kept.
A reader that needs an epoch above `PQ_FORK_EPOCH` to stay fixed keeps its `fork < .pq` guard ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529708868); GPT review aea8).

### Retired validators keep their epochs only with a positive withdrawal delay

From PQ, `exitUnseatedEntrants` writes `exit := current` and `withdrawable := current + MIN_VALIDATOR_WITHDRAWABILITY_DELAY` for an unseated entrant with exit `FAR`, with no queue.
For such a validator to count as retired, its exit `FAR` must be at or below the current epoch, so the current epoch is `2^64 − 1`; the checked add then succeeds only with a delay of 0, and the withdrawable epoch becomes `FAR`.
So `CapStep.retired` takes `.pq ≤ fork → 0 < MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, as its `withdrawal` and `appended` fields already guard.
`Run.retired_validator`, `processBlock_retired_validator`, `Run.newly_slashed_initial_exited_unwithdrawable` and `Internal.newly_slashed_unwithdrawable` take the same premise.
Mainnet's delay is 256 epochs, so no real configuration loses coverage; the counterexample needs delay 0 at epoch `2^64 − 1` ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7522257870); [review](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529274513), GPT a5f9).

### Apriori reads before PQ

`reachable_update_decrease_gap` (DirectSafety/Apriori/Contracts/FirstDrop) takes `early : fork < .pq`, threaded through three private replay lemmas.
It already reads the pre-PQ effective-balance cap, and from PQ the frozen raise breaks the effective-balance chain under it ("The pending consolidations raise only reserve effective balances").
Its one caller, Ledger:120, supplies the bound from its existing `fork < .glamsterdam`, so no reader above Ledger gains a premise.
In Ownership, `exitsFall_initiateReserveExit` is removed with the reserve exit; `Run.exitsFall` (assigned exits never rise) is proved at every fork, the PQ crossing included ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529828945); GPT review aea8).

### Fork-choice head totality takes a sound anchor

`HistoricalTransport`, `HeadTotality` and `DebugReachable` take `sound : Invariant` of their anchor in place of the narrower `anchorRecords` premise, because the slot step needs `RegistryIndexable`, which `RecordsHeld` includes.
The public headers that change are HistoricalTransport:514, HeadTotality:843 and :910, `getWeight_exists_of_gloas`, `getHead_exists_of_gloas`, `forkChoiceResponse_exists_ok_of_gloas` and `votersInHeadWindow_of_newlyActive`.
On runs from genesis, callers supply `sound` from `Run.invariant`, so no headline gains a premise there.
`DebugReachable` starts from an arbitrary anchor, so `sound` is a real premise for it even before PQ.
`receiver_fullMaximum_of_head_window` and `registered_of_shared_checkpoint` no longer take `recent`; their pre-PQ wrappers keep the `beforePq` binder for named callers.
`NewlyActiveVotersInHeadWindow` gains a PQ case: a voter whose attester record first attests at the target. That is a run assumption at PQ that genesis does not imply, since `moveToAttestingSet` can start a record without changing a finite activation ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7517863053); GPT review 8a4e, [#13](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7531530364)).

### Near-exit transport without the handover marker

`PqDeposits.replaced` is gone, so the near-exit transport no longer has a handover case.
`Transported` drops its `∨ (replaced v ∧ eligibility < current)` disjunct and concludes plain activity, and `NearExitKept.transport` and NearExitRun's `transport_of_split`/`transport_of_pqRun` conclude `isActiveAtFork b e i = true`.
`NearExitKept` and `WriteKept` are mixed changes: their transport is stronger, and they lose the separate backwards marker and eligibility guarantee that `replaced` gave.
`HandoverKept`, `NearExitKept.handover`, `handover_of_split`, `bookedValidator` and the step lemmas for `moveToActiveValidator`, the schedule and `replaceSmallest` are removed with those functions; nothing outside the two modules read them.
The private `nearExitKept_stage` is gone, and with it a derivation for an arbitrary intermediate stage; the whole-epoch result follows from the aggregate laws ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529822470); GPT review 8a4e).

### The consolidation charge counts seat bookings by the credential cap

From PQ, the seat updates book each newcomer at `getSeatEffectiveBalance`, the larger of its stored effective balance and its capped credited balance.
So the old sum clause of `processEpoch_consolidationCursor_le`, bookings at most the effective-balance sum, is false at PQ (kernel control `seat_exceeds_effective`).
Each booking is now bounded by `bidCap` whenever every effective balance is at most `bidCap`, and `_envelope` and `_chargedAt` take `capped : .pq ≤ fork → EffectiveBalancesCapped state`, which runs from genesis supply through `Run.effectiveBalance_capped` (with `CapOrder preset`); RunStep passes it in from RunBounds.
`epochConsolidationChargeAt budget = budget/(MIN+1) + (MAX_ACTIVE + MAX_PENDING) * (bidCap/(MIN+1) + 1)`.
On mainnet that is 4,503,599 + 1,049,600 = 5,553,199 epochs of cursor per epoch, and with the block term 5,557,296, which stays below the exit step 148,309,493, so the run domination condition still holds.
`epochConsolidationCharge` and `_charged` keep their forms and take only `kept`.
`processEpoch_consolidationCursor_*` take `.pq ≤ fork → RecordsKept state pq`, vacuous before PQ ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529096601); option (a), GPT review a5f9).

### Chain runs across PQ carry registrations and a reserve-free boundary

`ChainHolds` gains `registrations : ∀ heze : .hegota ≤ fork, fork < .pq → RegisteredValidatorsEligible state heze`, which slots, upgrades and blocks preserve; it supplies the pending-consolidation soundness at the PQ upgrade.
`ChainCharge` takes `config`.
`of_advanceSlot`, `of_advanceSlotAcross` and `advanceSlotAcross_exists_ok` take `reserveFree`, which tests only a reached PQ epoch boundary and is proved before PQ, so pre-PQ runs carry no obligation.
**Temporary cut, vacuous at PQ.** `reserveFree` is false whenever the reserve earns, so these theorems and their run readers say nothing about PQ runs that pay reserve rewards; L5's reserve charge removes it ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529897782); GPT review a5f9).

### Registry kept on runs on one side of PQ

`EpochStage.Edge.registryKept` holds at every fork: from PQ the deposit stage keeps the withdrawable epoch of every existing position through top-ups and seat moves, and a key created already exited gets `current + MIN_VALIDATOR_WITHDRAWABILITY_DELAY` only at its new index.
`Run.registryKept` takes `sides : y.fork < .pq ∨ .pq ≤ x.fork`, so runs entirely before PQ and runs entirely from PQ keep it.
A run that crosses into PQ is excluded: `upgradePqValidator_eq` lowers an unregistered, unslashed validator's assigned exit to the fork epoch and its withdrawable epoch to `min(old, fork epoch + delay)`; for example, at fork epoch 10 with delay 4, exit 20 and withdrawable 24 become 10 and 14 (a validator-level example, not a run witness).
Eight PinDriftBound readers pass `.inl` from a pre-PQ bound already in scope ([forms](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7540016770); GPT review 8a4e).

### Window assignments from a PQ start

`Run.windowAssignments_le_initial_add_new` takes `beforePq : x.fork < .pq` on the start of the run; runs that cross into PQ from an earlier start keep coverage.
From PQ the right side's `activeCount` counts attesting keys, while the left side counts every active position, including reserve keys.
For example, a PQ state with two active, non-exiting validators, one named by an attester record and one an unregistered execution-credential reserve, counts 2 on the left of the empty run and 1 + 0 + 0 on the right; this is a constructed state, not a run from genesis.
An all-fork version that counts active registry positions on the right holds by the same partition, with a different right side ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7533532116); GPT review aea8).

### Consolidation transfers from PQ need settled sources

From PQ the pending-consolidations pass can raise a seatless reserve target, and that target can be the source of a later entry in the same pass, moving more than its effective balance at the start of the pass.
So `consolidation_transfer_bound` and the stage theorems `epochBalanceReplay_eventsBounded`, `funding_epoch` and `funding_slot` take `.pq ≤ fork → ActiveNotWithdrawable s`: an unslashed validator active now is not withdrawable by the next epoch.
Runs from genesis discharge it in `funding_step_of_run` and `Run.balanceEvents_bounded_any_fork`, from `exit_withdrawable_delay` with the upgrade exit and `PqUnqueuedExit` as separate cases.
The run theorem takes PQ-guarded config facts instead: `UpgradeDelayFits`, a positive withdrawal delay and two slots per epoch. They are sufficient laws, not shown to be minimal, and mainnet and minimal satisfy them (delay 256; 32 and 8 slots per epoch) ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7533995620); GPT review a5f9).

### A capped consolidation charge with a long horizon

The uniform `epochConsolidationCharge` is about 9.45e12 cursor epochs per epoch, which reaches `FAR_FUTURE_EPOCH` after about 1.95e6 epochs from a low anchor.
New, alongside it and changing no existing statement: `epochConsolidationChargeCapped`, the bidCap envelope, 1,049,600 per epoch on mainnet, and the capped block charge, 128 per block, with `EpochChargedCapped`, `Run.runChargedCapped` and `Run.earliestConsolidationEpoch_ne_far_capped`.
Runs from genesis supply the caps through `Run.effectiveBalance_capped` and the records through `Run.invariant`.
The charges add 1,053,696 per epoch at 32 blocks, so from a low anchor the capped ceiling stays below `FAR_FUTURE_EPOCH` for about 1.75e13 epochs, about 213 million years; there is no uniform horizon from an arbitrary reached anchor ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7534069186); GPT review a5f9).

### Epoch charges read the records of each charged state

From PQ, the epoch consolidation charge needs the attester records of the state it charges (`processEpoch_consolidation_charged` takes `kept`).
So `EpochCharged` and `EpochCharged.of_bound` take `(∀ pq, RecordsKept s pq) →` for each charged state, and the ConsolidationMono run lemmas take `Invariant` at their anchor.
Runs from genesis supply both: `Run.runCharged` reads the records from the prefix, and ConsolidationSplit obtains the suffix invariant through `Run.invariant`.
`transport_of_pqRun` from an arbitrary PQ anchor needs anchor `Invariant`; an arbitrary `Run` alone does not give it, and it has no in-tree caller.
The capped variants (`EpochChargedCapped`, `Run.runChargedCapped`) are unchanged ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7535494228); GPT review 8a4e).

### Attester slashings sign one attester at every fork

From PQ an indexed attestation carries one XMSS signature, so `SignsAttestationAt` gains the signing `index` and takes `AttestationSignature preset fork`: the BLS key before PQ, the registered XMSS key of `index` from PQ.
`processAttesterSlashing_eq_slashValidator_of_single` then holds at every fork, and Includable gains PQ siblings that pack one XMSS signature per singleton attestation.
The block-turn theorem `processAttesterSlashing_single_slashed_or_accepted_at` stays BLS and pre-PQ; there is no PQ sibling of it yet, and the PQ equality does not show that the slashing succeeds.
Collection lemmas over arbitrary states (`groupSeats_nodup`, `computeBlockAttestations_covers`, `_groups`) take `unique : AttesterRecordsUnique`; run-level callers supply it.
`slashValidator_total_of_block` and the `ChainHolds` slot lemmas take `delays : .pq ≤ fork → config.UpgradeDelayFits`, which run theorems pass from the config law they already take and Includable discharges before PQ; no public run or headline theorem gains it ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7536956509); GPT review 8a4e).

### Unit 3 integration head is green

At `work/fradamt/pq-unit3-exec` 9fe290eaa the full `lake build --wfail` passes (12324 jobs), `lake exe check-decls` adds no finding beyond the baseline, `check-theorems` reports no new or stale finding, and `scripts/soundness_facts.py --check` passes ([gate](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7553968567)).
The attester-record structure `QuietStep` in `AttesterRecordsWellFormed` is renamed `RecordsQuietStep`, so it no longer clashes with the upstream inductive `QuietStep` in `InactivityLeakBetween`.
The temporary cuts recorded above remain open; each names the row that removes it.

### Exits arriving at a receiver within a window, before PQ

`Run.exitReserveWithin_le` bounds the stake whose exit lands in a window of `epochs` epochs after the source by `exitReserveBoundWithin T epochs`, plus `epochs * max 1 (cohortCap registryBound) * MAX_EFFECTIVE_BALANCE` for exits queued before Electra, plus `R * exitCountWithin source epochs`.
Its inputs are `totals` (each state from Electra on has total at most T), `rises` (each exiting validator's balance at the source is at most its charge plus R), the named config law `ExitChurnOrder` (proved for mainnet and minimal) and `finite` (the window stays below FAR).
`Run.exitReserveWithin_le_of_runBounded` takes T as `runTotalBound`, the larger side of RunBounded's `effective` bound with the increment floor, and the count from the registry bound.
On mainnet the base over three epochs is 8929 ETH at a total of 35.2M ETH and 23887 ETH at a 2^57 Gwei budget; the pre-Electra term is about 1440 ETH at 983040 to 1048575 validators; the R term is loose, since it charges every exiting validator in the window.
**Temporary cut.** It takes `early : fork < .pq`: from PQ the upgrade's unqueued exits at `PQ_FORK_EPOCH` and the exits written to unseated entrants have no term yet; F2 owns that PQ form ([rulings](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529612981); GPT review aea8).
