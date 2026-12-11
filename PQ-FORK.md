# Minimal PQ fork

**Spec pin:** ethlabs-org/consensus-specs pq-fast/gloas-min [51e7fd76f](https://github.com/ethlabs-org/consensus-specs/tree/51e7fd76f50406779d2254cd7d900b37867af47f/specs/_features/pq).
The mirror carries the consolidation queue and restores the Electra switch to compounding.
It also mirrors the fork-choice rules of 11946ee99 that a store of one fork can state.

## Summary for the gloas-min landing

This summary repeats, in short, what the entries below record; each item links to its entry.

### What unit 3 proves at PQ

- The FFG chain theorems on the justifying sets hold through the upgrade, on a run from the Phase 0 genesis: `slackJustifiedCheckpoints_justifyingSet_on`, `slackFinalized_justifyingSet_on` and `slackFinalized_justifyingSet_on_of_subset` ([entry](#the-ffg-chain-theorems-read-the-justifying-sets)).
- The near exit reserve bound `Run.exitReserveWithin_le` holds from Electra at every fork, PQ included, with one more exit churn and overshoot from PQ for the exit queue restart ([entry](#the-near-exit-reserve-bound-holds-from-electra-with-one-fork-schedule-cut)).
- A run is total through the Heze to PQ upgrade: `upgradeNext_exists_ok` takes the upgrade's success, `pqOk`, which the run discharges from its own facts and the merged draws ([entry](#run-bounds-across-pq)).
- An honest block applies at PQ under the XMSS signer premise: `applySignedBlock_of_processBlock_pq`, and the PQ arm of `exists_signed_of_processBlock` ([entry](#the-honest-proposers-xmss-block-signature-verifies-an-assumption)).
- `active_of_run` holds at PQ on a run that does not cross the upgrade ([entry](#activity-along-a-run-is-lifted-to-pq)).
- `processPendingBalances_total` covers every fork ([entry](#pending-balance-totality-at-every-fork)).
- `lives_processParentExecutionPayload` holds at every fork from Gloas: no parent request lowers an assigned exit ([entry](#no-parent-request-lowers-an-assigned-exit)).
- Within a PQ epoch a balance stays within the hysteresis band plus the block credits ([entry](#within-a-pq-epoch-a-balance-stays-within-the-band-plus-the-block-credits)).
- The reserve potential bounds the reserve issuance of a run by a static start bound; the per-step payment is not yet proved ([entry](#the-reserve-potential-pays-the-reserve-issuance-of-a-run)).

### Assumptions that PQ headline theorems still carry

| Premise | Mainnet value or reason | Discharge, or open | Review |
|---|---|---|---|
| `boundary` at `PQ_FORK_EPOCH - 1` (FFG) | forced by the spec: the upgrade gives attester records only to its signers, so an unregistered active validator splits the two reads of that epoch ([entry](#the-ffg-chain-theorems-read-the-justifying-sets)) | open by design; lifting it would change the model | 9762: control ACCEPT, docs ACCEPT-WITH-CHANGE (#13/7544134527), docs fixed in `de6d6aab6` |
| `separated : ForkEpochsSeparated` | excludes one slot that upgrades to both Electra and PQ; no planned network does ([entry](#the-near-exit-reserve-bound-holds-from-electra-with-one-fork-schedule-cut)) | none needed on mainnet; minimal never starts Electra | aea8 ACCEPT on F2's receiver bound (#13/7544104925) |
| `HonestXmssBlockSignature` (Model B; `xmssSigns` in `LivenessBlock`) | the honest proposer's leanXMSS block signature verifies, as `get_block_signature` computes it ([entry](#the-honest-proposers-xmss-block-signature-verifies-an-assumption)) | `honestXmssBlockSignature_of_honestSigner` under Model A, given the registered key, an unreserved leaf and the block's epoch | Model B: a5f9 ACCEPT-WITH-CHANGE (#13/7543395608), docs fixed in `921cd6d48`; Model A: a5f9 ACCEPT at `4d7bed142` (#13/7544164513), re-checked at `c701bc5b8` (#13/7545557858) |
| `xmssVotes` (PQ GathersVotes arm) | the attester analogue of Model B (#13/7545829829) | open; pending row (Q-mono's PQ GathersVotes arm, #13/7545829829) | pending |
| `distinctRoots`, restated as a collision disjunct (r415) | the collector groups votes by data root; the restated form concludes the gathering or two different `AttestationData` of one epoch with one root | pending row (Q-mono's PQ GathersVotes arm, restated per r415, #13/7546013105) | pending |
| `covered` (block credits) | bounds the leavers of a boundary; read by the band row's `leavers` ([entry](#within-a-pq-epoch-a-balance-stays-within-the-band-plus-the-block-credits)) | open; pending row (T-6de4662d, discharge (a1) by `Run.leaverStake_le`, #13/7545925474) | pending |
| `attestingTotal` | at most `2^14 · 2048` ETH of attesting balance; booked part at most 2,560 ETH per epoch (#13/7545583926) | discharged by `RecordsWellFormed.counted`, through `getTotalActiveBalance_le_of_wellFormed`; pending row `work/caspar/pq-unit3-seating` | comes with T-bdd057f0's `seating_le` review |
| `chained = false` (no chained consolidations) | a behaviour premise, not a protocol fact: no booking whose source has a consolidation pending into it ([entry](#the-reserve-potential-pays-the-reserve-issuance-of-a-run)) | open by design; the main bound (`chained = true`) does without it | proposed corollary |
| `reserveFree` | false whenever the reserve earns, so the PQ part of each chain theorem is vacuous then ([entry](#run-bounds-across-pq)) | temporary; group 1 replaces it with the reserve potential (r403) | ruling #2/7507072996 |
| ghost total of `unexitedStake` rises (`RunConditions`) | about 1.74M ETH a year on mainnet, with a constant 5 read from the source ([entry](#run-bounds-across-pq)) | open until the amortisation lemma | ruling #2/7508893015 |
| `rises` and `risesHandover` | a departing or replaced validator's effective balance rises by at most `R` ([entry](#the-near-exit-reserve-bound-holds-from-electra-with-one-fork-schedule-cut)) | open; documented as open in its entry | `risesHandover`: aea8 ACCEPT of F2's receiver bound (#13/7544104925) |
| `PqUpgradeReady` | the spec asks for a registered validator at the upgrade (fork.md:78–79) ([entry](#run-bounds-across-pq)) | no longer a run premise: the merged draws replace it (r898) | form and ruling linked in the entry |
| `ProposersDrawEnd` at the upgrade | a hypothesis, as at the other upgrades ([entry](#run-bounds-across-pq)) | `UpgradeDraws` from a registered validator at the cap | 8a4e ACCEPT-WITH-CHANGE (#13/7543438316), re-review ACCEPT at `74b444a16` (#13/7543749440) |
| `ptcPq`, `pqDelayRoom` | mainnet: 128 ≤ 512; a last epoch up to `2^40 + 2.25e6` ([entry](#run-bounds-across-pq)) | fields of `RunConditions`, which a run supplies | 8a4e ACCEPT-WITH-CHANGE on L7's (B) branch at `5e4337928` (#13/7543438316) |

### Properties that break at PQ

The [forced rows](#forced-rows-the-evidence-for-each-r394-audit) list 78 public theorems that take `fork < .pq`, each with its evidence and verdict.
- Removed by the spec, BLS signatures and aggregates: 16 rows.
- Removed by the spec, other objects (sync committee, light client, payload attestations in blocks, the BLS RANDAO reveal): 13 rows.
- Broken, with a control or a checked witness: 15 rows.
- Broken, with a cited reason and no kernel control yet: 17 rows, `isValidIndexedAttestation_lt_size` and `topicBound_eq_pectra` included.
- Pre-PQ facts by design: 15 rows.
- Not forced: `reservedReplay_upgrades`, being widened (r410), and `getSignedProposerPreferences_ok`, not translated at PQ.
- `exists_honestBlock_gathersVotes` keeps `beforePq`: a PQ block cannot gather every vote of a long gap ([entry](#an-honest-pq-block-cannot-gather-every-vote-of-a-long-gap)); the BLS signer cut is [here](#the-signed-honest-block-holds-before-pq-a-temporary-cut).

### Spec functions not yet translated at PQ

Every PQ function that signs with `xmss_sign` is missing at PQ or errors there, and the export `getValidatorSignatureOf` still returns BLS signatures at PQ ([list](#spec-functions-not-yet-translated-at-pq)).

PQ inherits Fulu's `DataColumnSidecarsByRoot` with the Gloas sidecar update.
EthLib's Req/Resp chunk decoder still rejects scheduled PQ contexts with code 307.
The guard runs before the decoder checks the protocol's bounds.

### Mainnet figures

- Reserve start bound at L5's landing head `871121181`, without / with chained consolidations ([entry](#the-reserve-potential-pays-the-reserve-issuance-of-a-run); a5f9 ACCEPT and evaluation, #13/7546139084):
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
  A booking moves the entrant's activation past the lookahead (`moveToActiveValidator_unactivates`, an arbitrary-state control in [#2](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7509789870)).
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
- **The merge** (`Transition/UpgradeMerge.lean`, consensus-specs fa80959a1 fork.md:145–206): each validator whose registration is a consolidation entry is consolidated into its target, with no churn, if the target holds a key registration, has compounding credentials and the same withdrawal address.
  - The target takes the source's balance, its effective balance is set from that balance up to `MAX_EFFECTIVE_BALANCE_PQ`, and above `MAX_EFFECTIVE_BALANCE_ELECTRA` it stores `MAX_EFFECTIVE_BALANCE_PQ` as its maximum.
  - The source exits at the upgrade epoch with no balance and no effective balance.
  - Pending consolidations into a source and partial withdrawals of a source move to its target.
  - Every consolidation entry is removed, so each registration left holds a key.
  - It fails where the specification fails on a generic preset: `SLOTS_PER_EPOCH = 0` (the epoch, read at entry), `EFFECTIVE_BALANCE_INCREMENT = 0` (only when a target is rounded), and a maximum whose count of increments needs more than 16 bits (only when a maximum is stored). Mainnet and minimal reach none of them.
- **The restart** (b002504af fork.md:341–347 and :384–385): both earliest epochs become `compute_activation_exit_epoch` of the upgrade epoch, and the two balances to consume become the exit and consolidation churn limits of the PQ state. Before, the Heze values were copied.
- **Changed statements** (Proofs/Transition/UpgradePq; each now takes `merged` with `mergeConsolidationRegistrations pre = .ok merged`, which `upgradeToPq_merged` provides):
  - `upgradeToPq_validators`: `computeValidators … pre = .ok post.validators.data` becomes `computeValidators … merged = .ok post.validators.data`.
  - `upgradeToPq_balances`: `post.balances.data = pre.balances.data` becomes `= merged.balances.data`.
  - `upgradeToPq_validator_bounds`: the validator before is read in `merged`, not `pre`; the epoch bound still reads `getCurrentEpoch pre`.
  - `upgradeToPq_attesterRecords`: `computeAttesterRecords … pre` becomes `computeAttesterRecords … merged`.
  - `upgradeToPq_exists_ok` (Totality/UpgradeNext): the old statement is now `upgradeToPqMerged_exists_ok`. The new one adds the premises of the merge and reads the drawable proposers on the merged state:
    - sufficient conditions for the merge to succeed (`mergeConsolidationRegistrations_exists_ok`, `Proofs/Transition/UpgradeMergeTotal`): `SLOTS_PER_EPOCH ≠ 0`, a nonzero increment, `MAX_EFFECTIVE_BALANCE_PQ / EFFECTIVE_BALANCE_INCREMENT < 2^16`, balances and registry of one size of at most `2^64`, registrations inside the registry, and twice the sum of the balances below `2^64` (a move never raises the sum, so no moved balance overflows, even for a source that is its own target);
    - the drawable proposers are read on the merged state; the epoch premises stay on `pre`, since the merge keeps the slot. The registrations stay inside the merged registry without a premise: the merge keeps the registry's size and filters the registrations (`mergeConsolidationRegistrations_keeps`);
    - the restart of the departure queues is a premise. On mainnet, given valid capped effective balances, it cannot fail: the epoch would need to reach `2^64 − 5`, the churn quotients are `2^15` and `2^16`, and the attesting total is at most `2^14` records of 8,192 ETH, about `1.34 · 10^17` Gwei, below `2^64`.
    - `upgradeToPq_exists_ok_of_capped` discharges that premise. It asks that every effective balance of `pre` is at most `MAX_EFFECTIVE_BALANCE_PQ`, that `MAX_ACTIVE_VALIDATORS · MAX_EFFECTIVE_BALANCE_PQ < 2^64`, room for the first exit epoch after the upgrade epoch, and two nonzero churn quotients. The merge keeps the bound (`mergeConsolidationRegistrations_keeps`), the upgrade keeps each effective balance, and a PQ total exists when the records times the bound fit 64 bits, with no registry limit, since from PQ every active index is that of a record inside the registry (`getTotalActiveBalance_exists_of_records`, `restartDepartureQueues_exists_ok`, both in `Proofs/Transition/UpgradePqRestart`).
  - `upgradeToPq_earliestConsolidationEpoch` (ConsolidationMono) no longer holds: the earliest consolidation epoch is reset, not copied. `upgradeToPq_departureQueues` states the new values.
  - Unchanged statements, new proofs: `upgradeToPq_builderFields`, `upgradeToPq_proposerLookahead` (the lookahead does not read the queues, `initializeProposerLookahead_queues`), `upgradeToPq_records_activated`.
  - `upgradeNext_supplyPotential_le` and `processUpgrades_supplyPotential_le` (Totality/PotentialUpgrades, #13 r814/r815) take `registered : RegisteredUnslashed pre`: the validator that each consolidation entry of a Heze state names as its source is unslashed. A key registration moves nothing, and a target may be slashed: its share gains at most the moved balance whatever its flag.
    - **Without it the bound is false.** `mergeConsolidationEntry` has no slashed check. Take a slashed source S with balance `b` and a consolidation entry naming an unslashed key holder T. Before the upgrade, S's share of the supply potential is 0, since the slashings counted it. The merge moves `b` to T. T's share rises by at most `b`, and by exactly `b` when T's balance is at least its effective balance, as for L6's chosen target; so the potential can rise by up to `b`. L6 checked this in the kernel on a constructed Heze state: 32 ETH before the merge, 64 ETH after (#13/7571687151). That control separates the merge only; it does not show the state `Shaped`, the full upgrade succeeding, or the state reachable from genesis.
    - With the premise, the merge only moves balance from unslashed sources: a target gains at most the source's balance, the source loses at least it, and each target's effective balance is cut to at most its balance.
    - Callers: `RegisteredUnslashed.of_eligible` gives it from `RegisteredValidatorsEligible` and `SlashedExitAssigned` (a registered validator has no exit, a slashed one has an exit), which ChainHolds holds. `RegisteredUnslashed.of_run` gives it after a slot of a run, from `Run.registeredValidator_afterSlot`. `upgradeNext_registeredUnslashed` keeps it across each upgrade, since the upgrade to Heze starts with no registration.
  - **The funding replay records the merge at the upgrade to PQ (r902, r917; ported from the ring: IntervalFunding e8874ec57 and 605de66db, FundingSlot ffa021c8f; cross-family review pending).** `upgradeBalanceReplay` no longer assumes that the upgrade copies the balances. It records one `.crossing` event at Heze to PQ, with credit and debit limit `mergeLimit`, which sums the Heze balances of the distinct sources that consolidation entries name (`mergeSources`, now public). It is a worst-case budget on the pre-state: an entry whose target is missing or ineligible moves nothing. The merge lowers only sources and raises no total (`MergeDrop`), so its credits and debits are each within that budget (`upgradeToPq_merge_bounds`). `upgradeBalanceReplay_bounded` and `coverage_upgrades` read the crossing; `coverage_upgrade_kept` takes `s.fork ≠ .hegota`. In FundingSlot, `funding_merge` bounds the rise of the funded stake by the balance credit position by position, and `funding_upgradeMerged` shows the rest of the upgrade only lowers it. Their statements are the ring's.
    - **Differs from the ring:** the main line keeps the reserve stage, so `Run.balanceEvents_bounded_any_fork` and `Step.balanceEvents_no_reserve` keep their `signers`, `pqConfig` and `before` premises, `funding_slot` keeps `signers` and `settled`, and `BalanceSource.reserve` stays. `funding_active_le` is not changed. The proofs read the main line's `upgradeToPqMerged` (attester records) and `upgradePqValidator`, where a registered validator may also lower its activation epoch; `funding_upgradeMerged` already handled that.
    - **Closed on the main line: IntervalBounds reads the merge crossing (R2, r949–r956; M7's aec596418 with aea8's changes; the ring's statement, R4b).** `intervalLoss_sites_upgrades` lets a crossing be the Dencun one with `creditLimit = 0` or the Heze-to-PQ merge, whose limit may be positive, and `intervalLoss_EventBetween` has that Heze case. `Step.balanceEvents_credit_sources_any_fork` lists `(.pq ≤ y.fork ∧ e.source = .crossing)` among the sources with credit. It and `Step.balanceEvents_withdrawals_any_fork` take `registered : .pq ≤ y.fork → ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze`, the `CapStep.run` shape, because only the upgrade to PQ reads the registrations (`registryLifecycleTo_upgradeToPq`). The upgrade fold carries it to the state before that upgrade by fork monotonicity (`processUpgrades_fork_le`) and `upgradeNext_registeredEligible`; the run-level readers discharge it by `Run.registeredEligible`. Neither theorem has a reader outside IntervalBounds.
    - **Closed on the main line: Apriori/Ceiling `upgradeBalanceReplay_credits` (R2, r957; proof-only, ported from the ring's fix).** It reads the replay's third branch: from Heze the merge leads with a crossing, which records no reward or sync credit. Its statement is unchanged.
  - `Totality.RunUpgrades` (R1, r846, r856, r858, ported from the ring: fb3f15a15; statements unchanged, proofs read the main line's `upgradeToPqMerged`, which forms attester records and no attesting sets): the PQ upgrade keeps `RunBounded` with no charge, and `Run.ReserveOn` and `Run.MergeOn` are untouched. `RunBounded.of_upgradeNext` and `of_processUpgrades` take `covered` (the budget covers either `effective` arm, from `RunConditions.effective_le_budget`), `slots` and `ratio : MergeRatio`. `MergeRatio` asks, only of a Heze state with a consolidation entry, that each effective balance is within the hysteresis multiple of its balance (`EffectiveWithinBalances`, new in `Supply`) and that the balances match. `upgradeNext_mergeRatio` gives it after every upgrade, and ChainHolds is to prove it at the first slot of an epoch from `EffectiveWithinBalances.of_processEpoch` (`EpochBounds`, new), so no caller takes it. `processUpgrades_effectiveBalanceSum_le` is retired: the merge can raise the sum. The exit churn needs no charge. The separating arithmetic, 2120 against 2112 and 6360 against 288, refutes both `effective` arms without the premise on constructed values only. It is not a checked reachable witness.
    - **Callers on the main line, in ChainHolds (`work/pari/pq-main-upgradenext`, 8bbbaa14c):** `processUpgrades_sharedPotential_le` passes `registered` from `RegisteredUnslashed.of_eligible` and carries it with `upgradeNext_registeredUnslashed`; the calls of `bounded.of_processUpgrades` and `bounded.of_upgradeNext` pass `covered`, the slot count and the ratio, which `ChainHolds.of_advanceSlot` gives at the first slot of an epoch from `EffectiveWithinBalances.of_processEpoch`, as the ring does in 3e0240162, ff8ba9c52 and 60c4b1a19. The premise that the upgrade succeeds (`computed`, `nextOk`) is discharged in ChainHolds by `pqOk` from `upgradeToPq_exists_ok_of_run` (r898), which reads the Heze arm of `UpgradeDrawsEnd`. Open: reading that arm as `PqUpgradeDrawsEnd` and the success through `upgradeToPq_exists_ok_of_run_draws` (`Totality.UpgradePqRun`, r914).
  - `Totality.UpgradePqRun` (R4c, r741, r892, ported from the ring: 7f5f550f9; reviewed, aea8): `upgradeToPq_exists_ok_of_run_draws` proves the upgrade to PQ at a due Heze state from the run, the preset facts `PqUpgradePreset` and `PqUpgradeDrawsEnd`, the one open premise, which states two things (`UpgradePqRun`:54–72). **(1) A candidate on the merged registry:** a validator registered on the merged state, unslashed and active as the upgrade leaves it (`PqUpgradeReady`). Registration is voluntary, so no run fact gives it. `upgradeToPq_ne_ok_of_no_candidate` proves only that it is necessary: without one the upgrade fails. **(2) Draw termination:** given a candidate, and the size and the cap of the upgraded registry, the proposer draws of the upgrade epoch and its lookahead end (`ProposersDrawEnd`). A candidate does not give this; the draw is a search that no run fact bounds. The premise is the pair, and `PqUpgradeReady.of_keyOnly` discharges only (1). `PqUpgradeDrawsEnd`, `PqUpgradeReady.of_keyOnly`, `upgradeToPqMerged_registered_candidate` and `mergedDraws` have the ring's statements. **Differs from the ring:** the main line carries the builders and the consolidation queue unchanged, so the payment, quorum and `BuilderDebtCovered` obligations of the ring's `PqUpgradeObligations.of_run` do not exist here. `PqUpgradePreset` asks the stored cap and `MAX_ACTIVE_VALIDATORS · MAX_EFFECTIVE_BALANCE_PQ < 2^64`, which the exit-queue restart reads (`upgradeToPq_exists_ok_of_capped`, with every effective balance of a shaped Heze state at most `MAX_EFFECTIVE_BALANCE_PQ`); there is no `AttestingSetFits`. The theorem takes no `MergeRatio` and no `covered`, since the restart needs no budget fact. `upgradeToPqMerged_draw` replaces the ring's `upgradeToPqMerged_steps`, which the main line does not have. `Shaped.le_drawCap_of_electra` (RunStep) becomes public. **The advances take `pqOk` (r915, r924; ported from the ring's 448aecd79; cross-family review pending).** `ChainHolds.advanceSlotAcross_exists_ok`, the `Run`, `ChainRun` and `AltairWitness` advances take `pqOk : PqUpgradesOk …` (per slot `PqUpgradeOkAt …`), placed after `limit`. It says that each due upgrade to PQ succeeds given the facts a run has at that state (`PqUpgradeContext`, new here: the run conditions, the bounds, the shape and eligible registrations). `PqUpgradesTotal.toOk` gives it from R1's unconditional law, and `PqUpgradesOk.of_draws` from the preset facts and `PqUpgradesDrawEnd`, the two-part premise above. `upgradeDraws` now excludes Heze, so the Heze arm of `UpgradeDrawsEnd` (RunHypotheses) is no longer read by an advance. **Differs from the ring:** the main line has no builder debt, so `PqUpgradesOk.of_draws` takes no `debt`, and `PqUpgradeContext` has no `MergeRatio` (`RunBounded.of_upgradeNext` still takes it, and ChainHolds proves it at the first slot of an epoch). `upgradeToPq_exists_ok_of_context` is the main-line `upgradeToPq_exists_ok_of_run_draws` read through the context. The mainnet wrappers (`processSlotsAcross_exists_ok_mainnet`, `…_of_chain_mainnet`, `…_of_chain_altairWitnessState`) take no `pqOk`: `PqUpgradesOk.mainnet` proves it for any start and count, since mainnet's `PQ_FORK_EPOCH` is `2^64 − 1` (R4c's 96475fdc4, r939). `UpgradeReady.of_run` and `upgradeToPq_exists_ok_of_run` (RunStep) are no longer read by the advances. `DrawsEnd` (RunHypotheses) guards its upgrade clause by `upgrading.fork ≠ .hegota` (aea8), so a run no longer assumes the pre-`pqOk` Heze `ProposersDrawable` for every matching post-state; `DrawsAtCap.drawsEnd`, which carries the Heze arm, still gives the guarded clause, so it stays a sufficient wrapper and no reader changes. The Run and ChainRun induction tuples carry the same guard and pass it on.
- **Readers to port:** the files that use those lemmas or unfold `upgradeToPq`; those that unfold it are marked †.
  - DirectSafety: Apriori/Contracts/FirstDrop, Apriori/Ownership, FundingSlot †, IntervalFunding.
  - Transition: ActivationExitOrder, ActiveKept, AttesterRecords †, BuilderDebtBlock, ConsolidationMono †, DepartureQueue/Charges, DepartureQueue/SeatRecords, DepartureQueue/Seats †, DepositCarryCore †, EffectiveKept, EligibilityAppended, EligibilityAssigned, ForkBoundary †, ForkVersions †, PaymentFactsRun, PaymentReleaseInvariants, PaymentReleaseRun, PendingConsolidations †, ProposerLookahead, ReachedExitKept, RegistryLifecycle, RootLinks †, Upgrade, ValidatorStep.
  - Totality: FlagsActive †, FlagsAttesting †, PotentialUpgrades †, Quiet †, RegistryLoadUpgrades †, RunUpgrades †, Shape †, UpgradeNext †.
  - The departure queues across the upgrade are read by ConsolidationMono `upgradeToPq_earliestConsolidationEpoch` (and its reader ConsolidationSplit:136), PendingConsolidations' private `upgradeToPq_earliestConsolidation` (which replaces the retired `upgradeToPq_copied`) and `upgradeToPq_pendingConsolidations` (:1955, :3475; the merge also moves pending consolidation targets), and DepartureQueue/Seats' private `upgradeToPq_consolidationQueue`, which replaces the retired `upgradeToPq_queues` (940d380f8).
- **`upgradeNext_validators_of_pq` (ActiveKept) reads the merged state** (r669, r672, accepted by 8a4e): `∃ state, pre = ⟨.hegota, state⟩ ∧ computeValidators … state = .ok post.validators` becomes `∃ state merged, pre = ⟨.hegota, state⟩ ∧ mergeConsolidationRegistrations state = .ok merged ∧ computeValidators … merged = .ok post.validators`. A successful upgrade supplies the merge witness, so callers take no new premise.
  - **Broken property: the upgrade no longer keeps every validator's credentials.** The second loop of the merge writes credential bytes 1–2 (the count `MAX_EFFECTIVE_BALANCE_PQ / EFFECTIVE_BALANCE_INCREMENT`) for exactly the final `target_of` targets whose recomputed, capped effective balance is strictly above `MAX_EFFECTIVE_BALANCE_ELECTRA`. Their value changes only if those bytes did not already encode that count. No other index is written; byte 0 (the prefix) and the address survive at every index.
  - `MergeKeep` (UpgradeMergeFacts) gives the size, the index, credential byte 0 and the exit alternatives; it does not give full credentials or the address.
  - Readers: ExitCharges `processUpgrades_credentials` now keeps credential byte 0 (enough for `slot_compounding_kept`); ExitReserveBound reads the new exits through `upgradeToPq_exit_of_far`.
- **RegistryLifecycle takes the r668 guarded anchor premise** (r683/r684, form #13/7562382718): the merge overwrites a consolidation source's exit with the upgrade epoch, so on an arbitrary Heze state a source whose exit had already passed would have it raised, and `ValidatorLifecycleTo` lets an assigned exit only stay or drop.
  - `registryLifecycleTo_upgradeToPq` adds `(registered : RegisteredValidatorsEligible pre (by decide))`.
  - `RegistryLifecycleTo.chainStep` and `Run.registryLifecycleTo` add `(registered : ∀ heze : .hegota ≤ first.fork, first.fork < .pq → RegisteredValidatorsEligible first.state heze)`, carried by the steps (`advanceSlot_registeredEligible`, `upgradeNext_registeredEligible`, `processBlock_registeredEligible`).
  - New `Run.registryLifecycleTo_of_genesis run shared genesis` discharges it through `Run.registeredEligible`, so genesis-anchored readers keep their contracts.
  - The excluded case (a registered, already-exited source) is arbitrary-state only: on runs every registered validator has no exit.
- **Pending consolidations: the withdraw order across the PQ upgrade, fixed in the spec at 8044f5612** (r808, #13/7571235347; before it, r754 §3 recorded the defect, #13/7569545460, with L2's trace #13/7563199738). The restart of `earliest_consolidation_epoch` at the upgrade let a source queued behind a carried one withdraw first and voided its consolidation. Since 8044f5612, `upgrade_to_pq` carries `consolidation_balance_to_consume` and `earliest_consolidation_epoch`, and only the exit queue restarts.
  - So `PendingConsolidationsOrdered` (Proofs/Transition/PendingConsolidations) keeps its pre-r754 statement at every fork: `bound < v.withdrawableEpoch` and `PendingWithdrawOrdered` hold with no fork guard. At the upgrade a carried source's withdrawable epoch moves to `min(old, e + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)`, which keeps the queue order and the cap against the carried earliest epoch (`upgradeToPq_earliestConsolidation`), and stays past `bound` since that delay is positive.
  - `PendingApart`, `PendingConsolidationInvariant`, the exit order, `exit ≤ earliestConsolidationEpoch`, `upgradeNext_pq_assigned` and the `Run.pendingConsolidations_*` facts keep their statements; the merge maps the queue in order and keeps each source (`mergeConsolidationRegistrations_consolidations`), and a moved target holds a registration, so it has no exit and is not the source.
  - Retired: the private `upgradeToPq_copied`, which stated the restart of the earliest consolidation epoch that 8044f5612 removed. This is the ring's port (7f1b1a6a5, 45ccbdac1) on the main line (r884).
- **ReachedExitKept takes the same guarded anchor premise** (form #13/7563699706, ruling pending): the merge raises a reached exit of an already-exited consolidation source to the upgrade epoch on an arbitrary Heze state. `upgradeToPq_reachedExitsKept` adds `RegisteredValidatorsEligible pre`; `upgradeNext_reachedExitsKept`, `ChainStep.reachedExitsKept` and `Run.reachedExitsKept` add the r668 guarded premise on their start; `Run.reachedExitsKept_of_genesis run shared genesis` discharges it. No reader outside the file.
- **`MaxEffectiveBalancesAligned` gains a fourth conjunct** (`Proofs/Accessors`, r663, accepted by 8a4e): `MAX_EFFECTIVE_BALANCE_PQ % EFFECTIVE_BALANCE_INCREMENT = 0`.
  - Why: the merge sets a target's effective balance to `min(b − b % inc, MAX_EFFECTIVE_BALANCE_PQ)`, so with the PQ cap off the increment grid `UpgradeFrame.aligned` (`EffectiveBalancesAligned` kept across an upgrade) is false.
  - Control (kernel-checked, `review/pq-upgrade-readers/AlignedCapControl.lean`, 8a4e's example): the minimal preset with a 2048.5 ETH PQ cap and its 1 ETH increment; a 2040 ETH compounding target takes a 9 ETH source, so its balance is 2049 ETH and its effective balance 2048.5 ETH, a remainder of 0.5 ETH. The three old conjuncts, `CapOrder.pq` and the two-byte bound hold, and every successful upgrade of that state fails `EffectiveBalancesAligned`.
  - **Narrowing, generic presets only:** every statement that takes `MaxEffectiveBalancesAligned` now also requires the PQ cap to be a whole number of increments. This includes the consumers that never reach PQ (pre-PQ fork choice, direct safety, totality and invariant statements), which do not use the conjunct. Mainnet and minimal satisfy it (`maxEffectiveBalancesAligned_mainnet`, `_minimal`, still `by decide`).
  - Where `CapOrder` is in scope, the conjunct is `CapOrder.pqStored.2` (Totality/Bound), not a new assumption.
  - Positional readers moved from `.2.2` to `.2.2.1`: `withdrawalMaxEffectiveBalance_aligned` (Accessors) and ExitCharges `cap_values_aligned`.

### Epoch and deposit transitions

- `processRegistryUpdates_ok_of_electra`: from Electra onward, success used to imply exactly the Electra per-index fold; now that equation also requires `fork < .pq`.
  PQ first folds `updateRegistryEntryElectra config 0`, then reads consolidation churn from the resulting state and runs refill.
  On proof candidate `35659128482`, Lean execution of the old registry stage (the earlier `refill`) at minimal PQ slot 80 with one active and one reserve validator of 64 ETH each and consolidation quotient 1 advanced the earliest consolidation epoch from 0 to 15 with two seats; it is a historical registry-stage check, not a current control.
  At this head a simpler state separates both lemmas: an expired attester record, no validators and no seat candidates, with valid churn parameters.
  The Electra fold is empty, but PQ prunes the record before the fold and the empty later passes do not put it back (`Transition/EpochUpdates.lean:129–136,144–181,195–213`).
  This is a reason derived from the source, on an arbitrary state, not a new kernel run (a5f9, #13/7545641340).
  With one seat and otherwise identical inputs the stage succeeded and kept 0.
  These are executable stage checks, not kernel-certified equalities or whole-epoch witnesses.
  `processRegistryUpdates_ok_of_pq` describes the PQ branch and `sameSizes_processRegistryUpdates` retains its cross-fork conclusion.
- `processRegistryUpdates_invariant_of_electra`: the same new bound restricts the old implication from preservation by each Electra step to `P after`.
  For example, take `P` to say the attester records equal the input records: the per-entry writes never edit records, but PQ prunes an expired one (a5f9, #13/7545641340).
  Readers of the two registry lemmas include `PartialFunding` (already pre-PQ), `ActiveKept`, `ActivationExitOrder`, `BalanceNotRaised`, `Invariants`, `PendingConsolidations`, `PendingTail`, `RegistryLifecycle`, `SyncCommitteeProvenance`, `ValidatorStep`, `DepartureQueue.Frames`, `DepartureQueue.Sites` and `RegisteredValidators`.
  The latter twelve require analysis of what each reads, not a common pre-PQ premise.
- `processEffectiveBalanceUpdates_hysteresis`: success under `IncrementWithinUpwardBand` implies the same `Hysteresis after` only with the added `fork < .pq` premise.
  An active, seatless compounding validator at 32 ETH effective and 40 ETH actual stays at 32 ETH, since its update cap is its effective balance; with a withdrawal maximum of 2048 ETH the old upper bound would require `40 <= 33.25` ETH (`Reserve.lean:135–140`, `Transition/EpochUpdates.lean:357–384`; a5f9, #13/7545641340).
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
The two theorems fail for different reasons (a5f9, #13/7545641340).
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
So the steps keep `capBoundAt` instead of the cap (r530, #13/7553842171; r547).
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
At PQ a compounding effective balance up to 2048 ETH can exceed the stored cap (`CapCrossingControl`), so the old form had no premise to give.
The new overflow term `capBoundAt + balanceSum < 2^64` comes from `capBoundAt_le_capMaxAt`, `raiseRoom` and the supply bound below `2^63`.

**Block-level cap readers (`RetiredValidator`, `ShapeBlock`) take `CapOrder` in place of the single order field; conclusions unchanged (r566, r580, r585).**
ShapeBlock's `processBlock_shaped` does so since r580.
`processBlock_retired_validator`'s premise was `MIN_ACTIVATION_BALANCE ≤ MAX_EFFECTIVE_BALANCE_ELECTRA`; it is now `caps : CapOrder preset`, and the conclusion is unchanged.
It reads the retired fact from `CapStep.block`, which needs the whole order since r527.
The switch proof uses `pqStored` and `pq` to read back the PQ maximum and prove the cap does not fall.
The retired fact itself holds on every preset, since the switch writes only credentials; this is a stronger premise, not a counterexample.
`processBlock_validatorCap_mono` takes `CapOrder` for the same reason (r553).
Their callers in `Apriori/Penalties` already have it.
`Step.balanceEvents_sites`, `Apriori.Internal.slashing_step_count_le` and `Apriori.Internal.slashing_credits_le` take `caps : CapOrder preset` in place of `compounding` too, with conclusions unchanged (r611).
They read `processConsolidationRequest_validatorCap_mono`, which needs the whole order, and before Gloas the bound is the cap.
Their callers pass `caps` instead of `caps.compounding`.

**The pin drift bound splits its cap readers at PQ (r671, r675).**
From PQ a compounding key may keep `MAX_EFFECTIVE_BALANCE_ELECTRA` above its stored cap (r547), so `PinTerms.capAt`, which reads `withdrawalMaxEffectiveBalance`, can fall at the upgrade.
`PinDrift.Internal.effective_le_cap_at` splits into `effective_le_capBound_at`, which bounds the effective balance by `capBoundAt` at every fork, and `effective_le_cap_at_of_lt_pq`, which keeps the `capAt` bound before PQ.
`PinDrift.Internal.cap_le_cap_of_run` splits into `cap_le_cap_of_run_of_lt_pq` for a run that ends before PQ and `cap_le_cap_of_run_of_pq` for a run that starts from PQ, read from `Run.withdrawalMax_mono_of_pq`.
Only a run across the upgrade is excluded.
The callers in `BalanceBounds`, `ActiveRise`, `HeaderSupplies`, `PreviousEpochRise` and `CreditBudgets` take the pre-PQ forms, and `capCeil_path`, whose run keeps its fork, takes either form.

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
That port is the follow-up row (r602, owner T-6de4662d, after the gate): runs ending before PQ then get `9 * 10^6` back.

### The mainnet chain run covers only chains that stay before PQ

**The mainnet chain-run instance covers only chains that stay pre-PQ, not PQ anchors or crossings.**
`BlockStep.mainnet` sets `top := .hegota`, so its bounds read the largest effective balance before PQ, 2048 ETH.
`ChainHolds` gains `regime : step.top < .pq → fork < .pq`, so a chain with this step starts before PQ and stays there.
On `Config.mainnet` the PQ fork epoch is `FAR_FUTURE_EPOCH`, so a chain that ends by epoch `2^40 + 6500` never reaches it (`pqForkEpoch_mainnet`).
The mainnet theorems keep their premises, but their `ChainHolds` anchor must now be before PQ; the Altair witness discharges it by `decide`.

- **Declarations:** `BlockStep` gains `top : Fork := .pq`, and `ChainHolds` gains `regime` (`Proofs/Transition/Totality/ChainHolds`).
  `BlockStep.Covers` reads `largestEffectiveBalanceAt step.top` in `whistle`, `slashed` and `ceiling`, and `departureRewardAt step.top` in `departures` (`ChainBlock`).
  `Preset.departureWeight` and `Preset.departureReward` become `departureWeightAt` and `departureRewardAt`, which read `largestEffectiveBalanceAt` of a fork; at `.pq` they are the old values.
  `activeBalanceAt_previous_le` and `flagRewardWeight_le_departing` (`Departures`), and `processBlock_slashedBalanceSum_le_count` and `slashingTurn_slashed_le` (`SlashedBlock`), read the figure of the state's fork; that is stronger, since it is at most the old figure.
  `Preset.largestEffectiveBalanceAt` moves from `RunHypotheses` to `Rewards`, with `capBoundAt_le_largestEffectiveBalanceAt` and `largestEffectiveBalanceAt_le_of_regime`.
- **Where the regime enters:** a slot run takes `step.top < .pq → next.fork < .pq` for the fork it ends at, beside its `delays` premise.
  A block takes it for its own fork (`ChainHolds.of_stateTransitionAcross`, `slashValidator_total_of_block`); Includable discharges it from its `x.fork < .pq`.
  Only the theorems whose end state is not given take an epoch condition, `topped : step.top < .pq → lastEpoch < config.PQ_FORK_EPOCH.toNat` (`ChainHolds.of_chainReaches`, `ChainHolds.processSlotsAcross_exists_ok`, `processSlotsAcross_exists_ok_of_chain`).
  `advanceSlotsAcross_fork_lt_pq` derives the regime there, since an upgrade to PQ is due only at the PQ fork epoch.
  `RunHolds.toChainHolds_step` takes the regime of its state.
  A step with the default `top := .pq` needs neither.
- **Reason:** `largestEffectiveBalance` includes `MAX_EFFECTIVE_BALANCE_PQ`, 8192 ETH, so ChainRun's `Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9` is false (r677).
  At the mainnet top load of 37,781,504 validators, the departure bound needs 18,876,240,124,313,600 Gwei at 2048 ETH and 75,504,960,421,691,392 Gwei at 8192 ETH, against `departures` = 19,000,000,000,000,000.
  Raising `departures` raises the top of the potential by about 5.7·10^16 Gwei, so `whistle` and `slashed` would then fail too.
  The form is workbench#13 7562715744, accepted with changes in r679.
- **Chains that reach PQ:** `BlockStep.mainnetPq` has `top := .pq`, with `blockStep_covers_mainnetPq` and `chainConditions_mainnetPq` for the `2^57` Gwei budget, 6500 epochs and a start epoch up to `2^40` (`ChainRun`).
  At 8192 ETH a departure costs `departureRewardAt .pq` = 1,998,463,598 Gwei, four times the figure at 2048 ETH.
  With the mainnet load allowance of `2^24`, the departures need 75,504,960,421,691,392 Gwei, and the chain's supply top of 114,130,359,000,000,000 Gwei fails `supplyRatio`: 457,153,132,106,496,000 > 3 · 2^57 = 432,345,564,227,567,616.
  So the PQ step halves the load allowance to `2^23`, and keeps the budget (r900, form workbench#14 7574968244).
  The load top is then 2^22 + 2 · (2^23 + 2^14) = 21,004,288, so `departures` = 42 · 10^15 covers 41,976,304,969,908,224 Gwei.
  The top of the potential is 367,635,362,474,339,840 Gwei; with one block of 2^10 slashings at 8192 ETH it is 376,023,970,474,339,840, within 511 · `whistle` = 511 · 736 · 10^12.
  `slashed` = 4 · 10^17 covers that sum plus the whistle bound, 376,759,970,474,339,840.
  The supply top is 80,063,359,000,000,000 Gwei, and the ratio holds at 320,885,132,106,496,000.
  The ceiling step stays `2^32`, and the other constants are those of `BlockStep.mainnet`.
  The trade: a chain that reaches PQ is covered for half the new registry load of a pre-PQ chain, at four times the cap per validator.
  The choice is accepted provisionally, with cross-family review pending.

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

`RunConditions.loadRoom` replaces `preset.PTC_SIZE.toNat * start.load < 2 ^ 64` with `(max preset.PTC_SIZE preset.PTC_SIZE_PQ).toNat * start.load < 2 ^ 64` (`Totality/RunStep.lean:115–133`).
Its sync and geometry conditions do not change.
The same bundle requires `ptcPq : PTC_SIZE_PQ ≤ PTC_SIZE`, so the max equals the old `PTC_SIZE` for every admissible `RunConditions`.
A PQ size of `2^63` with load 2 separates only the isolated products; it violates `ptcPq`, so it does not separate the full bundles.
The field gives enough arithmetic room; it is not necessary for a particular draw to end.
On mainnet the product is `512 · 2^22 = 2^31`, far below `2^64`; at the general load cap of `2^40` it is at most `2^49` on mainnet and `2^44` on minimal.
Review: 9762 ACCEPT of the arithmetic, ACCEPT-WITH-CHANGE of this wording, applied here ([#13/7546585822](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7546585822)).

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
  With withdrawal delay `2^64 - 1`, the plain deposit pass succeeds but the PQ pass overflows while setting the withdrawal epoch ([checked example](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7499984750), not a canonical configuration or a run from genesis).
  The field `delay` excludes it.
- **State fields:** `funded` (balances plus queue below `2^63`, which bounds each PQ bid, #2/7508714652), `summed` (effective balances plus queue below `2^64`), `delay` (current epoch plus withdrawal delay below `2^64`) and `reserve` (the consolidation cursor leaves one booking per deposit read).
  These are the inputs of `processPendingDepositsPq_total` that the old premises do not give.
- **Constants:** `PendingBalancesPqConstants` holds a consolidation quotient of at least 2, the seed lookahead plus one within the withdrawal delay, `MAX_EFFECTIVE_BALANCE_ELECTRA < 2^63` and the activation balance within it.
  `decide` proves them for mainnet and minimal (`PendingBalancesPqConstants.mainnet`, `.minimal`), and `PendingBalancesPqInputs.ofState` takes only the state fields when the constants decide.
- **Derived, not assumed:** the consolidation `rates` bound follows from the old `summed` and a quotient of at least 2, and the first activation epoch follows from `delay` and the lookahead constant.
- **Helpers:** `processPendingDeposits_pass_writes` (EpochPending) is public, and EpochElectra's `capped_increaseFrozenEffectiveBalance` and `capped_processPendingConsolidations` moved, public and unchanged, into the new module ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541380097)).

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
It also takes `booked`: from PQ, the end of the consolidation queue of each state of the run is below `FAR`.
`Run.exitReserveWithin_le_of_runBounded` discharges it from the exit ceiling of `RunBounded`.
Both theorems also take `risesHandover`, a new assumption.
It reads only a replaced seat holder that is active at the source and whose first record ends after the source's current epoch (r504, r510).
Every holder that the window charges is both, by `mem_exitWindow`.
It says that such a holder's effective balance at the source is at most its effective balance at the handover plus `R`.
It extends `rises` from departure charges to handover charges and is open, like `rises`.

From PQ the overshoot of each queue is `capMaxAt preset fork`, read at the source's fork.
Spec [d296c473b](https://github.com/ethlabs-org/consensus-specs/blob/d296c473bcb44b6fff8602c6c92525db9d1bf926/specs/heze/beacon-chain.md) lets a compounding validator store a maximum of up to `MAX_EFFECTIVE_BALANCE_PQ`, 8192 ETH, so one charge can reach it.
So `exitReserveBoundWithin` takes the fork, and its overshoot is `2 * capMaxAt`.
Before PQ `capMaxAt` is `MAX_EFFECTIVE_BALANCE_ELECTRA`, and the bound is unchanged.
The PQ upgrade restarts the exit queue (`upgradeToPq_departureQueues`), so a run that reaches PQ has two exit traces (`Run.departureCallTraces_seats`).
Exits still queued from before the upgrade can fall in the same window as exits of the restarted queue, so from PQ `exitReserveBoundWithin` adds one more exit churn per epoch and one more overshoot (r930).
`Run.exitReserveWithin_le` keeps its statement; only the value of the definition grows from PQ.
On mainnet, over three epochs at a total of 16384 × 2048 ETH, `exitReserveBoundWithin_mainnet_pq` goes from 20,992 ETH to 32,256 ETH: three more epochs of 1,024 ETH of exit churn and one more overshoot of 8,192 ETH.
`exitReserveBoundWithin_mainnet` at `.glamsterdam` still gives 8704 ETH.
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

### The signed honest block holds before PQ, a temporary cut

The integrator accepts the [HonestBlock form](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7533037107) and the [LivenessBlock form](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7533273704) ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7536036041)).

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

Model B of the honest XMSS block signer ([model](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541193759), [ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541219457), [correction](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541401371), [forms](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541456985)).
This is an assumption, not a proof, like the honest XMSS votes above.

- **Premise:** `HonestXmssBlockSignature config state pq block signature`, in `Proofs/HonestValidator`.
  The proposer domain of the current epoch and the signing root of the block exist.
  `leanXmssVerify` accepts the signature under `getValidatorXmssPubkey state _ block.proposerIndex` on that root.
- **Use:** `verifyBlockSignature_of_honestXmss` turns it into the PQ check of `verifyBlockSignature`.
  `applySignedBlock_of_processBlock_pq` takes it, guarded by `.pq ≤ fork`.
  The PQ arm of `exists_signed_of_processBlock` instead takes the conditions of the honest-signer model `honestSignerBlockSignature` ([form](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544153488)): the registered key is the encoding of the signer's key, the leaf is unreserved, and the signer finds a signature.
  It derives the premise from them with `honestXmssBlockSignature_of_honestSigner`.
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
  With no matching registration the lookup returns zero.
  The premise requires verification under the returned key; interpreting it as an honest signature assumes the first match contains the proposer's own key.
- **Leaf:** `leanXmssVerify` rejects leaves below `XMSS_RESERVED_LEAVES`.
  The guide's protection rules (validator.md, *Protection best practices*) require every message the beacon chain verifies to use a leaf at or above it, so the honest signer's leaf passes that test.
- **Cryptography:** that `xmss_sign` at an unreserved leaf yields a signature that leanXMSS verifies under the matching public key is assumed by the premise itself.
  Model A ([r403](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544245513)) proves it for a proofs-side model of the honest signer, `Xmss.HonestSigner.sign` in `Proofs/Models/XmssHonestSigner`, with `HonestSigner.verify_sign`.
  `honestXmssBlockSignature_of_honestSigner` in `Proofs/HonestXmssSigner` discharges the premise for a block that `honestSignerBlockSignature` signs.
  That theorem still takes the registered key, the unreserved leaf and the block's epoch as premises, and the model gives nothing when a randomizer search finds no codeword.
- **Not translated: the PQ `get_block_signature`.**
  Key derivation from `privkey: Bytes32` is not modelled, so the specification layer has no PQ `get_block_signature` ([validator.md:515–527](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#signature)).
  The proofs-side `honestSignerBlockSignature` models it given an already-derived key, the public parameter and the seed of the honest-signer model, and a 32-bit leaf index in place of `leaf_index: Uint64`.
  It matches the guide only for a key that the spec's derivation would produce, and nothing is claimed about key derivation.
  An adapter from the spec's `Uint64` leaf index must reject an index at or above `2^32`, not wrap it, since a wrapped index would sign at another leaf.
  The signer is a model for the same reason: the Xmss module's source fixes neither the key form nor the derivation, so `sign` is not in the specification layer.
- **Not claimed:** leaf reuse.
  The guide forbids it, but consensus never checks it, so verification does not depend on it.
- **Scope:** only the block-signature cuts move.
  `exists_honestBlock_gathersVotes` keeps `beforePq`, because from PQ no honest XMSS attestation or aggregate is modelled.

### An honest PQ block cannot gather every vote of a long gap

- **Obstruction:** `GathersVotes` says that after one honest block every honest member of every committee of the gap holds the timely target flag.
  From PQ each vote is a single XMSS signature, and a block carries at most `MAX_ATTESTATIONS_ELECTRA` attestations, one per data, and `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` signatures.
  The PQ validator guide says so ([validator.md:345–347](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#attestations)): "After missed slots, the single attestations of several slots wait for one block and can exceed these limits."
- **Evidence (kernel-checked):** `computeBlockAttestations_caps` in `Proofs/HonestBlockAttestationCap`.
  The attestations that `computeBlockAttestations` builds are at most `MAX_ATTESTATIONS_ELECTRA`, and their signers sum to at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`.
  With `MAX_ACTIVE_VALIDATORS = 2^14` and 32 slots, a mainnet slot's committees hold up to 512 attesters, so a gap of 3 slots holds up to 1536 > 1024 = `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` honest votes.
  Honest votes of one slot share one data, so a gap of more than 8 slots also exceeds `MAX_ATTESTATIONS_ELECTRA`.
- **No state-level control:** a counterexample on a concrete `BeaconState` would need committees from `get_beacon_committee`, whose shuffle does not reduce in the kernel.
  So the evidence is the cap lemma and the arithmetic, not a state.
- **Scope:** `exists_honestBlock_gathersVotes` keeps `beforePq` and its statement.
- **PQ arm:** `exists_honestBlock_gathersVotesPq` in `Proofs/LivenessBlock`.
  It concludes the honest step with `GathersVotesPq`: after the block at least `min(MAX_ATTESTATION_SIGNATURES_PER_BLOCK, |gapVoters|)` honest voters of the gap hold the timely target flag.
  The row is [#13 r404](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544255577), with its form in [7544482616](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544482616) and the rulings in r407, r413 and r415.
- **Or a hash collision, as a disjunct of the conclusion, not a premise.**
  The other disjunct gives two slots of the current epoch before the state, with honest vote data (`IsVoteData`) that differ but have one `hash_tree_root`.
  The collector groups singles by data root (validator.md:281–347), so such a collision would merge two slots under one data.
  The library assumes no injectivity of `hash_tree_root`, so the theorem returns the collision instead of excluding it.
- **Not covered: a gap of more than `MAX_ATTESTATIONS_ELECTRA` slots.**
  The arm holds only when the gap is at most `MAX_ATTESTATIONS_ELECTRA` (8) slots, which `ProposalConditions.capacity` states at PQ.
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
  - `xmssSigns` (Model A): the proposer holds the key that the state registers for it, at an unreserved leaf.
    The honest-signer model finds its signature of each honest block.
    `honestXmssBlockSignature_of_honestSigner` proves that the found signature verifies.
  - `xmssVotes`: the leanXMSS signature of each honest voter of the gap on its vote root verifies under its registered key, the attester analogue of Model B.

### Spec functions not yet translated at PQ

Every PQ spec function that takes `privkey` or calls `xmss_sign` is missing at PQ, or errors there until it is translated.
The specification layer models no key derivation from `privkey: Bytes32`, and has no `xmss_sign`.
The proofs-side model `Xmss.HonestSigner.sign` signs with an already-derived key and a 32-bit leaf, so it is not a translation.

Each entry has the same owner and the same end state.

- **Owner:** Q-mono (T-f50e1680, Caspar side).
- **End state:** translate the function with the spec's exact types, `privkey: Bytes32` and `leaf_index: Uint64`, once a signer model with key derivation exists.
  It then returns an `XMSSSignature` from `xmss_sign(privkey, leaf_index, signing_root)`.

The list, from the pinned specs:

- **`xmss_sign`** ([beacon-chain.md:770–774](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/beacon-chain.md#new-xmss_sign)).
  Today: absent.
  `Cryptography/Xmss` verifies (`leanXmssVerify`), but signs nowhere in the specification layer.
- **`get_signed_proposer_preferences`** ([validator.md:221–251](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#broadcasting-signedproposerpreferences)).
  Today: `getSignedProposerPreferences` in `HonestValidator.lean` throws `.noXmssSigner` at PQ.
  Before PQ it signs with BLS through `getProposerPreferencesSignature`.
- **`get_block_signature`** ([validator.md:515–527](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#signature)).
  Today: errors at PQ.
  `getBlockSignature` signs with a BLS `SecretKey` before PQ, and throws `.noXmssSigner` from PQ, since no PQ block carries a BLS signature.
  The proofs-side `honestSignerBlockSignature` models it for a derived key; see the section above.
- **`get_attestation_signature`** ([validator.md:541–553](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#signature-1)).
  Today: errors at PQ.
  `getAttestationSignature` signs with BLS before PQ, and throws `.noXmssSigner` from PQ; a PQ `SingleAttestationPq` carries an `XMSSSignature`.
- **`get_payload_attestation_message_signature`** ([validator.md:575–587](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/validator.md#constructing-the-payloadattestationmessage)).
  Today: errors at PQ.
  `getPayloadAttestationMessageSignature` signs with BLS from Gloas to PQ, and throws `.noXmssSigner` from PQ.
- **`get_execution_payload_bid_signature`** ([builder.md:32–48](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/builder.md#constructing-the-signedexecutionpayloadbid)).
  Today: errors at PQ.
  `getExecutionPayloadBidSignature` in `HonestBuilder.lean` signs with BLS before PQ, and throws `BuilderSigningError.noXmssSigner` for a PQ bid.
- **`get_execution_payload_envelope_signature`** ([builder.md:55–67](https://github.com/ethlabs-org/consensus-specs/blob/71f90794f23ba80499581aa84d1abddc34ea5c39/specs/_features/pq/builder.md#constructing-the-signedexecutionpayloadenvelope)).
  Today: errors at PQ.
  `getExecutionPayloadEnvelopeSignature` in `HonestBuilder.lean` signs with BLS before PQ, and throws `BuilderSigningError.noXmssSigner` from PQ.

`upgradeToPq` runs `mergeConsolidationRegistrations` before upgrading the merged state.
The merge consolidates qualifying entries, removes the consolidation registrations and retargets the pending queue (fork.md:145–206).

At c3bc14806 `upgrade_to_pq` restarts the exit queue (fork.md:345–347, :386): `earliest_exit_epoch` becomes `compute_activation_exit_epoch(epoch)`, and `exit_balance_to_consume` becomes the upgraded state's exit churn limit.
It carries `consolidation_balance_to_consume` and `earliest_consolidation_epoch` from the Heze state (fork.md:348–349).
`restartDepartureQueues` writes the two exit fields after the upgrade and leaves the consolidation fields alone.

The export `getValidatorSignatureOf` does not reach PQ: `forkOf` accepts forks only up to Heze (`forkUpTo .hegota`), so it rejects `pq` as not yet specified.
Once the export accepts `pq`, these duties return the library's `.noXmssSigner` error there.
The three generic request-root equalities and the private attestation signing equality require `fork < .pq`.

#### Fork-choice rules across the upgrade

Since 11946ee99 the PQ fork choice states the upgrade in spec code ([fork-choice.md](https://github.com/ethlabs-org/consensus-specs/blob/11946ee9953806d87d43d321ea09b286bea5178e/specs/_features/pq/fork-choice.md)).
EthLib's `Store preset fork` holds its blocks, block states, checkpoint states and messages at one fork, so it mirrors the rules that a store of one fork can state, and leaves the crossing untranslated (r763).

- **Owner of the crossing:** lane D (T-01a253c0-14af, Caspar side).
- **End state:** a store over either fork, translated with the port of that specification.

Translated, from PQ:

- `validateOnAttestation` rejects an attestation whose target epoch is before `PQ_FORK_EPOCH`, with the new error `targetBeforeUpgrade` (code 54), as PQ `validate_on_attestation` asserts.
  The check comes first, before the epoch checks against the clock.
- The new `updateCheckpointsPq` is PQ `update_checkpoints`: a newer justified checkpoint also stores its state through `storeTargetCheckpointState`.
  Before PQ it is `updateCheckpoints`.
  `onTickPerSlot`, `catchUp`, `onTick`, `addBlock` and `computePulledUpTip` call it, and take the signature checks of the slots that the stored state processes (default `.bls`).
- `onTickPerSlot` upgrades nothing: a store of one fork holds no Heze state.

Not translated: the five functions that hold or process a Heze state in a PQ store.
With them goes the slot-F parent of PQ `on_block`, which applies a block without processing slots when the upgraded parent state is already at the block's slot; only an upgraded parent can be, so on a store of one fork the branch is never taken.

- `upgrade_store_states` and the upgrade at the first tick of the upgrade epoch in `on_tick_per_slot`.
- `upgrade_state_for_fork_choice`.
- `Store.pre_upgrade_block_states`, and the Heze branch of `on_block` for a block before the upgrade epoch.
- The Heze branch of `on_execution_payload_envelope` for the envelope of such a block.
- The branch of `store_target_checkpoint_state` that upgrades the Heze state of a target before the upgrade epoch.

The six fork-choice tests of 11946ee99 all cross the upgrade, so no EthLib store can run them: `test_fork_choice_across_upgrade`, `test_fork_choice_first_tick_after_upgrade`, `test_fork_choice_late_pre_upgrade_blocks`, `test_fork_choice_last_pre_upgrade_epoch_after_upgrade_tick`, `test_fork_choice_block_at_upgrade_slot` and `test_fork_choice_pre_upgrade_payload_vote_margin` (`test/pq/fork_choice/test_upgrade.py`).
Neither can the two unit tests of `test/pq/unittests/test_fork_choice_upgrade.py`, `test_pre_upgrade_target_state_has_third_committees` and `test_head_block_state_read_through_the_upgrade`, which read upgraded store states.

- **Scope of the store theorems.** They hold for a store of one fork: its anchor and every block are of one fork, so none of them crosses the upgrade.
- **Statements that change.** `onTickPerSlot`, `catchUp`, `onTick` and `computePulledUpTip` gain an optional `checks` argument, which their old callers leave at its default `.bls`.
  `computePulledUpTip_frame` and `onTickPerSlot_frame` (`Proofs.ForkChoice.Handlers`) now hold for any `checks`; their conclusions are unchanged, since a stored checkpoint state changes none of the fields they name.
  New: `updateCheckpointsPq_eq` (the result is `updateCheckpoints` with the checkpoint states replaced), `updateCheckpointsPq_frame`, `updateCheckpointsPq_checkpointsAdvance`, `blockStateAtEpoch_ne_tickNotAdvancing` and `updateCheckpointsPq_ne_tickNotAdvancing`.
  The catch-up and tick theorems keep their statements at the default `.bls`.
  `Proofs.ForkChoice.StoreEntries` follows with no statement change.
- **Checkpoint states from PQ (`Proofs.ForkChoice.Checkpoints`).** A tick or a block can now store the state of a newer justified checkpoint, so "the checkpoint states are unchanged" fails from PQ.
  The new `CheckpointStatesStep config checks before after` states what such a step does instead: every checkpoint state of `before` stays, and every other state of `after` is `after.computeCheckpointState config checks checkpoint`, computed from the block states of `after`.
  `storeTargetCheckpointState_step` and `updateCheckpointsPq_step` prove it for one write; `CheckpointStatesStep.trans` composes steps with the same block states.
  - Restated: the private `computePulledUpTip_checkpointStates_latestMessages`, `onTickPerSlot_checkpointStates_latestMessages` and `catchUp_checkpointStates_latestMessages`, and the public `onTick_checkpointStates_latestMessages` and `onBlock_checkpointStates_latestMessages`.
    The first conjunct changes as follows; the latest votes still stay equal.

    ```text
    before: after.checkpointStates = store.checkpointStates ∧ after.latestMessages = store.latestMessages
    after:  CheckpointStatesStep config checks store after ∧ after.latestMessages = store.latestMessages
    ```
  - Generalized: the tick lemmas (`onTick_ok`, `onTick_frame`, `catchUp_frame`, `getCurrentSlot_onTick`, `onTick_ordered`, `onTick_slot_induction` and the rest) take the tick's signature checks.
    The tick of `Reachable`, `ForwardReachable` and `ForwardReachableWith` takes them too; `ForwardReachableWith` ticks with its own setting, so its checkpoint states still come from that setting.
  - Kept, with new proofs: `onBlock_ordered_finalized`, `onTickPerSlot_realizes`, `onBlock_pulledUp` (its witness store now carries the checkpoint states the step stores), `Store.Reachable.justified_le_of_blockState`, `Store.Reachable.checkpointStatesHold` and both `checkpointStatesFromBlocks`.
- **The stored justified state is spec behaviour (r812).** Spec `update_checkpoints` at 11946ee99 stores the state of a newer justified checkpoint, so from PQ a tick or a block can add a checkpoint state; `onTick_checkpointStates_latestMessages` and `onBlock_checkpointStates_latestMessages` are restated for that reason (accepted provisionally, a5f9 reviews).
- **Votes before the upgrade epoch (r812).** From PQ `validateOnAttestation` rejects a target before `PQ_FORK_EPOCH`, so the last-slot vote of `F − 1` delivered at `F` is rejected.
  The delivery theorems take the premise `upgraded : .pq ≤ fork → config.PQ_FORK_EPOCH ≤ attestation.data.target.epoch` where the vote is checked: `VoteAt.accepted_at_slot_of_payloadVote`, `VoteAt.accepted_at_next_slot_of_payloadVote`, `VoteAt.recorded_at_slot` and `VoteAt.recorded_at_next_slot`.
  `VoteAt.upgraded_of_slot` discharges it for an honest vote whose slot is in epoch `F` or later, so the readers carry that slot fact instead: `VoteAt.latest_signed_at_slot`, `latest_signed_at_next_slot`, `Execution.latest_signed_of_duty`, `latest_signed_in_window`, `latest_signed_of_prompt` (`VoteDelivery`), `Execution.latest_rank_of_voteAt` (the duty slot).
  `mem_supportersOf_of_duty_interval_core` carries it in its duty witness, for the selected duty slot alone (r831): an interval may start at the last slot of `F − 1` when its duty is at the first slot of `F`.
  The epoch-aligned `mem_supportersOf_of_duty_epoch` and `mem_supportersOf_of_duty_epoch_or_accountable` (`FastConfirmation.DutySupport`) keep the condition on the first slot of the epoch and derive the witness by monotonicity.
  The `margin` hypothesis of `isAncestor_getHead_of_duty_epoch` and its variants gains the same conjunct for its interval.
  `VoteAt.accepted_at_next_slot`, before Gloas, keeps its statement.
- **The anchor epoch comes from genesis reachability (r840).** A store holds no block below its anchor, so the votes it reads are from the anchor's epoch on.
  A bare `Store` does not check the fork schedule, so the anchor's epoch comes from the run: `Run.pqForkEpoch_le` (`Transition.ActivationExitOrder`) gives `PQ_FORK_EPOCH ≤ getCurrentEpoch anchorState` from PQ, for an anchor state reached from genesis.
  `source_surplus_or_historical_evidence_with` (`SourceWindowMargin`), the private `justifiedState_or_evidence` (`HonestHeads`) and `honestHeadsCover_of_viableAt` (`HistoricalCoverage`) derive it from their `genesis` and `pre` premises, then derive each duty-slot fact from it; no public statement changes.
  The store is untranslated across the upgrade (r763), so a PQ store's anchor is at or after the fork; a cross-fork store would revisit this derivation.
- **Proofs that break (census at this head).** None: `lake build --wfail EthLib Proofs Exports known-answers` passes.
- **Upstream's cross-fork vote rule (L3b) agrees with this pin at Heze → PQ (r799).** L3b keys a vote by epoch, strictly, across Gloas, and by fork rank on one side of it.
  At the PQ upgrade both rules give the same result: `latest_messages` survive the upgrade under the Gloas slot rule, and after the tick of the upgrade epoch no target before it is accepted.
- **Two mismatches with upstream L3b b3, ethereum/EthLib `pq` 6e24e3ca9 (r806).** Both stay open upstream until its b4 and b5.
  - Votes: b3's `getSupportedNode` reads a vote only at the store's exact fork, and fails with error 60 otherwise.
    The pin keeps `latest_messages` without a fork through the tick of the upgrade epoch, so a Heze vote still counts in `get_weight` after the upgrade.
  - Payloads: b3 reads payloads at the store's fork, and fails with error 59 otherwise.
    So the Heze payload of the first PQ block's parent fails to read on the proposer path, in the gas-limit walk and in the builder exit check.
    The pin reads it through `pre_upgrade_block_states` and the Heze branch of `on_execution_payload_envelope`: the slot-F parent case that this entry leaves untranslated.
- **Checks for the port of L3b.** (a) the key on the Gloas side; (b) `latest_messages` stay readable across Heze → PQ; (c) no target before the upgrade is accepted after the tick; (d) the payload of the slot-F parent stays readable.
- **Fast confirmation across the upgrade: the scope limit still holds.** fork.md at 11946ee99 keeps the text of `b002504af` unchanged: fast confirmation reads the committees of up to two epochs before the current one from the head state, and those before the upgrade are empty, so it should not confirm a block across the upgrade until the justified checkpoint is at or after the upgrade epoch ([fork.md:71–77](https://github.com/ethlabs-org/consensus-specs/blob/11946ee9953806d87d43d321ea09b286bea5178e/specs/_features/pq/fork.md#L71-L77)).
  The store upgrade of 11946ee99 replaces the Heze states of the store, but the upgraded state still holds no committees for the epochs before the upgrade, so the reason for the limit is unchanged.
  EthLib does not enforce the limit, and the fast-confirmation theorems state nothing across the upgrade, so this cut matches the specification.

#### The upgrade carries the consolidation queue

At [c3bc14806](https://github.com/ethlabs-org/consensus-specs/commit/c3bc148065df6c489758438de8de2c1a50321fed) (r808, r822) `upgrade_to_pq` carries `consolidation_balance_to_consume` and `earliest_consolidation_epoch` from the Heze state, as EIP-8530 does, and only the exit queue restarts.
A reset consolidation queue would let a later consolidation's source become withdrawable before an earlier, carried one; the sweep would then withdraw its balance while it waits, and the consolidation would move nothing.

- **Library:** `upgradeToPq` carries both consolidation fields and calls `restartDepartureQueues` to restart only the exit queue.
  The ring mirror at v2 8044f5612 uses the same split.
- **Withdrawn:** the planned PQ guard `fork < .pq →` on `PendingWithdrawOrdered` and the withdraw facts of `PendingConsolidationsOrdered` is not needed. With the queue carried the withdraw order holds across the upgrade, so this property leaves the broken list; `PendingWithdrawOrdered` keeps its statement at every fork.

#### Reference tests for the PQ upgrade

The `pq-reftests` known-answer family runs thirteen of the specification's own tests at c3bc14806 through EthLib's steps (tests/consensus/pq/README.md).
All thirteen count toward the verdict and agree.
The three fork tests cover the extended withdrawal delay for an unregistered slashed validator, the exit restart with the consolidation queue carried, and a queued source that cannot be swept early.

### A long gap is covered only in its source-timely slots

- **Scope of the liveness headline:** `exists_honestBlock_gathersVotesPq` covers gaps of at most `MAX_ATTESTATIONS_ELECTRA` (8) slots, the bound that `ProposalConditions.capacity` states at PQ.
  A longer gap is covered only at block level, by `processBlock_honestBlock_gathersTimely` in `Proofs/HonestBlockAttestationOrder`, and only in its source-timely slots ([#13 r428](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7548493335)).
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
  The timely slots are at most `integer_squareroot(SLOTS_PER_EPOCH)`, 5 on mainnet and 2 on minimal, so with one data per slot their roots fit `MAX_ATTESTATIONS_ELECTRA`.
- **The unordered remainder:** the other `MAX_ATTESTATIONS_ELECTRA − integer_squareroot(SLOTS_PER_EPOCH)` groups go to slots of the later classes in an order the guide leaves open.
  So no bound that holds for every guide-respecting input covers them, and a gap longer than the timely window is only partly covered ([#13 r409](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7545550127)).
- **No hash injectivity:** the collector groups singles by data root, so `computeBlockAttestations_covers_timely_or_collision` concludes the cover or two singles of the input with different data and the same `hash_tree_root`.
  The collision is a disjunct of the conclusion, not an assumption ([#13 r415](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7546013105)).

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

### Activity along a run is lifted to PQ

`active_of_run` (`PlausibleLivenessSteps`) now holds at PQ too, as landed at `d25bbc320` (F1's `ca0067c15`, r369).
- **Before:** it took `early : w.fork < .pq`.
- **After:** it takes `noCrossing : w.fork < .pq ∨ .pq ≤ x.fork` and `records : ∀ pq : .pq ≤ x.fork, RecordsHeld x.state pq`, and its conclusion is unchanged.
  Before PQ it keeps the old proof; from PQ the run stays on its fork, and `RunKept` keeps who attests at the next two epochs.
- **Records are a premise:** honest membership at `x` does not imply them, because stale entrant records can shorten the window of an unrelated holder (GPT aea8, #13/7541475745).
- **Callers:** `exists_counted_quorum` passes the pre-PQ arm only, so its own statement still stops before PQ.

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
- Ruled at r475 ([#13/7551487155](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7551487155)), in the form [#13/7551433038](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7551433038).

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
- **Proof forms (r439, r500, r502):** `applyPendingDeposit_cases` and `applyPendingDeposit_new_cases` widen their third case to an XMSS deposit from PQ and to the registration that may follow; `_of_lt_pq` corollaries keep the old forms. `DepositDroppable` asks from PQ that the deposit is no XMSS deposit.
  `applyPendingDepositPq_prefix_fields`, `_effectiveBalance_lt` and `_effectiveBalance_at` become `applyPendingDeposit_prefix_fields` (from Altair), `applyPendingDeposit_effectiveBalance_lt` and `applyPendingDeposit_effectiveBalance_at`; `applyPendingDepositPq_history` goes for `applyPendingDeposit_history`.
  `processPendingDepositsPq_total` drops `consolidation`, `delay`, `start`, `order`, `reserve` and `rates` (r433): a deposit books no consolidation churn, so the pass is the Electra pass. Removed with the refill: `replaceSmallestAttestingValidator_total`, `applyTopUp_total_of_active`, `applyPendingDepositPq_total_of_bids`, `passPendingDepositsPq_total_of_bids` and their `_of_two` forms.
- **Older entries:** where this file names the losing admission or a top-up booking, it describes the code before b002504af. The statements those entries cut keep their binders until their owners revisit them.
- **Retired with their functions (r475):** `replaceSmallest_follow` and `applyTopUp_follow` in `Proofs/Transition/AttesterRecords` read `replaceSmallestAttestingValidator` and `applyTopUp`, so they are removed with them (b002504af :1840; #13/7552280074, r497).
  In the same file `ActivityStep.of_exitUnseatedEntrants` takes `pq`, and `processRegistryUpdates_follow` reads the registry pass alone, its index and epoch premises now unused (`_indexable`, `_live`; :1852).
- **Removed pre-PQ wrappers (r546, r550):** `activeKept_advanceSlot` and `activeKept_processEpoch` hold at every fork (0a45fc50f), so `activeKept_advanceSlot_of_beforePq` and `activeKept_processEpoch_of_beforePq`, whose `fork < .pq` premises were unused, are removed. `RunKept` and `EffectiveRise` read the all-fork lemmas.
- **Who attests across the epoch (`Proofs/Transition/AttestingKept`, r542, forms [#13/7555178457](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7555178457)):** `processEpoch_attesting` and `processEpoch_attesting_of` keep their statements.
  - `registry_recordAt` splits in two, since the registry stage no longer prunes: `registry_marks` (the pass keeps the records, the slot and each activation epoch) and `seatPass_recordAt` (from the prune state, the seat pass keeps each first record up to the fixed epoch).
  - `processEpoch_recordAt` names the seat pass input `m`. It drops `m.validators = state.validators`, which fails once a deposit appends or the registry pass ejects. In its place, a validator that exits after the epoch is still at its index in `m`, with its activation epoch, and still exits after the epoch. That clause is proved: before `.seats` an exit is assigned only through the exit queue, after the current epoch plus `MAX_SEED_LOOKAHEAD`.
  - `pendingStep_applyPendingDepositPq` becomes `pendingStep_applyPendingDeposit`, and `pendingDeposits_agree` keeps its form with `_far` now unused. `marks_exitUnseatedEntrants` takes `pq`. `EpochStage.Edge.attesterRecords` takes `seats : stage ≠ .seats`.
  - Removed with their functions: `agree_replaceSmallestAttestingValidator`, `agree_applyTopUp` and the private `mem_of_smallest`.
- **Balance sources (`Proofs/DirectSafety/BalanceSources`, r594, form [#13/7558065245](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7558065245)):** `applyPendingDepositPq_cases_balances` is retired with `applyPendingDepositPq`; `pending_deposit_rises` covers the PQ deposit.
  The private `settledKept_applyPendingDepositPq` and `balancesFrame_replaceSmallest` go with it. `pending_deposit_rises_atFork`, `activeNotWithdrawable_processPendingDepositsAtFork` and `activeNotWithdrawable_processRegistryUpdates` keep their statements.
  In `Proofs/DirectSafety/IntervalFunding` the private PQ funding step (`fundingStep_applyPendingDepositPq`, with `PqKeep`, `PqTail` and `applyPendingDepositPq_steps`) is retired too; `funding_pending_funded` and `funding_pending_capacity_atFork` read the one deposit step at every fork, their PQ delay premises now unused (`_positive`, `_withdrawal`).

### Q across the seat pass needs a finalized epoch below FAR

- **Spec:** the D order (b002504af, beacon-chain.md:1776–1781) runs the seat pass after the pending deposits and consolidations, no longer right after the registry pass.
- **Why a premise appears:** before, the registry pass had just given every funded validator an eligibility epoch, so a seat candidate always had one. Now a deposit or a consolidation can fund a validator whose eligibility epoch is still `FAR_FUTURE_EPOCH` before `.seats` runs. A newcomer is a candidate only through `is_refill_candidate` or `is_eligible_for_activation`, and both need its eligibility epoch at most the finalized epoch. With the finalized epoch `FAR_FUTURE_EPOCH`, the seat updates give it an activation epoch, and Q (an activated validator has an eligibility epoch) fails. The kernel control is `review/pq-b002504-seats-q/SeatQControl.lean` (`seats_breaks_q`, `seats_keeps_q_of_finalized`).
- **Statements (r483, [#13/7551698475](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7551698475)):**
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
- Historical, replaced by r623 (see [A late registration writes an eligibility epoch in a block](#a-late-registration-writes-an-eligibility-epoch-in-a-block)): `Kept.eligible` and `Run.eligibility_le_finalized` became `eligibility ≤ finalized ∨ (.pq ≤ fork ∧ PqScheduled v)`.
  `PqScheduled` holds for a replaced signer, whose eligibility marks the handover, and for an entrant scheduled through churn, whose activation is at least its eligibility plus `MAX_SEED_LOOKAHEAD`.
  Control: `eligible_obstruction`: a winning admission at epoch 10 with finalized 0 writes eligibility 11 and activation 15, and the replaced signer gets eligibility 15.
- `CapStep.frozen`: `old exit = new exit ∨ (.pq ≤ h ∧ new exit = PQ_FORK_EPOCH)`, where `h` is the destination fork, for the exit that the upgrade lowers.
  Control: `upgrade_lowers_assigned_exit` (`8fd8e28e0`).
  `CapStep.withdrawal` has no PQ exception (workbench#13 r409).
  A slashed validator with an assigned exit keeps its withdrawable epoch, and a newly slashed one gets the slashings-vector bound, at every fork.
  Both arms once excused an activation of `FAR`, for the reserve exit that unit 3 removed; no PQ step builds that case.
  `CapStep.unqueued` keeps its conjuncts on `PqUnqueuedExit` and on an activation of `FAR`.
  The `withdrawal` and `frozen` proofs no longer need them to propagate an exception; `trans` still composes them to prove `unqueued` itself.
  `CapStep.run` and `Run.validatorCap_mono` keep their statements.
- `SlashedActivated state` states that every slashed validator has an exit and an activation other than `FAR`.
  `Run.newly_slashed_withdrawableEpoch`, `Run.slashed_withdrawableEpoch_mono_epoch` and `Run.slashed_withdrawable_eq` take `start : SlashedActivated x.state ∧ ∀ heze, x.fork < .pq → RegisteredValidatorsEligible x.state heze`.
  Since `CapStep.withdrawal` has no PQ exception, each has a primary form without `start`, on a run from any state (workbench#13 r413).
  They are `Run.newly_slashed_withdrawableEpoch_of_caps`, `Run.slashed_withdrawableEpoch_mono_epoch_of_assigned` and `Run.slashed_withdrawable_eq_of_assigned`.
  The latter two take the premise that the queried validator has an assigned exit.
  The forms with `start` stay as corollaries, so their callers keep their arguments; `start` supplies the exit there.
  `Run.slashedActivated_of` carries `start` along a run, and `Run.slashedActivated` proves `SlashedActivated` from genesis.
  Both need `CapOrder` and a positive `MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, because a slashing assigns an exit only then.
  `upgradeNext_pq_assigned` states that the PQ upgrade keeps the activation of a validator with an assigned exit when the Heze registrations are eligible.
  The arbitrary-state control `booking_unactivates_slashed` (`1eeab4ce7`) books a slashed signer that has no exit; `SlashedActivated` excludes that state.
  [Ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510332545).

- `Kept.eligible` and `Run.eligibility_le_finalized` keep their pre-PQ statement at every fork; see "Activation requires finality again at PQ".
- `CapStep.frozen`: `old exit = new exit ∨ (.pq ≤ f ∧ PqUnqueuedExit config new)`.
  `CapStep.withdrawal.1` concludes `w.withdrawableEpoch = v.withdrawableEpoch ∨ (.pq ≤ h ∧ w.activationEpoch = FAR)` for slashed validators with an assigned exit, since the upgrade keeps a slashed validator's withdrawable epoch.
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
  The pre-key charge conjunct of `CapStep.registry` takes `f < .pq`.
  `UnassignedEligibleBalance` is forced, by `registry_exits_unseated` and `refund_breaks_unassignedEligibleBalance` (`review/pq-validator-caps/UnseatedRefundControl.lean`).
  There the registry stage exits an unseated entrant with no activation, and at its withdrawable epoch the sweep withdraws its whole balance.
  The old controls of the other three cuts ran `moveToActiveValidator`, which unit 3 removed.
  `moveToAttestingSet` writes an activation only when it is `FAR`.
  So the pre-key charge conjunct, `AssignedPartials` and `ScheduledFree` are not known to be forced on the current mechanism (workbench#13/7545323330, reasoned and not kernel-checked).

  Controls: `booking_unassigns_partial`, `booking_unassigns_underfunded` (both with a `FAR` consolidation cursor) and `booking_schedules_underfunded` (an ordinary cursor).
- `preKeyCharge` also takes `f < .pq`: a booking at a `FAR` cursor takes the charge from 32 to 64 ETH (`BookingControl.lean`).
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
  `hysteresis_of_advanceSlot`, `_of_processSlots`, `_of_run_slot` and `_of_crossing_slot` take `fork < .pq`.
  `updateHysteresisAt_of_advanceSlot` and `_of_processSlots` also take `fork < .pq`, as the next section explains.
- Branch `work/caspar/pq-effective-kept` `57500f4da`; independent GPT review pending.

  `updateHysteresisAt_of_advanceSlot` and `_of_processSlots` take `fork < .pq` ("The pending consolidations raise only reserve effective balances"); the run and crossing forms `_of_run_slot` and `_of_crossing_slot` keep `fork < .pq` legacy conclusions, and their `UpdateHysteresisAt` corollaries are being added.
- Branch `work/caspar/pq-effective-kept` `12b5d3516`; [GPT review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510769850).

### A PQ re-switch raises the cap without a recorded conversion

**Closed by spec d1489dc92 / 51e7fd76f (r963, r990, r995; cross-family review pending, aea8).** A request from a compounding validator now leaves the state unchanged, and a switch only turns `0x01` credentials compounding, a recorded conversion.
The `y.fork < .pq` guard of `Run.balanceCorrections_of_same_epoch` is lifted: both cap conclusions hold at every fork.
For that, `BlockLedger.Ledger.kept` also keeps the cap off the converted validators: `withdrawalMaxEffectiveBalance preset fork later = withdrawalMaxEffectiveBalance preset fork validator`, next to the compounding test (a strengthening of a public structure, r995).
This reverses r896, whose PQ arm of `ledger_processConsolidationRequest` let a compounding validator raise its cap with `conv = ∅`; the mirror removed that arm.
Readers adapted proof-only: `BlockCredits`, `EffectiveFall`, `ExitCharges`, `EffectiveRise` and `QuorumDriftBound`.
The counterexample below describes the earlier rule at `b002504af`.

`Run.balanceCorrections_of_same_epoch` states two conclusions on the cap `withdrawalMaxEffectiveBalance`.
The first says a validator whose cap changed was converted, so its balance ends within `MIN_ACTIVATION_BALANCE` above its later credits.
The second says the cap stays off the debited validators.
Before r995 both took `y.fork < .pq`; now every conclusion keeps every fork.

The property lost at PQ: a switch of a compounding validator raises its cap, and the ledger records no conversion.
`switchToCompoundingValidator` takes its PQ arm and stores `MAX_EFFECTIVE_BALANCE_PQ` in credential bytes 1 and 2.
`ledger_processConsolidationRequest` records that arm with `conv = ∅`, because the compounding bit stays.
The 9762 reviewer checked a counterexample in the kernel (#13/7561146429).
A `processConsolidationRequest` self-request in a minimal PQ state moves the cap from 2048 to 8192 ETH.
The compounding bit stays true, the balance stays 2048 ETH, and the ledger has `conv = ∅`.
So neither equal caps nor equal credentials holds off the converted validators from PQ.

The two readers are pre-PQ; with the guard lifted they no longer pass `early` (`QuorumDriftBound`) or `earlyF` (`EffectiveRise`).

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
So `RegisteredValidatorsEligible` (registered implies unexited, with execution credentials) is carried only before PQ: `Run.registeredEligible` and its step lemmas take `fork < .pq`.
These include `advanceSlot_registeredEligible`, whose epoch runs the registry stage of the `processRegistryUpdates_registeredEligible` counterexample, and `upgradeNext_registeredEligible`, which has no premise on the state before the upgrade.
From PQ, `exitUnseatedEntrants` also exits registered entrants that win no seat, and keeps their registrations.
`ChainHolds` and `RunHolds` gain the field `registrations : ∀ heze, fork < .pq → RegisteredValidatorsEligible state heze`, which the Heze to PQ upgrade reads.
`registryLifecycle_processParentExecutionPayload_atFork` keeps the registry lifecycle at every fork: a PQ voluntary exit request only runs `initiateValidatorExit`, which leaves an assigned exit unchanged; the old name keeps `fork < .pq`.
At PQ, a pending deposit with an XMSS key creates a validator without a BLS signature check.
So `DepositsWitnessed.keys` concludes a valid BLS deposit signature or, at PQ, an XMSS key.
`Run.depositsWitnessed_of_before` recovers the old keys clause before PQ; its `.queued` clause comes from `Run.depositsWitnessed` itself.
The invalid-BLS successful-insertion kernel control that [#2/7507948904](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507948904) requires is `review/pq-unit3-f-controls/XmssDepositControl.lean` on `work/caspar/pq-unit3-f-controls` at `d5e3e857a`, by T-bdd057f0 ([#13/7544242085](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544242085)); 9762 accepted it ([#13/7544275844](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544275844)).

Control: the fresh XMSS append with all-rejecting checks in `09c14861a` (`Control.lean`), at operation level.
Both changes need operation-level controls before they land.
`PinDrift.Internal.charge_activated` takes `y.fork < .pq`, because from PQ `exitUnseatedEntrants` (`EpochUpdates.lean:173–182`) moves an existing validator from exit `FAR` to a finite exit while its activation is still `FAR`.
An unregistered pending validator can likewise get a finite exit at the upgrade.
A validator created already exited by the losing admission does not break it, since it has no input lookup for `site`; its readers end before Gloas.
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

`Run.windowAssignments_le_initial_add_new` holds at every fork.
Its right side counts the initially active validators with the new `activePositionCount`: the registry positions whose validator is active in the current epoch.
From PQ, `activeCount` reads only the attesting set and leaves out the reserves.
The earlier form took `fork < .pq` on the start of the run; it was true, only narrower.
Dropping `fork < .pq` while keeping `activeCount` would make the bound false: in the kernel-checked control `WindowPqControl` (branch `work/caspar/pq-unit3-window-assignments-control`, 401532a34, a constructed state and not a run from genesis), two reserves at epoch 10 with no attester record are window assignments on the empty run, while the old right side is 0 and the new one is 2.
Before PQ the two counts agree by `activeCount_eq_activePositionCount`, so the only reader, `Ceiling.windowAssignments_le_budget`, keeps its statement.

### Departure queues with the seat bookings at PQ

`Run.departureCallTraces_seats` traces both departure queues of a run from Electra at every fork, across the PQ upgrade (ring 940d380f8, r921).
It is an addition: `Run.departureCallTraces_ofStepRates` keeps `y.fork < .pq` and its statement.

- **Seat bookings:** From PQ, `moveToAttestingSet` books each new seat in the consolidation queue.
  A handover ends the replaced holder's first attester record at that booking's epoch.
  `Run.handoverCharges` reads each handover from the states, as `Run.departureCharges` reads an exit.
  Each handover is matched to its booking, which is at least the holder's effective balance.
  The booking is at most the larger of the entrant's effective balance at a step input and its cap.
- **Unqueued exits:** A departure is matched to a call, or its exit is at most the current epoch at the end.
  The upgrade, the unseated entrants and the created-exited deposits write such exits.
- **Records premise:** Each step from PQ takes `RecordsWellFormed` at its input.
  The trace reads its `unique` and `activated` fields; `Run.handover_charge_of_finite` reads only `unique`.
  The reasons below come from reading the code of the prune and of `replaceAttestingValidator`, not from a built state.
  They motivate the record conditions; they do not show that each field of the bundle is needed.
  - The prune alone cannot uncover a finite exit behind a first record with exit `FAR_FUTURE_EPOCH`.
    It drops such a record only when the validator itself has exited, and then it drops every record of that validator.
  - Without unique records, the prune can drop an expired finite first record and uncover a different finite exit.
    It can also uncover an active record, which then counts toward the churn that the bookings read.
  - A replacement reads the entrant's first record after the booking appends one.
    Without `activated`, an entrant could already hold a record, and the replaced exit would not be the booked epoch.
  - **Discharge:** On a run from genesis, `Run.recordsWellFormed` gives the premise at each PQ step input.
    It also needs that input's `earliestConsolidationEpoch ≠ FAR_FUTURE_EPOCH`, a condition on the caller, not on the trace.
- **Endpoint records:** `Run.handover_charge_of_finite` charges a handover for each finite first-record exit at a PQ endpoint of a run from before PQ.
- **Exit queue, broken by the spec:** the PQ upgrade restarts the exit queue at `compute_activation_exit_epoch` of the upgrade epoch with the exit churn of the PQ state (`upgradeToPq_departureQueues`), so no single exit trace spans it.
  The private `upgradeToPq_queues`, which carried the exit queue through the upgrade, is retired.
  A run that stays on one side of the upgrade has one exit trace from `x` to `y`.
  A run that crosses it names the Heze state `pre` that one of its slots upgrades to the PQ state `post` (`Run.PqUpgrade`, through the slot's `UpgradeLinks`).
  The exit calls before the upgrade, those of the crossing slot included, trace the exit queue from `x` to `pre`.
  The calls after it trace the restarted queue from `post` to `y`.
  The crossing slot books no seat: it starts before PQ, so it charges no handover.
- **Consolidation queue:** one trace from `x` to `y`, which now ends at the queue fields of `y`.
  The merge writes neither queue field (`mergeConsolidationRegistrations_shape`), and the upgrade carries the merged ones.
- **Main keeps the seats:** the ring retired the seat bookings, the `RecordsWellFormed` premise, `caps`, SeatEpoch and SeatRecords (120a47b9b, cb7ff52e4), since it has no seats.
  The main line still has them, so they stay, and the PQ epoch case still comes from SeatEpoch.
- **Callers:** `Run.exitReserveWithin_le` (ExitReserveBound) reads the exit trace; its window can cross PQ, so it reads both exit traces.

### Assigned exits do not rise across the merge, given the registrations

`Run.exitsFall` (Apriori/Ownership) says that along a run no assigned exit rises or becomes unassigned, at every fork.
The PQ merge breaks it from an arbitrary start: `mergeConsolidationEntry` sets a merged source's exit to the upgrade epoch whatever it was, so a source that had already exited at an earlier epoch gets a later exit (r942).
With `RegisteredValidatorsEligible` at the Heze state, every registered validator, and so every merged source, has no exit, and an unassigned exit may become assigned.

- **Statements:** `Run.exitsFall`, `Stop.selected_prefix_exit_gt` and `prefix_exit_gt_of_endpoint` take `registered`, the registrations of the run's start when the run reaches PQ, in the shape of `CapStep.run` (form workbench#14 7580405993).
- **Discharge:** on a run from genesis `Run.registeredEligible` gives `registered`; a run that ends before PQ needs none.
- **Inside:** a chain step carries the registrations to its Heze state (`ChainStep.registeredEligible`), and the private `upgradeNext_exitsFall` reads them through `mergeCap_merge`.

### Apriori first drop across the merge (OPEN PQ coverage gap, owner lane D)

Ported from lane D's ring entry (e18904687, r945); cross-family review pending (r890).

- **False as stated at PQ:** `Contracts.FirstDrop.step_decrease_of_regime` (`early : n.fork < .pq`): the merge at the PQ upgrade moves effective balances, so `effectiveAt_upgradeToPq_of_ok` was false and is removed.
  A merged source's effective balance drops to 0 at the upgrade, so the upgrade is a drop site that the first-drop argument does not cover.
  The PQ first-drop argument is open, owner lane D.
- **Not a cut:** `retained_local_replay` and the private `Stop.selected_local_replay` take the Heze-window eligibility `∀ heze, m.fork < .pq → RegisteredValidatorsEligible` inside their run quantifier, for `Run.exitsFall` above.
  It is vacuous from PQ and discharged on runs by `Run.registeredEligible`.
- **Not a cut:** `Contracts.Ledger.initial_active_exit_cutoff` and `Stop.inactive_charge_cutoff` take the same Heze-window premise, as `registered : ∀ heze : .hegota ≤ x.fork, x.fork < .pq → RegisteredValidatorsEligible x.state heze` (r950, lane D's d516eca91), for `Run.registryLifecycleTo`.
  Without it the merge at the PQ upgrade would raise an already-exited source's exit to the upgrade epoch (r942).
  `NewCohortCuts.exists` takes it too, for its two reads; runs discharge it with `Run.registeredEligible genesis`.
- **False as stated at PQ:** `Assembly.upgradeBalanceReplay_electra_nil` takes `ok : processUpgrades … = .ok v` and `beforePq : v.fork < .pq`: from Heze the upgrade replay records the merge crossing.
- Every reader is on the pre-Gloas Apriori branch and discharges `early` from `_ < .glamsterdam`, so no result is lost today.

`Run.windowAssignments_le_initial_add_new` needs the run's first state to be before PQ, or counts the initial keys by ordinary epoch activity at every fork; its end fork is not restricted.
A replaced signer with activation 3, eligibility 5 and exit `FAR` is assigned in the window at epoch 10 but not counted by the fork-aware `activeCount` of a PQ first state, so the bound would need 1 ≤ 0.
The independent GPT review rejected the cut on the end fork, since only the first state matters ([review](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7510672163)).

### Epoch totality at PQ

`processEpoch_total_of_electra` takes `fork < .pq`; at PQ its premises leave no room for the deposit cursor.
`processEpoch_total_of_pq` covers PQ with the same success conclusion.
Its remaining PQ premises are `holds` (the attester records are unique and follow activation), `ptcUnique` (unique records in the state the payload committees read), `raiseRoom` (the frozen raise of a target fits below `2^63`), `reserveQuotient` (the reserve rewards divide by a positive quotient) and `seatsReady` (`SeatsReady`: at the state after the pending consolidations, the effective balances fit and the consolidation cursor has room for the seat bookings; the deposits book no consolidation churn).
Before PQ it needs no reserve charge; the old exit-cursor bound does not bound the consolidation cursor that PQ books.
9762 notes that `ptcUnique` can be derived from `holds` along the successful epoch prefix ([#13/7544117183](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544117183)); that is a recorded follow-up, not yet compiled.
`processPendingDepositsPq_total` reads actual bids: its `room` premise becomes `rates`, and `funded` becomes `< 2^63`, with the conclusion unchanged ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508714652)).

`processEpoch_total_of_pq` covers PQ with lane B's reserve-reward premises and the cursor headroom; the narrowing lands with it.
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

### PotentialPqDeposits retires with `applyPendingDepositPq`

The module `Totality.PotentialPqDeposits` and its two public theorems, `applyPendingDepositPq_potential` and `supplyPotential_processPendingDepositsPq`, are retired with `applyPendingDepositPq` (r642, r652).
From b002504af the deposit pass applies the one `applyPendingDeposit` at every fork.
The replacement is the fork-generic `sharedPotential_processPendingDeposits` in `Totality.PotentialEpochSteps`, which its only reader, `sharedPotential_edge`, now reads at every fork.
The `.seats` arm of `sharedPotential_edge` is proof-only: bookings write records and activation epochs, and unseated entrants exit from no exit.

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
From cursor-a, `processEpoch_consolidation_charged` reads `RecordsKept` at the state before the epoch, so `EpochCharged` and `EpochCharged.of_bound` take `(∀ pq, RecordsKept s pq) →` per state ([#13 r318](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7535494228)).
`RecordsKept` holds on every reached state but not on every state, so a premise for all states would make the law vacuous.
`Run.runCharged`, `Run.earliestConsolidationEpoch_ne_far`, `Run.horizon` and `Run.horizon_ne_far` take `Invariant` at the anchor and read the records along the run.
`Run.split_ne_far` reads the invariant from genesis, so its statement is unchanged; `NearExitKept.transport_of_pqRun` takes `Invariant` at its PQ anchor.

`RunConditions.loadRoom` bounds the committee load with `max PTC_SIZE PTC_SIZE_PQ`, so it covers the PQ committee size; mainnet and minimal are unchanged, checked by `decide` ([ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7508087068); 9762 ACCEPT, [#13/7546585822](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7546585822)).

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

**Run totality through the PQ upgrade, under the liveness the specification requires.** `RunConditions` no longer takes `beforePq`; it takes `ptcPq : PTC_SIZE_PQ ≤ PTC_SIZE` and `pqDelayRoom : lastEpoch + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY < 2^64`.
On mainnet `ptcPq` is 128 ≤ 512, and `pqDelayRoom` holds for a last epoch up to `2^40 + 2.25e6`, with a delay of 16,384 epochs.
`upgradeToPq_exists_ok` proves the Heze to PQ upgrade from its conditions, which `PqUpgradeTotal` collects (`PqUpgradeTotal.upgradeToPq_ok`).
`UpgradeReady` has no PQ conditions; `upgradeNext_exists_ok` takes `pqOk`, that the upgrade to PQ succeeds at a Heze state, in place of `delayRoom` (r885, r888).
`pqOk` is open on that statement; r741's upgrade obligations are its route, and `PqUpgradeTotal` is a sufficient one. Cross-family review accepted the statements of r888, r898 and r899 (r910, 9762).
On a run, `upgradeToPq_exists_ok_of_run` discharges it at each due Heze state (r898).
The balances match, the registry is within `2^40`, `2 * balanceSum < 2^64` follows from the supply bound and `supplyRoom`, and the epoch rooms, the PQ payload committee bound and the delay room are fields of `RunConditions`.
The effective balances are within `MAX_EFFECTIVE_BALANCE_PQ` by the cap law, and the restart of the departure queues needs `RunConditions.pqTotalRoom`: `MAX_ACTIVE_VALIDATORS · MAX_EFFECTIVE_BALANCE_PQ < 2^64`, 2^14 records of 8,192 ETH on mainnet.
The one open condition is the merged draws, the Heze arm of `UpgradeDrawsEnd`.
The upgrade fails on a state with no validator PQ registration (controls `upgradeToPq_fails_unregistered` and `upgradeNext_fails_unregistered`, arbitrary state, on `work/caspar/pq-unit3-upgrade-ready-control` at `721c237ac`).
The Heze arms of `UpgradeDraws` and `UpgradeDrawsEnd` take the draws of the lookahead on the merged, upgraded registry, which `upgradeToPq_exists_ok` reads; `PqUpgradeReady` and the draws on the registry before the merge no longer appear there (r885, r898).
The clause below is the condition the specification states, kept as the definition `PqUpgradeReady`.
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

`reserveFree` stays a real premise from PQ, and a run past the upgrade reads it at each PQ epoch.
So the PQ part of each chain theorem is vacuous whenever the reserve earns.
Group 1's reserve-allowance row ([r347 item 4](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541104321)) removes it.
[Ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7507072996).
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
- **Review:** 9762 ACCEPT of all ten guards, since PQ removes the fields (beacon-chain.md:220–222 at `71f90794f`); ACCEPT-WITH-CHANGE of the wording, applied here ([#13/7546585822](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7546585822)).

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

## Every attester is registered, by index only

- **Declarations:** new, in `Proofs/Transition/AttestersRegistered`.
  - `AttestersRegistered s`: from PQ, `isRegisteredValidator s pq r.validatorIndex` holds for every attester record `r`.
  - `Run.attestersRegistered`: every state of a run from genesis has it, with no premise.
  - Step laws for the upgrade, an epoch, a slot and a block, and `processSeatUpdates_registered`.
  - `registrationsAppend_stage` becomes public. No existing statement changes.
- **Index membership, not a usable key:** `isRegisteredValidator` says only that some validator registration names the index. It does not say that the registration holds an XMSS key.
  - Until the upgrade runs `merge_consolidation_registrations` (the r607 translation gap), a validator whose only registration is a consolidation entry counts as registered. The upgrade can seat it, and its "key" is the consolidation data.
  - A reader that needs a key reads it through `RegistrationsAppend.xmssPubkey_eq`, which keeps whatever entry the index had; that entry need not be a key.
- **Reader:** group 1's `Execution.exists_sent_of_votesBelow` takes it as a premise (r632, option (a2)).
- **Review:** aea8 accepted it at 16d69b785 (r630).

## A validator's registration request keeps distinct keys only with distinct owners

- **Declaration:** `processValidatorPqRegistrationRequest_keys_nodup` in `Proofs/Transition/PqRegistrations`.
- **Before:** it took only that the registered keys are distinct.
- **After:** it also takes `indices`: the validator indices of the registrations are distinct.
  Its one reader, `processParentPqRegistrations_distinct`, has that premise from `PqRegistrationsDistinct`, and its statement does not change.
- **Reason:** spec 43baf66f3 (upstream #5956), heze/beacon-chain.md:630–641: the key check skips the entries of the requesting validator, which then overwrites its first entry.
  With two entries of one owner, `[(7, K1), (7, K2)]`, the request of validator 7 with `K2` leaves `[(7, K2), (7, K2)]` (T-ad0a20d1, #13/7548452404, checked by kernel reduction on a copy of the list logic).
- The builder request still compares the data against every builder entry, its own included (heze/beacon-chain.md:677–680), so the builder lemmas do not change.

## The PQ upgrade carries the bid's blob commitments by `cast`

- `upgradeToPq_builderFields` (`Proofs/Transition/UpgradePq`) now states the commitments as `(pre.latestExecutionPayloadBid _).blobKzgCommitments.cast .pq`, not `carryList`, since [43baf66f3](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md#executionpayloadbid) (upstream #5642) gives them a limit at every fork; same elements, form [#13/7549309424](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7549309424).

## A PQ switch request only accepts 0x01 credentials

Spec 51e7fd76f restores the Electra check and switch (r963).
`SwitchAccepted` and `consolidationRequest_cases` keep their shapes.
An already compounding validator now fails the check and keeps its stored cap.
An accepted switch sets the prefix to `0x02` and queues balance above the activation balance.

`switchToCompoundingValidator_steps` and `switchToCompoundingValidator_eq_result` drop the path premise.
Use `_steps` in place of `switchToCompoundingValidator_cases`, which is removed.
`switchToCompoundingValidator_run_or_credentials` proves its run disjunct for existing readers.
`switchToCompoundingValidator_compounding` keeps its statement.

`ValidatorStep` uses the first switch for the cap proof (r965).
The upgrade merge still uses `withdrawalMaxEffectiveBalance_setMax_pq`.

## CUT: run totality covers the epoch rewards only before PQ

**What is cut.** The run and chain totality theorems no longer show that an epoch transition at PQ succeeds.
- `processEpoch_exists_ok_of_run` (`Totality/RunStep`) takes `early : fork < .pq`, and its PQ arm is gone.
- `ChainHolds.advanceSlotAcross_exists_ok` and `RunHolds.advanceSlotAcross_exists_ok` take `early : … → forked.fork < .pq` at an epoch boundary.
- The theorems of `Totality/Run` and `Totality/ChainRun` that take `ReserveFree` also take `EpochsBeforePq` (`Totality/ChainHolds`): each epoch the advance ends is before PQ.
- `RunConditions.fit`, `horizon` and `half` hold for each fork `f < .pq`, at `capMaxAt preset f`.
- So `runConditions_mainnet` closes at the same figures as before the pin (2^57 Gwei, scores up to 2^23, 2.25 · 10^6 epochs), but only for runs whose epochs end before PQ.
- `processEpoch_total_of_pq` and `processEpoch_total_of_pq_records` (`Totality/EpochElectra`) keep their statements; no run theorem reads them now.

**Why.** From [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance) the largest effective balance is 8192 ETH.
At that cap and a 2^57 Gwei budget, the bound on a flag's numerator passes 2^64 unless the participating stake is near the total.
- `sumMarked_participating_le` and `participating_le_baseTotal_add_exitingStake` prove participating ≤ total + `exitingStake`, exactly and with no premise.
- That closes the fit only with `exitingStake ≤ 2 · 10^16` Gwei (about 21M ETH), and no proved law gives it (#13/7551883696):
  - by seat count alone, the bound is 2^14 attesters × 8192 ETH, 6.4 times too large;
  - the model has no floor on the curve total;
  - the exit queue bounds the effective balance booked per exit epoch, but not the effective balance at the exit.
- F2's counterexample (#13/7551773665): a consolidation into a validator that is already exiting raises its effective balance after its exit is booked, from 32 ETH to 2048 ETH, and to 8192 ETH at PQ.
  9762 confirmed it on mainline (r489), and F2's kernel control checks it on the standard axioms: `review/pq-unit3-receiver/TargetExitControl.lean` on `work/fradamt/pq-unit3-target-exit-control` at 1bd753116.
  Rewards also accrue over the exit-queue delay, which no constant bounds.

**What closes it.** A proved bound `exitingStake ≤ 2 · 10^16` Gwei at each PQ epoch boundary of a run.
- `flagNumerator_mainnet_pq` (`Totality/Rewards`) is ready: from that bound it shows the numerator fits at 8192 ETH and 2^57 Gwei.
- The bound needs F2's open law `R` (the rise of an exiting validator's effective balance after its exit is booked), a floor on the effective balance an exit is booked at, or a floor on the curve total.
- With it, the fit at PQ becomes a decided preset fact, `RunConditions.fit` covers every fork, and `early` and `EpochsBeforePq` drop.
- Until then `R` is an open law, not a premise. Ruled at r486 and r488.
- Restoring the PQ arm also needs RunStep to discharge `seatsReady` (r544, r548), which reads the state after the consolidations, mid-epoch:
  - (a) a stage lemma: across `stagesBefore .seats`, `effectiveBalanceSum` rises at most by the pending deposits and the balances of the epoch start, since a new validator's effective balance is at most its deposit and the frozen raise at most the moved stake;
  - (b) `RunConditions.tripled` widened from `3 · (EFFECTIVE_BALANCE_INCREMENT + budget) < 2^64` to `3 · (EFFECTIVE_BALANCE_INCREMENT + 3 · budget) < 2^64`, which `decide` still closes on mainnet.
  Until then RunStep discharges `seatsReady` by `early` ([#13/7555404159](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7555404159)).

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

- From PQ, an EIP-7251 switch request on compounding credentials sets the stored cap to `MAX_EFFECTIVE_BALANCE_PQ` ([pq/beacon-chain.md:1678–1683](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#L1678-L1683)).
- A cap stored in Heze takes effect at the upgrade.
- Neither queues the balance above the old cap, unlike Electra's switch (`queue_excess_active_balance`, [electra/beacon-chain.md:899–913](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/electra/beacon-chain.md#L899-L913)).
- That balance becomes effective through the hysteresis updates without passing the churn again.
- The pq-cl author chose this; it is not a defect ([r507](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7552821343)).
- The funding proofs charge it with `capRiseExcess` (r479), and the Apriori reserved replay is cut for the PQ switch (r485).
- Control: `SwitchRaiseControl.lean` (a9c92b69b).

## The consolidation charges book up to the PQ stored cap

- From PQ a compounding validator's cap reaches `MAX_EFFECTIVE_BALANCE_PQ` (8192 ETH), so a seat, deposit or request booking can be up to it ([b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance), spec commit 8a8cf639f).
- `processEpoch_consolidationCursor_envelope` and `consolidationEnvelope_le_epochConsolidationCharge` (`Totality/EpochExits`) charge each booking at `bidCapAt preset fork`, in place of `bidCap preset`; before PQ the two agree.
- `epochConsolidationChargeAt`, `epochConsolidationChargeCapped` and `requestChargeCapped` (`ConsolidationMono`) have no fork, so they charge at `bidCapAt preset .pq`, the largest bid at any fork.
- On mainnet a booking then charges 256 epochs, not 64.
  `blockChargeCapped_mainnet` is 512, not 128, and `epochConsolidationChargeCapped_mainnet` is 4,198,400, not 1,049,600.
  `epochConsolidationChargeAt` at a budget of 2^57 Gwei is 8,701,999, still below `exitStep` 148,309,493, so `consolidationFits_mainnet` keeps its statement.
- Control (a) on `work/caspar/pq-b002-cap-controls` at 81f8fc855 ([#13/7550501933](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7550501933)) raises a seated validator to 8192 ETH, which refutes the old 2048 ETH bound at PQ.
- Ruled at r444 ([#13/7549927172](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7549927172)).

## Honest aggregates fit the attestation bits at every fork

- **Type limit, every fork:** `maxAttesters preset fork` (`Containers/Attestation.lean:41–44`) is `MAX_VALIDATORS_PER_COMMITTEE` before Electra ([phase0/beacon-chain.md:204–210](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/phase0/beacon-chain.md#L204-L210)) and `MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT` from Electra ([electra/beacon-chain.md:147–153](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/electra/beacon-chain.md#L147-L153)); [43baf66f3](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md#attestation) (upstream #5642) keeps that limit from Gloas too, so the constructors check the fit at every fork.
- **Helper scope:** the honest aggregation helpers build BLS aggregates and take `beforePq`, which excludes PQ.
- `exists_constructAggregateOfSingleAttestations_eq_error_iff` and `aggregateAttestation_internal_iff_faults_of_electra` name the fault `maxAttesters preset fork < committee.size` without the old `fork < .glamsterdam` guard.
- `honestAttestation_exists_ok` takes `fits` without that guard.
- `honestSlotAggregate_exists_ok` takes `fits` over the committees with an honest member only, since only they contribute bits ([gloas/beacon-chain.md:193–199](https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/beacon-chain.md#L193-L199)).
  `honestSlotAggregate_exists_ok_of_slot_fits` keeps the all-slot sum as a sufficient premise.
- Forms: [#13/7549768393](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7549768393) (r442); `honestSlotAggregate_exists_ok` reworked per 8a4e at r453.
- Readers: `LivenessBlock` uses the all-slot corollary, which it already proves.

## The honest block collector needs each group's committees to fit

- `computeBlockAttestations_ok` takes `committeesFit`: for each group `(key, data, members)` of a successful collector loop, the sizes of the committees at `sortedSet (members.map (·.committeeIndex))` sum to at most `maxAttesters preset .pq`.
- Reason: upstream #5642 gives `aggregation_bits` its limit at every fork, so the emission of a group fails when its committees exceed it (`HonestProposer.lean:353–368`); the premise is that check, on the groups the loop actually forms.
- Form: 8a4e rejected an all-slot premise (r515) and a premise over any eligible same-data singles (r523), since the signature cap can stop the loop early.
- `collected_group_members` gives the eligible same-data members of such a group, so a stronger bound over all such members implies the premise.
- Readers: `LivenessBlock` proves the bound for any eligible same-data members, from the voters' seats (`seatOf`), `ProposalConditions.committeeSizes` and the count of committees, and applies it through `collected_group_members`; it has no new premise.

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
- **Reason:** [ruling](https://github.com/ethlabs-org/workbench/issues/2#issuecomment-7514734492); the departures bound of lane E reads the same total.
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
- **Temporary:** `reserveFree : .pq ≤ fork → preset.reserveIssuanceAt config state = 0` is false whenever the reserve earns.
  It stands in for the reserve charge of the run, and goes when lane B's run charge lands.
- **Callers:** `ChainHolds:1109` passes the same `reserveFree` and `consolidationRoom` as at `:825`, and the quotients of its configuration.
- **Checks:** `lake build --wfail` of `RunStep` passes on the unit-2 base with its real imports.

## The upward band of hysteresis fails at PQ, and a per-validator band replaces it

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
  At each later state its effective balance is unchanged, and its balance is at most the effective balance, plus `upwardBand`, plus `creditBound budget leavers` for each block it proposes, plus `whistleblowerShare` of the last state.
- **Premises at each block step of the run (`run.Contains`):** the base reward total `T'` at the state before the block reads and lies between one increment and `budget`.
  The increments of the validators whose flags the block changes, times the increment, are at most `2 T' + leavers` (`processBlock_balance_le_creditBound`, `Totality/ReservePotentialSteps`).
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
### Removed with the old deposit executables
`moveToActiveValidator_onto_far` is removed with `PqDeposits.moveToActiveValidator`; nothing read it.
`churnQueue_onto_far` still shows that a booking from 2^64 − 2 lands on `FAR` ([ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529096601); GPT review a5f9).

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
- **Stored cap from PQ (r630):** `CapStep.stored` says that from PQ a step lowers no existing validator's cap, `withdrawalMaxEffectiveBalance`, and not only its bound `capBoundAt`.
  Each write of one validator already keeps its cap (`CapStep.setValidatorAt`).
  From PQ only `switch_to_compounding_validator` writes bytes 1 and 2: it stores `MAX_EFFECTIVE_BALANCE_PQ` for 0x02 credentials, and for 0x01 credentials it changes byte 0, which leaves a cap of at least `MIN_ACTIVATION_BALANCE`.
  `Run.withdrawalMax_mono_of_pq` lifts it to a run that starts at PQ or later.
  For such a run, `Run.capAt_balancePath_of_pq_start` and `Run.effectiveAt_ge_of_balanceFloor_of_pq_start` give back the old floor with its starting-cap premise.
  Across the upgrade the cap can fall, so a run that crosses it keeps only the path-min form.
  Before PQ a compounding validator's cap is 2048 ETH, whatever bytes 1 and 2 hold.
  The upgrade keeps the credentials (`computeValidators_kept`; `_features/pq/fork.md`:188–197 rewrites only consolidation targets above 2048 ETH), and from PQ the cap reads those bytes.
  Control: `review/pq-unit3-receiver/CrossingFloorControl.lean` on `work/fradamt/pq-unit3-target-exit-control` at 2ec65505f, where `heze_cap` gives 2048 ETH and `pq_lowers` gives 64 ETH in the constructed PQ state with the computed registry and seat.
  Its states are constructed, not a run from genesis; it does not show that `upgradeToPq` succeeds or exhibit a crossing run.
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
  This cut is broader than forced and is being widened (r410 item 1; aea8 REJECT as forced, #13/7545588985): `upgrade_lowers_assigned_exit` breaks a registry equality the proof reads, not the replay conclusion, and a PQ to PQ `processUpgrades` is the identity.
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
  The queue A→X, X→C, X→C, with X active, in the reserve and withdrawable in the next epoch, debits 22 ETH against 12 ETH consumed (#13/7530798059).

### Readers of the epoch replay take the premise (ruling A′, #13/7533995620)

- **Declarations:** in `Proofs/DirectSafety/IntervalFunding`, `FundingEpoch` and `FundingSlot`:
  - `epochBalanceReplay_eventsBounded` takes `settled : .pq ≤ fork → 0 < MIN_VALIDATOR_WITHDRAWABILITY_DELAY ∧ ActiveNotWithdrawable s`;
  - `funding_epoch` takes `settled : .pq ≤ fork → ActiveNotWithdrawable s`, and its delay of at least 2 gives the positive delay;
  - `funding_slot` takes `settled : .pq ≤ x.fork → ActiveNotWithdrawable x.state`;
  - `Run.balanceEvents_bounded_any_fork` takes `pqConfig : .pq ≤ y.fork → UpgradeDelayFits ∧ 0 < MIN_VALIDATOR_WITHDRAWABILITY_DELAY ∧ 2 ≤ SLOTS_PER_EPOCH`, and discharges the premise from the run.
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
  `Internal.inactive_from_exit`, `Internal.inactive_of_exited` and `Internal.exited_not_proposer` read `Run.registryLifecycleTo`, which never raises an assigned exit, even across PQ.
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
  The multi-branch theorems retain `agree`; chain runs carry no Store collision evidence (workbench#13/7529897782).
  It is a root-binding hypothesis over paths, recorded for history only (r415 item 3, #13/7546181580).
  The three path-based theorems that take it, `SlackStepHypotheses.of_justifyingSet`, `slackJustifiedCheckpoints_justifyingSet_of_chainSteps` and `slackFinalized_justifyingSet_of_chainSteps`, stay public and say in their docstrings that the run-indexed `_on` forms supersede them.
- **Crossing excluded: one chain across the upgrade breaks `agree`** (workbench#13/7530077835).
  The step at the end of the last Heze epoch reads every validator active then.
  The first PQ step reads the same epoch as its previous epoch, through the attester records, which `computeAttesterRecords` makes only for the selected registered validators.
  So the two reads differ when a validator active at that epoch is not selected.
  This was reasoned from the definitions and is not kernel-checked.
  So the single-chain corollary excludes the crossing (workbench#13/7541380097).
- **Single-chain corollary: `JustifyingSetsAgreeOn.of_noCrossing`.** `JustifyingSetsAgreeOn block tail` is `agree` restricted to the justifying steps of one run `tail`, through `JustifyingAtOn`.
  It holds from `Invariant first.state` on a run that does not cross the upgrade: `sides : last.fork < .pq ∨ .pq ≤ first.fork`.
  Before PQ it is `JustifyingSetsAgree.of_beforePq`.
  From a PQ start the two justifying steps are ordered on the run, and `RunKept.activeIndices` keeps the set of the checkpoint's epoch between them.
  A path-based form is not a corollary: one run orders its own steps; the model supplies no ordering or root-binding evidence across different paths.
- **Run-indexed core, the form readers use** (workbench#13 r374).
  On one run from the Phase 0 genesis, readers use `slackJustifiedCheckpoints_justifyingSet_on` and `slackFinalized_justifyingSet_on`.
  Their sets are `justifyingSetOn` and `justifyingNextSetOn`, read at the justifying steps of the run; the weights and votes stay path-based.
  They take `separated : config.ForkEpochsSeparated` and `boundary`, the agreement at the epoch `e` with `e + 1 = PQ_FORK_EPOCH` only.
  `JustifyingSetsAgreeOnAt.of_genesis` discharges every other epoch through `JustifyingSetsAgreeOnAt.of_ne_upgrade`.
  If `e + 1 < PQ_FORK_EPOCH`, both justifying states are before PQ; from `PQ_FORK_EPOCH` on both are PQ states, by the schedule.
  So `e = PQ_FORK_EPOCH - 1` is the one epoch where the crossing still costs coverage: there one justifying step can be Heze and the other PQ.
- **`boundary` is forced by the specification: at `e = PQ_FORK_EPOCH - 1` the PQ FFG theorems, and so PQ fast confirmation, assume FFG agreement.** ([finding](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7543843309), [ruling r388](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7543864330)).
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
    Lane E's constructed control ([#13/7529897782](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7529897782), [7530077835](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7530077835)) describes the same split.
  - **Removal:** it is not a temporary cut; lifting it would change the model at the boundary, so that a checkpoint before the upgrade reads only the Heze step.
  The path-based theorems keep their statements, for readers with an `agree` of their own.
- **Headline FFG theorems at PQ** (workbench#13 r377).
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
- **Reason:** [ruling](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7541231536) and its follow-ups r364, r376, r379, r380, r393, r395, r403, r407, r408, r409, r413, r444 and r454.
  From PQ the reserve issuance of an epoch is at most the steady bound of its curve plus a wave, the issuance at the largest rate of the reserve that leaves the curve.
  The potential pays both, one state at a time, with the issuance rate κ of departing stake scaled by `1 / (1 − κ)`.
  On mainnet κ is about 0.0017077.
- **Protocol property: chained consolidations.** A validator that is the target of a pending consolidation can book its own consolidation before the first one is processed.
  The stake that arrives later departs again with it, so chained consolidations let stake depart faster than the consolidation churn suggests.
  The main bound (`chained = true`) charges each such booking up to the largest effective balance.
  The proposed corollary (`chained = false`) assumes no booking whose source has a consolidation pending into it.
  That premise is a behaviour assumption, not a fact of the protocol.
- **With chains the 12-year bound is vacuous at the 8192 ETH cap, and the protocol allows it** ([#13/7554202856](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7554202856)).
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

## The epoch funding replay reads the seat pass

- **Declarations:** `epochReplayAction` and `funding_epoch_site` (`Proofs/DirectSafety/IntervalFunding`), `funding_before_of` and `funding_epoch_of` (`Proofs/DirectSafety/FundingEpoch`).
- **New:** `funding_epoch_site_seats`, `EpochStage.Edge.seats_sameSizes` and `EpochStage.Edge.seats_balances`.
- **Before:** the replay of the stages before the payments skipped `.seats`, and `funding_epoch_site` ended with the pending consolidations at the state before the payments.
- **After:** `epochReplayAction` carries `.seats` through `EpochStage.action` and records no event.
  `funding_epoch_site_seats` gives the seat edge between the consolidations and the state before the payments, at every fork.
  `funding_epoch_site` keeps its statement under `early : fork < .pq`; its readers have `fork < .glamsterdam`.
  `funding_before_of` and `funding_epoch_of` exclude `.seats` from `ordinary`, and `funding_before_of` takes a `seats` bound on the potential with the carry (class (a)).
- **Reason:** spec [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md) runs the seat pass after the pending consolidations (r539).
  It writes activations and exits only from the far future, and keeps every balance and the deposit carry, so the funding does not rise there (`funding_seats`).
  The forms are on workbench#13 (7555202896, 7555487379; r543, r549).

## The upgrade-slot band skips a validator whose cap rises at PQ

- **Declarations:** `Hysteresis.upgrade` (`Proofs/Transition/Upgrade`), `hysteresis_of_run_slot` and `updateHysteresisAt_of_run_slot` (`Proofs/Transition/EffectiveKept`).
- **New:** `HysteresisUnraised` with `Hysteresis.unraised`, `HysteresisUnraised.hysteresis` and `HysteresisUnraised.updateHysteresisAt` (`Proofs/Transition/EpochUpdates`), and `hysteresisUnraised_of_run_slot`.
  They read `capRaised` from `Proofs/Accessors` (efb91e612).
- **Before:** `Hysteresis.upgrade` concluded `Hysteresis after.state`, and `hysteresis_of_run_slot` concluded `Hysteresis last.state` for every slot from before PQ.
  `updateHysteresisAt_of_run_slot` concluded `UpdateHysteresisAt last.state i` at every position.
- **After:** `Hysteresis.upgrade` concludes `HysteresisUnraised after.state`, whose upward band skips, from PQ, a validator with `capRaised`.
  `hysteresis_of_run_slot` takes `unraised : .pq ≤ last.fork → ∀ v ∈ last.state.validators.data, ¬ capRaised preset v` and still concludes `Hysteresis last.state`.
  `updateHysteresisAt_of_run_slot` gives the band at each position whose validator has not had its cap raised, and the downward band at every position.
  Before PQ nothing changes, and the two readers (QuorumDrift, PreviousEpochRise) discharge `unraised` from their own `fork < .pq`.
- **Reason:** spec [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md#modified-get_max_effective_balance) reads the cap from bytes 1 and 2 of compounding credentials from PQ.
  A stored cap above `MAX_EFFECTIVE_BALANCE_ELECTRA` rises at the upgrade, which keeps the effective balance and the balance, so the upward band can fail at once.
  A cap that falls keeps the band, since the band is then read against a smaller cap (r450; the falling-cap step is L2's `banded_keep_fall`, r452).
  The forms are on workbench#13 (7550157264).
- **Evidence:** arbitrary-state control `review/pq-b002-upgrade-band/CapCrossingControl.lean`, kernel-checked on a constructed minimal Heze state at slot 80 that is not a run from genesis.
  Validator 0 stores 8192 ETH, with effective balance 2048 ETH and balance 2100 ETH; the Heze bands hold (`pre_bands`).
  After the upgrade its band fails (`raised_band_fails`, `raised_hysteresis_fails`); validator 1 stores 100 ETH, and its band holds (`fallen_band_holds`).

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
  The forms are on workbench#13 (r645, r651).
- **Evidence:** arbitrary-state controls under `review/pq-upgrade-readers-l8/`, kernel-checked on constructed Heze states at slot 80 that are not runs from genesis. Each shows `Hysteresis pre` and that every `upgradeToPq` result from `pre` fails `HysteresisUnraised`; that the upgrade succeeds is not checked there.
  - `ClippedCapControl`: minimal with `MAX_EFFECTIVE_BALANCE_PQ = 64 ETH` (GPT reviewer 9762's case). A 64 ETH target and a 32 ETH source end at 96 ETH of balance on 64 ETH of effective balance under a 2048 ETH cap.
  - `IncrementBandControl`: minimal with upward multiplier 1. A 1000 ETH target and a 32.999999999 ETH source end at 1032.999999999 ETH on 1032 ETH.
  - `MergeBandControl`: minimal. A 32 ETH source with entries naming two 1000 ETH targets leaves the first at 1032 ETH of balance on 1000 ETH.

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
The type sizes come from `Desc.maxSize` evaluated with `lake env lean` at b40235f83, for the mainnet and minimal presets ([#13/7549218708](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7549218708)).

## Pre-PQ statements with no other entry, by file

Each public theorem below takes `early`, `beforePq` or `before` of a `… < .pq` type and had no entry.
Forced means the statement is false or meaningless at PQ, or states a fact that holds only before PQ by design.
Covered means a PQ, at-fork or all-fork form exists at this head, or the theorem unfolds the pre-PQ branch of a definition that branches on PQ.
The classes come from the audit table in #13/7541244242 and #13/7541244711; paths are under `Proofs/`.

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
- `getSignedProposerPreferences_ok`: not translated at PQ, rather than forced.
  The PQ duty exists (validator.md:221–251 at `71f90794f`) and signs with `xmss_sign(privkey, leaf_index, signing_root)`, but key derivation from `privkey: Bytes32` is not modelled, so the spec-layer function throws `.noXmssSigner` at PQ (`HonestValidator.lean:468`).
  Its `before` premise is implied by `made`, so it costs no coverage.
  It belongs in Q-mono's list "Spec functions not yet translated at PQ".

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
  - Registry updates: at PQ the same Q holds without finite finality, by `eligibleKept_processRegistryUpdates` with `EligibleKept.activatedEligible` and size preservation.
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

Twenty-nine of these rows had no cross-family review on record until the r384 batch (#13/7543827038).
That batch gives 18 ACCEPT and 11 ACCEPT-WITH-CHANGE, all documentation only; the changes are applied in this file.
The five rows that carried only an integrator ruling are reviewed by 9762 ([#13/7544117183](https://github.com/ethlabs-org/workbench/issues/13#issuecomment-7544117183)): 3 ACCEPT, 2 ACCEPT-WITH-CHANGE, documentation only.
`FlagsAttesting.of_lt_pq` and `ReserveRaised.eq_of_lt` are confirmed forced rather than covered.
`Run.activatedEligible_prePq` has no PQ sibling past the first PQ state on the head, so the row is T?; lane D's `Run.activatedEligible`, at every fork with no premise, makes it C, pending 0a6b63448.
That leaves 36 covered rows.
The 9762 table names `activatedEligible_processRegistryUpdates_prePq` and `activatedEligible_processEpoch_prePq` in place of `Step.activatedEligible_of_prePq` and `Run.activatedEligible_prePq`; the last two compose the reviewed step lemmas, and the named all-fork `Step.activatedEligible` and `Run.activatedEligible` do not exist on the head.

| Theorem | Covered by | Landed | Review |
|---|---|---|---|
| `isAttestingAtFork_of_lt` | the PQ branch of `isAttestingAtFork` | 75c7db9d2 | aea8 ACCEPT, #13/7543806582 |
| `BeaconState.attesterRecordsUnique_of_lt` | `RecordsWellFormed.attesterRecordsUnique` | 75c7db9d2 | 9762 ACCEPT, #13/7544117183; ruling #2/7519880642 |
| `mem_getActiveValidatorIndices_of_isActiveAt` | `mem_getActiveValidatorIndices_of_attesting`, `mem_getActiveValidatorIndices_pq` | f749e444e | aea8 ACCEPT-WITH-CHANGE, #13/7543806582 |
| `epochReplay_events_of_lt_pq` | `epochReplay_events` | 32d0ac8ac | aea8 ACCEPT, #13/7543806582 |
| `processAttesterSlashing_single_eq_slashValidator` | `processAttesterSlashing_single_eq_slashValidator_of_pq` | 29229a911 | 9762 ACCEPT-WITH-CHANGE, #13/7543799691 |
| `processAttesterSlashing_single_eq_slashValidator_run` | `processAttesterSlashing_single_eq_slashValidator_run_of_pq` | 29229a911 | 9762 ACCEPT-WITH-CHANGE, #13/7543799691 |
| `forkVersion_of_lt_pq` | `forkVersion_pq` | dc4b5c9fd | 9762 ACCEPT, #13/7543799691 |
| `backfillBlock_ok_of_lt_pq` | `backfillBlock_ok` | 21723b0c1 | 9762 ACCEPT, #13/7543799691 |
| `stepKeeps_processRegistryUpdates_of_beforePq` | `stepKeeps_processRegistryUpdates`, `stepKeeps_processRegistryUpdates_of_pq` | 3db7afcbe | 8a4e ACCEPT, #13/7543784562 |
| `ChainStep.activeKept_of_beforePq` | `ChainStep.activeKept_of_pq` | 20f04ebfc | aea8 ACCEPT, #13/7543806582 |
| `activeKept_of_chainSteps_of_beforePq` | `activeKept_of_chainSteps_of_pq` | 20f04ebfc | aea8 ACCEPT, #13/7543806582 |
| `voterSteps_kept_of_lt_pq` | `voterSteps_kept` | 14a1920fc | aea8 ACCEPT, #13/7543806582 |
| `ReserveRaised.eq_of_lt` | forced: the outside-reserve test is vacuous before PQ | 09036f696 | a5f9 ACCEPT (F), #13/7543787031 |
| `Run.effectiveAt_eq_of_balanceBand_of_lt` | `Run.effectiveAt_eq_of_balanceBand` | 09036f696 | 9762 ACCEPT, #13/7544117183; ruling #2/7528230883 |
| `Run.effectiveAt_ge_of_noEscape_of_lt` | `Run.effectiveAt_ge_of_noEscape` | 957301af3 | a5f9 ACCEPT, #13/7543787031 |
| `effective_gain_from_balance_of_lt` | `effective_gain_from_balance` | 09036f696 | a5f9 ACCEPT, #13/7543787031 |
| `Run.effective_origin_of_lt` | `Run.effective_origin`, with the `tail.ReserveOn i` disjunct | 09036f696 | a5f9 ACCEPT-WITH-CHANGE, #13/7543787031 |
| `activatedEligible_advanceSlot_prePq` | `activatedEligible_advanceSlot`, conditional on two FAR premises; `activatedEligible_advanceSlot_pq` without them, pending 0a6b63448 | b925babe6 | 9762 ACCEPT-WITH-CHANGE, #13/7543799691 |
| `Step.activatedEligible_of_prePq` | the PQ steps `activatedEligible_advanceSlot` and `activatedEligible_processBlock`, conditional on two FAR premises; `Step.activatedEligible_of_pq` without them, pending 0a6b63448 | b925babe6 | 9762, through the reviewed step lemmas, #13/7543799691 |
| `Run.activatedEligible_prePq` | T? on the head: `Run.activatedEligible_firstPq` covers the first PQ state only; C with `Run.activatedEligible`, pending 0a6b63448 | b925babe6 | 9762, through the reviewed step lemmas, #13/7543799691 |
| `getTotalActiveBalance_toNat_of_lt_pq` | `getTotalActiveBalance_toNat` | abb15616b | GPT ACCEPT, #2/7524427850 |
| `eligibleAtPosition_of_lt` | the PQ branch of `eligibleAtPosition` | 4320281cb | 9762 ACCEPT, #13/7544117183; ruling #2/7519605682 |
| `exists_exitEpoch_eq_of_mem_sdiff_active_of_beforePq` | `exists_exitEpoch_eq_of_mem_sdiff_active` | 12175143a | a5f9 ACCEPT of the all-fork form, #2/7528324899 |
| `getBaseRewardTotal_of_lt_pq` | the PQ branch of `getBaseRewardTotal` | d734d7051 | a5f9 ACCEPT, #2/7514459746 |
| `Run.depositsWitnessed_of_before` | `Run.depositsWitnessed` | beee9951e | 9762 ACCEPT-WITH-CHANGE, #13/7544117183; ruling #2/7507948904 |
| `registryLifecycle_processBlock` | `registryLifecycle_processBlock_atFork` | b72c4bbb6 | 8a4e ACCEPT, #13/7543784562 |
| `registryLifecycle_processRegistryUpdates` | `registryLifecycle_processRegistryUpdates_of_pq` | b72c4bbb6 | 8a4e ACCEPT, #13/7543784562 |
| `EpochStage.Edge.registryLifecycle` | `EpochStage.Edge.registryLifecycle_atFork` | b72c4bbb6 | 8a4e ACCEPT-WITH-CHANGE, #13/7543784562 |
| `registryLifecycle_processEpoch` | `registryLifecycle_processEpoch_atFork` | b72c4bbb6 | 8a4e ACCEPT, #13/7543784562 |
| `registryLifecycle_advanceSlot` | `registryLifecycle_advanceSlot_atFork` | b72c4bbb6 | 8a4e ACCEPT, #13/7543784562 |
| `RegistryLifecycle.chainStep` | `RegistryLifecycle.chainStep_of_pq` | b72c4bbb6 | aea8, guard sufficient, #2/7527273781 |
| `Run.registryLifecycle` | `Run.registryLifecycle_of_pq`; across the upgrade `Run.registryLifecycleTo` | b72c4bbb6 | aea8, guard sufficient, #2/7527273781 |
| `Run.registryLifecycleTo_of_lt` | `Run.registryLifecycleTo`, which allows lowering to `PQ_FORK_EPOCH` | d93d1815c | 8a4e ACCEPT-WITH-CHANGE, #13/7543784562 |
| `processEpoch_total_of_electra` | `processEpoch_total_of_pq` | 30d93af5f | 9762 ACCEPT-WITH-CHANGE, #13/7544117183; ruling #2/7508797271 |
| `FlagsAttesting.of_lt_pq` | forced: the first quantifier needs `.pq ≤ fork` | 2be4c338c | aea8 ACCEPT (F), #13/7543806582 |
| `flagsAttesting_of_chainSteps_of_lt_pq` | `flagsAttesting_of_chainSteps`, which keeps `Invariant` | 2be4c338c | aea8 ACCEPT, #13/7543806582 |
| `processRegistryUpdates_total_of_electra` | `processRegistryUpdates_total_of_pq` | 352c4ac1e | 8a4e ACCEPT-WITH-CHANGE, #13/7543784562 |
| `getBaseRewardTotal_le_of_lt_pq` | `getBaseRewardTotal_le_deficit` | 13a03f1ab | a5f9 ACCEPT-WITH-CHANGE, #13/7543787031 |
| `reserveIssuanceAt_of_lt_pq` | `reserveIssuanceAt_eq`; the PQ arm of `RunBounded` waits for the run charge | 24125eaa2 | a5f9 ACCEPT, #13/7543787031 |

The siblings `stepKeeps_processRegistryUpdates_of_pq`, `registryLifecycle_processBlock_atFork` and `registryLifecycle_advanceSlot_atFork` are public from this audit (r382).


## Forced rows: the evidence for each (r394 audit)

Each public theorem below takes a `… < .pq` binder because its statement is false at PQ, is about an object PQ removes, or is a pre-PQ fact by design.
Spec lines are in `specs/_features/pq/` of ethlabs consensus-specs `pq-fast/gloas-min` at `71f90794f`.
The landing commit is the one that added the binder.
A row marked "no kernel control yet" rests on the cited reason only.
The review column links the verdict for each row.

| Theorem | Evidence | Landed | Review |
|---|---|---|---|
| `getActiveValidatorIndicesChecked_eq_error` | broken: from PQ the checked read returns the record indices unconverted (`Accessors.lean:213–214`), so it never overflows; control `eq_error_fails` (`3bbb83988`) | `75c7db9d2` | aea8 ACCEPT, #13/7545588985 |
| `lt_of_getActiveValidatorIndicesChecked_ok` | broken: as the row above; success bounds no position; control `lt_ok_fails` (`3bbb83988`) | `75c7db9d2` | aea8 ACCEPT, #13/7545588985 |
| `dutiesResponse_sync_unknown` | removed: no sync committees (beacon-chain.md:220) | `d47bd19c4` | aea8 ACCEPT, #13/7545588985 |
| `bootstrapFor_ok_of_reachable` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | aea8 ACCEPT, #13/7545588985 |
| `bootstrapFor_error_iff_of_reachable` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | aea8 ACCEPT, #13/7545588985 |
| `reservedReplay_upgrades` | cut broader than forced, being widened (r410 item 1): `upgrade_lowers_assigned_exit` breaks a registry equality the proof reads, not the replay conclusion, and a PQ to PQ `processUpgrades` is the identity | `1905b7c8c` | aea8 REJECT as forced, #13/7545588985 |
| `singleAttesterSlashing` | removed: PQ indexed attestations carry `XMSSSignatures` (beacon-chain.md:495) | `29229a911` | aea8 ACCEPT, #13/7545588985 |
| `Step.balanceEvents_no_reserve` | by design: reserve events start at PQ | `8af1dc0ca` | aea8 ACCEPT, #13/7545588985 |
| `xmssVoteCalls_before` | by design: no XMSS call before PQ | `0785096f4` | aea8 ACCEPT, #13/7545588985 |
| `xmssHeaderCalls_before` | by design: no XMSS call before PQ | `2fe5b7e35` | aea8 ACCEPT, #13/7545588985 |
| `charge_activated` | broken: `exitUnseatedEntrants` gives an existing validator a finite exit while its activation is `FAR` (`EpochUpdates.lean:173–182`), and an unregistered pending validator can likewise get one at the upgrade; a validator created already exited has no input lookup for `site`; no kernel control yet | `33b496ab5` | aea8 ACCEPT-WITH-CHANGE, #13/7545588985 |
| `Run.charge_of_exit` | broken: the losing admission creates a validator already exited with no charge (`EpochPending.lean:63–69`), and the upgrade rewrites a finite exit with no new charge at the new epoch (control `upgrade_lowers_assigned_exit`) | `88c373f90` | aea8 ACCEPT-WITH-CHANGE, #13/7545588985 |
| `onPayloadAttestationMessage_from_block` | removed: blocks carry no payload attestations (beacon-chain.md:222–225) | `909674fcb` | aea8 ACCEPT, #13/7545588985 |
| `notifyPtcMessages_of_zero` | removed: blocks carry no payload attestations (beacon-chain.md:222–225) | `5d37b687b` | aea8 ACCEPT, #13/7545588985 |
| `syncCommitteeAtSlot_of_period` | removed: no sync committees (beacon-chain.md:220) | `646cf9943` | aea8 ACCEPT, #13/7545588985 |
| `lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | aea8 ACCEPT, #13/7545588985 |
| `isValidIndexedAttestation_of_fastAggregateVerify` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | aea8 ACCEPT, #13/7545588985 |
| `isValidIndexedAttestation_constructAggregateOfSingleAttestations` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | aea8 ACCEPT, #13/7545588985 |
| `validateAggregateInCommittee_constructAggregateOfSingleAttestations_eq_accept` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | 8a4e ACCEPT, #13/7545595870 |
| `AttestationSignature.bls_ofBls` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT, #13/7545595870 |
| `mapM_sign_eq_of_forall₂` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT, #13/7545595870 |
| `fastAggregateVerify_getAggregateSignature` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT, #13/7545595870 |
| `constructAggregateOfSingleAttestations_spec` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `249995bfa` | 8a4e ACCEPT, #13/7545595870 |
| `honestAttestation_exists_ok` | removed: the BLS aggregate (beacon-chain.md:133–134); the helper refuses at PQ before committee lookup | `6818efcf9` | 8a4e ACCEPT, #13/7545595870 |
| `verifyExecutionPayloadBidSignature_of_sign` | removed: the bid is checked with the builder's registered XMSS key, not its BLS key (beacon-chain.md:679–682, 2332–2340) | `59163810e` | 8a4e ACCEPT-WITH-CHANGE, #13/7545595870 |
| `verifyExecutionPayloadEnvelopeSignature_of_sign` | removed: the envelope uses the proposer's XMSS key for a self-build and the builder's XMSS key otherwise (beacon-chain.md:690–693, 2307–2322) | `57e7b6f59` | 8a4e ACCEPT-WITH-CHANGE, #13/7545595870 |
| `honestSlotAggregate_exists_ok` | removed: the BLS aggregate (beacon-chain.md:133–134); the helper refuses at PQ before committee lookup | `aecb18f09` | GPT ACCEPT, `aecb18f09` |
| `verifyBlockSignature_of_getBlockSignature` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `bca743201` | 8a4e ACCEPT, #13/7545595870 |
| `processRandao_ne_invalidRandaoReveal` | removed: the RANDAO reveal is a VRF proof (beacon-chain.md:520) | `bca743201` | 8a4e ACCEPT-WITH-CHANGE, #13/7545595870 |
| `validatePtcMessage_getPayloadAttestationMessageSignature` | removed: PTC votes stay but carry leanXMSS signatures (beacon-chain.md:133–134, 222–225) | `909674fcb` | 8a4e ACCEPT, #13/7545595870 |
| `isValidProposerPreferencesSignature_of_sign` | removed: validators sign with leanXMSS, not BLS (beacon-chain.md:133–134) | `8d49521ae` | 8a4e ACCEPT, #13/7545595870 |
| `getSignedProposerPreferences_ok` | not translated at PQ: the duty exists (validator.md:221–251), key derivation is not modelled, the function throws `.noXmssSigner`; listed under "Spec functions not yet translated at PQ" | `8d49521ae` | 9762 REJECT as forced, #13/7545580389 |
| `stateForkAtSlot_gindices` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT, #13/7545580389 |
| `lightClientGindices_eq_of_glamsterdam_le` | removed: no sync committees (beacon-chain.md:220) | `fcd9b4289` | Claude only; GPT owed |
| `getLcExecutionRoot_rebuild` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT, #13/7545580389 |
| `LightClientHeader.isValidLightClientHeader_toGloas` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT, #13/7545580389 |
| `LightClientHeader.isValidLightClientHeader_upgrade` | removed: no light client protocol (beacon-chain.md:220–221, p2p-interface.md:42–43) | `a026ef883` | 9762 ACCEPT, #13/7545580389 |
| `activeKept_upgradeNext` | broken: the upgrade reassigns epochs; see `upgradeNext_validators_of_electra` and control `upgrade_lowers_assigned_exit` (`8fd8e28e0`) | `20f04ebfc` | 9762 ACCEPT, #13/7545580389 |
| `upgradeNext_validators_of_electra` | broken: the upgrade lowers the assigned exit 14 to 10 (control `upgrade_lowers_assigned_exit`) | `5039fb50a` | 9762 ACCEPT-WITH-CHANGE, #13/7545580389 |
| `isValidIndexedAttestation_lt_size` | broken, not removed: the PQ check reads the registrations with a zero-key fallback and never indexes `state.validators` (beacon-chain.md:878–904, 1042–1049; `Transition/Block.lean:181–206`, `Xmss.lean:20–25`), so success does not bound the indices by the registry; no kernel control yet | `343763a6a` | 9762 ACCEPT-WITH-CHANGE, #13/7545580389 |
| `RecordsKept.of_lt` | by design: no attester records before PQ | `96b18c81c` | 9762 ACCEPT, #13/7545580389 |
| `randaoRevealValid_of_lt_pq` | removed: the RANDAO reveal is a VRF proof (beacon-chain.md:520) | `eb2e09a34` | 9762 ACCEPT, #13/7545580389 |
| `Run.split_firstPq` | by design: the split at the first PQ state | `d3b694f82` | 9762 ACCEPT, #13/7545580389 |
| `Run.split_ne_far` | by design: the crossing-to-endpoint corollary of the first-PQ split; it consumes the crossing and the PQ suffix and bounds the PQ endpoint cursor | `d3b694f82` | 9762 ACCEPT-WITH-CHANGE, #13/7545580389 |
| `processUpgrades_validators_of_electra` | broken: controls `upgrade_lowers_assigned_exit`, `upgrade_assigns_exit_without_churn` (`8fd8e28e0`) | `07f6a344a` | GPT pending |
| `processUpgrades_retained_data` | broken: as the row above | `07f6a344a` | GPT pending |
| `advanceSlotAcross_consolidationQueue` | broken: control `admission_moves_consolidation_queue` (`8fd8e28e0`) | `07f6a344a` | GPT pending |
| `departure_charges_le_window_electra_cap` | broken: controls `upgrade_assigns_exit_without_churn`, `admission_moves_consolidation_queue` (`8fd8e28e0`) | `07f6a344a` | GPT pending |
| `queueCarry_le_of_tail` | broken: as the row above | `07f6a344a` | GPT pending |
| `ReserveRaised.eq_of_lt` | by design: no reserve before PQ | `09036f696` | a5f9 ACCEPT (F), #13/7543787031 |
| `OutsideReserve.of_lt` | by design: no reserve before PQ | `09036f696` | 9762 ACCEPT, #13/7545580389 |
| `Run.outsideAll_of_lt` | by design: no reserve before PQ | `09036f696` | 9762 ACCEPT, #13/7545580389 |
| `activatedEligible_processRegistryUpdates_prePq` | by design: the pre-PQ half of Q | `b925babe6` | 9762, #13/7543799691 |
| `activatedEligible_processEpoch_prePq` | by design: the pre-PQ half of Q | `b925babe6` | 9762, #13/7543799691 |
| `Run.activatedEligible_firstPq` | by design: the step into PQ | `b925babe6` | 9762, through the reviewed step lemmas, #13/7543799691 |
| `updateRegistryEntryElectra_breaks_of_finalized_far` | by design: a control for the forks from Electra to Heze | `b925babe6` | a5f9 ACCEPT, #13/7545641340 |
| `processRegistryUpdates_ok_of_electra` | broken: an expired attester record with no validators and no seat candidates; PQ prunes it before the empty fold (`Transition/EpochUpdates.lean:129–136,144–181`); reason, no kernel control yet | `6e6936b5c` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `processRegistryUpdates_invariant_of_electra` | broken: P = "attester records equal the input records" holds for every per-entry write, but PQ prunes an expired record; no kernel control yet | `6e6936b5c` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `hysteresis_of_updateHysteresisAt` | broken: an active, seatless compounding validator at 32 ETH effective and 40 ETH actual stays at 32 ETH; no kernel control yet | `6e6936b5c` | a5f9 ACCEPT, #13/7545641340 |
| `processEffectiveBalanceUpdates_hysteresis` | broken: the same seatless validator; `Hysteresis.up` would demand 40 ≤ 33.25 ETH; no kernel control yet | `6e6936b5c` | a5f9 ACCEPT, #13/7545641340 |
| `NearExitKept.transport_of_split` | by design: starts before PQ and splits at the first PQ state | `3d3501c02` | a5f9 ACCEPT, #13/7545641340 |
| `processDepositRequest_of_fusaka` | broken: a mismatching XMSS request leaves the state unchanged; no kernel control yet | `75ab0a830` | a5f9 ACCEPT, #13/7545641340 |
| `processDepositRequest_ok` | broken: the slot-7 request, checked by Lean reduction | `57ae316d2` | a5f9 ACCEPT, #13/7545641340 |
| `parentRequestsRoot_of_before` | broken: a pre-Heze parent with a PQ child and one voluntary exit; the PQ branch returns `tooManyOperations 1 0` (historical prefix check at `41ec304f`) | `646cf9943` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `parentRequestsRoot_of_not_before` | broken: for a Heze parent before PQ, one preregistration makes the root return `tooManyOperations 1 0`; no kernel control yet | `646cf9943` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `applyParentExecutionPayload_ok` | broken: a successful application with one fresh preregistration grows the array from 0 to 1; no kernel control yet | `0ac4f881e` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `initiateValidatorExit_registeredEligible` | broken: the `slashValidator` witness at `263eb5fe` runs through it | `8f8d23e78` | reviewed, family not stated |
| `queueConsolidation_registeredEligible` | broken: the source keeps its registration with a finite exit; no kernel control yet | `b72c4bbb6` | a5f9 ACCEPT, #13/7545641340 |
| `slashValidator_registeredEligible` | broken: executable witness at `263eb5fe` | `b72c4bbb6` | reviewed, family not stated |
| `processBlock_registeredEligible` | broken: a block slashing; control `blockSlashing_not_registeredEligible` (`3bbb83988`) | `b72c4bbb6` | reviewed, family not stated |
| `processRegistryUpdates_registeredEligible` | broken: executable witness at `263eb5fe` | `b72c4bbb6` | reviewed, family not stated |
| `registryLifecycle_upgradeNext` | broken: the upgrade lowers an assigned exit 14 to 10; record-level control `upgrade_lowers_assigned_exit` (`8fd8e28e0`), not a whole `upgradeNext` run | `b72c4bbb6` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `writesRegistry_processDepositRequest` | broken: the slot-7 request, checked by Lean reduction | `20ca840a8` | OpenAI ACCEPT, `3dc3d9cbd` |
| `processEffectiveBalanceUpdates_effectiveBalance_eq` | broken: owner kernel check, 35 versus 32 ETH | `db6010b0e` | OpenAI ACCEPT |
| `processEffectiveBalanceUpdates_effectiveBalance` | broken: the same kernel check | `db6010b0e` | OpenAI ACCEPT |
| `processEpoch_earliestConsolidationEpoch` | broken: a newcomer taking a free seat books consolidation churn (`Transition/EpochUpdates.lean:144–169`, `Transition/PqDeposits.lean:40–51`), and the rest of the epoch cannot undo it; no kernel control yet | `9084ac0a5` | a5f9 ACCEPT-WITH-CHANGE, #13/7545641340 |
| `topicBound_eq_pectra` | broken: without the removed size cap, a PQ attester slashing has a larger type, 632291608 bytes on mainnet against 2097616 at Electra, and a PQ subnet attestation is the XMSS `SingleAttestationPq` ([entry](#gossip-count-checks-and-size-caps-removed-5642)); evaluated, no kernel control yet | `work/caspar/pq-pin-gossip` | GPT pending |
| `FlagsAttesting.of_lt_pq` | by design: vacuous before PQ | `2be4c338c` | aea8 ACCEPT (F), #13/7543806582 |

## The consolidation bounds of an epoch read the seat pass at `.seats`

From [b002504af](https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/_features/pq/beacon-chain.md) the seat pass runs as its own stage, after the pending deposits and consolidations. A pending deposit books no consolidation churn.
- `EpochStage.Edge.earliestConsolidationEpoch_eq` and `EpochStage.Edge.consolidationBalanceToConsume_eq` (`Totality/EpochExits`) take the auto-param `seats : .pq ≤ fork → stage ≠ .seats`, because the seat bookings write both fields. Every concrete stage discharges it by `decide`.
- `replaceSmallestAttestingValidator_consolidationCursor`, `applyPendingDepositPq_consolidationCursor` and `processPendingDepositsPq_consolidationCursor` are retired with their functions.
- `processEpoch_consolidationCursor_le` keeps its statement. The seat bookings fill both lists:
  - `refill` holds the first `min MAX_ACTIVE_VALIDATORS size` bookings;
  - `deposits` holds the rest, at most `MAX_PENDING_DEPOSITS_PER_EPOCH` of them, since the seat input has at most that many new validators.
- Form: #13/7556148946, accepted at r557.

## A late registration writes an eligibility epoch in a block

- **On the main line (r855):** L5's `pq-late-reg-integration-b` (8fddedca0) is merged into `work/fradamt/pq-main-11946`.
  At c3bc14806 `process_validator_pq_registration_request` is the same as at b002504af, including the execution credentials of f64f07613, so `processValidatorPqRegistrationRequestPq` cites it unchanged.
  The export of the `validator_pq_registration_request` operation runs it from PQ, and the Heze handler before.
- **A late registration proposes once it is finalized (cde985536).** `pqProposerCandidates` adds the clause `activationEligibilityEpoch ≤ finalizedCheckpoint.epoch`, as `get_beacon_proposer_indices` at c3bc14806 does.
  - `mem_pqProposerCandidates` (`Proofs.Proposers`) takes the new premise `finalized : validator.activationEligibilityEpoch ≤ state.finalizedCheckpoint.epoch`.
  - `ProposersDrawEnd.of_atCap` (`Totality.ProposerLookahead`): the PQ clause of its `full` witness also asks that the witness's eligibility epoch be finalized.
  - `ProposersDrawEnd.of_eq` and `ProposersDrawable.of_eq` take `finalized : ∀ _ _, other.finalizedCheckpoint.epoch = state.finalizedCheckpoint.epoch` for two PQ states, since the clause reads only the finalized epoch.
  - The outer callers of `of_atCap` and `of_eq` (`RunHypotheses`, `Upgrades`) are before PQ and discharge the PQ parts by `absurd`.
    Inside `of_atCap`, the call of `mem_pqProposerCandidates` consumes a real PQ proof of the finalized eligibility, and `ProposersDrawable.of_eq` forwards its `finalized` premise to `ProposersDrawEnd.of_eq`.
  - `pqProposerCandidates_spec` keeps its statement.

- **Spec:** b002504af pq/beacon-chain.md:2658–2713. From PQ, a validator PQ registration request is a late registration. It sets `activation_eligibility_epoch = current_epoch + 1` on an active, unexited, unregistered validator.
- **Why statements change (r582, forms r592):** a block, through its parent payload, no longer keeps every eligibility epoch. Activation epochs are kept, and so is activity: the pin's active-index test reads no eligibility epoch.
- **Control:** `review/pq-late-registration/MarksControl.lean` is a one-request control, kernel-checked, on the minimal-preset state of `PqRing.EnterCoreControl` at epoch 10. One late registration of validator 2 moves its (eligibility, activation) epochs from (0, 0) to (11, 0). It is not a whole-block or reachable-run counterexample.
- **The exception, named:** `MarksKeptExcept epoch` (MarksKept.lean) keeps activation epochs, and eligibility epochs except that, from PQ, an active validator's may become `epoch + 1`.
  `marksKeptExcept_processValidatorPqRegistrationRequestPq` and `marksKeptExcept_lateRegistrations` read the late registrations.
- **`marksKept_processParentExecutionPayload` (MarksKept.lean):** before PQ it is `marksKept_processParentExecutionPayload_of_lt_pq`, with the old statement. At every fork, `marksKeptExcept_processParentExecutionPayload` (Invariants) gives `MarksKeptExcept (getCurrentEpoch state) state after`.
- **`marksKept_processBlock` (Invariants):** at every fork, `marksKeptExcept_processBlock` gives `MarksKeptExcept (getCurrentEpoch state) state after`. Before PQ, `marksKept_processBlock_of_lt_pq` keeps the old statement.
- **Statements kept:** `activationKept_processBlock` and ActiveKept's `forkActiveKept_processBlock`. The new `forkActiveKept_of_activeKept` reads activity alone, since the active-index test is the ordinary activity test (aea8).
- **Q across a block (r592, in aea8's form), shared with L8's NearExitHandover:**
  - **The counterexample:** with one slot per epoch, the current epoch can be `2^64 − 2`. A late registration there sets the eligibility epoch of an activated validator to `2^64 − 1 = FAR`, which breaks Q.
  - **The premise:** `room_of_slotsPerEpoch (slots : SLOTS_PER_EPOCH ≠ 1)` gives `current.toNat + 1 ≠ FAR.toNat`. With no slots per epoch, `UInt64` division gives epoch 0.
  - `eligibleKept_processBlock` (EligibilityAssigned) and `activatedEligible_processBlock_any` (EligibilityPrePq) take `room : .pq ≤ fork → current.toNat + 1 ≠ FAR.toNat`, required only from PQ.
  - `activatedEligible_processBlock` (EligibilityAppended, PQ only) takes `room : current.toNat + 1 ≠ FAR.toNat`. `activatedEligible_processBlock_of_lt_pq` keeps the old, premise-free statement before PQ.
  - `Step.activatedEligible_of_pq` and `Run.activatedEligible` take `slots : preset.SLOTS_PER_EPOCH ≠ 1`, which holds at mainnet (32) and minimal (8).
  - L8's `nearExitKept_processBlock` (NearExitHandover) takes the same `room`, required only from PQ. `nearExitKept_stateTransition`, `nearExitKept_processBlock_pq` and `nearExitKept_stateTransition_pq` take `slots : preset.SLOTS_PER_EPOCH ≠ 1` and discharge it with `room_of_slotsPerEpoch`. Their conclusions are unchanged.
- **`Run.eligibility_le_finalized` (ActivationExitOrder, r623):** a late registration writes eligibility epoch current + 1 on an activated validator, which lies above the finalized epoch until finality reaches it.
  It now concludes `eligibility ≤ finalized ∨ (.pq ≤ last.fork ∧ activation < eligibility)`.
  The strict inequality is a consequence of a late write; it does not identify a validator as late-registered, nor trace one registration. `Run.eligibility_le_finalized_of_lt_pq` keeps the old statement, which PinDriftBound's BalanceBounds and ExitCharges read before PQ.
  Internally `Elig` also records that the activation is at most the current epoch, so a later activation-queue write keeps the eligibility past the activation.
  Control: open. No run-level counterexample is proved; the one-request control above is the only kernel check.

## The reserved switch lemmas take the Electra path

**Closed by spec 51e7fd76f (r963).** The request no longer raises a compounding validator's cap.
The guards below stay until their owners lift them.

| Cross-line disposition | Spec mirror on the r963 branches | Owner follow-up after the ring mirror lands |
| --- | --- | --- |
| r963, main `51e7fd76f` and ring `d1489dc92` | Both mirrors restore the Electra switch and request check. The cap lemmas in `ValidatorStep` stay; only the re-switch branch is gone. | Lift the five (α) `early : fork < .pq` guards. Stop (β) `coverCap`. Drop the ring lookup's option (a) disjunct. |

- **Declarations:** `switchToCompoundingValidator_lookup` and `endpointCover_switch` in `Proofs/DirectSafety/Apriori/Reserved/Operations`, `reservedReplay_switchToCompounding` and the private `reserveCut_switch` in `SlotReplay`, `endpointCover_processConsolidationRequest` (Operations) and `reservedReplay_consolidationRequest` (`Common`).
- **Before:** each held at every fork from Electra.
- **Historical (r459):** the four switch lemmas took `electraPath : ∀ w, getValidator u index = .ok w → ¬(.pq ≤ fork ∧ hasCompoundingWithdrawalCredential w = true)`, then a premise of `switchToCompoundingValidator_steps`.
  The two consolidation-request lemmas took `early : fork < .pq` and supplied `electraPath`.
  The r963 mirror removes that premise from `_steps` and keeps compatibility premises on its readers.
  Before PQ both premises hold, so the statements are the old ones.
- **Historical reason:** a PQ re-switch raised the cap to `MAX_EFFECTIVE_BALANCE_PQ` and queued no excess.
  See b002504af pq/beacon-chain.md, `switch_to_compounding_validator`.
  So `min(balance, cap)` could rise with no balance event, invalidating the lookup's last conjunct.
  T-bdd057f0's `review/pq-b002-switch/SwitchRaiseControl.lean` (`work/caspar/pq-b002-switch-control` a9c92b69b) is the counterexample: cap 2048 ETH, balance 2100 ETH, and `min(balance, cap)` goes from 2048 to 2100 ETH.
- **A narrowed lemma, not a headline cut (r480, r485):** the only reader outside Reserved, `guardedReplay_consolidationRequest` (BlockFold), takes `early : fork < .glamsterdam` and gives both premises. The Apriori headlines take `y.fork < .glamsterdam`, so none narrows. No PQ funding term goes in: the PQ switch jump is cut in these lemmas, not covered.
- **With them, `pendingRaise_kept`** (Operations) bounds the raised effective balance by `withdrawalMaxEffectiveBalance preset fork w`, the cap that `increaseFrozenEffectiveBalance` now reads, in place of `getMaxEffectiveBalance preset w` (r461).

## The effective-balance fall reads the largest cap and a clip to the cap at `T`

- **Declarations:** `effectiveFall_le` (`Proofs/Transition/EffectiveFall`), `processOperations_floor` (`Proofs/Transition/BlockCredits`).
- **New:** `effectiveFall_le_of_lt_pq`, which keeps the pre-PQ statement for its reader `QuorumDriftBound`.
- **Before:** `maskCap` was `MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP × (MAX_EFFECTIVE_BALANCE_ELECTRA − MIN_ACTIVATION_BALANCE)` from Electra.
  The fall of a voter was bounded by `fall v + credit term`.
  `processOperations_floor` asked every validator's effective balance to be within its cap.
- **After:** `maskCap` reads `capMaxAt preset P.fork` in place of `MAX_EFFECTIVE_BALANCE_ELECTRA` (r644).
  So it is 0 before Electra, 16128 ETH from Electra and 65280 ETH from PQ on mainnet.
  The fall bound adds `clip v`, which is the effective balance at `P` minus the cap of the validator read at `T`, and 0 when `T` has no such index.
  `processOperations_floor` asks for the cap only for a validator without compounding credentials.
  This strengthens it, since the old premise `val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork val` implies the new one: the proof reads the cap only for a validator that the block converts to compounding credentials, and such a validator did not compound before the block (`ops.ledger.fresh`), so a compounding validator, whose effective balance can exceed its cap from PQ until the next update, needs no cap.
  `effectiveFall_le_of_lt_pq` takes `early : P.fork < .pq`, drops `delays`, and concludes the old bound, with no clip and with `MAX_EFFECTIVE_BALANCE_ELECTRA` in `maskCap`.
- **Reason:** from PQ the cap of a compounding validator is stored in its credentials (b002504af pq/beacon-chain.md, `get_max_effective_balance`), and the update pass lowers an effective balance above that cap to it.
  The cap read at `T` does not fall later in the epoch (`Run.withdrawalMax_mono_of_pq`, 7ee9c97e9), so the clip at the end of the epoch is at most `clip v`.
  Historical counterexample before r963: an update clips 100 ETH to 64 ETH, and a later re-switch raises the cap to 8192 ETH.
  In that example a clip at `y` reads 0 and does not bound the fall.
  Before PQ an effective balance stays within its cap from genesis, so the clip is 0 and the old statement holds.
  Whether the clip is 0 on every run from genesis across PQ is open; a proof would make it a corollary, not a premise.
  The forms are on workbench#13 (7561539747), accepted by the GPT reviewer.
- **Historical evidence before r963:** `review/pq-b002-effective-fall/MaskCapControl.lean`, kernel-checked with a setter and a record update on mainnet values.
  A validator whose switch stored the PQ maximum had cap 8192 ETH (`reswitched_cap`, `grown_capped`).
  One queued partial paid it 8160 ETH, above the Electra band of 2016 ETH (`owed_exceeds`).
  The sweep bound is 16128 ETH before PQ and 65280 ETH from PQ (`old_maskCap`, `new_maskCap`, `capMaxAt_hegota`).

## The per-validator fall and rise estimates break at the crossing for a merged validator

- **Declarations:** `effectiveFall_le` (`Proofs/Transition/EffectiveFall`) and `effectiveRise_le` (`Proofs/Transition/EffectiveRise`); new `Step.mergeLoss`, `Run.mergeLoss` (EffectiveFall), `Step.mergeGain`, `Run.mergeGain` (EffectiveRise), with `_append`, `_eq_zero`, `_eq_zero_of_pq` and `_eq_zero_of_fork_eq` lemmas.
- **Before:** each validator falls by at most its computed fall plus its clip, and the upcoming validators rise by at most the sum of crossings, bands and transfers.
- **After:** the per-voter fall adds `tailS.mergeLoss v`, and the summed rise adds `∑ tailS.mergeGain i` (r829 (ii), (iii)).
  Each term sums, over the slot steps of the branch whose upgrades cross into PQ, what the upgrades remove or add at that position, read from the step's actual `advanceSlot` output.
  It is 0 on a branch that ends before PQ (`_eq_zero`), starts at PQ (`_eq_zero_of_pq`) or keeps its fork (`_eq_zero_of_fork_eq`).
  `effectiveFall_le_of_lt_pq` takes `y.fork < .pq` in place of `P.fork < .pq` (the branch to `y` must end before PQ), and keeps its conclusion.
  Its reader, `QuorumDriftBound`, has both, since its states share one fork.
  `QuorumDriftBound` rewrites the rise's gain to 0 with `mergeGain_eq_zero`.
- **Reason:** the merge sets a consolidation source's effective balance to 0 and recounts a target from the combined balance. The separator is a source and a target, each with 32 ETH actual and effective balance: the source ends at 0 with a fall gap of 0, and the target ends at 64 with no upward band crossed before the merge (r829, source-level, not an executed genesis run).
- **Merge and reserve:** the charge reads the merge only. The reserve keeps its own exception, `Run.ReserveOn`, in the readers of a lower bound.
  The slot step is charged when its upgrades cross into PQ, which is the crossing `UpgradesReach` and `processUpgrades_reach` describe.
  The discharge of `balanceDrift_upgrades_active`'s `unmerged` premise at a slot that ends before PQ reads `processUpgrades_reach` (Ceiling, `crossing_fall`).
- Forms on workbench#13 (7572343791), accepted by a5f9 with the zero corollaries; ported from L8's 112e2f9cc, 6fad99bb3 and 45886bc4c on the ring.

## Fork-choice vote statements: the anchor's attesters must be registered

`Execution.exists_sent_of_votesBelow` (`ForkChoice/JustifiedVotes`) takes a new premise, `registered : AttestersRegistered anchorState`: from PQ, every attester record of the anchor state names a registered validator (r632, option (a2)).
- **Why:** with the PQ late registration of b002504af (:2658–2713), a validator that had no registration can register late and change its XMSS key from zero. `RegistrationsAppend` keeps a key only for an index already registered. The proof reads a signature checked in a block back in the vote's target state, so every signer must be registered there.
- **How it reaches the target:** every signer attests at the target state, so it holds a record there. A private store induction (`Store.Reachable.blockState_induction` over L8's `attestersRegistered_processBlock` and `_advanceSlot`) carries the premise from the anchor to each held state and through the lookahead's slots. The private `KeysKept` now carries `RegistrationsAppend` in place of "every key is kept".
- **Coverage kept:** `Execution.exists_sent_of_votesBelow_of_run` discharges the premise for an anchor reached by a `Run` from a `Genesis`, through L8's `Run.attestersRegistered`, so the genesis-anchored result has no new hypothesis. Its one reader, `Execution.justifiedSigned_at` (`FastConfirmation/HistoricalSigners`), already has such a run and keeps its statement.
- **Open:** a checkpoint (weak-subjectivity) anchor with no run from genesis must supply `AttestersRegistered` itself. No law yet derives it from a checkpoint state alone.
- Ruled at r632 (#13/7560779524); aea8 reviews.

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
From PQ, `exitUnseatedEntrants` writes `exit := current` and `withdrawable := current + MIN_VALIDATOR_WITHDRAWABILITY_DELAY` for an unseated entrant with exit `FAR`, with no queue.
For such a validator to count as retired, its exit `FAR` must be at or below the current epoch, so the current epoch is `2^64 − 1`; the checked add then succeeds only with a delay of 0, and the withdrawable epoch becomes `FAR`.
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

### The payload window refuses a drawn epoch that ends at slot 2^64 - 1
Spec 6c0a7d141 `process_ptc_window` (gloas/beacon-chain.md, the same text as at 3d396fa7a) draws `range(start_slot, start_slot + SLOTS_PER_EPOCH)`.
Its end is a 64-bit sum, so the epoch two after the current one (with `MIN_SEED_LOOKAHEAD = 1`) is refused when its last slot is 2^64 - 1.
`processPtcWindow` checked each slot alone and accepted it; it now fails with an overflow, and `processPtcWindow_eq_error_of_end` states this.
`processPtcWindow_minimal_last_slot` (minimal, current epoch `2^61 - 3`) and `processPtcWindow_mainnet_last_slot` (mainnet, 32 slots, current epoch `2^59 - 3`) are new theorems for the two edges.
`initialize_ptc_window` adds an index below `SLOTS_PER_EPOCH` to the first slot and has no such end, so `initializePtcWindow` keeps its check.
At minimal (8 slots, lookahead 1), the current epoch `2^61 - 3` fails and `2^61 - 4` runs; the Python test `test_ptc_window_needs_the_end_of_the_drawn_epoch` runs both.
`processPtcWindow_ok`, `processEpoch_total_of_pq_records` and `processEpoch_total_of_pq` take `slotRoom` strictly below 2^64.
`processEpoch_total_of_electra` keeps `slotRoom` at most 2^64 and adds `gloasRoom`, which asks the strict bound from Gloas on, so Electra and Fulu keep their earlier hypothesis.
The run conditions (`RunConditions.slotRoom`) already were strict.
Cross-family (GPT) review pending.
