# PQ ring: statement sets

This is the list of properties EthLib states for the core + orbit ring (#13 r551). The design is pq-cl `investigations/uniform-dynasties/orbit-structure.md` at a28d10b ("the sketch"; `:N` is a line of that file). The model is `PqRing.Model` ([`PqRing/Model.lean`](PqRing/Model.lean)), on `work/fradamt/pq-ring-model`.

The model `PqRing.Model` translates consensus-specs `pq-fast/gloas-min-ring` at 48c8fb1c7 (on b002504af) line for line (#13 r588, r617, r630, r657, r682, r697, r705, r712, r758). Rows still cite the sketch's lines; the model name column names the translated spec function.

**What changed from b46f3d41e to 48c8fb1c7 (r758).**
- **The upgrade writes F−1 (48c8fb1c7).** `upgrade_to_pq` writes an empty attesting set for the epoch before the upgrade, when the upgrade epoch is past genesis, and `get_attesting_set` drops its pre-fork branch: a read of an epoch before F−1 fails with `staleAttestingSet` like any read outside the ring. Model: `getAttestingSet` (no pre-fork branch) and `upgradeAttestingSets` (the F−1 write first).
- The leak's `core_entry_balance` is capped at `MAX_EFFECTIVE_BALANCE_PQ` in the spec mirror (56c37e91b, L0's `updateCore_of_leak`, r738); rows 9 and 100 below state the pre-cap form until that merge.

**What changed from 0272625d3 to b46f3d41e (r712).**
- **A freed core seat is charged to the entry budget (b46f3d41e).** `update_core` computes `departed`, the effective balance of the previous core validators that are no longer candidates (`departedBalance`). Out of a leak the budget is `core_entry_balance + get_core_entry_churn_limit + departed`, and every entrant is charged to it, into a free seat or in place of the lowest-balance validator. `can_enter_core` and `enter_core` read `CORE_SIZE` again (`canEnterCore rc s core index`, `enterCore rc s core index`). ee145c6a8's free fill at no charge is gone.
- **The leak carries what left (b46f3d41e).** No validator enters during a leak, and `core_entry_balance` gains `departed` instead of resetting to 0, so the seats refill after the leak. Restated: `updateCore_of_leak` gives the checked sum `coreEntryBalance + departed`.
- Kernel controls: `admitEntrants_freeSeat` (a free seat and a budget of 64 ETH admit the 64 ETH entrant) and `admitEntrants_freeSeat_waits` (with 32 ETH it waits, and the budget is kept).
- The weak subjectivity period is unchanged; only its comments change.

**What changed from 7d9ddc33e to 0272625d3 (r705).**
- **One branch for a new validator's deposit (838e0dff4):** an XMSS deposit with a new key registers; any other new validator exits. The old rule also kept a validator whose index a registration already named; under registrations inside the registry no registration names the new index, so the two agree. `is_registered_validator` goes. The model has no deposit function; the Deposits row reads EthLib's `applyPendingDeposit` on the mirror.
- **Proposers are drawn from `get_attesting_candidates` (b471df7f2):** the same set and order as before. `getBeaconProposerIndices` now calls `getAttestingCandidates`.
- **`is_attesting_validator` goes (3795e1411):** `isAttestingValidator` is removed from the model; read membership in `getActiveValidatorIndices`.
- Not modelled: the gossip rule that ignores a target two epochs before the head state's (20877fe42) and the restored warning not to fast-confirm across the upgrade (0272625d3). The rest are refactors, docs and tests.

**What changed from 1dd41bfa6 to 7d9ddc33e (r697).**
- **Free seats refill at no charge (ee145c6a8).** A seat freed by an exit or a slashing takes the largest waiting entrant with no budget; the budget meters displacement only. `can_enter_core` and `enter_core` now act on a full core only and no longer read `CORE_SIZE` (`canEnterCore s core index`, `enterCore s core index`). The leak still blocks all entry. Kernel control: `admitEntrants_freeSeat`.
- **The WSP weighs exit churn 1, not 2/3 (ee145c6a8):** an exit also frees a core seat, which refills at once.
- 7d9ddc33e is docs only.

**What changed from ff6b25d3e to 1dd41bfa6 (r682).**
- **Three sets, not four (512002a6f).** The state holds the sets of the previous, current and next epochs. The upgrade leaves only F−1 empty.
- **Candidates are the active unslashed validators, in index order (53bf6bfad).** `is_attesting_candidate` and the registration-order list are gone; every active validator is registered.
- **No core entry during an inactivity leak (9bc9e0553).** `update_core` then keeps the previous core less non-candidates, admits no one and resets `core_entry_balance` to 0. Proved: `updateCore_of_leak`.
- **Fork choice counts a voter set (7f27e3d9f).** On time it is the union of the sets of J's epoch and the next; delayed, when J's state is more than one epoch behind the store, the core of J's epoch only. Boost and reorg thresholds read the set of the epoch after J. Model: `getForkChoiceIndices`, `calculateCommitteeFraction`, `committeeWeightOf`.
- **The proposer's inclusion reward scales orbit attesters by C/K (1dd41bfa6).** Model: `getAttesterBaseReward`, `attestationProposerReward`.
- **The gossip epoch check comes before any committee read (afb73c398).** Not modelled: the model has no gossip layer.
- Renamed: `get_smallest_core_validator_index` is now `get_lowest_balance_core_validator` (`getLowestBalanceCoreValidator`).

**Rules for every row (r551).** Orbit issuance and reward scaling are stated deterministically, and expected-value figures appear only in PQ-FORK prose. Byzantine stake in the orbit is an explicit hypothesis. There is no `sorry` and no `native_decide`, and a statement is proved, not assumed, wherever the model allows.

## Superseded at e181c0d1e: the PQ late-registration prerequisite

**Registration now ends at the upgrade (5f84c0b89),** so the ring has no late registration and no `has_finalized_registration`; the history below is kept for R2's earlier work. The late-registration design lives on `pq-fast/gloas-min-ring-late-registration`.

**The snapshot rule is false on the current model, so this port comes first.**
- **The spec:** at b002504af (pq/beacon-chain.md:2685–2713), a PQ late registration skips consolidation entries, checks the key against registrations, preregistrations and deposits, and sets `activation_eligibility_epoch = current_epoch + 1`. `has_finalized_registration` (:128–135) relies on that write: "a late registration sets the eligibility epoch to the epoch after it".
- **The model:** EthLib applies the Heze rule `processValidatorPqRegistrationRequest` at PQ (ParentPayload.lean:152), and it writes no eligibility epoch.
- **The consequence:** a validator active since long before the fork can late-register on one branch and be a candidate in the same epoch, with an unfinalized key. That is the orbit-v2 gap (:23) that the snapshot rule exists to close.
- **Routing (r556):** R2 translates the spec's PQ late registration line for line in `PqRing.Registration` (pq-ring-finality 50eacdfd1) and states the snapshot law over it. L8 ports it into EthLib proper (ParentPayload.lean:152), queued; it is the pending late-registration disjunct of `RegistrationsAppend` (r446/r450).

## Removed from the current pin

The ring removes these (sketch :27–40, :322). Their rows on pin-b002504 are not ported to the ring; each one's theorems go when the spec branch lands.

| Removed | Pin objects and rows that go |
| --- | --- |
| Attester records | `attesterRecords`, `AttesterRecord`, `getAttesterIndices`, `getAttesterRecord?`, `pruneAttesterRecords`, the 3N bound (`RecordsWellFormed.counted`, `attestingTotal`), AttesterRecordsWellFormed, AttesterRecordsEpoch, the attester-record registration law (L8), (I2) |
| Seats | `processSeatUpdates`, `getTopSeatCandidates`, `getSeatHolders`, `hasSeat`, `isSeatCandidate`, `isRefillCandidate`, the `.seats` stage and `seatPass_*` (r475, r521), `.seats` Q (r483/r494), `processSeatUpdates_of_booked`, SeatQControl (retired; last at `c9e272483`) |
| Freeze | `getEffectiveBalanceCap` / `effectiveBalanceCapOf`, `increase_frozen_effective_balance`, `get_seat_effective_balance`, the freeze overrides to the sweep, EB updates, consolidations and registry updates, the frozen-raise rows (FrozenRaiseControl, retired after `99e3a6afe`; FrozenRaiseCoverControl, retired after `39b05cbe5`; FrozenDriftControl, retired after `09036f696`), "the pending consolidations raise only reserve effective balances" |
| Handover | `moveToAttestingSet`, `replaceAttestingValidator`, `risesHandover`, F2's handover overshoot in `exitReserveBoundWithin`, HandoverBooking |
| `exit_unseated_entrants` | `exitUnseatedEntrants`, `ActivityStep.of_exitUnseatedEntrants`, NearExitTransport's `exitUnseatedEntrants_keeps`, "Removed activations" (activations return to Heze) |
| Reserve pay | `isReserveValidator`, `getReserveValidatorIndices`, `getTotalReserveBalance`, `getBaseRewardTotal`'s reserve term, the reserve potential and the reserve issuance of a run, `reserveFree`, `chained`, the paying-reserve stage |

## Owners and claims

**A lane claims a row through R1 before starting it, so that no two lanes take the same row (r564).** The Owner column records each claim and the ruling that gave it.
- **Unclaimed** rows are open.
- **Fixed by ruling** means the integrator assigned the row.
- R3 and R4 run on fradamt's box. A Caspar or Pari lane does not claim a row they hold; held forms go to R3 or R4 instead.

| Lane | Thread or side | Holds |
| --- | --- | --- |
| R2 | fradamt box, pq-ring-finality | snapshot rule, the orbit-v2 counterexample, `PqRing.Registration`, the PQ arm of `RegistrationsKept`, proposers are candidates (r588) |
| R3 | T-01a25b72-60d8 | slot well-formedness and `staleAttestingSet` (r565) |
| R4 | T-01a25b72-67f0 | admission bound, WS, departure bound with chains (r564, r565) |
| lane E | Caspar | membership well-formedness `PqRing.Membership` M1–M4 (r565) and `PqRing.CoreEntry` K1–K3, N1–N2, restated on R1's model 614fbb01a (ff6b25d3e) at e68725776, accepted by aea8 (r671); N1 control `PqRing.CoreEntryControl` |
| group 1 | Caspar | rows R4 does not hold, starting with the crossing port, after EpochExits (r565) |
| L6 | Caspar | orbit issuance, `PqRing.OrbitIssuance` (r559, r564) |
| L8 | Caspar | upgrade sets U1–U6 (r558); the PQ late-registration port into EthLib; `KeysKept` (r564) |
| lane D | Caspar | window W0–W2, citing R3's stale-slot row for W3; fast confirmation FC1/FC2 over `getSlotCommitteeOf`; the Ordering row (r564, r565, r588) |
| L5 | Caspar | the retirement map (r556); the FFG boundary link at F−1 |
| bc0d | Pari | accountable safety on the ring, excluding the Heze-tail stake (r568, r587) |
| b306 | Pari | the Heze churn arm of `RegistrationsKept`; R2 has the PQ arm (r568) |

## Carried over from the top-N work

Each family keeps its statement. The column "Ring change" says what reads differently.

| Family | Statement, informally | Sketch | Ring change | Owner |
| --- | --- | --- | --- | --- |
| Deposits | the D port: a deposit credits the balance; `applyPendingDeposit_*` at every fork | :36, :331 | the seat-replacement arms go, and an XMSS deposit registers if its key is new, whatever its balance; a new validator without a key is exited at once (e181c0d1e `apply_pending_deposit`, as in EIP-8530). EthLib's `applyPendingDeposit` has neither change; the code mirror R5 adds them. Activations revert to Heze's Electra pass with no limit, so the PQ branch of `processRegistryUpdates` (spec :1852, "no activations") is restored, and Q (an activation needs an eligibility epoch) holds again by the Electra rule. Model: `processRegistryUpdates`, with `initiateValidatorExit` booking exit churn of the attesting set | R3, over `processRegistryUpdates` and EthLib's `applyPendingDeposit` on `s.beacon` |
| Queue carry | the upgrade carries the exit and consolidation queues (`upgradeToPq_departureQueues`) | fork.md `upgrade_to_pq` at 1747ff569 | `upgradeToPqRing` no longer resets them | done in cut 3b |
| Caps and switch | EB ≤ `capBoundAt`; `capMaxAt`; the switch raises the stored cap; `capRiseExcess` | :37, :331 | the freeze goes, so the sweep, EB updates and consolidations are Heze's with key merge's `get_max_effective_balance`. The "EB above the cap is unswept" finding stays: it comes from option (g)'s stored cap (:37) | pin rows (L6); no ring work until the spec branch |
| Records from F | the upgrade's selection is the only counted set from F | :82, :303–313 | records from F become sets from F: the upgrade writes the sets of F and F+1, and an empty set for F−1 (48c8fb1c7). **Law:** every index in `core ∪ orbit` of a set from F is a candidate at that epoch (active and unslashed, hence registered) | lane E (membership, r565) |
| FFG boundary | F−1 is justified only by Heze's processing (r454) | :82, :120–121 | the same link: the upgrade writes an empty set for F−1 (48c8fb1c7); there is no pre-fork branch in `getAttestingSet` any more, so earlier epochs fail with `staleAttestingSet` | L5, `PqRing.BoundaryLink`, `work/caspar/pq-ring-boundary` off 7c6934c78 (#13/7556941253) |
| Rewards cut | the PQ arm of run-level rewards totality is cut (r488) | :282–300 | the reserve-issuance rework stops (r551). **New totality premise:** `scaleOrbitDeltas` multiplies, so it is total when `delta · orbitCandidateCount < 2^64` for each orbit delta (sketch :94: below about 10^14 Gwei) | group 1, `PqRing.OrbitScale` on `work/caspar/pq-ring-g1` off 1dfbeafa7: the `scaleOrbitDeltas` totality discharge, `delta · orbitCandidateCount < 2^64` from `C < 2^31` and the largest orbit delta (r571). C is bounded by registry growth (r574). The reward half takes `PrevSetStakeWithin` (previous-set stake ≤ 2 × current), to be discharged from R4's departure bound. L6 keeps issuance |
| Finality laws | a candidate's eligibility epoch is finalized (`finalized ≠ FAR` premises, r483) | :128–146 | gone at e181c0d1e: candidates and proposers are active and unslashed, with no finality gate, since registration ends at the upgrade | R2 |

## New with the ring

| Statement, informally | Sketch | Model name | Owner |
| --- | --- | --- | --- |
| **Membership** (`PqRing.Membership` M1–M4, `work/caspar/pq-ring-membership` off 36e2ed433). The core ⊆ attesting candidates (active and unslashed), with no duplicates; `orbit ⊆ pool = candidates \ core`, so `core ∩ orbit = ∅`; `orbit.length = min(ORBIT_SIZE, pool.length)` ≤ `ORBIT_SIZE`; `orbitCandidateCount = pool.length` | :10–14, :228–243, :330 | `updateCore`, `computeOrbit`, `computeAttestingSet`, `processAttestingSetUpdate` | lane E (membership); R3 (slots and windows) |
| **Orbit has no duplicates.** It needs `compute_shuffled_index` to be a permutation (the lemma L8 reuses for U2, r564) and the candidates to be unique. Since 53bf6bfad the candidates are registry positions in increasing order, so they are unique by construction and the run-level Nodup discharge from `RegistrationsAppend` (r570) is no longer needed. **Proved** in `PqRing.OrbitNodup` (`processAttestingSetUpdate_orbit_nodup`, `computeUpgradeAttestingSet_orbit_nodup`) with no registration premise. The model's `Nat.toUInt64` wraps a position at `2^64`, so `getAttestingCandidates_nodup` takes `RegistryIndexable` (`size ≤ 2^64`, r849), with `_of_within` forms through `RegistryWithinLimit.indexable`; EthLib's checked conversion needs none | :260–268 | `computeOrbit`, `getAttestingCandidates` | L8, M5 |
| **Core size and order.** `core.length ≤ CORE_SIZE` after an update, given it before; the core and the orbit are sorted | :178–191, :225, :266 | `enterCore`, `updateCore`, `computeOrbit` | lane E (r570) |
| **Accumulator matches the admitted entrants.** `coreEntryBalance` after an update is the budget left when an entrant waits, and 0 otherwise. During an inactivity leak no one enters and it gains `departed`, the effective balance of the core validators that left (b46f3d41e; `updateCore_of_leak`, proved; on EthLib, `updateCore_budget`) | :202–225 | `admitEntrants`, `updateCore` | lane E (membership, M1–M4); R3 (slots and windows) |
| **Core monotone in candidacy.** The core of e+1 is the core of e less non-candidates, plus entrants, less displaced members. A displaced member has the smallest EB, the highest index on a tie, and the entrant's EB is strictly larger. Kernel control: `PqRing.EnterCoreControl` | :173–191, :210–211 | `canEnterCore`, `enterCore`, `getLowestBalanceCoreValidator` | lane E |
| **No exiting entrant.** Every validator that enters the core has `exit_epoch = FAR_FUTURE_EPOCH` | :61, :149–160 | `getCoreEntrants` | lane E |
| **Slots hold their epoch.** After `initialRingState`, `upgradeAttestingSets` and each `processAttestingSetUpdate`, every slot read in the window holds that epoch's set. An in-window read succeeds, and a stale slot fails with `staleAttestingSet` | :118–125, fix (a) | `getAttestingSet`, `RingState.withSet` | R3 (r565); green at pq-ring-wf 8ed6498db8746 (r571) |
| **Accumulator bound.** `coreEntryBalance < MAX_EFFECTIVE_BALANCE_PQ` after every update, given EB ≤ `MAX_EFFECTIVE_BALANCE_PQ` | :57–59, :202–225 | `admitEntrants`, `updateCore` | R4 |
| **Entry budget.** Every entrant is charged to the budget, into a free seat or by displacement (b46f3d41e). Over Δe consecutive updates, the EB that enters the core is ≤ `coreEntryBalance₀ + Σ churn_e / 2 + Σ departed_e − coreEntryBalance_Δe`, so it is < `MAX_EFFECTIVE_BALANCE_PQ` + the churn + what left when `coreEntryBalance₀ < MAX_EFFECTIVE_BALANCE_PQ`. Proved on EthLib per step: `updateCore_budget`; the window bound is R4's (r716) (:65) | :59, :65, :194–199 | `getCoreEntryChurnLimit`, `admitEntrants` | R4 |
| **No deadlock.** A waiting entrant takes a free seat at once. Otherwise a waiting entrant of EB b with no larger waiting entrant enters within ⌈b / (churn/2)⌉ updates without an inactivity leak, if candidacy, its rank and the churn hold. A leak resets the budget, so the count restarts after it. This is deterministic; the 27–32 epochs for 8,192 ETH (:60) are prose only | :56, :60 | `admitEntrants` | R4 |
| **WS term.** The swap budget enters the WS delta at weight 1 (Neon, :47), and exit churn at 1, not 2/3, since an exit's seat refills, funded by the effective balance that left (b46f3d41e). The model's WS period totals the attesting set's stake, core and orbit, as 48c8fb1c7 does, while the pin 196f71028 totals the core's (PQ-FORK, "Open mirror gaps") | :44–54 | `computeWeakSubjectivityPeriod`, `getCoreEntryChurnLimit`, the ring churn readers | R4 |
| **Departure bound with chains** | none (pin work carried to the ring) | — | R4 |
| **Registration ends at the upgrade** (e181c0d1e, replacing the snapshot rule). No validator registers after the upgrade, and the upgrade exits every unregistered one, so every validator active from F on holds the key it had at the upgrade. A conflict whose last shared finalized checkpoint is at or after F holds the counted stake accountable; one whose last shared checkpoint is before F need not (fork.md, `upgrade_to_pq` note) | :128–146 | `computeValidators`, `upgradeToPqRing`, `getAttestingCandidates` | R2 |
| **The counterexample to orbit-v2.** Under `eligibility < epoch` (f5eee2265 beacon-chain.md:1354), one active validator late-registers key A on one branch and key B on another, and both enter the orbit | :23 | a control against orbit-v2, not this model | R2 (accepted, r563) |
| **PQ late registration in EthLib.** b002504af :2658–2713 ported into EthLib proper, with R2's translation as the reference; registrations become append-only until exit initiation; then `KeysKept` | :132–133 | `processValidatorPqRegistrationRequest` at PQ | L8 (r564) |
| **Orbit issuance, deterministic.** For one flag in one epoch, the K orbit validators' scaled rewards sum to at most C · r_max, where C = `orbitCandidateCount` and r_max is the largest unscaled orbit reward. With r_max at most the reward at b_max, the largest pool EB, which is at most the core cutoff: orbit issuance per epoch ≤ C · b_max · base reward (r551 §4). C/K expectations go in prose only | :86–100, :282–300 | `scaleOrbitDeltas`, `getTotalActiveStake`, `getBaseRewardPerIncrement`, `getEligibleValidatorIndices` | L6 (r559) |
| **Unscaled outside the orbit.** Core rewards, and inactivity penalties everywhere, are not scaled | :296–300 | `scaleOrbitDeltas`, `getFlagIndexDeltas`, `getInactivityPenaltyDeltas`, `getRewardsAndPenaltiesDeltas`, `processRewardsAndPenalties` | L6 (r559) |
| **Byzantine orbit stake is a hypothesis; accountable safety.** Safety statements take a bound on Byzantine stake in the orbit as a premise, and orbit membership is never assumed honest. ≥ ⅓ of counted stake is slashable, less the orbit weight and less one epoch's entrants (:64–67) | :64–67 | statement premise | bc0d (r568), Pari since r1013; at PQ the certificate counts the core only, so the counted stake is the core's (r1008, r1019); the counted stake excludes the Heze-tail stake (r587). L6 keeps orbit issuance and the unscaled row; group 1 keeps the crossing port |
| **Upgrade sets.** `upgradeAttestingSets` writes F and F+1: the core is the top `CORE_SIZE` entrants with no budget, the orbit is drawn from the rest, F−1 is written empty (when F is past genesis), and `coreEntryBalance = 0`. Since ff6b25d3e the upgrade also exits unregistered builders (withdrawable at the upgrade epoch), pays their pending payments that reached the quorum as withdrawals and clears the rest | :82, :303–313 | `upgradeAttestingSets`, `computeUpgradeAttestingSet`, `initialRingState`, `computeBuilders`, `computeBuilderPendingPayments`, `computeBuilderPendingWithdrawals` | L8, U1–U6 (r558) |
| **Upgrade burst.** The EB added to the core of F+2 over that of F+1 is at most one budget, not the whole top N. Only the added EB is bounded: incumbents that stop being candidates drop out free (a5f9, r570) | :65, :303 | the same plus `updateCore` | L8, U1–U6 (r558) |
| **Window.** The state holds the sets of the previous, current and next epochs (512002a6f). `getActiveValidatorIndices s e` reads only through `getAttestingSet`; the spec dropped the window assert (e181c0d1e, r588), so an out-of-window read fails `staleAttestingSet`, R3's row above, which lane D cites for W3 | :69–78, :118–125 | `getActiveValidatorIndices`, `getAttestingSet` | lane D, W0–W2 (r564, r588) |
| **Fork-choice voter set (7f27e3d9f).** `getForkChoiceIndices storeEpoch s` is the union of the sets of `s`'s epoch and the next when `s` is at most one epoch behind the store, and the core of `s`'s epoch otherwise. Every latest-message filter (attestation score, head weakness, node support, committee weight, equivocation score) reads it. `calculateCommitteeFraction` reads the set of the epoch after `s`. Laws to state: the voter set ⊆ the union of two held sets, delayed ⊆ the core; support and committee weight count the same validators. Soundness when delayed needs half the previous orbit's weight honest and voting, which is a hypothesis, not a theorem | none (spec only) | `getForkChoiceIndices`, `calculateCommitteeFraction`, `committeeWeightOf` | unclaimed (proposed: lane D) |
| **Proposer inclusion reward, deterministic (1dd41bfa6).** `getAttesterBaseReward` is the base reward times `orbitCandidateCount / len(orbit)` for an orbit attester and the base reward otherwise. So the proposer reward for an orbit attester's new flags is at most C · base reward · weight / (K · d), and over one epoch the orbit's inclusion rewards are at most C · b_max · base reward times the proposer share. C/K expectations stay in prose | :86–100 | `getAttesterBaseReward`, `addAttesterFlag`, `attestationProposerReward` | unclaimed (proposed: L6, with orbit issuance) |
| **Fast confirmation reads the slot's committees from the head's chain.** `get_slot_committee` reads them from the head's ancestor at the slot, processed to the start of the slot's epoch. The model gives the committee part, `getSlotCommitteeOf source slot`; that choice of `source` is a named hypothesis, which R5 discharges | :76–78 | `getSlotCommitteeOf`, `getBeaconCommittee`, `getCommitteeCountPerSlot` | lane D, FC1/FC2 (r564, r588) |
| **Crossing safety, reusing M6g.** Port `withoutPq` and the IndexDrift chain, and restate the upgrade and PQ drift terms for the ring (crossing section 1) | :64–67 | ring drift bound (R4) | group 1, `work/caspar/pq-ring-g1`, held until R4's drift bound (r570); it reuses upstream `pq` bb2f08e0a, not cc6c41d9a |
| **Ordering.** `process_attesting_set_update` runs after `process_proposer_lookahead` and before `process_ptc_window`, so the PTC of E+2 reads the set of E+2; the reserve, seat and freeze steps are gone (e181c0d1e `process_epoch`) | :74, :271–279 | to place in the epoch schedule (the model has no `process_epoch` yet) | lane D (r588) |
| **Proposers.** `get_beacon_proposer_indices` draws from the validators active and not slashed, in registry order; every active one holds a key (e181c0d1e) | :38 | `getBeaconProposerIndices`, `initializeProposerLookahead` | R2 (r588) |

## Crossing safety: reusing Thomas's M6g (upstream `pq` bb2f08e0a)

This section is read only and checks two questions. Sources: ethereum/EthLib `Consensus/Proofs/AccountablePq/*.lean` at cc6c41d9a, our pin, and b002504af.

**Reuse bb2f08e0a, not cc6c41d9a.** At bb2f08e0a (ethereum/consensus-specs#5627, comment 7557843814) Thomas weakened M6g's second assumption: `Run.PqEntryDriftWithin` asks only for the a priori drift bound at the PQ state, `forkDrift t high ≤ bound`, without `forkGuardAt t high` (CrossingApriori.lean:229). His new lemmas `stake_unslashedAt_le_indexDriftOn` and `forkDrift_eq_stake_of_not_guard` (:242, :279) remove the guard. If the ring's safety reuses his crossing result, it takes this weaker form, and group 1's port starts from bb2f08e0a. Points 1 and 2 below were read at cc6c41d9a; the files they name are the same at bb2f08e0a, except for that assumption.

### 1. Reuse of the drift lemmas: the Heze leg yes, the upgrade and PQ terms no

**What carries over.** `indexDriftOn_le_forkDrift_of_enterPq` bounds the Heze state that the upgrade reads by the a priori drift at x. It argues about the run before PQ (`config.withoutPq`) and does not read PQ selection. So its statement fits the ring unchanged, and so does the by-index counting (IndexDrift, QuorumIndices, IndexApriori, the evidence disjunct), if our Heze matches upstream's.

**What does not carry over.**
- **The upgrade term.** `indexDriftOn_upgradeToPq_le` and `upgradeExitStake` say that the upgrade drops only unregistered stake, because upstream's counted set at PQ is every active validator. In the ring, the counted set at F is `core ∪ orbit`, so the upgrade drops all Heze active stake outside the sets of F. The ring needs that term, call it `upgradeUnselectedStake`, in place of `2 · upgradeExitStake`.
  - M6g's form is informative only below ¼ of stake. The term is about 9% at the plateau and about 23% at Hegotá. It is about 71% in the 2,048-cap combined bad case, before the orbit is subtracted, so the statement is vacuous there. These figures come from core stake against 43.8M ETH of all stake (:50–54).
- **The PQ term.** `forkDrift t high` is the churn-paced drift. In the ring the counted set also changes by the whole orbit every epoch, and by core entries paced by the accumulator. The ring's PQ drift is therefore at most 2 · orbit stake per epoch, plus the entry budget (R4), plus exits and slashings. That is a ring lemma, not `forkDrift`.

**What would need porting.** Our fork has `forkDrift` and `forkGuardAt` (DirectSafety/Apriori/Bound.lean) but none of AccountablePq/*, DirectSafety/IndexSafety, EvidenceAt, AprioriFork or AprioriSlotPrefix, and no `withoutPq` machinery (`config.withoutPq`, `Run.withoutPq`, `advanceSlotAcross_withoutPq_of_pq`). The two PQ models differ:
- upstream `getActiveValidatorIndices` is every active validator at every fork, and its PQ state has preregistrations and an aggregation-committee window;
- ours has Heze `validatorPqRegistrations`, and attester records at PQ, which become the ring.

**Group 1 claims it (r570), on `work/caspar/pq-ring-g1`, held** until R4's ring drift bound exists, which it plugs into. **The port is roughly:** `withoutPq` plus IndexDrift, QuorumIndices, IndexSafety, EvidenceAt, DriftBridge and IndexApriori, reused as they are. UpgradeDrift and the second half of CrossingApriori would then be rewritten for the ring's upgrade and PQ drift.

**The model difference that blocks plain reuse:** the counted set at PQ is a selection, not the active set.

**One gain over upstream.** AcrossPq says that a pair of votes under keys that differ between the branches is attributable, not slashable in protocol. With the snapshot rule and the late-registration port, keys counted at PQ agree on branches that share the registration's finalized checkpoint. So PQ–PQ pairs become slashable (R2). Heze BLS vs PQ XMSS pairs across F still have no in-protocol slashing.

### 2. Discharging the tail assumptions: neither follows from the snapshot rule

**`RegistrationsKept`: not before PQ; the PQ arm may follow from the append-only rule.**
- **Before PQ it stays an assumption.** As M6g states it, `RegistrationsKeptAt` reads only Heze states, from x to the state the upgrade reads. Before PQ, `removeValidatorPqRegistration` (Mutators.lean:164–170) drops a registration when an exit or a consolidation starts (`initiateValidatorExit`, Requests.lean:155). So "registered at x and still active at the upgrade, hence still registered" fails in our fork as it does upstream. The snapshot rule is a PQ-side rule and says nothing about these removals.
- **At PQ the registration stays.** From PQ, `removeValidatorPqRegistration` keeps the list (Mutators.lean:169; spec b002504af :1546, :1575, r567). With the late-registration port, registrations are append-only up to exit initiation (r564). So a PQ-side arm, an index registered at a PQ state keeps its registration at every later state of the run, may follow from `RegistrationsAppend` alone. A ring crossing statement whose x is at or after F would then need no `RegistrationsKept` premise. **R2 states this PQ arm: a registration kept through exit (r568).**
- **Superseded in cut 3c:** the PQ state holds no registration lists (`3d396fa7a`), so `RegistrationsAppend` and its module are removed, and this PQ arm has no list to read (PQ-FORK.md, "The PQ state holds no registration lists").
- **The churn term for the Heze arm, b306 (r568), hold lifted:** bound the stake that loses its registration in the window by the exit and consolidation churn booked in it, through our near exit reserve bound `Run.exitReserveWithin_le`. That turns the assumption into a churn term.

**`PqEntryDriftWithin`: no, and it stays an explicit assumption.** We do not plan to discharge it. Thomas estimates that deriving the drift at t from x is work on the scale of DirectSafety, about 20 run invariants.
- At bb2f08e0a it is only `forkDrift t high ≤ bound`, with no guard half.
- In the ring the assumed quantity is the ring drift bound at the PQ state: the entry budget (R4) plus the core and orbit well-formedness and orbit size (R3). The churn-paced `forkDrift` is the wrong drift for the ring (point 1), and finality does not bound it.

**The role of R2's finality lemma** is the key question, not the drift: it makes a counted index carry one key on both branches. The upstream port could then count by key again for PQ quorums, which `DriftBridge` already relates to the by-index count while keys are kept.

**Coordination:** the integrator forwarded this section, the late-registration prerequisite and the Heze removal at exit start to R2 (r556).
