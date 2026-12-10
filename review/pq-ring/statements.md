# PQ ring: statement sets

This is the list of properties EthLib states for the core + orbit ring (#13 r551). The design is pq-cl `investigations/uniform-dynasties/orbit-structure.md` at a28d10b ("the sketch"; `:N` is a line of that file). The model is `PqRing.Model` ([`PqRing/Model.lean`](PqRing/Model.lean)), on `work/fradamt/pq-ring-model`.

The model is a sketch until the consensus-specs ring branch lands. `AttestingSet.epoch` and `getAttestingSet` are provisional (fix (a), r555).

**Rules for every row (r551).** Orbit issuance and reward scaling are stated deterministically, and expected-value figures appear only in PQ-FORK prose. Byzantine stake in the orbit is an explicit hypothesis. There is no `sorry` and no `native_decide`, and a statement is proved, not assumed, wherever the model allows.

## A prerequisite the model lacks: PQ late registration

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
| Seats | `processSeatUpdates`, `getTopSeatCandidates`, `getSeatHolders`, `hasSeat`, `isSeatCandidate`, `isRefillCandidate`, the `.seats` stage and `seatPass_*` (r475, r521), `.seats` Q (r483/r494), `processSeatUpdates_of_booked`, SeatQControl |
| Freeze | `getEffectiveBalanceCap` / `effectiveBalanceCapOf`, `increase_frozen_effective_balance`, `get_seat_effective_balance`, the freeze overrides to the sweep, EB updates, consolidations and registry updates, the frozen-raise rows (FrozenRaiseControl, FrozenRaiseCoverControl, FrozenDriftControl), "the pending consolidations raise only reserve effective balances" |
| Handover | `moveToAttestingSet`, `replaceAttestingValidator`, `risesHandover`, F2's handover overshoot in `exitReserveBoundWithin`, HandoverBooking |
| `exit_unseated_entrants` | `exitUnseatedEntrants`, `ActivityStep.of_exitUnseatedEntrants`, NearExitTransport's `exitUnseatedEntrants_keeps`, "Removed activations" (activations return to Heze) |
| Reserve pay | `isReserveValidator`, `getReserveValidatorIndices`, `getTotalReserveBalance`, `getBaseRewardTotal`'s reserve term, the reserve potential and the reserve issuance of a run, `reserveFree`, `chained`, the paying-reserve stage |

## Carried over from the top-N work

Each family keeps its statement. The column "Ring change" says what reads differently.

| Family | Statement, informally | Sketch | Ring change |
| --- | --- | --- | --- |
| Deposits | the D port: a deposit credits the balance; `applyPendingDeposit_*` at every fork | :36, :331 | the seat-replacement arms go. Activations revert to Heze's Electra pass with no limit, so the PQ branch of `processRegistryUpdates` (spec :1852, "no activations") is restored, and Q (an activation needs an eligibility epoch) holds again by the Electra rule |
| Queue restart | the departure queues restart at the upgrade (`crossing_queueCarry`, possibly restorable) | none (fork.md unchanged) | none |
| Caps and switch | EB ≤ `capBoundAt`; `capMaxAt`; the switch raises the stored cap; `capRiseExcess` | :37, :331 | the freeze goes, so the sweep, EB updates and consolidations are Heze's with key merge's `get_max_effective_balance`. The "EB above the cap is unswept" finding stays: it comes from option (g)'s stored cap (:37) |
| Records from F | the upgrade's selection is the only counted set from F | :82, :303–313 | records from F become sets from F: the upgrade writes the sets of F and F+1, and F−2, F−1 stay empty. **Law:** every index in `core ∪ orbit` of a set from F is registered and a candidate at that epoch (lane E) |
| FFG boundary | F−1 is justified only by Heze's processing (r454) | :82, :120–121 | the same link: `getAttestingSet` returns the empty set before `fork.epoch`, and the sets of F−2 and F−1 are empty |
| Rewards cut | the PQ arm of run-level rewards totality is cut (r488) | :282–300 | the reserve-issuance rework stops (r551). **New totality premise:** `scaleOrbitDeltas` multiplies, so it is total when `delta · orbitCandidateCount < 2^64` for each orbit delta (sketch :94: below about 10^14 Gwei). L6 states it, with the issuance bound below |
| Finality laws | a candidate's eligibility epoch is finalized (`finalized ≠ FAR` premises, r483) | :128–146 | `is_refill_candidate`'s finality test becomes `has_finalized_registration`, shared by the core, the orbit and proposers. See the snapshot rule below |

## New with the ring

| Owner | Statement, informally | Sketch | Model name |
| --- | --- | --- | --- |
| lane E / R3 | **Core and orbit split.** `core ∩ orbit = ∅`; each list has no duplicates and is sorted; `core.length ≤ MAX_ACTIVE_VALIDATORS`; `orbit.length = min(ORBIT_SIZE, orbitCandidateCount)`; `orbit ⊆ pool = candidates \ core` | :10–14, :228–243, :330 | `computeCore`, `computeOrbit`, `processAttestingSetUpdate` |
| lane E / R3 | **Core monotone in candidacy.** The core of e+1 is the core of e less non-candidates, plus entrants, less displaced members. A displaced member has the smallest EB, the highest index on a tie, and the entrant's EB is strictly larger | :173–191, :210–211 | `canEnterCore`, `enterCore`, `getSmallestCoreValidatorIndex` |
| lane E / R3 | **No exiting entrant.** Every validator that enters the core has `exit_epoch = FAR_FUTURE_EPOCH` | :61, :149–160 | `getCoreEntrants` |
| group 1 / R4 | **Accumulator bound.** `coreEntryBalance < MAX_EFFECTIVE_BALANCE_PQ` after every update, given EB ≤ `MAX_EFFECTIVE_BALANCE_PQ`; it is 0 when no entrant waits | :57–59, :202–225 | `admitEntrants`, `computeCore` |
| group 1 / R4 | **Entry budget.** Over Δe consecutive updates, the EB that enters the core is ≤ `coreEntryBalance₀ + Σ churn_e / 2 − coreEntryBalance_Δe`, so it is < `MAX_EFFECTIVE_BALANCE_PQ + Δe · max churn / 2`. In one epoch it is < `MAX_EFFECTIVE_BALANCE_PQ` + one budget (:65) | :59, :65, :194–199 | `getCoreEntryBudget`, `admitEntrants` |
| group 1 / R4 | **No deadlock.** A waiting entrant of EB b with no larger waiting entrant enters within ⌈b / (churn/2)⌉ updates, if candidacy, its rank and the churn hold. This is deterministic; the 27–32 epochs for 8,192 ETH (:60) are prose only | :56, :60 | `admitEntrants` |
| group 1 / R4 | **WS term.** The swap budget enters the WS delta at weight 1 (Neon, :47); the WS period on core stake | :44–54 | proposed `getActiveValidatorIndices`-based total |
| R2 | **Snapshot rule.** `isAttestingCandidate s i e → hasFinalizedRegistration s i`, and with the late-registration port, the key registered at the finalized epoch is the key counted. So two branches that share a finalized checkpoint at or after the registration count one key per validator, and an equivocation is slashable | :128–146, :38–39 | `isAttestingCandidate`, `hasFinalizedRegistration` |
| R2 | **The counterexample to orbit-v2.** Under `eligibility < epoch` (f5eee2265 beacon-chain.md:1354), one active validator late-registers key A on one branch and key B on another, and both enter the orbit | :23 | a control against orbit-v2, not this model |
| L6 | **Orbit issuance, deterministic.** For one flag in one epoch, the K orbit validators' scaled rewards sum to at most C · r_max, where C = `orbitCandidateCount` and r_max is the largest unscaled orbit reward. With r_max at most the reward at b_max, the largest pool EB, which is at most the core cutoff: orbit issuance per epoch ≤ C · b_max · base reward (r551 §4). C/K expectations go in prose only | :86–100, :282–300 | `scaleOrbitDeltas`, `RingState.previousSet` |
| L6 | **Unscaled outside the orbit.** Core rewards, and inactivity penalties everywhere, are not scaled | :296–300 | `scaleOrbitDeltas` |
| L6 | **Byzantine orbit stake is a hypothesis.** Safety statements take a bound on Byzantine stake in the orbit as a premise, and orbit membership is never assumed honest. Accountable safety: ≥ ⅓ of counted stake is slashable, less the orbit weight and less one epoch's entrants (:64–67) | :64–67 | statement premise |
| L8 | **Upgrade sets.** `upgradeAttestingSets` writes F and F+1: the core is the top `MAX_ACTIVE_VALIDATORS` entrants with no budget, the orbit is drawn from the rest, F−2 and F−1 are empty, and `coreEntryBalance = 0` | :82, :303–313 | `upgradeAttestingSets`, `upgradeAttestingSet`, `initialRingState` |
| L8 | **Upgrade burst.** The core of F+2 differs from that of F+1 by at most one budget, not the whole top N | :65, :303 | the same plus `computeCore` |
| lane D | **Window.** `getActiveValidatorIndices s e` is defined for `current − 2 ≤ e ≤ current + MIN_SEED_LOOKAHEAD + 1`, and `getAttestingSet` never returns another epoch's set (fix (a)) | :69–78, :118–125 | `getActiveValidatorIndices`, `getAttestingSet` |
| lane D | **Fast confirmation reads the pulled-up head state** (`get_slot_committee`), so it never asks a ring outside its window | :76–78 | not in the model yet; waits for the spec's fork-choice override |
| lane D | **Ordering.** `process_attesting_set_update` runs after the EB updates and before `process_ptc_window`, so the PTC of E+2 reads the set of E+2 | :74, :271–279 | to place in the epoch schedule when the spec lands |
| L8 / R2 | **Proposers are candidates.** A proposer at PQ has a finalized registration, as the core and the orbit do | :38 | waits for the spec's proposer rule |

## Crossing safety: reusing Thomas's M6g (upstream `pq` cc6c41d9a)

This section is read only and checks two questions. Sources: ethereum/EthLib `Consensus/Proofs/AccountablePq/*.lean` at cc6c41d9a, our pin, and b002504af.

### 1. Reuse of the drift lemmas: the Heze leg yes, the upgrade and PQ terms no

**What carries over.** `indexDriftOn_le_forkDrift_of_enterPq` bounds the Heze state that the upgrade reads by the a priori drift at x. It argues about the run before PQ (`config.withoutPq`) and does not read PQ selection. So its statement fits the ring unchanged, and so does the by-index counting (IndexDrift, QuorumIndices, IndexApriori, the evidence disjunct), if our Heze matches upstream's.

**What does not carry over.**
- **The upgrade term.** `indexDriftOn_upgradeToPq_le` and `upgradeExitStake` say that the upgrade drops only unregistered stake, because upstream's counted set at PQ is every active validator. In the ring, the counted set at F is `core ∪ orbit`, so the upgrade drops all Heze active stake outside the sets of F. The ring needs that term, call it `upgradeUnselectedStake`, in place of `2 · upgradeExitStake`.
  - M6g's form is informative only below ¼ of stake. The term is about 9% at the plateau and about 23% at Hegotá. It is about 71% in the 2,048-cap combined bad case, before the orbit is subtracted, so the statement is vacuous there. These figures come from core stake against 43.8M ETH of all stake (:50–54).
- **The PQ term.** `forkDrift t high` is the churn-paced drift. In the ring the counted set also changes by the whole orbit every epoch, and by core entries paced by the accumulator. The ring's PQ drift is therefore at most 2 · orbit stake per epoch, plus the entry budget (R4), plus exits and slashings. That is a ring lemma, not `forkDrift`.

**What would need porting.** Our fork has `forkDrift` and `forkGuardAt` (DirectSafety/Apriori/Bound.lean) but none of AccountablePq/*, DirectSafety/IndexSafety, EvidenceAt, AprioriFork or AprioriSlotPrefix, and no `withoutPq` machinery (`config.withoutPq`, `Run.withoutPq`, `advanceSlotAcross_withoutPq_of_pq`). The two PQ models differ:
- upstream `getActiveValidatorIndices` is every active validator at every fork, and its PQ state has preregistrations and an aggregation-committee window;
- ours has Heze `validatorPqRegistrations`, and attester records at PQ, which become the ring.

**On hold (r556)** until R3/R4's ring drift bound exists, which it plugs into. **The port is roughly:** `withoutPq` plus IndexDrift, QuorumIndices, IndexSafety, EvidenceAt, DriftBridge and IndexApriori, reused as they are. UpgradeDrift and the second half of CrossingApriori would then be rewritten for the ring's upgrade and PQ drift.

**The model difference that blocks plain reuse:** the counted set at PQ is a selection, not the active set.

**One gain over upstream.** AcrossPq says that a pair of votes under keys that differ between the branches is attributable, not slashable in protocol. With the snapshot rule and the late-registration port, keys counted at PQ agree on branches that share the registration's finalized checkpoint. So PQ–PQ pairs become slashable (R2). Heze BLS vs PQ XMSS pairs across F still have no in-protocol slashing.

### 2. Discharging the tail assumptions: neither follows from the snapshot rule

**`RegistrationsKept`: no.** It concerns Heze states between x and the upgrade slot. Our Heze removes a registration when an exit or a consolidation starts (`removeValidatorPqRegistration`, Mutators.lean:164, called from `initiateValidatorExit` and Requests.lean:155). So "registered at x and still active at the upgrade, hence still registered" fails in our fork as it does upstream. The snapshot rule is a PQ-side rule and says nothing about Heze removals.
- **An unchecked candidate, on hold (r556):** bound the stake that loses its registration in the window by the exit and consolidation churn booked in it, through our near exit reserve bound `Run.exitReserveWithin_le`. That turns the assumption into a churn term.

**`PqEntryDriftWithin`: no, and in the ring it is replaced rather than discharged.** Its `forkDrift t high ≤ bound` is the wrong drift for the ring (point 1). The ring's PQ drift bound comes from the entry budget (R4) and the core/orbit well-formedness and orbit size (R3), not from finality. Its `forkGuardAt t high` half stays a run condition.

**The role of R2's finality lemma** is the key question, not the drift: it makes a counted index carry one key on both branches. The upstream port could then count by key again for PQ quorums, which `DriftBridge` already relates to the by-index count while keys are kept.

**Coordination:** the integrator forwarded this section, the late-registration prerequisite and the removal at exit start to R2 (r556).
