module

public import EthLib.Consensus.Proofs.Transition.Totality.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.Totality.EpochAltair
public import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead
public import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.Totality.Supply
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
public import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
import EthLib.Consensus.Proofs.Transition.Totality.IzarEpochFrames
import EthLib.Consensus.Proofs.Transition.Totality.PendingBalancesPq
import EthLib.Consensus.Proofs.Transition.Totality.PendingDepositsPq
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositPostconditions
import EthLib.Consensus.Proofs.Transition.Totality.RegistryPq
import EthLib.Consensus.Proofs.Transition.AttestingSetUpdateTotal
import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound

/-!
# Proofs: the epoch transition succeeds from Electra

From Electra the epoch also drains the queues of deposits and consolidations.

From Fulu it moves the lookahead of proposers.

From Gloas it pays builders and moves the window of payload timeliness committees.

From Heze it skips the reset of the deposit votes.

The supply and the size of the registry stay bounded from the start, so the draws can succeed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The stages of the epoch before the sync committee update. -/
abbrev readyStages : List EpochStage := prefixStages ++ middleStages ++ [.participation]

/-- From PQ, what the epoch reads beyond the bounds that hold at every fork.

- The ring window holds the sets of the epochs around the current one.
  Their members are in the registry.
  Every stage before the attesting-set update keeps both.
- At the state after the scores, the orbit fits its issuance bound and its scaling.
  At that state the base reward has room.
  See `supply_le_of_head` and `processRewardsAndPenalties_total`.
  The one scenario assumption inside is `PrevSetStakeWithin`.
- The core entry budget is at most three times `MAX_EFFECTIVE_BALANCE_IZAR`, as on a run.
  That bound is `CoreEntryWithin`.
  Before the attesting-set update, these fit 64 bits together:
  three times that balance and one exit churn ceiling, which counts the effective balances.
- After that update, the draws of the payload committees of the epoch it writes end. -/
structure PqEpochInputs (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (pq : .pq ≤ fork) (cap budget scale count bound : Nat) :
    Prop where
  window : RingWindow preset
  inRange : AttestingSetsInRange state
  nodup : AttestingSetsNodup state
  ring : RingHolds state (getCurrentEpoch state).toNat
  fits : AttestingSetFits preset config
  head : ∀ scored, EpochTrace (action config checks) [.justification, .inactivity] state scored →
    OrbitHeadFit config scored pq count bound ∧ OrbitScaleFit scored pq scale ∧
      BaseRewardRoom scored
  rewardsFit : preset.baseRewardCeiling cap * 26 < 2 ^ 38 * 64 ∧
    preset.rewardsCeilingPq budget scale cap < 2 ^ 64
  -- At the state after the scores, each flag's checked numerator fits 64 bits.
  --
  -- It reads the participating balance of the previous attesting set (`PqFlagNumeratorFits`).
  numerator : ∀ scored,
    EpochTrace (action config checks) [.justification, .inactivity] state scored →
      PqFlagNumeratorFits config scored cap
  coreEntry : (state.coreEntryBalance pq).toNat ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  movedRoom : ∀ moved,
    run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
        .ok moved →
      3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + exitChurnCeiling config moved < 2 ^ 64
  ptcEnd : ∀ updated,
    run (action config checks)
        (readyStages ++ [.syncCommittees, .proposerLookahead, .attestingSetUpdate]) state =
      .ok updated →
      (∀ validator ∈ updated.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      updated.validators.data.size ≤ 2 ^ 40 →
      (ptcSize preset fork).toNat * updated.validators.data.size < 2 ^ 64 →
      PtcDrawsEnd updated (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)

/-- The pending consolidations move balances only: the pass keeps the registry at every fork. -/
private theorem passPendingConsolidations_validators {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state after : BeaconState preset fork}
      {read : Nat}, passPendingConsolidations nextEpoch state consolidations = .ok (after, read) →
      after.validators = state.validators
  | [], state, after, read, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    rw [computed.1]
  | c :: rest, state, after, read, computed => by
    simp only [passPendingConsolidations, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i source _
    split at computed
    · split at computed
      · cases computed
      rename_i pair passed
      obtain ⟨after', read'⟩ := pair
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      rw [← computed.1]
      exact passPendingConsolidations_validators passed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      rw [computed.1]
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i pair passed
    obtain ⟨after', read'⟩ := pair
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    rw [← computed.1, passPendingConsolidations_validators passed,
      increaseBalance_validators (liftAccessor_ok.mp raisedOk),
      decreaseBalance_validators (liftAccessor_ok.mp loweredOk)]

/-- The pending consolidations keep the registry at every fork. -/
private theorem processPendingConsolidations_validators {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} (computed : processPendingConsolidations state electra = .ok after) :
    after.validators = state.validators := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i pair passed
  obtain ⟨passedState, read⟩ := pair
  cases computed
  exact (passPendingConsolidations_validators passed :)

/-- A trace of stages other than the attesting-set update keeps:

- the members of the sets in the registry;
- the sets without repeats;
- the window of a ring. -/
private theorem sets_of_trace {config : Config} {checks : SignatureChecks}
    {stages : List EpochStage} {s t : BeaconState preset fork} {c : Nat} (altair : .altair ≤ fork)
    (absent : ∀ k ∈ stages, k ≠ .attestingSetUpdate)
    (trace : EpochTrace (action config checks) stages s t)
    (inRange : AttestingSetsInRange s) (ring : RingHolds s c) (nodup : AttestingSetsNodup s) :
    AttestingSetsInRange t ∧ RingHolds t c ∧ AttestingSetsNodup t := by
  have sets : SetsKept s t := setsKept_epochTrace absent trace
  refine ⟨AttestingSetsInRange.of_kept sets (stepKeeps_epochTrace altair trace).1 inRange,
    ring.of_setsKept sets, fun pq e set ok => ?_⟩
  rw [sets.getAttestingSet_eq] at ok
  exact nodup pq e set ok

/-- Take a window of a ring at the epoch of another state with the same epoch.

It is the window of its own epoch. -/
private theorem ring_at {s t : BeaconState preset fork}
    (hold : RingHolds t (getCurrentEpoch s).toNat) (same : getCurrentEpoch t = getCurrentEpoch s) :
    RingHolds t (getCurrentEpoch t).toNat :=
  RingHolds.window_eq (by rw [same]) hold

/-- A stage other than the attesting-set update keeps:

- the members of the sets in the registry;
- the window of a ring. -/
private theorem sets_of_action {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork} {c : Nat} (altair : .altair ≤ fork)
    (other : stage ≠ .attestingSetUpdate) (ok : action config checks stage s = .ok t)
    (inRange : AttestingSetsInRange s) (ring : RingHolds s c) :
    AttestingSetsInRange t ∧ RingHolds t c :=
  have sets := setsKept_epochStage other ok
  ⟨AttestingSetsInRange.of_kept sets (stepKeeps_epochTrace altair (.cons ok .nil)).1 inRange,
    ring.of_setsKept sets⟩

/-- Deposits applied in order keep each effective balance below a bound that exceeds each amount.

A new validator takes at most the amount of its deposit. -/
private theorem foldlM_applyPendingDeposit_effectiveBalance_lt {config : Config}
    {checks : SignatureChecks} {bound : Nat} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset fork},
      deposits.foldlM (applyPendingDeposit config checks) state = .ok after →
      (∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < bound) →
      (∀ deposit ∈ deposits, deposit.amount.toNat < bound) →
      ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < bound :=
  fun computed old amounts => foldlM_ok_invariant_of_mem
    (fun s : BeaconState preset fork => ∀ v ∈ s.validators.data, v.effectiveBalance.toNat < bound)
    (fun _ deposit _ member held applied => by
      rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
        ⟨_, added, addedOk, same |
          ⟨_, _, _, -, position, read, -, written⟩⟩
      · exact held
      · rw [increaseBalance_validators raised]
        exact held
      rotate_left 1
      -- From PQ an exit at once writes only the exit fields of the validator added.
      · intro validator member'
        rw [(exitAtOnce_spec addedOk position read written).1] at member'
        rcases Array.mem_push.mp member' with member' | rfl
        · exact held validator member'
        · exact Nat.lt_of_le_of_lt
            (UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le _ _ _))
            (amounts deposit member)
      -- A new validator keeps the validators before it.
      · rw [same]
        have pushed := addValidatorToRegistry_validators_eq_push addedOk
        intro validator member'
        have inAdded : validator ∈ added.validators.data := member'
        rw [pushed] at inAdded
        rcases Array.mem_push.mp inAdded with member' | rfl
        · exact held validator member'
        · exact Nat.lt_of_le_of_lt
            (UInt64.le_iff_toNat_le.mp (validatorOfDeposit_effectiveBalance_le _ _ _))
            (amounts deposit member))
    old computed

/-- From Electra, the pending deposits keep each effective balance below a bound.

The bound must be above each effective balance and above the sum of the queue. -/
private theorem processPendingDeposits_effectiveBalance_lt {config : Config}
    {checks : SignatureChecks} {electra : .pectra ≤ fork} {after : BeaconState preset fork}
    {bound : Nat} (computed : processPendingDeposits config checks state electra = .ok after)
    (old : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < bound)
    (queued : pendingDepositSum state < bound) :
    ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < bound := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  refine (foldlM_applyPendingDeposit_effectiveBalance_lt (after := run.next) run.applies old
    fun deposit member => ?_ :)
  have inQueue : deposit ∈ (state.pendingDeposits electra).data.toList := by
    rw [run.split]
    exact List.mem_append_left _ (run.appliedSublist.subset member)
  have le : deposit.amount.toNat ≤ pendingDepositSum state := by
    unfold pendingDepositSum
    simp only [electra, ↓reduceDIte, pendingAmount]
    exact List.le_sum_of_mem (List.mem_map_of_mem inQueue)
  omega

/-- A write of a validator keeps the bound on the stored maxima.

The validator written must meet the bound. -/
private theorem storedBound_setValidatorAt {s t : BeaconState preset fork} {position : Nat}
    {validator : Validator} (written : s.setValidatorAt position validator = .ok t)
    (own : validator.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (stored : ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok written
  intro v member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact stored v old
  · exact own

/-- From Electra, the registry updates keep the bound on the stored maxima.

They write only the epochs of a validator. -/
private theorem storedBound_processRegistryUpdates {config : Config} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (computed : processRegistryUpdates config s = .ok t)
    (stored : ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  refine processRegistryUpdates_invariant_of_electra electra
    (fun s : BeaconState preset fork => ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) ?_ stored computed
  intro _ _ current index next held step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨validator, found, step⟩ := step
  have own := held validator (Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp found))
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, written⟩ := step
    exact storedBound_setValidatorAt written own held
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨exiting, _, exited⟩ := step
    -- An exit writes the exit epochs, after a queue update that keeps the registry.
    obtain ⟨old, read, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, -, written⟩⟩ :=
      initiateValidatorExit_ok exited
    · exact held
    · have same : queued.validators = current.validators :=
        (exitEpochAndUpdateChurnAtFork_validators queue).1
      obtain ⟨_, rfl⟩ := setValidator_ok written
      intro v member
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, same]
        at member
      rcases Array.mem_or_eq_of_mem_set member with kept | rfl
      · exact held v kept
      · exact held old (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp read))
  split at step
  · rw [liftAccessor_ok] at step
    exact storedBound_setValidatorAt step own held
  · simp only [pure, Except.pure, Except.ok.injEq] at step
    exact step ▸ held

/-- From Izar, the pending deposits keep the bound on the stored maxima.

A new validator stores at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
private theorem storedBound_processPendingDeposits {config : Config} {checks : SignatureChecks}
    (izar : .izar ≤ fork) {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s electra = .ok t)
    (stored : ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  unfold processPendingDepositsAtFork at computed
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  exact (foldlM_ok_invariant (fun s : BeaconState preset fork => ∀ v ∈ s.validators.data,
    v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fun _ deposit _ held applied => by
      have new := getValidatorFromDeposit_maxEffectiveBalance_le_izar (preset := preset) izar
        (pubkey := validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials)
        (credentials := deposit.withdrawalCredentials) (amount := deposit.amount)
        (xmssPubkey := (depositRecordKeys fork deposit).1)
        (vrfRoot := (depositRecordKeys fork deposit).2)
      rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
        ⟨_, added, addedOk, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
      · exact held
      · rw [increaseBalance_validators raised]
        exact held
      · rw [addValidatorToRegistry_validators_eq_push addedOk]
        intro v member
        rcases Array.mem_push.mp member with old | rfl
        · exact held v old
        · exact new
      -- An exit at once writes only the exit fields of the validator added.
      · rw [(exitAtOnce_spec addedOk position read written).1]
        intro v member
        rcases Array.mem_push.mp member with old | rfl
        · exact held v old
        · exact new)
    stored run.applies :)

/-- The largest effective balance of a validator of the registry is at most the cap of the draws.

The caps of the preset must be ordered.

From Izar it is the stored maximum, which `stored` bounds for the validators of the registry. -/
private theorem maxEffectiveBalanceAtFork_le_drawCap (order : CapOrder preset)
    {state : BeaconState preset fork}
    (stored : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {validator : Validator} (member : validator ∈ state.validators.data) :
    (maxEffectiveBalanceAtFork preset fork validator).toNat ≤ drawCap preset fork := by
  by_cases izar : .izar ≤ fork
  · simp only [maxEffectiveBalanceAtFork, drawCap, izar, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mp (stored izar validator member)
  · rw [drawCap_eq_capMaxAt]
    exact UInt64.le_iff_toNat_le.mp
      (maxEffectiveBalanceAtFork_le_capMaxAt order (Nat.lt_of_not_le izar) validator)

/-- The cap law of a validator is at most the cap of the draws. -/
private theorem capBoundAt_le_drawCap (order : CapOrder preset) (validator : Validator) :
    (capBoundAt preset fork validator).toNat ≤ drawCap preset fork := by
  rw [drawCap_eq_capMaxAt]
  exact UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt order fork validator)

/-- From Electra, the pending deposit stage succeeds, at PQ with the PQ applicator. -/
private theorem pendingDepositsStage_total {config : Config} {checks : SignatureChecks}
    (s : BeaconState preset fork) (electra : .pectra ≤ fork)
    (configPositive : config.DivisorsPositive)
    -- The churn of deposits and the new effective balances are rounded to the increment.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (loaded : registryLoad s ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (matched : BalancesMatch s) (sized : ParticipationMatches s) (scored : InactivityScoresMatch s)
    (capped : EffectiveBalancesCapped s)
    -- The supply bound of the epoch keeps the balances plus the queue below `2^63`.
    (funded : balanceSum s + pendingDepositSum s < 2 ^ 63)
    -- The effective balances plus one increment, times three, fit in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum s) < 2 ^ 64)
    (churned : (s.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    (fits : (getCurrentEpoch s).toNat + 1 < 2 ^ 64)
    (finalized : s.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The first activation epoch plus the withdrawability delay is below `2^64 - 1`.
    (exitRoom : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- From PQ the churn reads the held attesting set of the current epoch, inside the registry.
    (active : .pq ≤ fork → ∀ i ∈ getActiveValidatorIndices s (getCurrentEpoch s),
      i.toNat < s.validators.data.size)
    (held : .pq ≤ fork → AttestingSetHeld s (getCurrentEpoch s)) :
    ∃ deposited, action config checks .pendingDeposits s = .ok deposited ∧
      registryLoad deposited ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      BalancesMatch deposited ∧ ParticipationMatches deposited ∧
      InactivityScoresMatch deposited ∧ EffectiveBalancesCapped deposited ∧
      MutatorFrame s deposited ∧
      deposited.pendingConsolidations electra = s.pendingConsolidations electra ∧
      -- The step keeps the effective balances below `2^63` and the summaries.
      ((∀ validator ∈ s.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) →
        ∀ validator ∈ deposited.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) ∧
      deposited.historicalSummaries = s.historicalSummaries ∧
      -- The effective balances plus the queue do not grow.
      effectiveBalanceSum deposited + pendingDepositSum deposited ≤
        effectiveBalanceSum s + pendingDepositSum s := by
  by_cases pq : .pq ≤ fork
  · have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    -- From b002504af a deposit books no consolidation churn, so the cursor needs no room.
    obtain ⟨deposited, ok, loaded', matched', sized', scored', capped', frame, consolidations⟩ :=
      processPendingDepositsPq_total config checks s pq configPositive.churnGloas increment loaded
        matched sized scored capped (by omega) (by omega) churned fits finalized (active pq)
        (held pq) (by omega)
    exact ⟨deposited, action_cases.mpr (by simp only [Edge, electra, ↓reduceDIte]; exact ok),
      loaded', matched', sized', scored', capped', frame, congrFun consolidations electra,
      fun old => processPendingDepositsPq_effectiveBalance_lt pq ok old (by omega),
      (processPendingDepositsPq_history pq ok).2.2,
      processPendingDepositsPq_effectiveSupply_le pq ok matched sized scored capped⟩
  · have before : fork < .pq := Nat.lt_of_not_le pq
    obtain ⟨deposited, ok, loaded', matched', -, -, consolidations, -, sized', scored', -,
      capped'⟩ := processPendingDeposits_total config checks s electra
        (by split <;> first | exact configPositive.churnGloas | exact configPositive.churn)
        increment loaded matched sized scored capped (by omega) (by omega) churned fits finalized
        (fun _ member => lt_size_of_mem_getActiveValidatorIndices
          (AttestingSetsInRange.of_lt before s) member)
        (AttestingSetHeld.of_lt before s _)
        -- From Izar the exit of a legacy deposit reads the room of the epoch.
        (fun _ => by omega)
    refine ⟨deposited, action_cases.mpr (by
        simp only [Edge, electra, ↓reduceDIte,
          processPendingDepositsAtFork_of_before _ _ _ _ before]
        exact ok), loaded', matched', sized', scored', capped', frame_processPendingDeposits ok,
      consolidations, fun old => processPendingDeposits_effectiveBalance_lt ok old (by omega),
      (processPendingDeposits_history ok).2.2, processPendingDeposits_effectiveSupply_le ok⟩

/-- From Electra, the epoch transition succeeds under bounds on the state and the PQ inputs. -/
private theorem processEpoch_total_core {config : Config} {checks : SignatureChecks}
    {cap budget scoreBound ceiling : Nat}
    -- The vector of slashed balances is not empty.
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- The vector of mixes is not empty.
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- From PQ the epoch reads the ring, the orbit and the room of the entry budget.
    (scale count bound : Nat)
    (pqInputs : ∀ pq : .pq ≤ fork, PqEpochInputs config checks state pq cap budget scale count bound)
    -- The divisors of the preset are positive.
    (positive : preset.DivisorsPositive)
    -- The divisors of the configuration are positive.
    (configPositive : config.DivisorsPositive)
    -- An epoch has two slots at least, and the block roots reach the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The hysteresis bands of the preset are below `2^63`.
    (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFit preset config cap budget (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat) ∨
      RewardsFitRoot preset config cap budget (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat) 0)
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget cap < 2 ^ 63)
    -- The cap bounds the largest effective balance of each validator.
    (capFits : ∀ validator, (capBoundAt preset fork validator).toNat ≤ cap)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (members : fork < .pq → preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- From Gloas, the shuffle has at most 256 rounds.
    (rounds : .glamsterdam ≤ fork → preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is at most `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- From Gloas it is below `2^64`, so the window move fits the slot after the drawn epoch.
    (ptcSlotRoom : .glamsterdam ≤ fork →
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance, one flag set and one score per validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one its credentials allow.
    --
    -- From Izar it is at most the largest one of the preset instead.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ capBoundAt preset fork validator)
    -- From Izar, each stored maximum is at most the largest one of the preset.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the bound, and that bound plus the bias fits in 64 bits.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ scoreBound)
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance and the balance behind each flag of the previous epoch are computed.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) electra)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- Before PQ, no flag of the previous epoch was set by more balance than is active now.
    --
    -- That is an assumption, not a consequence of validity, and the issuance bound needs it.
    (kept : fork < .pq → ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- From PQ, the previous signers of each flag outweigh the reward curve by at most `slack`.
    {slack : Nat}
    (participating : ∀ pq : .pq ≤ fork,
      ParticipatingWithin config state (Nat.le_trans (by decide) pq) slack)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    --
    -- From PQ the bound reads the reward curve and the slack.
    (supply : if .pq ≤ fork then ∀ curve, getBaseRewardTotal config state = .ok curve →
        balanceSum state + pendingDepositSum state + preset.pqSlackIssuance curve.toNat slack +
          min (orbitIssuance count bound) (orbitIssuanceRootSlack preset scale budget slack
            curve.toNat) < 2 ^ 63
      else balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat < 2 ^ 63)
    -- The checkpoints are in order, and the current justified epoch is at most the previous epoch.
    (ordered : CheckpointsOrdered state) (settled : JustifiedSettled state)
    -- An epoch bounds the first activation epoch.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- It also bounds the end of the exit queue.
    (queued : (state.earliestExitEpoch electra).toNat ≤ ceiling)
    -- It also bounds every finite exit epoch.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- Add to that epoch the cost of the exits not yet started and the withdrawability delay.
    --
    -- The sum is below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn and the largest shared churn are each at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The slashed balances fit, and so does their sum times the multiplier.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits too.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) electra)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- That number times the size of a sync committee fits in 64 bits.
    (syncRoom : fork < .pq → preset.SYNC_COMMITTEE_SIZE.toNat * registryLoad state < 2 ^ 64)
    -- From Gloas, so does that number times the size of a payload committee.
    --
    -- From Gloas, so does it times the committees per slot plus one, times the slots of an epoch.
    (ptcRoom : .glamsterdam ≤ fork → (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- When the next epoch starts a sync committee period, take the state reached before that draw.
    --
    -- Every key of that state must pass validation.
    (keys : fork < .izar →
      (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        ∀ validator ∈ ready.validators.data,
          ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- Each draw must end on the state it reads, under the bounds of the draw.
    --
    -- No bound on the state makes a draw end, so that is assumed.
    --
    -- Each draw also needs a validator at its cap, which the steps take as an assumption.
    (syncEnds : fork < .izar →
      (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        (∀ validator ∈ ready.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        ready.validators.data.size ≤ 2 ^ 40 →
        preset.SYNC_COMMITTEE_SIZE.toNat * ready.validators.data.size < 2 ^ 64 →
        SyncDrawEnds ready (getCurrentEpoch state + 1))
    -- The other two draws are for the epoch one past the seed lookahead, from Fulu and from Gloas.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        synced.validators.data.size ≤ 2 ^ 40 →
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    -- From PQ the window reads the state after the update instead (`PqEpochInputs.ptcEnd`).
    (ptcEnd : .glamsterdam ≤ fork ∧ fork < .pq → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved →
        (∀ validator ∈ moved.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        moved.validators.data.size ≤ 2 ^ 40 →
        (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
        PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) :
    ∃ after, processEpoch config checks state = .ok after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have notBefore : ¬fork < .pectra := Nat.not_lt.mpr electra
  have next : state.slot.toNat + 1 < 2 ^ 64 := by
    have := roots.reach
    have := roots.twoSlots
    omega
  have epochNext : (getCurrentEpoch state).toNat + 1 < 2 ^ 64 := by
    have := getCurrentEpoch_toNat_le_slot state
    omega
  have within : state.RegistryWithinLimit := by
    unfold registryLoad at loaded
    exact Nat.le_trans (Nat.le_add_right _ _) loaded
  have budgetBelow : budget < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) half
  -- From PQ the reward curve is the active stake, which a registry within the budget reads.
  have curved (pq : .pq ≤ fork) : ∃ curve, getBaseRewardTotal config state = .ok curve := by
    obtain ⟨curve, stakeOk, -⟩ := getTotalActiveStake_exists_ok within (by omega)
    exact ⟨curve, by simp only [getBaseRewardTotal, pq, ↓reduceIte]; exact stakeOk⟩
  have supplyBelow : balanceSum state + pendingDepositSum state < 2 ^ 63 := by
    by_cases pq : .pq ≤ fork
    · simp only [pq, ↓reduceIte] at supply
      obtain ⟨curve, based⟩ := curved pq
      have := supply curve based
      omega
    · simp only [pq, ↓reduceIte] at supply
      omega
  have effectiveSupply : effectiveBalanceSum state + pendingDepositSum state < 2 ^ 64 := by
    omega
  have largest : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ cap := fun validator member =>
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (capped validator member)) (capFits validator)
  -- From PQ the members of the sets are in the registry, and the ring holds the window.
  have inRange0 : AttestingSetsInRange state := fun pq => (pqInputs pq).inRange pq
  have ring0 : RingHolds state (getCurrentEpoch state).toNat := fun pq => (pqInputs pq).ring pq
  -- Justification and finalization change only the checkpoints and their bits.
  obtain ⟨justified, justifiedOk⟩ := processJustificationAndFinalization_total roots last room
    within ordered settled tripled sized (fun early => absurd altair (Nat.not_le_of_lt early))
    inRange0 ring0.held_current ring0.held_previous
  have frame1 := processJustificationAndFinalization_eq justifiedOk
  have sets1 := sets_of_action (config := config) (checks := checks) (stage := .justification)
    altair (by decide)
    (action_cases.mpr justifiedOk) inRange0 ring0
  have currentEpoch1 : getCurrentEpoch justified = getCurrentEpoch state := by
    rw [frame1]
    rfl
  have finalized1 :=
    processJustificationAndFinalization_finalizedSettled ordered settled justifiedOk
  -- The update of the scores changes only the scores, each by at most the bias.
  obtain ⟨inactive, inactiveOk⟩ := processInactivityUpdates_total config altair
    (by rw [frame1]; exact within) finalized1 (by rw [frame1]; exact scoresMatch)
    (by rw [frame1]; exact sized) (fun score member => by
      rw [frame1] at member
      have := scored score member
      omega)
    sets1.1 (ring_at sets1.2 currentEpoch1).held_previous
  have frame2 := processInactivityUpdates_frame inactiveOk
  have scored2 := processInactivityUpdates_scoreBound inactiveOk (by rw [frame1]; exact scored)
  have scoresSize2 := (processInactivityUpdates_sizes inactiveOk).2
  -- From PQ the state after the scores meets the orbit's fits; before PQ no set is read.
  have scoredTrace : EpochTrace (action config checks) [.justification, .inactivity] state
      inactive :=
    .cons (action_cases.mpr justifiedOk)
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk)) .nil)
  have headFit := fun pq => (pqInputs pq).head inactive scoredTrace
  -- The scores keep the ring, so the sets of the current and the previous epoch are held.
  have sets2 := sets_of_action (config := config) (checks := checks) (stage := .inactivity)
    altair (by decide)
    (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk)) sets1.1 sets1.2
  have currentEpoch2 : getCurrentEpoch inactive = getCurrentEpoch state := by
    rw [frame2]
    exact currentEpoch1
  have ring2 := ring_at sets2.2 currentEpoch2
  obtain ⟨wellFormed2, held2, previousHeld2⟩ : AttestingSetsWellFormed inactive ∧
      AttestingSetHeld inactive (getCurrentEpoch inactive) ∧
      AttestingSetHeld inactive (getPreviousEpoch inactive) := by
    by_cases pq : .pq ≤ fork
    · exact ⟨(headFit pq).1.wellFormed, ring2.held_current, ring2.held_previous⟩
    · have early := Nat.lt_of_not_le pq
      exact ⟨.of_lt early _, .of_lt early _ _, .of_lt early _ _⟩
  -- The scores keep every read of the rewards, so no flag's measured balance exceeds the total.
  obtain ⟨activeSame, totalSame, indicesSame, previousSame⟩ := rewardReads_congr
      (other := inactive) (state := state) (by rw [frame2, frame1])
      (fun _ => ⟨by rw [frame2, frame1], by rw [frame2, frame1]⟩) (by rw [frame2, frame1])
      (by rw [frame2, frame1]) (by rw [frame2, frame1])
  have measured (early : fork < .pq) : MeasuredParticipationLeActive inactive altair := by
    refine .of_reads (activeSame.trans active) (fun flag => ?_) (kept early)
    obtain ⟨indices, listed, weighs⟩ := weighed flag
    exact ⟨indices, by rw [indicesSame, previousSame]; exact listed, by rw [totalSame]; exact weighs⟩
  -- The rewards and penalties change only the balances.
  have perFits := fit.elim (fun f => f.perIncrement) (fun f => f.perIncrement)
  have rewards := fit.elim
    (fun plain => processRewardsAndPenalties_total (state := inactive) altair positive configPositive plain)
    (fun root => processRewardsAndPenalties_total_of_root altair positive configPositive root
      (participatingWithin := fun early => .of_measured (measured early) wellFormed2.active
        (activeSame.trans active)))
  obtain ⟨rewarded, rewardedOk, -⟩ := rewards (by rw [frame2, frame1]; exact within)
    (by rw [frame2, frame1]; exact matched) wellFormed2 held2 previousHeld2
    (by rw [frame2, frame1]; exact largest)
    (by unfold effectiveBalanceSum; rw [frame2, frame1]; exact summed)
    (by rw [frame2, frame1]; exact funded) scored2 (by rw [frame2]; exact finalized1)
    (fun a => by rw [scoresSize2, frame2, frame1]; exact scoresMatch a)
    (by rw [frame2, frame1]; exact sized) (fun pq => (headFit pq).2.2) scale
    (fun pq => (headFit pq).2.1) (fun pq => (pqInputs pq).numerator inactive scoredTrace)
    (fun pq => (pqInputs pq).rewardsFit)
  have frame3 := processRewardsAndPenalties_frame rewardedOk
  have sets3 := sets_of_action (config := config) (checks := checks) (stage := .rewards)
    altair (by decide) (action_cases.mpr rewardedOk) sets2.1 sets2.2
  have matched3 : BalancesMatch rewarded :=
    (frame_processRewardsAndPenalties rewardedOk).balancesMatch
      (by rw [frame2, frame1]; exact matched)
  have head : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state rewarded :=
    .cons (action_cases.mpr justifiedOk)
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk))
      (.cons (action_cases.mpr rewardedOk) .nil))
  -- The state after the scores is the one `headFit` reads, so it meets the root form's fit.
  have rootFit : ∀ pq : .pq ≤ fork, ∀ scored, EpochTrace (action config checks)
      [.justification, .inactivity] state scored → OrbitHeadFitRoot scored pq scale budget := by
    intro pq scored trace
    have same : scored = inactive := by
      cases trace with
      | cons first rest =>
        rename_i mid
        have m : mid = justified :=
          Except.ok.inj ((action_cases.mp first).symm.trans justifiedOk)
        subst m
        cases rest with
        | cons second tail =>
          cases tail
          have e2 := action_cases.mp second
          simp only [Edge, altair, ↓reduceDIte] at e2
          exact Except.ok.inj (e2.symm.trans inactiveOk)
    subst same
    exact ⟨(headFit pq).1.wellFormed, fun set read => ((headFit pq).2.1 set read).2.2,
      by unfold effectiveBalanceSum; rw [frame2, frame1]; exact summed⟩
  -- The supply stays below `2^63`.
  --
  -- From PQ the orbit adds the smaller of its count and root bounds, each with the slack.
  have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive.increment (UInt64.toNat_inj.mp zero)
  have supply3 : balanceSum rewarded + pendingDepositSum rewarded < 2 ^ 63 := by
    by_cases pq : .pq ≤ fork
    · simp only [pq, ↓reduceIte] at supply
      obtain ⟨curve, based⟩ := curved pq
      have count := supply_le_of_head_slack altair pq within increment perFits active weighed
        (participating pq) based count bound
        (fun scored trace => ((pqInputs pq).head scored trace).1) head
      have root := supply_le_of_head_root_slack altair pq within increment perFits active
        weighed (participating pq) based scale budget (rootFit pq) head
      have room := supply curve based
      omega
    · simp only [pq, ↓reduceIte] at supply
      have count := supply_le_of_head altair within increment perFits active weighed
        (kept (Nat.lt_of_not_le pq)) count bound
        (fun pq scored trace => ((pqInputs pq).head scored trace).1) head
      simp only [pq, ↓reduceIte, Nat.add_zero] at count
      omega
  have frame3R : rewarded = { inactive with balances := rewarded.balances } := frame3
  have matchedR : BalancesMatch rewarded := matched3
  have validators3 : rewarded.validators = state.validators := by
    rw [frame3R, frame2, frame1]
  have slot3 : rewarded.slot = state.slot := by rw [frame3R, frame2, frame1]
  have currentEpoch3 : getCurrentEpoch rewarded = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot3]
  have effectiveSum3 : effectiveBalanceSum rewarded = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    rw [validators3]
  have summedBelow : effectiveBalanceSum state < 2 ^ 64 := by omega
  -- The registry updates keep the balances and the effective balances.
  have withinRewarded : rewarded.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit; rw [validators3]; exact within
  have firstRewarded : (getCurrentEpoch rewarded).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      ceiling := by rw [currentEpoch3]; exact first
  have queuedRewarded : (rewarded.earliestExitEpoch electra).toNat ≤ ceiling := by
    rw [frame3R, frame2, frame1]; exact queued
  have exitsRewarded : ∀ validator ∈ rewarded.validators.data,
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH → validator.exitEpoch.toNat ≤ ceiling := by
    rw [validators3]; exact exits
  have roomRewarded : ceiling + exitCost preset rewarded +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1 := by
    have same : exitCost preset rewarded = exitCost preset state := by
      unfold exitCost
      rw [validators3]
    rw [same]
    exact exitRoom
  have carriedRewarded : (rewarded.exitBalanceToConsume electra).toNat +
      3 * exitChurnCeiling config rewarded < 2 ^ 64 := by
    have same : exitChurnCeiling config rewarded = exitChurnCeiling config state := by
      unfold exitChurnCeiling
      rw [effectiveSum3]
    rw [same, frame3R, frame2, frame1]
    exact exitCarried
  have cursorRewarded : rewarded.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
    rw [frame3R, frame2, frame1]
  obtain ⟨registered, registeredOk, slot4, balances4, effective4⟩ : ∃ registered,
      processRegistryUpdates config rewarded = .ok registered ∧
        registered.slot = rewarded.slot ∧ registered.balances = rewarded.balances ∧
        registered.validators.data.map (·.effectiveBalance) =
          rewarded.validators.data.map (·.effectiveBalance) := by
    by_cases pq : .pq ≤ fork
    · -- From PQ the exit churn reads the current set, which the stages so far keep.
      obtain ⟨registered, ok, slot, balances, effective, -⟩ :=
        processRegistryUpdates_total_of_pq (config := config) rewarded pq
          configPositive.churnGloas withinRewarded
          (UInt64.pos_iff_ne_zero.mpr positive.increment) minimum ceiling firstRewarded
          queuedRewarded exitsRewarded roomRewarded carriedRewarded sets3.1
          (ring_at sets3.2 currentEpoch3).held_current
      exact ⟨registered, ok, slot, balances, effective⟩
    · obtain ⟨registered, ok, -, -, -, slot, balances, effective⟩ :=
        processRegistryUpdates_total_of_electra (config := config) rewarded electra
          (Nat.lt_of_not_le pq) configPositive.exitQuotient withinRewarded
          (by rw [effectiveSum3]; exact summedBelow)
          (UInt64.pos_iff_ne_zero.mpr positive.increment) minimum maximum ceiling firstRewarded
          queuedRewarded exitsRewarded roomRewarded carriedRewarded
      exact ⟨registered, ok, slot, balances, effective⟩
  have registeredAction : action config checks .registry rewarded = .ok registered :=
    action_cases.mpr registeredOk
  have fields4 := processRegistryUpdates_fields registeredOk
  have sets4 := sets_of_action altair (by decide) registeredAction sets3.1 sets3.2
  have load4 : LoadKept rewarded registered := loadKeptLaws.epochEdge (by simp) registeredAction
  have frame4 := frame_processRegistryUpdates registeredOk
  obtain ⟨kept4, consolidations4⟩ := processRegistryUpdates_kept registeredOk
  have matched4 := frame4.balancesMatch matchedR
  rw [validators3] at effective4
  have sum4 : effectiveBalanceSum registered = effectiveBalanceSum state :=
    effectiveBalanceSum_eq_of_map effective4
  have size4 : registered.validators.data.size = state.validators.data.size := by
    simpa using congrArg Array.size effective4
  have currentEpoch4 : getCurrentEpoch registered = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot4, slot3]
  have below4 : ∀ validator ∈ registered.validators.data,
      validator.effectiveBalance.toNat < 2 ^ 63 := fun validator member => by
    obtain ⟨old, oldMember, same⟩ := exists_effectiveBalance_of_map effective4 member
    have := effectiveBalance_le_effectiveBalanceSum oldMember
    rw [same] at this
    omega
  have slashings4 : registered.slashings = state.slashings := by
    rw [fields4.1, frame3R, frame2, frame1]
  -- The slashing penalties only lower balances.
  obtain ⟨slashed, slashedOk⟩ := processSlashings_total positive
    (by unfold BeaconState.RegistryWithinLimit; rw [size4]; exact within) matched4
    (by rw [sum4]; exact summedBelow) sets4.1 (ring_at sets4.2 currentEpoch4).held_current below4
    (by unfold slashedBalanceSum; rw [slashings4]; exact slashedFits)
    (by unfold slashedBalanceSum; rw [slashings4]; exact slashedProduct)
    (by rw [currentEpoch4]; exact halfway)
    (fun before => absurd electra (Nat.not_le_of_lt before))
  have slashedAction : action config checks .slashings registered = .ok slashed :=
    action_cases.mpr slashedOk
  have frame5 := processSlashings_frame slashedOk
  have sets5 := sets_of_action altair (by decide) slashedAction sets4.1 sets4.2
  have matched5 := (frame_processSlashings slashedOk).balancesMatch matched4
  -- The reset of the deposit votes changes only those votes, and Heze skips it.
  obtain ⟨reset, resetOk, frame6⟩ : ∃ reset,
      action config checks .eth1Reset slashed = .ok reset ∧
        reset = { slashed with eth1DataVotes := reset.eth1DataVotes } := by
    by_cases hegota : fork < .hegota
    · obtain ⟨reset, ok⟩ := processEth1DataReset_total (state := slashed) hegota
        positive.votingPeriod
        (by rw [frame5, slot4, slot3]; exact next)
      exact ⟨reset, action_cases.mpr (by simp only [Edge, hegota, ↓reduceDIte]; exact ok),
        processEth1DataReset_frame ok⟩
    · exact ⟨slashed, action_cases.mpr (by simp only [Edge, hegota, ↓reduceDIte]), rfl⟩
  have sets6 := sets_of_action altair (by decide) resetOk sets5.1 sets5.2
  have supply6 : balanceSum reset + pendingDepositSum reset ≤
      balanceSum rewarded + pendingDepositSum rewarded := by
    have registry := supply_le_of_action (by simp) registeredAction
    have slashings := supply_le_of_action (by simp) slashedAction
    have votes := supply_le_of_action (by simp) resetOk
    omega
  -- Up to the queues, the registry keeps its size, its effective balances and its credentials.
  have validators6 : reset.validators = registered.validators := by rw [frame6, frame5]
  have size6 : reset.validators.data.size = state.validators.data.size := by
    rw [validators6, size4]
  have currentEpoch6 : getCurrentEpoch reset = getCurrentEpoch state := by
    rw [frame6, frame5]
    exact currentEpoch4
  have sum6 : effectiveBalanceSum reset = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    rw [validators6]
    exact sum4
  have pending6 : pendingDepositSum reset = pendingDepositSum state := by
    have pending : reset.pendingDeposits = state.pendingDeposits := by
      rw [frame6, frame5]
      exact load4.2.trans (by rw [frame3R, frame2, frame1])
    unfold pendingDepositSum
    rw [pending]
  have finalizedRoom : justified.finalizedCheckpoint.epoch.toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    have settled1 := UInt64.le_iff_toNat_le.mp
      (UInt64.le_trans finalized1 (getPreviousEpoch_le justified))
    have currentEpoch1 : getCurrentEpoch justified = getCurrentEpoch state := by
      rw [frame1]
      rfl
    rw [currentEpoch1] at settled1
    have perEpoch : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => positive.slotsPerEpoch (UInt64.toNat_inj.mp zero)
    calc justified.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
        < (justified.finalizedCheckpoint.epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
          rw [Nat.succ_mul]
          omega
      _ ≤ ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
          preset.SLOTS_PER_EPOCH.toNat := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ 64 := slotRoom
  -- The pending deposits move amounts from the queue to the balances or drop them.
  have load6 : registryLoad reset = registryLoad state := by
    rw [frame6, frame5]
    exact load4.registryLoad_eq.trans (by rw [frame3R, frame2, frame1]; rfl)
  have cursor6 : reset.earliestConsolidationEpoch = registered.earliestConsolidationEpoch := by
    rw [frame6, frame5]
  obtain ⟨deposited, depositedAction, loaded7, matched7, -, -, capped7, frame7, consolidations7,
    effective7, summaries7, effectiveSupply7⟩ :=
    pendingDepositsStage_total reset electra configPositive positive.increment
    (by rw [load6]; exact loaded)
    (by rw [frame6]; exact matched5)
    (fun altair => by
      rw [frame6, frame5]
      show (registered.previousEpochParticipation altair).data.size = _ ∧
        (registered.currentEpochParticipation altair).data.size = _
      rw [fields4.2.1, fields4.2.2.1, load4.1, frame3R, frame2, frame1]
      exact sized altair)
    (fun altair => by
      rw [frame6, frame5]
      show (registered.inactivityScores altair).data.size = _
      rw [fields4.2.2.2.1, load4.1, frame3R, scoresSize2, frame2, frame1]
      exact scoresMatch altair)
    (by
      unfold EffectiveBalancesCapped
      rw [validators6]
      intro validator member
      obtain ⟨old, oldMember, -, same, credentials, -⟩ :=
        kept4.exists_of_mem (Nat.le_of_eq load4.1) member
      rw [validators3] at oldMember
      have := capped old oldMember
      have law : capBoundAt preset fork validator = capBoundAt preset fork old := by
        by_cases izar : .izar ≤ fork
        · -- From Izar the cap law reads only the preset.
          simp only [capBoundAt, izar, ↓reduceIte]
        · -- Before Izar the registry keeps the credentials, so it keeps the cap law.
          simp only [capBoundAt, maxEffectiveBalanceAtFork, izar, ↓reduceIte]
          unfold getMaxEffectiveBalance hasCompoundingWithdrawalCredential
          rw [credentials]
      rw [same, law]
      exact this)
    (by omega) (by rw [sum6]; exact tripled)
    (by
      rw [frame6, frame5]
      show (registered.depositBalanceToConsume electra).toNat + _ < _
      rw [fields4.2.2.2.2.2.2, frame3R, frame2, frame1]
      exact depositCarried)
    (by rw [currentEpoch6]; exact epochNext)
    (by
      rw [frame6, frame5]
      show registered.finalizedCheckpoint.epoch.toNat * _ < _
      rw [frame4.finalized, frame3R, frame2]
      exact finalizedRoom)
    (by rw [currentEpoch6]; omega)
    (fun _ _ member => lt_size_of_mem_getActiveValidatorIndices sets6.1 member)
    (fun _ => (ring_at sets6.2 currentEpoch6).held_current)
  have effective7 := effective7 (by rw [validators6]; exact below4)
  have supply7 := supply_le_of_action (by simp) depositedAction
  have size7 := frame7.registryGrows
  have epoch7 : getCurrentEpoch deposited = getCurrentEpoch reset := by
    simp only [getCurrentEpoch, frame7.slot]
  have size7Load : deposited.validators.data.size ≤ registryLoad state := by
    have edge := action_cases.mp depositedAction
    simp only [Edge, electra, ↓reduceDIte] at edge
    exact Nat.le_trans (Nat.le_add_right _ _)
      ((processPendingDepositsAtFork_registryLoad_le edge).trans (Nat.le_of_eq load6))
  -- The pending consolidations move balances between validators of the registry.
  obtain ⟨consolidated, consolidatedOk⟩ := processPendingConsolidations_total deposited electra
    matched7 (by omega)
    (by
      rw [consolidations7, frame6, frame5]
      intro consolidation member
      change consolidation ∈ (registered.pendingConsolidations electra).data at member
      rw [consolidations4, frame3R, frame2, frame1] at member
      have := inside consolidation member
      omega)
    (by rw [epoch7, currentEpoch6]; exact epochNext)
  have consolidatedAction :
      action config checks .pendingConsolidations deposited = .ok consolidated :=
    action_cases.mpr (by simp only [Edge, electra, ↓reduceDIte]; exact consolidatedOk)
  have fields8 := processPendingConsolidations_fields consolidatedOk
  have kept8 := processPendingConsolidations_kept consolidatedOk
  have effectiveSupply8 := processPendingConsolidations_effectiveSupply_eq consolidatedOk
  have frame8 := frame_processPendingConsolidations consolidatedOk
  have summaries8 := fields8.2.2.2.2.2.2.1
  -- The pass keeps each effective balance within its largest one, and the size of the registry.
  have capped8 : EffectiveBalancesCapped consolidated :=
    capped_processPendingConsolidations electra consolidatedOk capped7
  have size8 : consolidated.validators.data.size = deposited.validators.data.size := by
    have same := fields8.1.2.2
    rcases Nat.lt_trichotomy consolidated.validators.data.size
      deposited.validators.data.size with lt | eq | gt
    · have := same consolidated.validators.data.size
      simp [Array.getElem?_eq_getElem lt] at this
    · exact eq
    · have := same deposited.validators.data.size
      simp [Array.getElem?_eq_getElem gt] at this
  -- No seat pass runs on the ring, so the payments read the consolidated state.
  have matchedS : BalancesMatch consolidated := frame8.balancesMatch matched7
  have sets7 := sets_of_action altair (by decide) depositedAction sets6.1 sets6.2
  have sets8 := sets_of_action altair (by decide) consolidatedAction sets7.1 sets7.2
  have currentEpoch8 : getCurrentEpoch consolidated = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame8.slot, frame7.slot]
    exact currentEpoch6
  -- From Gloas the payments to builders change only their own queues.
  obtain ⟨paid, paidAction, validators9, balances9, slot9, summaries9⟩ : ∃ paid,
      action config checks .payments consolidated = .ok paid ∧
        paid.validators = consolidated.validators ∧ paid.balances = consolidated.balances ∧
        paid.slot = consolidated.slot ∧
        paid.historicalSummaries = consolidated.historicalSummaries := by
    by_cases gloas : Fork.glamsterdam ≤ fork
    · -- The quorum reads the total active balance of the state the pass reaches.
      obtain ⟨paidTotal, paidTotalOk⟩ : ∃ paidTotal,
          getTotalActiveBalance consolidated = .ok paidTotal := by
        -- The pass moves balances only, so it keeps the sum of the effective balances.
        have summed : effectiveBalanceSum consolidated < 2 ^ 64 := by
          have same : effectiveBalanceSum consolidated = effectiveBalanceSum deposited := by
            unfold effectiveBalanceSum
            rw [processPendingConsolidations_validators consolidatedOk]
          rw [same]
          omega
        obtain ⟨paidTotal, paidTotalOk, -, -⟩ := getTotalActiveBalance_exists_ok
          (by
            unfold registryLoad at loaded7
            unfold BeaconState.RegistryWithinLimit
            rw [size8]
            omega)
          summed sets8.1 (ring_at sets8.2 currentEpoch8).held_current
        exact ⟨paidTotal, paidTotalOk⟩
      obtain ⟨paid, ok⟩ : ∃ paid, processBuilderPendingPayments consolidated gloas = .ok paid := by
        -- At least six slots per epoch make the quorum multiplication fit in 64 bits.
        have quorum := getBuilderPaymentQuorumThreshold_of_total paidTotalOk (slots gloas)
        simp only [processBuilderPendingPayments, quorum, bind, Except.bind, pure, Except.pure]
        exact ⟨_, rfl⟩
      have same := processBuilderPendingPayments_eq ok
      refine ⟨paid, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte]; exact ok),
        ?_, ?_, ?_, ?_⟩ <;> rw [same]
    · exact ⟨consolidated, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte]),
        rfl, rfl, rfl, rfl⟩
  -- The effective balances move toward the balances, which stay below the supply.
  have matched9 : BalancesMatch paid := by
    unfold BalancesMatch
    rw [balances9, validators9]
    exact matchedS
  obtain ⟨updated, updatedOk⟩ := processEffectiveBalanceUpdates_total positive.increment
    positive.hysteresis bands matched9
    (by
      rw [balances9]
      intro balance member
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
      have := balance_le_balanceSum consolidated inside
      have := kept8.2
      omega)
    (by
      rw [validators9]
      intro validator member
      rw [processPendingConsolidations_validators consolidatedOk] at member
      exact effective7 validator member)
  have frame10 := processEffectiveBalanceUpdates_frame updatedOk
  -- From Izar the stages so far keep the bound on the stored maxima.
  have stored9 : .izar ≤ fork → ∀ v ∈ paid.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
    intro izar
    rw [validators9, processPendingConsolidations_validators consolidatedOk]
    have edge := action_cases.mp depositedAction
    simp only [Edge, electra, ↓reduceDIte] at edge
    refine storedBound_processPendingDeposits izar edge ?_
    rw [validators6]
    refine storedBound_processRegistryUpdates electra registeredOk ?_
    rw [validators3]
    exact storedBound izar
  -- Each effective balance stays or moves to at most its largest one, so to the cap of the draws.
  have capped10 : ∀ validator ∈ updated.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset fork := by
    intro validator member
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have insidePaid : i < paid.validators.data.size := by
      rw [← (sameSizes_processEffectiveBalanceUpdates updatedOk).1]
      exact inside
    obtain ⟨cap, effectiveBalance, capCases, -, read, computed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_cap updatedOk
        (Array.getElem?_eq_getElem insidePaid)
        (Array.getElem?_eq_getElem (by rw [matched9]; exact insidePaid))
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
    rw [read]
    have old := Nat.le_trans (UInt64.le_iff_toNat_le.mp (capped8 paid.validators.data[i] (by
        rw [← validators9]
        exact Array.getElem_mem insidePaid)))
      (capBoundAt_le_drawCap order paid.validators.data[i])
    rcases updatedEffectiveBalance_eq_or_le computed with same | ⟨-, le⟩
    · rw [same]
      exact old
    · -- From PQ a frozen cap is the old effective balance; otherwise the largest one.
      rcases capCases with frozen | largest
      · rw [frozen] at le
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) old
      · rw [largest] at le
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le)
          (maxEffectiveBalanceAtFork_le_drawCap order stored9 (Array.getElem_mem insidePaid))
  have size10 : updated.validators.data.size ≤ registryLoad state := by
    rw [(sameSizes_processEffectiveBalanceUpdates updatedOk).1, validators9, size8]
    exact size7Load
  have slot10 : updated.slot = state.slot := by
    rw [frame10, slot9, frame8.slot, frame7.slot, frame6, frame5, slot4, slot3]
  have summaries10 : updated.historicalSummaries = state.historicalSummaries := by
    rw [frame10, summaries9, summaries8, summaries7, frame6, frame5]
    show registered.historicalSummaries = _
    rw [fields4.2.2.2.2.2.1, frame3R, frame2, frame1]
  -- The resets and the update of the summaries need only a next slot.
  obtain ⟨cleared, clearedOk⟩ := processSlashingsReset_total (state := updated)
    (by rw [slot10]; exact next)
  obtain ⟨_, _, _, _, frame11⟩ := processSlashingsReset_eq clearedOk
  obtain ⟨mixed, mixedOk⟩ := processRandaoMixesReset_total (state := cleared)
    (by rw [frame11]; exact slot10 ▸ next)
  obtain ⟨_, _, _, _, _, _, frame12⟩ := processRandaoMixesReset_eq mixedOk
  obtain ⟨rooted, rootedOk⟩ := processHistoricalSummariesUpdate_total (state := mixed) capella
    positive.historicalPeriod
    (by rw [frame12, frame11]; exact slot10 ▸ next)
    (by rw [frame12, frame11, summaries10]; exact summariesRoom)
  obtain ⟨slot13, validators13⟩ : rooted.slot = state.slot ∧
      rooted.validators = updated.validators := by
    obtain ⟨-, -, kept⟩ := processHistoricalSummariesUpdate_eq rootedOk
    split at kept
    · obtain ⟨_, _, _, _, _, rest⟩ := kept
      have slot : rooted.slot = mixed.slot := by rw [← rest]
      have validators : rooted.validators = mixed.validators := by rw [← rest]
      rw [slot, validators, frame12, frame11, slot10]
      exact ⟨rfl, rfl⟩
    · rw [kept, frame12, frame11, slot10]
      exact ⟨rfl, rfl⟩
  -- The rotation of the flags keeps the slot, which the draws then read.
  let flagged := processParticipationFlagUpdates rooted altair
  have currentEpochFlagged : getCurrentEpoch flagged = getCurrentEpoch state := by
    simp only [getCurrentEpoch, show flagged.slot = rooted.slot from rfl, slot13]
  have readyTrace : EpochTrace (action config checks) readyStages state flagged :=
    .cons (action_cases.mpr justifiedOk)
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk))
      (.cons (action_cases.mpr rewardedOk)
      (.cons registeredAction (.cons slashedAction
      (.cons resetOk (.cons depositedAction (.cons consolidatedAction
      (.cons paidAction
      (.cons (action_cases.mpr updatedOk) (.cons (action_cases.mpr clearedOk)
      (.cons (action_cases.mpr mixedOk)
      (.cons (action_cases.mpr (by simp only [Edge, capella, ↓reduceDIte]; exact rootedOk))
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte, flagged]))
        .nil)))))))))))))
  -- The sync committee is drawn at the end of a period, from the state the steps reach.
  have validatorsFlagged : flagged.validators = updated.validators := validators13
  -- Before PQ the sync committee is drawn at the end of a period; from PQ the step is skipped.
  obtain ⟨synced, syncedOk, validatorsSyncedFlagged, slotSynced⟩ : ∃ synced,
      action config checks .syncCommittees flagged = .ok synced ∧
        synced.validators = flagged.validators ∧ synced.slot = flagged.slot := by
    by_cases during : .altair ≤ fork ∧ fork < .izar
    · obtain ⟨synced, ok⟩ := processSyncCommitteeUpdates_ok during
        (by rw [currentEpochFlagged]; omega) lookahead (members (Nat.lt_trans during.2 (by decide)))
        (fun boundary => by
          have boundary :
              (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 := by
            rw [← currentEpochFlagged]; exact boundary
          have ran := run_ok_iff.mpr readyTrace
          have fewFlagged : flagged.validators.data.size ≤ 2 ^ 40 := by
            rw [validatorsFlagged]
            omega
          refine ⟨keys during.2 boundary flagged ran, fewFlagged, ?_⟩
          rw [currentEpochFlagged]
          exact syncEnds during.2 boundary flagged ran
            (by rw [validatorsFlagged]; exact capped10)
            fewFlagged
            (by
              rw [validatorsFlagged]
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ size10)
                (syncRoom (Nat.lt_trans during.2 (by decide)))))
      refine ⟨synced,
        action_cases.mpr (by simp only [Edge, during, and_self, ↓reduceDIte]; exact ok), ?_⟩
      unfold processSyncCommitteeUpdates at ok
      simp only [bind, Except.bind, pure, Except.pure] at ok
      repeat' (split at ok <;> try cases ok)
      all_goals exact ⟨rfl, rfl⟩
    · exact ⟨flagged, action_cases.mpr (by simp only [Edge, during, ↓reduceDIte]), rfl, rfl⟩
  have validatorsSynced : synced.validators = updated.validators := by
    rw [validatorsSyncedFlagged, validatorsFlagged]
  have syncedTrace : EpochTrace (action config checks) (readyStages ++ [.syncCommittees])
      state synced :=
    append_iff.mpr ⟨flagged, readyTrace, .cons syncedOk .nil⟩
  have currentEpochSynced : getCurrentEpoch synced = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slotSynced]
    exact currentEpochFlagged
  -- From Fulu the lookahead of the proposers moves by one epoch.
  obtain ⟨moved, movedOk, slotMoved, validatorsMoved⟩ : ∃ moved,
      action config checks .proposerLookahead synced = .ok moved ∧ moved.slot = synced.slot ∧
        moved.validators = synced.validators := by
    by_cases fulu : Fork.fusaka ≤ fork
    · have fewSynced : synced.validators.data.size ≤ 2 ^ 40 := by
        rw [validatorsSynced]
        omega
      obtain ⟨moved, ok, same⟩ := processProposerLookahead_ok fulu
        (by rw [currentEpochSynced]; exact seedRoom) lookahead
        (by rw [currentEpochSynced]; exact slotRoom)
        (by
          rw [currentEpochSynced]
          exact ⟨fewSynced, proposersEnd fulu synced (run_ok_iff.mpr syncedTrace)
            (by rw [validatorsSynced]; exact capped10) fewSynced⟩)
      exact ⟨moved, action_cases.mpr (by simp only [Edge, fulu, ↓reduceDIte]; exact ok),
        by rw [same], by rw [same]⟩
    · exact ⟨synced, action_cases.mpr (by simp only [Edge, fulu, ↓reduceDIte]), rfl, rfl⟩
  have movedTrace : EpochTrace (action config checks)
      (readyStages ++ [.syncCommittees, .proposerLookahead]) state moved := by
    obtain ⟨middle, ready, last⟩ := append_iff.mp syncedTrace
    exact append_iff.mpr ⟨middle, ready, by
      obtain _ | ⟨first, rest⟩ := last
      cases rest
      exact .cons first (.cons movedOk .nil)⟩
  have currentEpochMoved : getCurrentEpoch moved = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slotMoved]
    exact currentEpochSynced
  have validatorsMovedU : moved.validators = updated.validators := by
    rw [validatorsMoved, validatorsSynced]
  have fewMoved : moved.validators.data.size ≤ 2 ^ 40 := by
    rw [validatorsMovedU]
    omega
  -- From PQ the update writes the set of epoch `current + MIN_SEED_LOOKAHEAD + 1`, and succeeds.
  --
  -- Before PQ it keeps the state.
  obtain ⟨upd, setOk, validatorsUpd, slotUpd, pqUpd⟩ : ∃ upd,
      action config checks .attestingSetUpdate moved = .ok upd ∧
        upd.validators = moved.validators ∧ upd.slot = moved.slot ∧
        (fork < .pq → upd = moved) ∧
        (∀ pq : .pq ≤ fork, AttestingSetsNodup upd ∧ AttestingSetsInRange upd ∧
          AttestingSetHeld upd (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) := by
    by_cases pq : .pq ≤ fork
    · have inputs := pqInputs pq
      -- No stage before the update writes the sets.
      obtain ⟨inRangeMoved, ringMoved, nodupMoved⟩ :=
        sets_of_trace altair (by decide) movedTrace inRange0 ring0 (fun pq => inputs.nodup pq)
      have ringMoved' := ring_at ringMoved currentEpochMoved
      -- No stage after justification moves the slot or the finalized checkpoint.
      have finalizedMoved : FinalizedSettled moved := by
        have split : EpochTrace (action config checks)
            (.justification :: [.inactivity, .rewards, .registry, .slashings, .eth1Reset,
              .pendingDeposits, .pendingConsolidations, .payments, .effectiveBalances,
              .slashingsReset, .randaoReset, .history, .participation, .syncCommittees,
              .proposerLookahead]) state moved := movedTrace
        cases split with
        | cons first rest =>
          rename_i mid
          have same : mid = justified :=
            Except.ok.inj ((action_cases.mp first).symm.trans justifiedOk)
          subst same
          have slot := slot_epochTrace rest
          obtain ⟨-, -, finalized, -⟩ := finalityKept_epochTrace (by decide) rest
          unfold FinalizedSettled at finalized1 ⊢
          rw [finalized]
          simpa only [getPreviousEpoch, getCurrentEpoch, slot] using finalized1
      have withinMoved : moved.RegistryWithinLimit := by
        unfold BeaconState.RegistryWithinLimit registryLoad at *
        rw [validatorsMovedU]
        omega
      -- No stage before the update writes the core entry budget.
      --
      -- A run keeps that budget below three times `MAX_EFFECTIVE_BALANCE_IZAR`.
      have bound := inputs.movedRoom moved (run_ok_iff.mpr movedTrace)
      have room : (moved.coreEntryBalance pq).toNat + exitChurnCeiling config moved < 2 ^ 64 := by
        have kept : CoreKept state moved := coreKept_epochTrace (by decide) movedTrace
        have entry := inputs.coreEntry
        unfold CoreKept at kept
        rw [kept]
        omega
      obtain ⟨total, totalOk, -, -⟩ := getTotalActiveBalance_exists_ok withinMoved (by
          unfold exitChurnCeiling at room
          omega)
        inRangeMoved ringMoved'.held_current
      -- The core entry churn is the exit churn.
      obtain ⟨exit, exitOk⟩ : ∃ e, getExitChurnLimit config moved = .ok e :=
        ⟨_, getExitChurnLimit_ok_iff.mpr ⟨total, totalOk, configPositive.churnGloas,
          roundToIncrement_ok_iff.mpr ⟨positive.increment, rfl⟩⟩⟩
      have churnOk : getCoreEntryChurnLimit config moved = .ok exit := exitOk
      have churnLe := getExitChurnLimit_le_ceiling exitOk
      obtain ⟨upd, updOk⟩ := processAttestingSetUpdate_exists_ok pq inputs.window ringMoved'
        inRangeMoved fewMoved (rounds (Nat.le_trans (by decide) pq))
        (by rw [currentEpochMoved]; exact seedRoom) lookahead finalizedMoved inputs.fits (by
          rw [validatorsMovedU]
          intro v member
          apply UInt64.le_iff_toNat_le.mpr
          simpa only [drawCap_eq_capMaxAt, capMaxAt_of_pq pq] using capped10 v member)
        churnOk (by omega) (by omega)
      obtain ⟨validatorsU, -⟩ := processAttestingSetUpdate_spec updOk
      have setOk : action config checks .attestingSetUpdate moved = .ok upd :=
        action_cases.mpr (by simp only [Edge, pq, ↓reduceDIte]; exact updOk)
      -- The update holds the set it writes, of epoch `current + MIN_SEED_LOOKAHEAD + 1`.
      obtain ⟨w, written, wValue, -, reads⟩ := processAttestingSetUpdate_getAttestingSet_exact updOk
      have wEq : w = getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1 := by
        apply UInt64.toNat_inj.mp
        rw [wValue, currentEpochMoved]
        have first : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat =
            (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat :=
          toNat_add_of_lt (by omega)
        rw [toNat_add_of_lt (by rw [first, UInt64.toNat_one]; omega), first, UInt64.toNat_one]
      refine ⟨upd, setOk, validatorsU, slot_epochStage setOk,
        fun early => absurd pq (Nat.not_le_of_lt early), fun _ => ⟨
          AttestingSetsNodup.of_processAttestingSetUpdate updOk nodupMoved,
          AttestingSetsInRange.of_processAttestingSetUpdate updOk inRangeMoved,
          fun _ => ⟨written, by rw [← wEq, (reads w).2 rfl]; simp⟩⟩⟩
    · have notPq : ¬Fork.pq ≤ fork := pq
      exact ⟨moved, action_cases.mpr (by simp only [Edge, notPq, ↓reduceDIte]), rfl, rfl,
        fun _ => rfl, fun late => absurd late notPq⟩
  have updTrace : EpochTrace (action config checks)
      (readyStages ++ [.syncCommittees, .proposerLookahead, .attestingSetUpdate]) state upd := by
    have whole := append_iff.mpr ⟨moved, movedTrace, .cons setOk .nil⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using whole
  have currentEpochUpd : getCurrentEpoch upd = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slotUpd]
    exact currentEpochMoved
  have validatorsUpdU : upd.validators = updated.validators := by
    rw [validatorsUpd, validatorsMovedU]
  -- From Gloas the window of the payload committees moves by one epoch.
  obtain ⟨windowed, windowedOk⟩ : ∃ windowed,
      action config checks .ptcWindow upd = .ok windowed := by
    by_cases gloas : Fork.glamsterdam ≤ fork
    · have size : upd.validators.data.size ≤ registryLoad state := by
        rw [validatorsUpdU]
        exact size10
      obtain ⟨ptcFits, committeeFits⟩ := ptcRoom gloas
      have fewUpd : upd.validators.data.size ≤ 2 ^ 40 := by omega
      have cappedUpd : ∀ validator ∈ upd.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork := by
        rw [validatorsUpdU]
        exact capped10
      have ptcUpd : (ptcSize preset fork).toNat * upd.validators.data.size < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ size) ptcFits
      -- Before PQ the update kept the state, so the draws read the state the premise names.
      have ends : PtcDrawsEnd upd (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) := by
        by_cases pq : .pq ≤ fork
        · exact (pqInputs pq).ptcEnd upd (run_ok_iff.mpr updTrace) cappedUpd fewUpd ptcUpd
        · obtain rfl := pqUpd.1 (Nat.lt_of_not_le pq)
          exact ptcEnd ⟨gloas, Nat.lt_of_not_le pq⟩ upd (run_ok_iff.mpr movedTrace) cappedUpd
            fewUpd ptcUpd
      obtain ⟨windowed, ok, -⟩ := processPtcWindow_ok gloas
        (by rw [currentEpochUpd]; exact seedRoom) lookahead
        (by rw [currentEpochUpd]; exact ptcSlotRoom gloas) positive.slotsPerEpoch
        (by
          rw [currentEpochUpd]
          exact ⟨ends, fun pq => (pqUpd.2 pq).1 pq, fun pq => (pqUpd.2 pq).2.1 pq,
            fun pq => (pqUpd.2 pq).2.2 pq, fewUpd,
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size))
              committeeFits, rounds gloas⟩)
      exact ⟨windowed, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte]; exact ok)⟩
    · exact ⟨upd, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte])⟩
  refine ⟨windowed, ?_⟩
  have whole : epochStages = readyStages ++
      [.syncCommittees, .proposerLookahead, .attestingSetUpdate, .ptcWindow] := rfl
  rw [processEpoch_eq_run, whole]
  obtain ⟨middle, ready, last⟩ := append_iff.mp movedTrace
  obtain _ | ⟨first, rest⟩ := last
  obtain _ | ⟨second, rest⟩ := rest
  cases rest
  exact run_ok_iff.mpr (append_iff.mpr ⟨middle, ready,
    .cons first (.cons second (.cons setOk (.cons windowedOk .nil)))⟩)

/-- From Electra and before Izar, the epoch transition succeeds under bounds on the state.

The vectors of slashed balances and of mixes are not empty. -/
theorem processEpoch_total_of_electra {config : Config} {checks : SignatureChecks}
    {cap budget scoreBound ceiling : Nat}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    (electra : .pectra ≤ fork) (beforeIzar : fork < .izar)
    -- The divisors of the preset and the configuration are positive.
    (positive : preset.DivisorsPositive) (configPositive : config.DivisorsPositive)
    -- The block roots reach the previous epoch, and the hysteresis bands fit.
    (roots : preset.RootsReachPreviousEpoch) (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFit preset config cap budget
      (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat))
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget cap < 2 ^ 63)
    -- The cap bounds the largest effective balance of each validator.
    (capFits : ∀ validator, (maxEffectiveBalanceAtFork preset fork validator).toNat ≤ cap)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A sync committee is not empty.
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- From Gloas, the shuffle has at most 256 rounds.
    --
    -- A round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : .glamsterdam ≤ fork → preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is at most `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- From Gloas, that slot fits in 64 bits as the end of the drawn epoch.
    (ptcSlotRoom : .glamsterdam ≤ fork →
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance for each validator.
    (matched : BalancesMatch state)
    -- Each list of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- The list of inactivity scores has one entry for each validator.
    (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one its credentials allow.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork validator)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the score bound.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ scoreBound)
    -- The score bound plus the score bias fits in 64 bits.
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance is `total`.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    -- The unslashed participants of each flag of the previous epoch hold its participating balance.
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) electra)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- The issuance bound assumes, beyond validity, that no flag has more balance than is active.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    (supply : balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat <
      2 ^ 63)
    -- The finalized, previous justified and current justified epochs are in order.
    (ordered : CheckpointsOrdered state)
    -- The current justified epoch is at most the previous epoch.
    (settled : JustifiedSettled state)
    -- The epoch `ceiling` is at least the first epoch that a new activation or exit may take.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- The end of the exit queue is at most `ceiling`.
    (queued : (state.earliestExitEpoch electra).toNat ≤ ceiling)
    -- Every finite exit epoch is at most `ceiling`.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- The ceiling, the cost of unstarted exits and the withdrawability delay sum below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest churn shared by activations and exits is at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The sum of the slashed balances fits in 64 bits.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    -- That sum times the proportional slashing multiplier fits in 64 bits.
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits in 64 bits.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) electra)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits, called the load, number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- The load times the size of a sync committee fits in 64 bits.
    (syncRoom : preset.SYNC_COMMITTEE_SIZE.toNat * registryLoad state < 2 ^ 64)
    -- From Gloas, two more products of the load fit in 64 bits.
    (ptcRoom : .glamsterdam ≤ fork →
      -- The load times the size of a payload committee at the fork fits in 64 bits.
      (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      -- The load times the committees per slot plus one, times the epoch slots, fits in 64 bits.
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- When the next epoch starts a sync committee period, the state before the draw has valid keys.
    (keys : fork < .izar →
      (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      -- The steps before the draw reach a state `ready`.
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        -- Each key of `ready` passes validation as a point.
        ∀ validator ∈ ready.validators.data,
          ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- No bound makes a draw end or puts a validator at its cap, so the draw's end is assumed.
    --
    -- The sync committees, which PQ removes, are drawn only before PQ.
    (syncEnds : fork < .izar →
      -- The assumption applies when the next epoch starts a sync committee period.
      (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      -- The steps before the draw reach a state `ready`.
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        -- Each effective balance of `ready` is at most the cap of the draw.
        (∀ validator ∈ ready.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        -- The registry of `ready` holds at most `2^40` validators.
        ready.validators.data.size ≤ 2 ^ 40 →
        -- The sync committee size times the registry size of `ready` fits in 64 bits.
        preset.SYNC_COMMITTEE_SIZE.toNat * ready.validators.data.size < 2 ^ 64 →
        -- The sync committee draw among validators active at the next epoch ends on `ready`.
        SyncDrawEnds ready (getCurrentEpoch state + 1))
    -- From Fulu, the proposer draws for the epoch one past the seed lookahead are assumed to end.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      -- The steps through the update of the sync committees reach the state `synced`.
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        -- Each effective balance of `synced` is at most the cap of the draw.
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        -- The registry of `synced` holds at most `2^40` validators.
        synced.validators.data.size ≤ 2 ^ 40 →
        -- The proposer draws for that epoch end on `synced`.
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    -- From Gloas, the payload committee draws for that same epoch are assumed to end.
    (ptcEnd : .glamsterdam ≤ fork → ∀ moved,
      -- The steps through the proposer lookahead reach the state `moved`.
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved →
        -- Each effective balance of `moved` is at most the cap of the draw.
        (∀ validator ∈ moved.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        -- The registry of `moved` holds at most `2^40` validators.
        moved.validators.data.size ≤ 2 ^ 40 →
        -- The payload committee size times the registry size of `moved` fits in 64 bits.
        (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
        -- The payload committee draws for that epoch end on `moved`.
        PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) :
    -- The epoch transition succeeds.
    ∃ after, processEpoch config checks state = .ok after := by
  have beforePq : fork < .pq := Nat.lt_trans beforeIzar (by decide)
  apply processEpoch_total_core electra 0 0 0 (fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (fit := Or.inl fit)
    (kept := fun _ => kept) (slack := 0)
    (participating := fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (supply := by
      have before : ¬ .pq ≤ fork := Nat.not_le_of_lt beforePq
      simp only [before, ↓reduceIte]
      exact supply)
    (active := active) (weighed := weighed) (keys := keys)
    (syncEnds := syncEnds) (members := fun _ => members)
    (syncRoom := fun _ => syncRoom) (ptcEnd := fun gloas => ptcEnd gloas.1)
    (capFits := fun validator => capBoundAt_of_lt_izar beforeIzar validator ▸ capFits validator)
    (capped := fun validator member =>
      capBoundAt_of_lt_izar beforeIzar validator ▸ capped validator member)
    (storedBound := fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
  all_goals assumption

/-- From PQ, the epoch transition succeeds under bounds on the state and the PQ inputs.

The bounds are those of `processEpoch_total_of_electra` without the sync committee.

The previous signers may outweigh the reward curve by a slack, which the supply room counts.

The vectors of slashed balances and of mixes are not empty. -/
theorem processEpoch_total_of_pq {config : Config} {checks : SignatureChecks}
    {cap budget scoreBound ceiling : Nat}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    (pq : .pq ≤ fork) {scale count bound : Nat}
    (inputs : PqEpochInputs config checks state pq cap budget scale count bound)
    -- The divisors of the preset and the configuration are positive.
    (positive : preset.DivisorsPositive) (configPositive : config.DivisorsPositive)
    -- The block roots reach the previous epoch, and the hysteresis bands fit.
    (roots : preset.RootsReachPreviousEpoch) (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFitRoot preset config cap budget
      (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat) 0)
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget cap < 2 ^ 63)
    -- The cap bounds the largest effective balance of each validator.
    (capFits : ∀ validator, (capBoundAt preset fork validator).toNat ≤ cap)
    -- The seed lookahead is shorter than the history of mixes, and a sync committee is not empty.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, the shuffle has at most 256 rounds.
    (rounds : .glamsterdam ≤ fork → preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is below `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance, one flag set and one score per validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one of the preset.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ capBoundAt preset fork validator)
    -- Each stored maximum is at most the largest one of the preset.
    --
    -- An effective balance can exceed its own stored maximum, so this bounds only the maximum.
    (storedBound : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the bound, and that bound plus the bias fits in 64 bits.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) pq)).data,
      score.toNat ≤ scoreBound)
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance and the balance behind each flag of the previous epoch are computed.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- The previous signers of each flag outweigh the reward curve by at most `slack`.
    --
    -- That is an assumption, not a consequence of validity, and the issuance bound needs it.
    {slack : Nat}
    (participating : ParticipatingWithin config state (Nat.le_trans (by decide) pq) slack)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    --
    -- The bound reads the reward curve and the slack.
    (supply : ∀ curve, getBaseRewardTotal config state = .ok curve →
      balanceSum state + pendingDepositSum state + preset.pqSlackIssuance curve.toNat slack +
        min (orbitIssuance count bound) (orbitIssuanceRootSlack preset scale budget slack
          curve.toNat) < 2 ^ 63)
    -- The checkpoints are in order, and the current justified epoch is at most the previous epoch.
    (ordered : CheckpointsOrdered state) (settled : JustifiedSettled state)
    -- An epoch bounds the first activation epoch.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- It also bounds the end of the exit queue.
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    -- It also bounds every finite exit epoch.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- Add to that epoch the cost of the exits not yet started and the withdrawability delay.
    --
    -- The sum is below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn and the largest shared churn are each at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat + depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations (Nat.le_trans (by decide) pq)).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The slashed balances fit, and so does their sum times the multiplier.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits too.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) pq)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- From Gloas, that number times the size of a payload committee fits in 64 bits.
    --
    -- From Gloas, so does it times the committees per slot plus one, times the slots of an epoch.
    (ptcRoom : .glamsterdam ≤ fork →
      (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The draws of the proposers one epoch past the seed lookahead end.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        synced.validators.data.size ≤ 2 ^ 40 →
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) :
    ∃ after, processEpoch config checks state = .ok after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  apply processEpoch_total_core electra scale count bound (fun _ => inputs)
    (storedBound := fun _ => storedBound)
    (slotRoom := slotRoom.le) (ptcSlotRoom := fun _ => slotRoom)
    (fit := Or.inr fit)
    (kept := fun early => absurd pq (Nat.not_le_of_lt early))
    (participating := fun _ => participating)
    (supply := by simp only [pq, ↓reduceIte]; exact supply)
    (active := active) (weighed := weighed)
    (keys := fun early => absurd pq (Nat.not_le_of_lt (Nat.lt_trans early (by decide))))
    (syncEnds := fun early => absurd pq (Nat.not_le_of_lt (Nat.lt_trans early (by decide))))
    (members := fun early => absurd pq (Nat.not_le_of_lt early))
    (syncRoom := fun early => absurd pq (Nat.not_le_of_lt early))
    (ptcEnd := fun gloas => absurd pq (Nat.not_le_of_lt gloas.2))
  all_goals assumption

end EthLib.Consensus
