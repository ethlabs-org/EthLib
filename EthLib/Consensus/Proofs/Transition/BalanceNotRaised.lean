module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Frames

/-!
# Proofs: an epoch raises no uncredited balance after its rewards

From Altair, the rewards and penalties of an epoch come after justification.

They also come after the update of the inactivity scores.

The steps that follow them run up to the update of the effective balances.

Those steps credit a balance in two ways:

- From Electra, a pending deposit adds to the balance of the validator with its key.
- From Electra, a pending consolidation adds to the balance of its target.

The registry updates, the slashings, the eth1 vote reset and the builder payments raise none.

So the balance of a validator that no pending deposit or consolidation credits does not rise.

The update of the effective balances reads the balance reached at that point.

The later steps keep the balances and the registry.

The same steps keep the inactivity score of each validator already in the registry.

Only a pending deposit writes a score, and it writes it at the end of the registry.

The trace bounds of an inactivity leak assume these facts.

This module proves them per epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The balance at a position of the registry does not rise from one state to another.

A position with no balance in the second state counts as not raised. -/
def BalanceNotRaised (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ later, after.balances.data[index]? = some later →
    ∃ earlier, state.balances.data[index]? = some earlier ∧ later ≤ earlier

/-- A state raises no balance over itself. -/
theorem BalanceNotRaised.refl (index : Nat) (state : BeaconState preset fork) :
    BalanceNotRaised index state state :=
  fun later found => ⟨later, found, Nat.le_refl _⟩

/-- Two steps that raise no balance at a position raise none there. -/
theorem BalanceNotRaised.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : BalanceNotRaised index first second) (two : BalanceNotRaised index second third) :
    BalanceNotRaised index first third := by
  intro later found
  obtain ⟨middle, atMiddle, low⟩ := two later found
  obtain ⟨earlier, atFirst, lower⟩ := one middle atMiddle
  exact ⟨earlier, atFirst, UInt64.le_trans low lower⟩

/-- A step that keeps the balances raises none. -/
theorem BalanceNotRaised.of_balances (same : after.balances = state.balances) (index : Nat) :
    BalanceNotRaised index state after := by
  rw [BalanceNotRaised, same]
  exact BalanceNotRaised.refl index state

/-- From Altair, the inactivity score at a position is the same in both states.

Before Altair there are no scores, so the property says nothing. -/
def ScoreKept (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork,
    (after.inactivityScores altair).data[index]? = (state.inactivityScores altair).data[index]?

/-- A state keeps its own scores. -/
theorem ScoreKept.refl (index : Nat) (state : BeaconState preset fork) :
    ScoreKept index state state :=
  fun _ => rfl

/-- Two steps that keep the score at a position keep it. -/
theorem ScoreKept.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : ScoreKept index first second) (two : ScoreKept index second third) :
    ScoreKept index first third :=
  fun altair => (two altair).trans (one altair)

/-- A step that keeps the scores keeps the score at each position. -/
theorem ScoreKept.of_scores (same : after.inactivityScores = state.inactivityScores)
    (index : Nat) : ScoreKept index state after := by
  intro altair
  rw [same]

/-- Lowering a balance raises none. -/
theorem balanceNotRaised_decreaseBalance {position : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state position delta = .ok after) (index : Nat) :
    BalanceNotRaised index state after := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp computed
  intro later found
  simp only [BeaconState.putBalance, Array.getElem?_set] at found
  split at found
  · rename_i same
    subst same
    refine ⟨_, Array.getElem?_eq_getElem inside, ?_⟩
    rw [← Option.some.inj found, Uint64.saturatingSub]
    split
    · exact UInt64.sub_le (UInt64.le_of_lt ‹_›)
    · exact UInt64.zero_le
  · exact ⟨later, found, UInt64.le_refl _⟩

/-- Raising one balance raises no balance at another position. -/
theorem balanceNotRaised_increaseBalance {position : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state position delta = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : BalanceNotRaised index state after := by
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  intro later found
  simp only [BeaconState.putBalance, Array.getElem?_set, other, ↓reduceIte] at found
  exact ⟨later, found, UInt64.le_refl _⟩

/-- A validator keeps its key, its effective balance and its withdrawal credentials.

It also stays slashed or unslashed. -/
def ValidatorSame (old new : Validator) : Prop :=
  new.pubkey = old.pubkey ∧ new.effectiveBalance = old.effectiveBalance ∧
    new.withdrawalCredentials = old.withdrawalCredentials ∧ new.slashed = old.slashed

/-- Each validator keeps its position, its key, its effective balance and its credentials.

It also stays slashed or unslashed. -/
def ValidatorsKept (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) old, state.validators.data[i]? = some old →
    ∃ new, after.validators.data[i]? = some new ∧ ValidatorSame old new

/-- Each state keeps its own validators. -/
theorem ValidatorsKept.refl (state : BeaconState preset fork) :
    ValidatorsKept state state :=
  fun _ old found => ⟨old, found, rfl, rfl, rfl, rfl⟩

/-- Two steps that keep the validators keep them. -/
theorem ValidatorsKept.trans {first second third : BeaconState preset fork}
    (one : ValidatorsKept first second) (two : ValidatorsKept second third) :
    ValidatorsKept first third := by
  intro i old found
  obtain ⟨middle, atMiddle, a, b, c, d⟩ := one i old found
  obtain ⟨new, atThird, e, f, g, h⟩ := two i middle atMiddle
  exact ⟨new, atThird, e.trans a, f.trans b, g.trans c, h.trans d⟩

/-- A step with the same registry keeps each validator. -/
theorem ValidatorsKept.of_eq (same : after.validators = state.validators) :
    ValidatorsKept state after := by
  intro i old found
  exact ⟨old, by rw [same]; exact found, rfl, rfl, rfl, rfl⟩

/-- If a step keeps each validator and adds none, each validator after it matches one before it. -/
theorem ValidatorsKept.exists_of_mem (kept : ValidatorsKept state after)
    (size : after.validators.data.size ≤ state.validators.data.size) {validator : Validator}
    (member : validator ∈ after.validators.data) :
    ∃ old ∈ state.validators.data, ValidatorSame old validator := by
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  have insideOld : i < state.validators.data.size := Nat.lt_of_lt_of_le inside size
  obtain ⟨new, read, same⟩ := kept i _ (Array.getElem?_eq_getElem insideOld)
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
  exact ⟨_, Array.getElem_mem insideOld, read ▸ same⟩

/-- A step that keeps each validator, the balances, both pending queues and the scores.

It also keeps the slashed balances, the flags, the historical roots and the historical summaries.

It keeps the churn carried for deposits too. -/
private def Kept (state after : BeaconState preset fork) : Prop :=
  ValidatorsKept state after ∧ after.balances = state.balances ∧
    after.pendingDeposits = state.pendingDeposits ∧
    after.pendingConsolidations = state.pendingConsolidations ∧
    after.inactivityScores = state.inactivityScores ∧
    after.slashings = state.slashings ∧
    after.previousEpochParticipation = state.previousEpochParticipation ∧
    after.currentEpochParticipation = state.currentEpochParticipation ∧
    after.historicalRoots = state.historicalRoots ∧
    after.historicalSummaries = state.historicalSummaries ∧
    after.depositBalanceToConsume = state.depositBalanceToConsume

/-- The frame of the validators, balances, queues, scores and other fields holds and chains. -/
private theorem Kept.laws : KeptLaws (@Kept preset fork) :=
  (⟨ValidatorsKept.refl, ValidatorsKept.trans⟩ : KeptLaws ValidatorsKept).and <|
    (KeptLaws.eq _).and <| (KeptLaws.eq _).and <| (KeptLaws.eq _).and <| (KeptLaws.eq _).and <|
    (KeptLaws.eq _).and <| (KeptLaws.eq _).and <| (KeptLaws.eq _).and <| (KeptLaws.eq _).and <|
    (KeptLaws.eq _).and (KeptLaws.eq _)

private theorem Kept.refl (state : BeaconState preset fork) : Kept state state :=
  laws.refl state

private theorem Kept.trans {first second third : BeaconState preset fork}
    (one : Kept first second) (two : Kept second third) : Kept first third :=
  laws.trans one two

/-- A fold whose every step keeps the validators, balances, queues and scores keeps them. -/
private theorem Kept.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (kept : ∀ s x s', step s x = .ok s' → Kept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Kept state after :=
  laws.foldlM kept computed

/-- A write of a validator with the same key, effective balance and credentials keeps them. -/
private theorem kept_putValidator {position : Nat} {old validator : Validator}
    (inside : position < state.validators.data.size)
    (found : state.validators.data[position]? = some old) (same : ValidatorSame old validator) :
    Kept state (state.putValidator position inside validator) := by
  refine ⟨fun i earlier atI => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  by_cases here : position = i
  · subst here
    rw [found, Option.some.injEq] at atI
    subst atI
    exact ⟨validator, by simp, same⟩
  · simp only [here, ↓reduceIte]
    exact ⟨earlier, atI, rfl, rfl, rfl, rfl⟩

/-- A write at a plain position with the same key, effective balance and credentials keeps them. -/
private theorem kept_setValidatorAt {position : Nat} {old validator : Validator}
    (set : state.setValidatorAt position validator = .ok after)
    (found : getValidatorAt state position = .ok old) (same : ValidatorSame old validator) :
    Kept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact kept_putValidator inside (getValidatorAt_eq_ok_iff.mp found) same

/-- The start of an exit keeps each validator's key, effective balance and credentials.

It also keeps the balances and both pending queues. -/
private theorem kept_initiateValidatorExit {config : Config} {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Kept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact Kept.refl _
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff] at found
  exact (Kept.refl state).trans (kept_putValidator (old := validator) inside
    (by exact found) ⟨rfl, rfl, rfl, rfl⟩)

/-- Joining the activation queue keeps the key, the effective balance and the credentials. -/
private theorem same_queueForActivation {validator queued : Validator}
    (computed : queueForActivation state validator = .ok queued) :
    ValidatorSame validator queued := by
  unfold queueForActivation at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- From PQ, a move to the attesting set books churn, adds a record and may set an activation.
-/
private theorem kept_moveToAttestingSet {config : Config} {pq : .pq ≤ fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (moved : moveToAttestingSet config state pq index effectiveBalance = .ok (after, epoch)) :
    Kept state after := by
  unfold moveToAttestingSet at moved
  obtain ⟨⟨_, _⟩, churnOk, moved⟩ := bind_ok_iff.mp moved
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, moved⟩ := bind_ok_iff.mp moved
  -- The churn and the record write no field of the frame.
  have booked : Kept state { state with
      consolidationBalanceToConsume := fun _ => run.left
      earliestConsolidationEpoch := fun _ => run.epoch
      attesterRecords := fun pq => ⟨(state.attesterRecords pq).data.push
        ⟨index, run.epoch, FAR_FUTURE_EPOCH⟩⟩ } :=
    ⟨ValidatorsKept.of_eq rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at moved
  · obtain ⟨_, set, done⟩ := bind_ok_iff.mp moved
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, -⟩ := done
    rw [setValidator_eq_setValidatorAt] at set
    rw [getValidator_eq_getValidatorAt] at found
    exact booked.trans (kept_setValidatorAt set found ⟨rfl, rfl, rfl, rfl⟩)
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
    obtain ⟨rfl, -⟩ := moved
    exact booked

/-- From PQ, a replacement moves the entering validator, then ends a record. -/
private theorem kept_replaceAttestingValidator {config : Config} {pq : .pq ≤ fork}
    {replaced index : ValidatorIndex} {effectiveBalance : Gwei}
    (computed : replaceAttestingValidator config state pq replaced index effectiveBalance =
      .ok after) : Kept state after := by
  unfold replaceAttestingValidator at computed
  obtain ⟨⟨moved, _⟩, movedOk, computed⟩ := bind_ok_iff.mp computed
  refine (kept_moveToAttestingSet movedOk).trans ?_
  dsimp only at computed
  repeat' split at computed
  all_goals first
    | (simp [throw, throwThe, MonadExceptOf.throw] at computed; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at computed
       subst computed
       exact ⟨ValidatorsKept.of_eq rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- From PQ, the smallest replacement keeps the state or replaces one validator. -/
private theorem kept_replaceSmallestAttestingValidator {config : Config} {pq : .pq ≤ fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {won : Bool}
    (computed : replaceSmallestAttestingValidator config state pq index effectiveBalance =
      .ok (after, won)) : Kept state after := by
  rcases replaceSmallestAttestingValidator_cases computed with ⟨-, rfl⟩ | ⟨-, _, replaced⟩
  · exact Kept.refl _
  · exact kept_replaceAttestingValidator replaced

/-- The registry updates keep each validator's key, effective balance and credentials.

They also keep the balances and both pending queues, at every fork. -/
private theorem kept_processRegistryUpdates {config : Config}
    (computed : processRegistryUpdates config state = .ok after) : Kept state after := by
  -- From Electra each entry update keeps the frame, at any activation epoch.
  have entry : ∀ {activationEpoch : Epoch} {current next : BeaconState preset fork} {index : Nat},
      updateRegistryEntryElectra config activationEpoch current index = .ok next →
        Kept current next := by
    intro _ _ _ _ ok
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, set⟩ := ok
      exact kept_setValidatorAt set found ⟨rfl, rfl, rfl, rfl⟩
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact kept_initiateValidatorExit exited
    split at ok
    · exact kept_setValidatorAt (liftAccessor_ok.mp ok) found ⟨rfl, rfl, rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ Kept.refl _
  by_cases pq : .pq ≤ fork
  -- At PQ the records are pruned, the pass runs, the seats are written and entrants exit.
  · obtain ⟨pruned, updated, seated, prunedOk, pass, seatedOk, exited⟩ :=
      processRegistryUpdates_ok_of_pq pq computed
    have prune : Kept state pruned := by
      obtain ⟨_, rfl⟩ := pruneAttesterRecords_eq prunedOk
      exact ⟨ValidatorsKept.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have seats : Kept updated seated := processSeatUpdates_of Kept Kept.refl Kept.trans
      kept_moveToAttestingSet kept_replaceAttestingValidator seatedOk
    -- An unseated entrant exits, which keeps its key, effective balance and credentials.
    have exits : Kept seated after := exitUnseatedEntrants_of Kept Kept.refl Kept.trans
      (fun found _ _ _ set => kept_setValidatorAt set found ⟨rfl, rfl, rfl, rfl⟩) exited
    exact prune.trans ((Kept.foldlM (fun _ _ _ ok => entry ok) pass).trans (seats.trans exits))
  by_cases electra : .pectra ≤ fork
  · exact processRegistryUpdates_invariant_of_electra electra (Nat.lt_of_not_le pq) (Kept state)
      (fun _ _ _ _ _ before ok => before.trans (entry ok)) (Kept.refl state) computed
  obtain ⟨_, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  refine (Kept.foldlM (fun _ _ _ ok => ?_) updatedOk).trans
    (Kept.foldlM (fun _ _ _ ok => ?_) activated)
  · simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, queuedOk, _, markedOk, ok⟩ := ok
    have set := kept_setValidatorAt markedOk found (same_queueForActivation queuedOk)
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact set.trans (kept_initiateValidatorExit exited)
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ set
  · simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, _, set⟩ := ok
    rw [setValidator_eq_setValidatorAt] at set
    rw [getValidator_eq_getValidatorAt] at found
    exact kept_setValidatorAt set found ⟨rfl, rfl, rfl, rfl⟩

/-- The registry updates keep the balances, at every fork. -/
theorem processRegistryUpdates_balances
    (computed : processRegistryUpdates config state = .ok after) :
    after.balances = state.balances :=
  (kept_processRegistryUpdates computed).2.1

/-- The registry updates keep each validator's key, effective balance and credentials.

They keep each validator slashed or unslashed.

They keep the pending consolidations, at every fork. -/
theorem processRegistryUpdates_kept (computed : processRegistryUpdates config state = .ok after) :
    ValidatorsKept state after ∧ after.pendingConsolidations = state.pendingConsolidations :=
  ⟨(kept_processRegistryUpdates computed).1, (kept_processRegistryUpdates computed).2.2.2.1⟩

/-- The registry updates keep the slashed balances, the flags and the scores.

They also keep the historical roots and the historical summaries.

They keep the churn carried for deposits, at every fork. -/
theorem processRegistryUpdates_fields
    (computed : processRegistryUpdates config state = .ok after) :
    after.slashings = state.slashings ∧
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation ∧
      after.inactivityScores = state.inactivityScores ∧
      after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries ∧
      after.depositBalanceToConsume = state.depositBalanceToConsume := by
  obtain ⟨-, -, -, -, scores, slashings, previous, current, roots, summaries, churn⟩ :=
    kept_processRegistryUpdates computed
  exact ⟨slashings, previous, current, scores, roots, summaries, churn⟩

/-- A step that keeps each validator, both queues and the scores.

It raises no balance at a position. -/
private def Lowered (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ValidatorsKept state after ∧ BalanceNotRaised index state after ∧
    after.pendingDeposits = state.pendingDeposits ∧
    after.pendingConsolidations = state.pendingConsolidations ∧
    after.inactivityScores = state.inactivityScores

/-- Two steps that raise no balance at a position raise none there. -/
private theorem Lowered.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : Lowered index first second) (two : Lowered index second third) :
    Lowered index first third :=
  ⟨one.1.trans two.1, one.2.1.trans two.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.trans one.2.2.2.2⟩

/-- A step that keeps the balances raises none. -/
private theorem Lowered.of_kept {index : Nat} (kept : Kept state after) :
    Lowered index state after :=
  ⟨kept.1, BalanceNotRaised.of_balances kept.2.1 index, kept.2.2.1, kept.2.2.2.1,
    kept.2.2.2.2.1⟩

/-- A fold whose every step raises no balance at a position raises none there. -/
private theorem Lowered.foldlM {index : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (lowered : ∀ s x s', step s x = .ok s' → Lowered index s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Lowered index state after :=
  foldlM_ok_invariant (Lowered index state) (fun _ _ _ before ok => before.trans (lowered _ _ _ ok))
    (Lowered.of_kept (Kept.refl state)) computed

/-- Lowering a balance keeps each validator and both queues. -/
private theorem lowered_decreaseBalance {index : Nat} {position : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state position delta = .ok after) : Lowered index state after := by
  refine ⟨ValidatorsKept.of_eq (decreaseBalance_validators computed),
    balanceNotRaised_decreaseBalance computed index, ?_⟩
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp computed
  exact ⟨rfl, rfl, rfl⟩

/-- A slashing penalty is a lowered balance, or nothing. -/
private theorem lowered_applySlashingPenalty {index : Nat} {total adjusted : Gwei} {position : Nat}
    (computed : applySlashingPenalty state total adjusted position = .ok after) :
    Lowered index state after := by
  simp only [applySlashingPenalty, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, _, _, _, _, lowered⟩ := computed
      exact lowered_decreaseBalance lowered
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ Lowered.of_kept (Kept.refl _)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ Lowered.of_kept (Kept.refl _)

/-- From Electra, a slashing penalty is a lowered balance, or nothing. -/
private theorem lowered_applySlashingPenaltyElectra {index : Nat} {perIncrement : Gwei}
    {position : Nat}
    (computed : applySlashingPenaltyElectra state perIncrement position = .ok after) :
    Lowered index state after := by
  simp only [applySlashingPenaltyElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, _, _, _, lowered⟩ := computed
      exact lowered_decreaseBalance lowered
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ Lowered.of_kept (Kept.refl _)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ Lowered.of_kept (Kept.refl _)

/-- The slashings keep each validator and both queues, and raise no balance. -/
private theorem lowered_processSlashings {index : Nat}
    (computed : processSlashings state = .ok after) : Lowered index state after := by
  unfold processSlashings at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, applied⟩ := computed
    exact Lowered.foldlM (fun _ _ _ ok => lowered_applySlashingPenaltyElectra ok) applied
  · exact Lowered.foldlM (fun _ _ _ ok => lowered_applySlashingPenalty ok) computed

/-- The slashings raise no balance, at every fork. -/
theorem balanceNotRaised_processSlashings (computed : processSlashings state = .ok after)
    (index : Nat) : BalanceNotRaised index state after :=
  (lowered_processSlashings computed).2.1

/-- A step that keeps each validator, the consolidations and the score at a position.

When `quiet` holds, it also raises no balance at that position. -/
private def Credited (quiet : Prop) (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ValidatorsKept state after ∧ (quiet → BalanceNotRaised index state after) ∧
    after.pendingConsolidations = state.pendingConsolidations ∧ ScoreKept index state after

/-- Each state raises no balance over itself. -/
private theorem Credited.refl {quiet : Prop} (index : Nat) (state : BeaconState preset fork) :
    Credited quiet index state state :=
  ⟨ValidatorsKept.refl state, fun _ => BalanceNotRaised.refl index state, rfl,
    ScoreKept.refl index state⟩

/-- Two steps that raise no balance at a position under their conditions raise none under both. -/
private theorem Credited.trans {one two : Prop} {index : Nat}
    {first second third : BeaconState preset fork}
    (before : Credited one index first second) (after : Credited two index second third) :
    Credited (one ∧ two) index first third :=
  ⟨before.1.trans after.1, fun both => (before.2.1 both.1).trans (after.2.1 both.2),
    after.2.2.1.trans before.2.2.1, before.2.2.2.trans after.2.2.2⟩

/-- A step that raises no balance under a condition raises none under a stronger one. -/
private theorem Credited.mono {weak strong : Prop} {index : Nat}
    {state after : BeaconState preset fork} (stronger : strong → weak)
    (holds : Credited weak index state after) : Credited strong index state after :=
  ⟨holds.1, fun held => holds.2.1 (stronger held), holds.2.2⟩

/-- From Altair, a new validator at the end keeps each validator and the consolidations.

It keeps the balance and the score at each position that holds a validator.

It takes the score zero, and no other score moves. -/
theorem addValidatorToRegistry_keeps {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} (altair : .altair ≤ fork)
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    ValidatorsKept state after ∧ after.pendingConsolidations = state.pendingConsolidations ∧
      (∀ index, index < state.validators.data.size →
        after.balances.data[index]? = state.balances.data[index]? ∧ ScoreKept index state after) ∧
      ∀ (i : Nat) (v : UInt64), (after.inactivityScores altair).data[i]? = some v →
        (state.inactivityScores altair).data[i]? = some v ∨ v = 0 := by
  have pushed := addValidatorToRegistry_validators_eq_push computed
  have kept : ValidatorsKept state after := by
    intro i old found
    refine ⟨old, ?_, rfl, rfl, rfl, rfl⟩
    have below := (Array.getElem?_eq_some_iff.mp found).1
    rw [pushed, Array.getElem?_push, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact found
  unfold addValidatorToRegistry at computed
  simp only [altair, ↓reduceDIte, addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, indexOk, _, _, _, balancesOk, _, _, _, _, _, scoresOk, rfl⟩ := computed
  have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
  refine ⟨kept, rfl, fun index inside => ⟨?_, fun _ => ?_⟩, fun i v found => ?_⟩
  · rw [setOrAppendList_getElem? balancesOk, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · show _ = _
    rw [setOrAppendList_getElem? scoresOk, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · simp only at found
    rw [setOrAppendList_getElem? scoresOk] at found
    split at found
    · exact .inr (Option.some.inj found).symm
    · exact .inl found

/-- From Altair, a new validator at the end keeps each validator and the consolidations.

It keeps the balance and the score at a position that holds a validator. -/
theorem addValidatorToRegistry_kept {index : Nat} {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} (altair : .altair ≤ fork)
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after)
    (inside : index < state.validators.data.size) :
    ValidatorsKept state after ∧ after.balances.data[index]? = state.balances.data[index]? ∧
      after.pendingConsolidations = state.pendingConsolidations ∧ ScoreKept index state after := by
  obtain ⟨kept, consolidations, indexed, -⟩ := addValidatorToRegistry_keeps altair computed
  exact ⟨kept, (indexed index inside).1, consolidations, (indexed index inside).2⟩

/-- From Altair, a new validator at the end keeps each validator and the balance at a position.

The position holds a validator. -/
private theorem credited_addValidatorToRegistry {quiet : Prop} {index : Nat}
    {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} (altair : .altair ≤ fork)
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after)
    (inside : index < state.validators.data.size) : Credited quiet index state after := by
  obtain ⟨kept, balance, consolidations, score⟩ :=
    addValidatorToRegistry_kept altair computed inside
  exact ⟨kept, fun _ later found => ⟨later, by rw [← balance]; exact found, UInt64.le_refl _⟩,
    consolidations, score⟩

/-- From Altair, a deposit keeps each validator and the score at the position of a validator.

A deposit to another key raises no balance there. -/
private theorem credited_applyPendingDeposit {config : Config} {checks : SignatureChecks}
    {index : Nat} {validator : Validator} {deposit : PendingDeposit} (altair : .altair ≤ fork)
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (found : state.validators.data[index]? = some validator) :
    Credited (deposit.pubkey ≠ validator.pubkey) index state after := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  cases located : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) with
  | none =>
    rcases applyPendingDeposit_new_cases located computed with rfl | ⟨-, added⟩
    · exact Credited.refl index _
    · exact credited_addValidatorToRegistry altair added inside
  | some position =>
    obtain ⟨target, positioned, raised⟩ := applyPendingDeposit_known_increase located computed
    obtain ⟨there, keyed⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    have apart (other : deposit.pubkey ≠ validator.pubkey) : target.toNat ≠ index := by
      rw [positioned]
      rintro rfl
      rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
      subst found
      exact other (beq_iff_eq.mp keyed.1).symm
    refine ⟨ValidatorsKept.of_eq (increaseBalance_validators raised),
      fun other => balanceNotRaised_increaseBalance raised (apart other), ?_⟩
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, ScoreKept.refl index _⟩

/-- From Electra, deposits keep each validator, the consolidations and the score at a position.

Deposits to other keys than that of the validator there raise no balance at that position. -/
private theorem credited_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator) :
    Credited (∀ deposit ∈ (state.pendingDeposits electra).data,
      deposit.pubkey ≠ validator.pubkey) index state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Each deposit applied comes from the queue, so its key is not that of the validator.
  refine (foldlM_ok_invariant_of_mem (fun now => Credited
      (∀ deposit ∈ (state.pendingDeposits electra).data, deposit.pubkey ≠ validator.pubkey)
      index state now)
    (fun _ deposit _ member prior credited => ?_) (Credited.refl index _) run.applies :)
  -- The validator at the position keeps its key up to this deposit.
  obtain ⟨now, atNow, same, -⟩ := prior.1 index validator found
  refine (prior.trans (credited_applyPendingDeposit altair credited atNow)).mono
    fun unnamed => ⟨unnamed, ?_⟩
  rw [same]
  -- The deposit is in the prefix that the epoch reads, at the front of the queue.
  have queued : deposit ∈ (state.pendingDeposits electra).data.toList := by
    rw [run.split]
    exact List.mem_append_left _ (run.appliedSublist.subset member)
  exact unnamed deposit (by simpa using queued)

/-- A state that keeps the validators, balances, queues and scores credits nothing. -/
private theorem Credited.of_kept {quiet : Prop} {index : Nat} (kept : Kept state after) :
    Credited quiet index state after :=
  ⟨kept.1, fun _ => BalanceNotRaised.of_balances kept.2.1 index, kept.2.2.2.1,
    ScoreKept.of_scores kept.2.2.2.2.1 index⟩

/-- From PQ, a deposit to a known key raises its balance, then may book a seat for it.

A deposit to a new key adds a validator, then may book a seat or start its exit. -/
private theorem applyPendingDepositPq_cases {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) :
    Kept state after ∨
      (∃ position target credited,
        state.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some position ∧
        target.toNat = position ∧ increaseBalance state target deposit.amount = .ok credited ∧
        Kept credited after) ∨
      ∃ added, addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials
        deposit.amount = .ok added ∧ Kept added after := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · -- A known key: the balance at its position rises, then a refill may book it.
    rename_i position located
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨target, converted, top⟩ := computed
    unfold applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    refine .inr (.inl ⟨position, target, credited, located,
      (Uint64.ofNatChecked_ok_iff.mp converted).2, credit, ?_⟩)
    split at rest
    · obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨⟨_, _⟩, replaceOk, rest⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact kept_replaceSmallestAttestingValidator replaceOk
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact Kept.refl _
  · -- A new key: a validator joins at the end, and may book a seat or start to exit.
    obtain ⟨creates, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    rotate_left
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact .inl (Kept.refl _)
    obtain ⟨newIndex, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨v, vFound, computed⟩ := bind_ok_iff.mp computed
    refine .inr (.inr ⟨added, addedOk, ?_⟩)
    rw [liftAccessor_ok, getValidator_eq_getValidatorAt] at vFound
    -- A new validator that does not take a seat starts to exit at once.
    have exits {withdrawable : Epoch} {later : BeaconState preset fork}
        (set : liftAccessor (added.setValidator newIndex
          { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := withdrawable }) =
            .ok later) : Kept added later := by
      rw [liftAccessor_ok, setValidator_eq_setValidatorAt] at set
      exact kept_setValidatorAt set vFound ⟨rfl, rfl, rfl, rfl⟩
    split at computed
    · -- A new XMSS validator is registered, which writes only the registrations.
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨ValidatorsKept.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
      exact exits computed

/-- From PQ, a deposit keeps each validator and the score at the position of a validator.

A deposit to another key raises no balance there. -/
private theorem credited_applyPendingDepositPq {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {index : Nat} {validator : Validator} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after)
    (found : state.validators.data[index]? = some validator) :
    Credited (deposit.pubkey ≠ validator.pubkey) index state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rcases applyPendingDepositPq_cases computed with kept | ⟨position, target, credited, located,
    positioned, credit, kept⟩ | ⟨added, addedOk, kept⟩
  · exact Credited.of_kept kept
  · obtain ⟨there, keyed⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    have apart (other : deposit.pubkey ≠ validator.pubkey) : target.toNat ≠ index := by
      rw [positioned]
      rintro rfl
      rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
      subst found
      exact other (beq_iff_eq.mp keyed.1).symm
    have first : Credited (deposit.pubkey ≠ validator.pubkey) index state credited := by
      refine ⟨ValidatorsKept.of_eq (increaseBalance_validators credit),
        fun other => balanceNotRaised_increaseBalance credit (apart other), ?_⟩
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit
      exact ⟨rfl, ScoreKept.refl index _⟩
    exact (first.trans (Credited.of_kept (quiet := True) kept)).mono
      fun other => ⟨other, trivial⟩
  · exact ((credited_addValidatorToRegistry altair addedOk inside).trans
      (Credited.of_kept (quiet := True) kept)).mono fun other => ⟨other, trivial⟩

/-- From PQ, a deposit writes a score only as a zero. -/
private theorem scoresKeptOrZero_applyPendingDepositPq {config : Config}
    {checks : SignatureChecks} {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after)
    (altair : .altair ≤ fork) (i : Nat) (v : UInt64)
    (found : (after.inactivityScores altair).data[i]? = some v) :
    (state.inactivityScores altair).data[i]? = some v ∨ v = 0 := by
  rcases applyPendingDepositPq_cases computed with kept | ⟨_, _, credited, _, _, credit, kept⟩ |
    ⟨added, addedOk, kept⟩
  · rw [kept.2.2.2.2.1] at found
    exact .inl found
  · rw [kept.2.2.2.2.1] at found
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit
    exact .inl found
  · rw [kept.2.2.2.2.1] at found
    exact (addValidatorToRegistry_keeps altair addedOk).2.2.2 i v found

/-- A pass over the pending deposits keeps a property of the states it reaches.

Each deposit it applies is one of those it reads. -/
private theorem passPendingDeposits_invariant_of_mem (P : BeaconState preset fork → Prop)
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      (∀ s t d, d ∈ deposits → P s → applyOne s d = .ok t → P t) → P state →
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits applyOne = .ok pass → P pass.1.state
  | [], _, _, _, _, _, _, holds, computed => by
    cases computed
    exact holds
  | d :: rest, _, _, _, _, _, step, holds, computed => by
    have tail := fun {state : BeaconState preset fork} {processed count postponed pass} =>
      passPendingDeposits_invariant_of_mem P (stop := stop) (nextEpoch := nextEpoch)
        (available := available) (deposits := rest) (state := state)
        (processed := processed) (count := count) (postponed := postponed) (pass := pass)
        (fun s t e member => step s t e (List.mem_cons_of_mem _ member))
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' (split at computed <;> try cases computed)
    all_goals first
      | exact holds
      | exact tail holds ‹_›
      | exact tail (step _ _ d List.mem_cons_self holds ‹_›) ‹_›

/-- The pending deposits of an epoch keep a property of the states they reach.

Each deposit applied is one of the queue, and the final write keeps the property. -/
private theorem processPendingDeposits_invariant_of_mem (P : BeaconState preset fork → Prop)
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)} {electra : .pectra ≤ fork}
    (step : ∀ s t d, d ∈ (state.pendingDeposits electra).data.toList → P s →
      applyOne s d = .ok t → P t)
    (finish : ∀ s pending carried, P s →
      P { s with pendingDeposits := pending, depositBalanceToConsume := carried })
    (holds : P state)
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    P after := by
  unfold processPendingDeposits at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  all_goals exact finish _ _ _ (passPendingDeposits_invariant_of_mem P step holds ‹_›)

/-- At every fork from Electra, deposits keep each validator, the consolidations and the score
at a position.

Deposits to other keys than that of the validator there raise no balance at that position. -/
private theorem credited_processPendingDepositsAtFork {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator) :
    Credited (∀ deposit ∈ (state.pendingDeposits electra).data,
      deposit.pubkey ≠ validator.pubkey) index state after := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · rename_i pq
    refine processPendingDeposits_invariant_of_mem (fun now => Credited
        (∀ deposit ∈ (state.pendingDeposits electra).data, deposit.pubkey ≠ validator.pubkey)
        index state now) (fun s t deposit member prior applied => ?_)
      (fun _ _ _ held => held) (Credited.refl index _) computed
    obtain ⟨now, atNow, same, -⟩ := prior.1 index validator found
    refine (prior.trans (credited_applyPendingDepositPq applied atNow)).mono
      fun unnamed => ⟨unnamed, ?_⟩
    rw [same]
    exact unnamed deposit (by simpa using member)
  · exact credited_processPendingDeposits computed found

/-- From Electra, the pending deposits raise no balance of a validator whose key none carries.

The deposits are those of the queue before the step. -/
theorem balanceNotRaised_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (unnamed : ∀ deposit ∈ (state.pendingDeposits electra).data,
      deposit.pubkey ≠ validator.pubkey) :
    BalanceNotRaised index state after :=
  (credited_processPendingDeposits computed found).2.1 unnamed

/-- Each validator keeps its credentials, and stays the same when no consolidation targets it.

From PQ a consolidation raises the effective balance of its target. -/
private def CredentialsKept (targeted : Nat → Prop) (state after : BeaconState preset fork) :
    Prop :=
  ∀ (i : Nat) (x : Validator), state.validators.data[i]? = some x →
    ∃ y, after.validators.data[i]? = some y ∧
      y.withdrawalCredentials = x.withdrawalCredentials ∧ (¬ targeted i → y = x)

private theorem CredentialsKept.of_eq {targeted : Nat → Prop}
    (same : after.validators = state.validators) : CredentialsKept targeted state after :=
  fun _ x read => ⟨x, by rw [same]; exact read, rfl, fun _ => rfl⟩

private theorem CredentialsKept.trans {targeted : Nat → Prop}
    {first second third : BeaconState preset fork}
    (one : CredentialsKept targeted first second) (two : CredentialsKept targeted second third) :
    CredentialsKept targeted first third := fun i x read => by
  obtain ⟨y, mid, cy, sy⟩ := one i x read
  obtain ⟨z, last, cz, sz⟩ := two i y mid
  exact ⟨z, last, cz.trans cy, fun other => (sz other).trans (sy other)⟩

private theorem CredentialsKept.mono {weak strong : Nat → Prop}
    (stronger : ∀ i, weak i → strong i) (kept : CredentialsKept weak state after) :
    CredentialsKept strong state after := fun i x read =>
  let ⟨y, at_, cy, sy⟩ := kept i x read
  ⟨y, at_, cy, fun other => sy fun w => other (stronger i w)⟩

/-- From PQ the frozen effective balance of a consolidation target rises; nothing else changes.
-/
private theorem increaseFrozenEffectiveBalance_kept {pq : .pq ≤ fork} {target : ValidatorIndex}
    {amount : Gwei} (computed : increaseFrozenEffectiveBalance state pq target amount = .ok after) :
    CredentialsKept (· = target.toNat) state after ∧ after.balances = state.balances ∧
      after.inactivityScores = state.inactivityScores := by
  unfold increaseFrozenEffectiveBalance at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact ⟨.of_eq rfl, rfl, rfl⟩
  split at computed
  · cases computed
    exact ⟨.of_eq rfl, rfl, rfl⟩
  obtain ⟨_, _, set⟩ := bind_ok_iff.mp computed
  have read := getValidator_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨fun i x at_ => ?_, rfl, rfl⟩
  by_cases same : i = target.toNat
  · subst same
    rw [read] at at_
    cases at_
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self inside, Option.some.injEq, exists_eq_left']
    exact ⟨trivial, fun other => absurd trivial other⟩
  · refine ⟨x, ?_, rfl, fun _ => rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact at_

/-- A pass over consolidations keeps the credentials, each untargeted validator and the scores.

When they all target other positions, it raises no balance at the given position. -/
private theorem kept_passPendingConsolidations {nextEpoch : Epoch} {index : Nat} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      CredentialsKept (fun i => ∃ c ∈ consolidations, c.targetIndex.toNat = i) state result.1 ∧
        ((∀ consolidation ∈ consolidations, consolidation.targetIndex.toNat ≠ index) →
          BalanceNotRaised index state result.1) ∧
        result.1.inactivityScores = state.inactivityScores
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨.of_eq rfl, fun _ => BalanceNotRaised.refl index _, rfl⟩
  | consolidation :: rest, state, result, computed => by
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨source, _, computed⟩ := computed
    have later : ∀ i, (∃ c ∈ rest, c.targetIndex.toNat = i) →
        ∃ c ∈ consolidation :: rest, c.targetIndex.toNat = i :=
      fun _ ⟨c, member, same⟩ => ⟨c, List.mem_cons_of_mem _ member, same⟩
    split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨⟨passed, read⟩, passedOk, computed⟩ := computed
      cases computed
      obtain ⟨same, lower, scores⟩ :=
        kept_passPendingConsolidations (result := (passed, read)) passedOk
      exact ⟨same.mono later, fun untargeted => lower fun c member =>
        untargeted c (List.mem_cons_of_mem _ member), scores⟩
    by_cases stop : nextEpoch < source.withdrawableEpoch
    · simp only [stop, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨.of_eq rfl, fun _ => BalanceNotRaised.refl index _, rfl⟩
    simp only [stop, ↓reduceIte] at computed
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨lowered, loweredOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨raised, raisedOk, computed⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok] at loweredOk raisedOk
    -- From PQ the target may also gain effective balance.
    obtain ⟨frozen, frozenKept, ⟨passed, read⟩, passedOk, rfl⟩ : ∃ frozen,
        (CredentialsKept (fun i => ∃ c ∈ consolidation :: rest, c.targetIndex.toNat = i)
          raised frozen ∧ frozen.balances = raised.balances ∧
          frozen.inactivityScores = raised.inactivityScores) ∧
        ∃ passed : BeaconState preset fork × Nat,
          passPendingConsolidations nextEpoch frozen rest = .ok passed ∧
          result = (passed.1, passed.2 + 1) := by
      split at computed
      · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
        obtain ⟨passed, passedOk, computed⟩ := bind_ok_iff.mp computed
        cases computed
        obtain ⟨kept, balances, scores⟩ := increaseFrozenEffectiveBalance_kept
          (liftAccessor_ok.mp frozenOk)
        exact ⟨frozen, ⟨kept.mono fun i same => ⟨consolidation, List.mem_cons_self, same.symm⟩,
          balances, scores⟩, passed, passedOk, rfl⟩
      · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
        cases frozenOk
        obtain ⟨passed, passedOk, computed⟩ := bind_ok_iff.mp computed
        cases computed
        exact ⟨raised, ⟨.of_eq rfl, rfl, rfl⟩, passed, passedOk, rfl⟩
    obtain ⟨same, lower, scores⟩ :=
      kept_passPendingConsolidations (result := (passed, read)) passedOk
    have balanced : CredentialsKept (fun i => ∃ c ∈ consolidation :: rest,
        c.targetIndex.toNat = i) state raised :=
      .of_eq ((increaseBalance_validators raisedOk).trans (decreaseBalance_validators loweredOk))
    refine ⟨balanced.trans (frozenKept.1.trans (same.mono later)), fun untargeted => ?_, ?_⟩
    · exact (balanceNotRaised_decreaseBalance loweredOk index).trans
        ((balanceNotRaised_increaseBalance raisedOk
          (untargeted consolidation List.mem_cons_self)).trans
          ((BalanceNotRaised.of_balances frozenKept.2.1 index).trans
            (lower fun c member => untargeted c (List.mem_cons_of_mem _ member))))
    · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
      exact scores.trans frozenKept.2.2

/-- From Electra, the consolidations keep the credentials, each untargeted validator and the
scores.

When they all target other positions, they raise no balance at the given position. -/
private theorem kept_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : Nat} :
    CredentialsKept (fun i => ∃ c ∈ (state.pendingConsolidations electra).data,
        c.targetIndex.toNat = i) state after ∧
      ((∀ consolidation ∈ (state.pendingConsolidations electra).data,
          consolidation.targetIndex.toNat ≠ index) → BalanceNotRaised index state after) ∧
      after.inactivityScores = state.inactivityScores := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i passed
  cases computed
  obtain ⟨same, lower, scores⟩ := kept_passPendingConsolidations (index := index) passed
  exact ⟨same.mono fun i ⟨c, member, eq⟩ => ⟨c, by simpa using member, eq⟩,
    fun untargeted => lower fun c member => untargeted c (by simpa using member), scores⟩

/-- From Electra, the pending consolidations raise no balance of a validator none targets.

The consolidations are those of the queue before the step. -/
theorem balanceNotRaised_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : Nat}
    (untargeted : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.targetIndex.toNat ≠ index) :
    BalanceNotRaised index state after :=
  (kept_processPendingConsolidations computed).2.1 untargeted

/-- Two states with the same balances, the same registry and the same scores. -/
def SameBalancesRegistryScores (state after : BeaconState preset fork) : Prop :=
  after.balances = state.balances ∧ after.validators = state.validators ∧
    after.inactivityScores = state.inactivityScores

/-- From Altair, the steps after the effective balances keep the balances and the registry.

They also keep the scores. -/
theorem sameBalancesRegistryScores_tail (altair : .altair ≤ fork)
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesAfter .effectiveBalances) state after) :
    SameBalancesRegistryScores state after := by
  refine trace.transport SameBalancesRegistryScores (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    fun k member a b ok => ?_
  have edge := EpochStage.action_cases.mp ok
  cases k <;> simp only [EpochStage.Edge] at edge <;> try exact absurd member (by decide)
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact ⟨rfl, rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl, rfl⟩
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl⟩
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl⟩
  case participation =>
    simp only [altair, ↓reduceDIte] at edge
    subst edge
    exact ⟨rfl, rfl, rfl⟩
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case preregistrationExpiry =>
    split at edge <;> (subst edge; exact ⟨rfl, rfl, rfl⟩)

/-- The stages between the builder payments and the effective balances keep the balances.

They also keep the registry and the scores.

No stage runs between those two today. -/
theorem sameBalancesRegistryScores_between
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBetween .payments .effectiveBalances) state after) :
    SameBalancesRegistryScores state after :=
  trace.transport SameBalancesRegistryScores (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    fun k member _ _ _ => by cases k <;> exact absurd member (by decide)

/-- The update of the effective balances keeps the scores. -/
private theorem processEffectiveBalanceUpdates_scores
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    after.inactivityScores = state.inactivityScores := by
  rw [processEffectiveBalanceUpdates_frame computed]

/-- From Altair, the pending deposits write a score only as a zero.

Each score after the deposits was there before, or is zero. -/
private theorem scoresKeptOrZero_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (altair : .altair ≤ fork) (i : Nat) (v : UInt64)
    (found : (after.inactivityScores altair).data[i]? = some v) :
    (state.inactivityScores altair).data[i]? = some v ∨ v = 0 := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have each := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ∀ (i : Nat) (v : UInt64),
      (s.inactivityScores altair).data[i]? = some v →
        (state.inactivityScores altair).data[i]? = some v ∨ v = 0)
    (fun s deposit t held step j w seen => by
      rcases applyPendingDeposit_cases step with rfl | ⟨_, raised⟩ | ⟨_, added⟩
      · exact held j w seen
      · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact held j w seen
      · exact ((addValidatorToRegistry_keeps altair added).2.2.2 j w seen).elim (held j w) .inr)
    (fun _ _ found => .inl found) run.applies
  exact each i v found

/-- At every fork from Altair and Electra, the pending deposits write a score only as a zero. -/
private theorem scoresKeptOrZero_processPendingDepositsAtFork {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after)
    (altair : .altair ≤ fork) (i : Nat) (v : UInt64)
    (found : (after.inactivityScores altair).data[i]? = some v) :
    (state.inactivityScores altair).data[i]? = some v ∨ v = 0 := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · refine processPendingDeposits_invariant_of_mem (fun now => ∀ (i : Nat) (v : UInt64),
        (now.inactivityScores altair).data[i]? = some v →
          (state.inactivityScores altair).data[i]? = some v ∨ v = 0)
      (fun s t _ _ held applied j w seen =>
        (scoresKeptOrZero_applyPendingDepositPq applied altair j w seen).elim (held j w) .inr)
      (fun _ _ _ held => held) (fun _ _ found => .inl found) computed i v found
  · exact scoresKeptOrZero_processPendingDeposits computed altair i v found

/-- From Altair, a successful epoch runs its steps in order, each with its effect on a validator.

Justification comes first, then the update of the inactivity scores, then the rewards.

The steps up to the update of the effective balances follow, then that update, then the rest.

Up to that update, a validator of the registry before the epoch keeps its effective balance.

Its balance there does not rise from the rewards on, if no deposit or consolidation credits it.
-/
private theorem processEpochAltair_walk {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    ∃ justified scored rewarded reserved settled updated,
      -- Justification comes first.
      processJustificationAndFinalization state = .ok justified ∧
      -- Justification keeps the balances and the registry.
      justified.balances = state.balances ∧ justified.validators = state.validators ∧
      -- The update of the inactivity scores comes next.
      processInactivityUpdates config justified altair = .ok scored ∧
      -- Then come the rewards.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- From PQ the reserve is paid; before PQ this stage keeps the state.
      EpochStage.Edge config checks .reserveRewards rewarded reserved ∧
      -- The update of the effective balances then runs.
      processEffectiveBalanceUpdates settled = .ok updated ∧
      -- The later steps keep the balances and the registry.
      after.balances = updated.balances ∧ after.validators = updated.validators ∧
      -- Every score after the epoch was there after the update of the scores, or is zero.
      --
      -- Only the pending deposits write a score, and each such score is zero.
      (∀ (i : Nat) (v : UInt64), (after.inactivityScores altair).data[i]? = some v →
        (scored.inactivityScores altair).data[i]? = some v ∨ v = 0) ∧
      -- At the position of a validator of the registry before the epoch, the rest follows.
      ∀ {index : Nat} {validator : Validator},
        state.validators.data[index]? = some validator →
        ∃ kept,
          -- Uncredited: no pending deposit has its key, and no pending consolidation targets it.
          --
          -- Its balance then does not rise from the reserve rewards up to the effective-balance
          -- update.
          ((∀ electra : .pectra ≤ fork, ∀ deposit ∈ (state.pendingDeposits electra).data,
              deposit.pubkey ≠ validator.pubkey) →
            (∀ electra : .pectra ≤ fork,
              ∀ consolidation ∈ (state.pendingConsolidations electra).data,
                consolidation.targetIndex.toNat ≠ index) →
            BalanceNotRaised index reserved settled) ∧
          -- It keeps its effective balance up to the effective-balance update.
          --
          -- It also keeps its withdrawal credentials up to the same update.
          --
          -- From PQ a consolidation raises the effective balance of its target, so the effective
          -- balance is kept when none targets the position.
          settled.validators.data[index]? = some kept ∧
          ((∀ electra : .pectra ≤ fork,
              ∀ consolidation ∈ (state.pendingConsolidations electra).data,
                consolidation.targetIndex.toNat ≠ index) →
            kept.effectiveBalance = validator.effectiveBalance) ∧
          kept.withdrawalCredentials = validator.withdrawalCredentials ∧
          -- Every step after the rewards keeps the inactivity score at the position.
          ScoreKept index rewarded after := by
  rw [processEpochAltair_eq_run] at computed
  obtain ⟨run⟩ := (EpochTrace.run_ok_iff.mp computed).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, reserved, reservedOk,
      registered, registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk,
      consolidated, consolidatedOk, paid, paidOk, settled, settledOk := between, updated, updatedOk,
      laterOk := trace, .. } => ?_
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    EpochStage.action_cases.mp justifiedOk
  have scoredEq := EpochStage.action_cases.mp scoredOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok rewarded :=
    EpochStage.action_cases.mp rewardedOk
  have updatedEq : processEffectiveBalanceUpdates settled = .ok updated :=
    EpochStage.action_cases.mp updatedOk
  -- Justification keeps the balances, the registry and both queues.
  have justifiedSame : justified.balances = state.balances ∧
      justified.validators = state.validators ∧
      justified.pendingDeposits = state.pendingDeposits ∧
      justified.pendingConsolidations = state.pendingConsolidations := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩
  -- The scores and the rewards keep the registry and both queues.
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  have rewardedValidators : rewarded.validators = state.validators :=
    (congrArg BeaconState.validators rewardedFrame).trans
      ((congrArg BeaconState.validators scoredFrame).trans justifiedSame.2.1)
  have rewardedDeposits : rewarded.pendingDeposits = state.pendingDeposits :=
    (congrArg BeaconState.pendingDeposits rewardedFrame).trans
      ((congrArg BeaconState.pendingDeposits scoredFrame).trans justifiedSame.2.2.1)
  have rewardedConsolidations : rewarded.pendingConsolidations = state.pendingConsolidations :=
    (congrArg BeaconState.pendingConsolidations rewardedFrame).trans
      ((congrArg BeaconState.pendingConsolidations scoredFrame).trans justifiedSame.2.2.2)
  have rewardedScores : rewarded.inactivityScores = scored.inactivityScores := by
    rw [rewardedFrame]
  -- The registry updates, the slashings and the reset of the votes raise no balance.
  have resetKept : Kept slashed reset := by
    have edge := EpochStage.action_cases.mp resetOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processEth1DataReset, bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge <;>
        (simp only [pure, Except.pure, Except.ok.injEq] at edge
         subst edge
         exact ⟨ValidatorsKept.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · subst edge
      exact Kept.refl _
  -- The rewards of the reserve raise only balances.
  have reserveFrame : ValidatorsKept rewarded reserved ∧
      reserved.pendingDeposits = rewarded.pendingDeposits ∧
      reserved.pendingConsolidations = rewarded.pendingConsolidations ∧
      reserved.inactivityScores = rewarded.inactivityScores := by
    have edge := EpochStage.action_cases.mp reservedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · refine processReserveRewards_rel
        (fun s t => ValidatorsKept s t ∧ t.pendingDeposits = s.pendingDeposits ∧
          t.pendingConsolidations = s.pendingConsolidations ∧
          t.inactivityScores = s.inactivityScores)
        (fun s => ⟨ValidatorsKept.refl s, rfl, rfl, rfl⟩)
        (fun one two => ⟨one.1.trans two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
          two.2.2.2.trans one.2.2.2⟩)
        (fun increased => ?_) edge
      obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp increased
      exact ⟨ValidatorsKept.of_eq rfl, rfl, rfl, rfl⟩
    · subst edge
      exact ⟨ValidatorsKept.refl _, rfl, rfl, rfl⟩
  have toReset (index : Nat) : Lowered index reserved reset :=
    (Lowered.of_kept (kept_processRegistryUpdates (EpochStage.action_cases.mp registeredOk))).trans
      ((lowered_processSlashings (EpochStage.action_cases.mp slashedOk)).trans
        (Lowered.of_kept resetKept))
  -- From Electra a pending deposit adds to the balance of the validator with its key.
  --
  -- The deposits carry other keys, and only they write a score, as a zero.
  have depositedStep : (∀ (i : Nat) (v : UInt64), (deposited.inactivityScores altair).data[i]? =
        some v → (reset.inactivityScores altair).data[i]? = some v ∨ v = 0) ∧
      ∀ (index : Nat) (atReset : Validator), reset.validators.data[index]? = some atReset →
        Credited (∀ electra : .pectra ≤ fork,
          ∀ deposit ∈ (reset.pendingDeposits electra).data, deposit.pubkey ≠ atReset.pubkey)
          index reset deposited := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      exact ⟨scoresKeptOrZero_processPendingDepositsAtFork edge altair,
        fun index atReset atResetEq =>
          (credited_processPendingDepositsAtFork edge atResetEq).mono
            fun unnamed => unnamed electra⟩
    · subst edge
      exact ⟨fun _ _ found => .inl found, fun index _ _ => Credited.refl index _⟩
  -- From Electra a pending consolidation adds to the balance of its target.
  --
  -- The consolidations name other targets.
  have consolidatedStep (index : Nat) : CredentialsKept (fun i => ∃ electra : .pectra ≤ fork,
        ∃ c ∈ (deposited.pendingConsolidations electra).data, c.targetIndex.toNat = i)
        deposited consolidated ∧
      ((∀ electra : .pectra ≤ fork,
          ∀ consolidation ∈ (deposited.pendingConsolidations electra).data,
            consolidation.targetIndex.toNat ≠ index) →
        BalanceNotRaised index deposited consolidated) ∧
      consolidated.inactivityScores = deposited.inactivityScores := by
    have edge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      obtain ⟨same, lower, scores⟩ := kept_processPendingConsolidations edge (index := index)
      exact ⟨same.mono fun _ ⟨c, member, eq⟩ => ⟨electra, c, member, eq⟩,
        fun untargeted => lower (untargeted electra), scores⟩
    · subst edge
      exact ⟨.of_eq rfl, fun _ => BalanceNotRaised.refl index _, rfl⟩
  -- The builder payments keep the balances, the registry and the scores.
  --
  -- So do the stages after them and before the update.
  have settledSame : settled.validators = consolidated.validators ∧
      settled.balances = consolidated.balances ∧
      settled.inactivityScores = consolidated.inactivityScores := by
    have edge := EpochStage.action_cases.mp paidOk
    have later := sameBalancesRegistryScores_between between
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processBuilderPendingPayments_eq edge
      exact ⟨by rw [later.2.1, frame], by rw [later.1, frame], by rw [later.2.2, frame]⟩
    · subst edge
      exact ⟨later.2.1, later.1, later.2.2⟩
  -- The update of the effective balances reads the balance reached at that point.
  have tail := sameBalancesRegistryScores_tail altair trace
  refine ⟨justified, scored, rewarded, reserved, settled, updated, justifiedEq, justifiedSame.1,
    justifiedSame.2.1, scoredEq, rewardedEq, EpochStage.action_cases.mp reservedOk, updatedEq,
    tail.1, tail.2.1, ?_, ?_⟩
  · intro i v found
    have afterUpdated : (updated.inactivityScores altair).data[i]? = some v := by
      rw [← tail.2.2]
      exact found
    have afterSettled : (settled.inactivityScores altair).data[i]? = some v := by
      rw [← processEffectiveBalanceUpdates_scores updatedEq]
      exact afterUpdated
    rw [settledSame.2.2, (consolidatedStep 0).2.2] at afterSettled
    rcases depositedStep.1 i v afterSettled with kept | zero
    · rw [(toReset 0).2.2.2.2, reserveFrame.2.2.2, rewardedScores] at kept
      exact .inl kept
    · exact .inr zero
  intro index validator found
  have foundRewarded : rewarded.validators.data[index]? = some validator := by
    rw [rewardedValidators]
    exact found
  obtain ⟨atReset, atResetEq, sameReset⟩ :=
    (reserveFrame.1.trans (toReset index).1) index validator foundRewarded
  have depositedAt : Credited (∀ electra : .pectra ≤ fork,
      ∀ deposit ∈ (state.pendingDeposits electra).data, deposit.pubkey ≠ validator.pubkey)
      index reset deposited :=
    (depositedStep.2 index atReset atResetEq).mono fun unnamed electra => by
      rw [(toReset index).2.2.1, reserveFrame.2.1, rewardedDeposits, sameReset.1]
      exact unnamed electra
  have raised (unnamed : ∀ electra : .pectra ≤ fork,
      ∀ deposit ∈ (state.pendingDeposits electra).data, deposit.pubkey ≠ validator.pubkey)
      (untargeted : ∀ electra : .pectra ≤ fork,
        ∀ consolidation ∈ (state.pendingConsolidations electra).data,
          consolidation.targetIndex.toNat ≠ index) :
      BalanceNotRaised index reserved settled :=
    (toReset index).2.1.trans ((depositedAt.2.1 unnamed).trans
      (((consolidatedStep index).2.1 fun electra => by
        rw [depositedAt.2.2.1, (toReset index).2.2.2.1, reserveFrame.2.2.1,
          rewardedConsolidations]
        exact untargeted electra).trans
        (BalanceNotRaised.of_balances settledSame.2.1 index)))
  obtain ⟨atDeposited, atDepositedEq, sameDeposited⟩ :=
    (reserveFrame.1.trans ((toReset index).1.trans depositedAt.1)) index validator
      foundRewarded
  obtain ⟨kept, atConsolidated, credentials, untouched⟩ :=
    (consolidatedStep index).1 index atDeposited atDepositedEq
  have atKept : settled.validators.data[index]? = some kept := by
    rw [settledSame.1]
    exact atConsolidated
  have effective (untargeted : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ≠ index) :
      kept.effectiveBalance = validator.effectiveBalance := by
    rw [untouched fun ⟨electra, c, member, eq⟩ => untargeted electra c (by
      rw [depositedAt.2.2.1, (toReset index).2.2.2.1, reserveFrame.2.2.1,
        rewardedConsolidations] at member
      exact member) eq]
    exact sameDeposited.2.1
  -- Only the deposits write a score, and only at the end of the registry.
  have scoreKept : ScoreKept index rewarded after :=
    (ScoreKept.of_scores reserveFrame.2.2.2 index).trans <|
      (ScoreKept.of_scores (toReset index).2.2.2.2 index).trans <| depositedAt.2.2.2.trans <|
      (ScoreKept.of_scores (settledSame.2.2.trans (consolidatedStep index).2.2) index).trans <|
      (ScoreKept.of_scores (processEffectiveBalanceUpdates_scores updatedEq) index).trans
        (ScoreKept.of_scores tail.2.2 index)
  exact ⟨kept, raised, atKept, effective, credentials.trans sameDeposited.2.2.1, scoreKept⟩

/-- From Altair, an epoch raises no balance of an uncredited validator after its rewards.

This holds when the epoch succeeds.

Uncredited means that no pending deposit carries its key, and no pending consolidation targets it.

The queues are those of the state before the epoch.

There are none before Electra. -/
theorem balanceNotRaised_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (unnamed : ∀ electra : .pectra ≤ fork, ∀ deposit ∈ (state.pendingDeposits electra).data,
      deposit.pubkey ≠ validator.pubkey)
    (untargeted : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ≠ index) :
    ∃ justified scored rewarded reserved settled updated kept,
      -- Justification comes first.
      processJustificationAndFinalization state = .ok justified ∧
      -- Justification keeps the balances and the registry.
      justified.balances = state.balances ∧ justified.validators = state.validators ∧
      -- The update of the inactivity scores comes next.
      processInactivityUpdates config justified altair = .ok scored ∧
      -- Then come the rewards.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- From PQ the reserve is paid; before PQ this stage keeps the state.
      EpochStage.Edge config checks .reserveRewards rewarded reserved ∧
      -- From there up to the update of the effective balances, the balance does not rise.
      BalanceNotRaised index reserved settled ∧
      -- At that point the validator keeps its effective balance and its withdrawal credentials.
      settled.validators.data[index]? = some kept ∧
      kept.effectiveBalance = validator.effectiveBalance ∧
      kept.withdrawalCredentials = validator.withdrawalCredentials ∧
      -- That update then runs.
      processEffectiveBalanceUpdates settled = .ok updated ∧
      -- The later steps keep the balances and the registry.
      after.balances = updated.balances ∧ after.validators = updated.validators ∧
      -- Every step after the rewards keeps the inactivity score of the validator.
      ScoreKept index rewarded after := by
  obtain ⟨justified, scored, rewarded, reserved, settled, updated, justifiedOk, balances,
    validators, scoredOk, rewardedOk, reservedOk, updatedOk, afterBalances, afterValidators, -,
    atIndex⟩ := processEpochAltair_walk computed
  obtain ⟨kept, raised, atKept, effective, credentials, scoreKept⟩ := atIndex found
  exact ⟨justified, scored, rewarded, reserved, settled, updated, kept, justifiedOk, balances,
    validators, scoredOk, rewardedOk, reservedOk, raised unnamed untargeted, atKept,
    effective untargeted,
    credentials, updatedOk, afterBalances, afterValidators, scoreKept⟩

/-- From Altair, an epoch keeps the withdrawal credentials of each validator of the registry. -/
theorem processEpochAltair_credentials {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator) :
    ∃ later, after.validators.data[index]? = some later ∧
      later.withdrawalCredentials = validator.withdrawalCredentials := by
  obtain ⟨_, _, _, _, settled, updated, -, -, -, -, -, -, updatedOk, -, afterValidators, -,
    atIndex⟩ := processEpochAltair_walk computed
  obtain ⟨kept, -, atKept, -, credentials, -⟩ := atIndex found
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned updatedOk atKept
  obtain ⟨new, read, -⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap updatedOk atKept owned
  exact ⟨{ kept with effectiveBalance := new }, by rw [afterValidators]; exact read, credentials⟩

/-- From Altair, the steps of an epoch after the update of the inactivity scores keep a score.

This holds when the epoch succeeds, at each position of the registry before the epoch.

It needs no premise on the deposits or the consolidations. -/
theorem scoresKept_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    ∃ justified scored, processJustificationAndFinalization state = .ok justified ∧
      -- The update of the scores follows justification, as in the epoch itself.
      processInactivityUpdates config justified altair = .ok scored ∧
      (∀ index, index < state.validators.data.size → ScoreKept index scored after) ∧
      -- At every position, also past that registry, a later score is the updated one, or zero.
      ∀ (i : Nat) (v : UInt64), (after.inactivityScores altair).data[i]? = some v →
        (scored.inactivityScores altair).data[i]? = some v ∨ v = 0 := by
  -- Only the pending deposits write a score, and each such score is zero.
  obtain ⟨justified, scored, rewarded, _, _, _, justifiedOk, -, -, scoredOk, rewardedOk, -, -,
    -, -, zero, atIndex⟩ := processEpochAltair_walk computed
  refine ⟨justified, scored, justifiedOk, scoredOk, fun index inside => ?_, zero⟩
  obtain ⟨-, -, -, -, -, kept⟩ := atIndex (Array.getElem?_eq_getElem inside)
  have scores : rewarded.inactivityScores = scored.inactivityScores := by
    rw [processRewardsAndPenalties_frame rewardedOk]
  exact (ScoreKept.of_scores scores index).trans kept

/-- From Altair, the steps of an epoch after the update of the inactivity scores keep a score.

This holds when the epoch succeeds, at each position of the registry before the epoch.

It needs no premise on the deposits or the consolidations.

The update of the scores follows justification, as in the epoch itself. -/
theorem scoreKept_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ∃ justified scored, processJustificationAndFinalization state = .ok justified ∧
      processInactivityUpdates config justified altair = .ok scored ∧
      ScoreKept index scored after := by
  obtain ⟨justified, scored, justifiedOk, scoredOk, kept, -⟩ :=
    scoresKept_processEpochAltair computed
  exact ⟨justified, scored, justifiedOk, scoredOk, kept index inside⟩

end EthLib.Consensus
