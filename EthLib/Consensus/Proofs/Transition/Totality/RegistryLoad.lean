module

public import EthLib.Consensus.Proofs.Transition.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# Proofs: a slot never raises the validators plus the pending deposits

The proofs that the steps of an epoch succeed assume a registry within its limit.

From Electra an epoch adds validators, one for each pending deposit with a new key that it applies.

So the size of the registry alone can grow from one slot to the next.

The validators plus the pending deposits cannot, as each case of a pending deposit shows:

- A deposit that adds a validator leaves the queue, so the count stays the same.
- A top-up leaves the queue and adds no validator, so the count falls by one.
- A postponed deposit leaves the queue and enters it again at its end.

No other step of a slot adds a validator or a pending deposit.

So a slot never raises the count, at every fork.

The upgrades between forks and the blocks have their own statements.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A step that keeps the size of the registry and the queue of pending deposits. -/
def LoadKept (state after : BeaconState preset fork) : Prop :=
  after.validators.data.size = state.validators.data.size ∧
    after.pendingDeposits = state.pendingDeposits

/-- Each state keeps its registry size and its queue. -/
theorem LoadKept.refl (state : BeaconState preset fork) : LoadKept state state :=
  ⟨rfl, rfl⟩

/-- Two steps that keep the count chain. -/
theorem LoadKept.trans {first second third : BeaconState preset fork}
    (one : LoadKept first second) (two : LoadKept second third) : LoadKept first third :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- A step that leaves the registry and the queue unchanged keeps both sizes. -/
theorem LoadKept.of_validators
    (validators : after.validators = state.validators := by rfl)
    (pending : after.pendingDeposits = state.pendingDeposits := by rfl) : LoadKept state after :=
  ⟨by rw [validators], pending⟩

/-- A step that keeps both sizes leaves the validators plus the pending deposits unchanged. -/
theorem LoadKept.registryLoad_eq (same : LoadKept state after) :
    registryLoad after = registryLoad state := by
  unfold registryLoad
  rw [same.1, same.2]

/-- A fold whose every step keeps the count keeps it. -/
theorem LoadKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (same : ∀ s x s', step s x = .ok s' → LoadKept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : LoadKept state after :=
  foldlM_ok_rel LoadKept LoadKept.refl LoadKept.trans same computed

/-- The steps of an epoch other than the pending deposits keep the registry size and the queue.

Writes to a balance or to a validator, and the start of an exit, keep them too. -/
theorem loadKeptLaws : EpochStepLaws (@LoadKept preset fork) where
  refl := LoadKept.refl
  trans := LoadKept.trans
  setValidatorAt set _ _ _ _ _ := by
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    exact ⟨(sameSizes_putValidator _ inside _).1, rfl⟩
  increaseBalance computed := by
    obtain ⟨_, set⟩ := increaseBalance_ok computed
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact ⟨rfl, rfl⟩
  decreaseBalance computed := by
    obtain ⟨_, set⟩ := decreaseBalance_ok computed
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact ⟨rfl, rfl⟩
  initiateValidatorExit computed := by
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok computed
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      exact ⟨(sameSizes_putValidator _ inside _).1, rfl⟩
  -- From PQ the churn booking writes only the consolidation churn.
  bookConsolidation _ _ _ _ _ _ _ _ _ := ⟨rfl, rfl⟩
  -- From PQ, the attester record writes touch only the attester records.
  recordsPush _ _ _ := ⟨rfl, rfl⟩
  recordsPrune _ _ _ _ := ⟨rfl, rfl⟩
  recordsSet _ _ _ _ := ⟨rfl, rfl⟩
  eth1DataVotes _ _ := ⟨rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl⟩
  -- From PQ the expiry writes only the preregistrations.
  preregistrationExpiry _ _ := ⟨rfl, rfl⟩

/-- A fold whose steps each add at most one validator adds at most one for each item. -/
theorem foldlM_validators_size_le {α ε : Type}
    {action : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (bound : ∀ s a t, action s a = .ok t →
      t.validators.data.size ≤ s.validators.data.size + 1)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM action s = .ok t) :
    t.validators.data.size ≤ s.validators.data.size + items.length := by
  simpa using foldlM_ok_le_add_sum (·.validators.data.size) (fun _ => 1) bound ok

/-- The pending deposits of an epoch never raise the validators plus the pending deposits. -/
theorem processPendingDeposits_registryLoad_le {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    registryLoad after ≤ registryLoad state := by
  -- From Electra an epoch adds a validator for each pending deposit with a new key that it applies.
  --
  -- So the size of the registry alone can grow from one slot to the next.
  --
  -- A deposit that adds a validator leaves the queue, so the count stays the same.
  --
  -- A top-up leaves the queue and adds no validator, so the count falls by one.
  --
  -- A postponed deposit leaves the queue and enters it again at its end.
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have grown := foldlM_validators_size_le
    (fun _ _ _ ok => (applyPendingDeposit_validators_size_le_and_mem ok).1) run.applies
  have lengths := run.perm.length_eq
  have queueLength := congrArg List.length run.split
  have pushedLength := congrArg List.length run.pushed
  simp only [Array.length_toList, List.length_append] at queueLength pushedLength lengths
  unfold registryLoad
  simp only [electra, ↓reduceDIte]
  omega

/-- A pass over the pending deposits never raises the validators plus the deposits it holds.

Each deposit that it applies adds at most one validator and leaves the queue. -/
private theorem passPendingDeposits_load_le
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (grow : ∀ {s t} {d : PendingDeposit}, applyOne s d = .ok t →
      t.validators.data.size ≤ s.validators.data.size + 1)
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
    {count : Nat} {postponed : Array PendingDeposit} {pass}
    (computed : passPendingDeposits config checks stop nextEpoch available state processed count
      postponed deposits applyOne = .ok pass) :
    pass.1.state.validators.data.size + pass.1.rest.length + pass.1.postponed.size ≤
      state.validators.data.size + deposits.length + postponed.size := by
  induction deposits generalizing state processed count postponed with
  | nil => cases computed; simp
  | cons d rest ih =>
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' (split at computed <;> try cases computed)
    all_goals first
      | (have later := ih ‹_›
         have added := grow ‹_›
         simp only [List.length_cons] at later ⊢
         omega)
      | (have later := ih ‹_›
         simp only [List.length_cons, Array.size_push] at later ⊢
         omega)
      | simp

/-- The pending deposits of an epoch never raise the validators plus the pending deposits,
when each deposit that they apply adds at most one validator. -/
private theorem processPendingDeposits_load_le
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (grow : ∀ {s t} {d : PendingDeposit}, applyOne s d = .ok t →
      t.validators.data.size ≤ s.validators.data.size + 1)
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    registryLoad after ≤ registryLoad state := by
  unfold processPendingDeposits at computed
  simp only [bind_ok_iff, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, _, _, _, _, pass, passOk, last⟩ := computed
  have bound := passPendingDeposits_load_le grow passOk
  simp only [Array.length_toList, Array.size_empty, Nat.add_zero] at bound
  -- The new queue holds the deposits that the pass did not reach, then those it postponed.
  split at last <;>
  · obtain ⟨_, _, written⟩ := bind_ok_iff.mp last
    cases written
    unfold registryLoad
    simp only [electra, ↓reduceDIte, Array.size_append, List.size_toArray]
    omega

/-- A booking of the PQ churn keeps the size of the registry. -/
private theorem replaceSmallest_validators_size {perEpoch amount : Gwei} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {path : PqDeposits.Admission} {forkEpoch : Epoch} {won : Bool}
    (computed : PqDeposits.replaceSmallest perEpoch state electra index amount path forkEpoch =
      .ok (after, won)) :
    after.validators.data.size = state.validators.data.size := by
  unfold PqDeposits.replaceSmallest at computed
  split at computed
  · cases computed; rfl
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨⟨mid, _⟩, scheduled, _, set, rfl, _⟩ := computed
    rw [(sameSizes_setValidatorAt set).1]
    obtain ⟨⟨moved, _⟩, moveOk, rest⟩ := bind_ok_iff.mp scheduled
    have movedSize := (PqDeposits.moveToActiveValidator_frame moveOk).1
    cases path with
    | fromReserve => cases rest; exact movedSize
    | newValidator =>
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨_, _, _, _, _, entered, rfl, _⟩ := rest
      exact (sameSizes_setValidator entered).1.trans movedSize
  · cases computed; rfl

/-- From PQ a pending deposit adds at most one validator. -/
private theorem applyPendingDepositPq_validators_size_le {pq : .pq ≤ fork}
    {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) :
    after.validators.data.size ≤ state.validators.data.size + 1 := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  -- A top-up keeps the size of the registry.
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, topUp⟩ := computed
    exact Nat.le_succ_of_le (Nat.le_of_eq (PqDeposits.applyTopUp_frame topUp).1)
  · obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
    cases creates
    · cases rest; exact Nat.le_succ _
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨_, _, added, add, _, _, branch⟩ := rest
    -- A new key adds one validator, and the steps after it keep the size of the registry.
    have pushed : added.validators.data.size = state.validators.data.size + 1 := by
      rw [addValidatorToRegistry_validators_eq_push add, Array.size_push]
    rw [← pushed]
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
      cases won
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at finish
        obtain ⟨_, _, set⟩ := finish
        exact Nat.le_of_eq ((sameSizes_setValidator set).1.trans (by rfl))
      · cases finish
        exact Nat.le_of_eq (replaceSmallest_validators_size (after := scheduled) replace)
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, set⟩ := branch
      exact Nat.le_of_eq (sameSizes_setValidator set).1

/-- The pending deposits of an epoch never raise the validators plus the pending deposits,
at every fork from Electra. -/
theorem processPendingDepositsAtFork_registryLoad_le {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    registryLoad after ≤ registryLoad state := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · exact processPendingDeposits_load_le applyPendingDepositPq_validators_size_le computed
  · exact processPendingDeposits_registryLoad_le computed

/-- Justification and finalization keep the registry size and the queue. -/
theorem loadKept_justification
    (computed : processJustificationAndFinalization state = .ok after) : LoadKept state after := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
    exact ⟨by rw [← rest], by rw [← rest]⟩

/-- The builder payments keep the registry size and the queue. -/
theorem loadKept_builderPayments {gloas : .glamsterdam ≤ fork}
    (computed : processBuilderPendingPayments state gloas = .ok after) : LoadKept state after := by
  rw [processBuilderPendingPayments_eq computed]
  exact ⟨rfl, rfl⟩

/-- The epoch transition never raises the validators plus the pending deposits, at every fork. -/
theorem processEpoch_registryLoad_le (computed : processEpoch config checks state = .ok after) :
    registryLoad after ≤ registryLoad state := by
  -- Each stage of the epoch other than the pending deposits keeps the registry size and the queue.
  refine (processEpoch_trace computed).transport (fun a b => registryLoad b ≤ registryLoad a)
    (fun _ => Nat.le_refl _) (fun one two => Nat.le_trans two one) fun stage _ a b ok => ?_
  have edge := EpochStage.action_cases.mp ok
  by_cases deposits : stage = .pendingDeposits
  · subst stage
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDepositsAtFork_registryLoad_le edge
    · exact edge ▸ Nat.le_refl _
  refine Nat.le_of_eq (LoadKept.registryLoad_eq ?_)
  cases stage
  case justification => exact loadKept_justification edge
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact loadKept_builderPayments edge
    · exact edge ▸ LoadKept.refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · subst edge
      exact ⟨rfl, rfl⟩
    · exact loadKeptLaws.processParticipationRecordUpdates edge
  case pendingDeposits => exact absurd rfl deposits
  all_goals exact loadKeptLaws.epochEdge (by simp) ok

/-- A slot never raises the validators plus the pending deposits, at every fork.

The slot stays in its fork: the upgrades come after it. -/
theorem advanceSlot_registryLoad_le (computed : advanceSlot config checks state = .ok after) :
    registryLoad after ≤ registryLoad state := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- No step of a slot other than the pending deposits adds a validator or a pending deposit.
  have slotKept : LoadKept run.epoched run.result := ⟨rfl, rfl⟩
  rw [LoadKept.registryLoad_eq slotKept]
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · rw [cachedEq] at epochedOk
    refine Nat.le_trans (processEpoch_registryLoad_le epochedOk) (Nat.le_of_eq ?_)
    exact LoadKept.registryLoad_eq ⟨rfl, rfl⟩
  · rw [same, cachedEq]
    exact Nat.le_of_eq (LoadKept.registryLoad_eq ⟨rfl, rfl⟩)

/-- A run of slots never raises the validators plus the pending deposits, at every fork. -/
theorem advanceSlots_registryLoad_le {count : Nat}
    (computed : advanceSlots config checks count state = .ok after) :
    registryLoad after ≤ registryLoad state := by
  induction count generalizing state with
  | zero =>
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ Nat.le_refl _
  | succ count hold =>
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact Nat.le_trans (hold rest) (advanceSlot_registryLoad_le nextOk)

end EthLib.Consensus
