module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: the withdrawal ledger along a run

Along every run, each withdrawal index is charged once, with no gap and no repeat.

The next withdrawal index advances by the number of charged withdrawals, across every fork upgrade.

From Gloas, a block on a full parent counts as charged the list it records for the next payload.

Slots, upgrades and blocks on an empty parent keep that record, so it is a suffix of the charges.

A block on a full parent first charges the withdrawals queued for builders, in queue order.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The next withdrawal index of a state, or zero before Capella.

The upgrade to Capella sets the index to zero, so both readings agree across that upgrade. -/
def nextWithdrawalIndexOrZero (x : ForkedBeaconState preset) : Nat :=
  if capella : .shapella ≤ x.fork then (x.state.nextWithdrawalIndex capella).toNat else 0

/-- The withdrawals that a step charges.

From Gloas, its full parent test agrees with that of the withdrawal step on accepted blocks. -/
def Step.chargedWithdrawals {x y : ForkedBeaconState preset} :
    Step config checks x y → List Withdrawal
  -- A slot charges none.
  | .slot _ => []
  | .block (fork := fork) (before := before) (after := after) _ signed _ _ =>
    if capella : .shapella ≤ fork then
      if gloas : .glamsterdam ≤ fork then
        -- A full parent: the bid builds on the hash of the latest bid.
        if (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (before.latestExecutionPayloadBid gloas).blockHash then
          -- From Gloas, a block on a full parent charges the list it records for the next payload.
          (after.payloadExpectedWithdrawals gloas).data.toList
        -- A block on an empty parent charges none.
        else []
      -- Before Gloas, a block charges the withdrawals of its own payload.
      else ((signed.message.body.executionPayload
        ⟨Nat.le_trans (by decide) capella, Nat.lt_of_not_le gloas⟩).withdrawals capella).data.toList
    -- Before Capella, a block charges none.
    else []

/-- The second state keeps the next withdrawal index, the recorded withdrawals and the bid. -/
private def LedgerKept (s t : BeaconState preset fork) : Prop :=
  t.nextWithdrawalIndex = s.nextWithdrawalIndex ∧
    t.payloadExpectedWithdrawals = s.payloadExpectedWithdrawals ∧
    t.latestExecutionPayloadBid = s.latestExecutionPayloadBid

namespace LedgerKept

variable {s t u : BeaconState preset fork}

/-- Keeping the withdrawal fields is reflexive. -/
private theorem refl (s : BeaconState preset fork) : LedgerKept s s := ⟨rfl, rfl, rfl⟩

/-- Keeping the withdrawal fields is transitive. -/
private theorem trans (one : LedgerKept s t) (two : LedgerKept t u) : LedgerKept s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- A step that writes only what the registry mutators write keeps the withdrawal fields. -/
private theorem of_writes (step : WritesRegistry s t) : LedgerKept s t :=
  step.keeps fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Epoch frame laws for withdrawal-field preservation. -/
private theorem laws : EpochFrameLaws (@LedgerKept preset fork) where
  refl := refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := of_writes (writesRegistry_setValidatorAt set)
  increaseBalance ok := of_writes (writesRegistry_increaseBalance ok)
  decreaseBalance ok := of_writes (writesRegistry_decreaseBalance ok)
  initiateValidatorExit ok := of_writes (writesRegistry_initiateValidatorExit ok)
  addValidatorToRegistry added _ := of_writes (writesRegistry_addValidatorToRegistry added)
  eth1DataVotes _ _ := ⟨rfl, rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl, rfl⟩
  pendingDeposits _ _ _ := ⟨rfl, rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl, rfl⟩

/-- Processing an attestation keeps the withdrawal fields. -/
private theorem attestation {x : Attestation preset fork} {p : Slot}
    (ok : processAttestation config checks s p x = .ok t) : LedgerKept s t := by
  by_cases altair : Base.Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have last : LedgerKept run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        LedgerKept s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl, rfl⟩
    exact (flags _ _).trans ((of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl, rfl⟩

/-- Processing the parent execution payload keeps the withdrawal fields. -/
private theorem parent {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : LedgerKept s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, rfl⟩
  · exact refl _
  have fold {α ε : Type} {f : BeaconState preset fork → α → Except ε _}
      (each : ∀ s x t, f s x = .ok t → LedgerKept s t) {items : List α}
      {a b : BeaconState preset fork}
      (ok : items.foldlM f a = .ok b) : LedgerKept a b :=
    foldlM_ok_rel LedgerKept refl (fun one two => one.trans two) each ok
  have first : LedgerKept s settled := by
    rw [settleParentPayment_eq settledOk]
    exact ⟨rfl, rfl, rfl⟩
  exact first.trans <|
    (fold (fun _ _ _ ok => of_writes (writesRegistry_processDepositRequest ok)) depositsOk).trans <|
    (fold (fun _ _ _ ok => of_writes (writesRegistry_processWithdrawalRequest ok))
      withdrawalsOk).trans <|
    (fold (fun _ _ _ ok => of_writes (writesRegistry_processConsolidationRequest ok))
      consolidationsOk).trans <|
    (fold (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact ⟨rfl, rfl, rfl⟩) buildersOk).trans <|
    (fold (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact ⟨rfl, rfl, rfl⟩) exitsOk).trans ⟨rfl, rfl, rfl⟩

/-- Every epoch stage keeps the withdrawal fields. -/
private theorem edge {k : EpochStage} (ok : EpochStage.action config checks k s = .ok t) :
    LedgerKept s t := by
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
      k ≠ .pendingDeposits
  · exact laws.toEpochStepLaws.epochEdge ordinary ok
  have edge := EpochStage.action_cases.mp ok
  cases k
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl⟩
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl⟩
    · exact edge ▸ refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · cases edge
      exact ⟨rfl, rfl, rfl⟩
    · simp only [processParticipationRecordUpdates] at edge
      cases edge
      exact ⟨rfl, rfl, rfl⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of LedgerKept refl (fun one two => one.trans two)
        (fun ok => of_writes (writesRegistry_applyPendingDeposit ok)) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
        edge
    · exact edge ▸ refl _
  all_goals simp at ordinary

/-- Advancing one slot keeps the withdrawal fields. -/
private theorem slot (ok : advanceSlot config checks s = .ok t) : LedgerKept s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have one : LedgerKept s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact ⟨rfl, rfl, rfl⟩
  have two : LedgerKept run.cached run.epoched := by
    obtain ⟨_, ok⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact (processEpoch_trace ok).transport LedgerKept refl (fun a b => a.trans b)
        (fun _ _ _ _ ok => edge ok)
    · rw [same]
      exact refl _
  exact one.trans (two.trans ⟨rfl, rfl, rfl⟩)

/-- Processing block operations keeps the withdrawal fields. -/
private theorem operations {body : BeaconBlockBody preset fork} {p : Slot}
    (ok : processOperations config checks s body p = .ok t) : LedgerKept s t := by
  have laws : BlockOperationLaws config checks (@LedgerKept preset fork) :=
    { refl := refl
      trans := fun one two => one.trans two
      proposerSlashing := fun ok =>
        of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok))
      attesterSlashing := fun ok => foldlM_slashIfSlashable_rel LedgerKept refl
        (fun one two => one.trans two) (fun _ _ ok => of_writes (writesRegistry_slashValidator ok))
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
      attestation := fun ok => attestation ok
      deposit := fun ok => of_writes (writesRegistry_processDeposit ok)
      initiateValidatorExit := fun ok => of_writes (writesRegistry_initiateValidatorExit ok)
      setValidatorAt := fun _ set _ _ => of_writes (writesRegistry_setValidatorAt set)
      executionRequests := fun ok => of_writes (writesRegistry_processExecutionRequests ok) }
  exact laws.processOperations ok

end LedgerKept

/-- The withdrawals that a state records for the next payload, or none before Gloas. -/
private def recordedList (x : ForkedBeaconState preset) : List Withdrawal :=
  if gloas : .glamsterdam ≤ x.fork then (x.state.payloadExpectedWithdrawals gloas).data.toList
  else []

/-- The next withdrawal index and recorded withdrawals agree across forks. -/
private def LedgerCarried {f h : Base.Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop :=
  nextWithdrawalIndexOrZero { fork := h, state := t } =
    nextWithdrawalIndexOrZero { fork := f, state := s } ∧
    recordedList { fork := h, state := t } = recordedList { fork := f, state := s }

/-- A same-fork withdrawal-preserving step carries the index and recorded withdrawals. -/
private theorem LedgerKept.carry {s t : BeaconState preset fork} (same : LedgerKept s t) :
    LedgerCarried s t := by
  simp only [LedgerCarried, nextWithdrawalIndexOrZero, recordedList, same.1, same.2.1, and_self]

/-- Carrying the ledger across forks is transitive. -/
private theorem LedgerCarried.trans {f g h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : LedgerCarried s t) (two : LedgerCarried t u) :
    LedgerCarried s u :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- Every fork upgrade keeps the next withdrawal index and recorded withdrawals. -/
private theorem ledgerCarried_upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : LedgerCarried pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case phase0 =>
    obtain ⟨_, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  case altair => subst ok; exact ⟨rfl, rfl⟩
  case bellatrix => subst ok; exact ⟨rfl, rfl⟩
  case shapella => subst ok; exact ⟨rfl, rfl⟩
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queuedOk, compounded⟩ := upgraded
    have two := foldlM_ok_rel LedgerKept LedgerKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · exact LedgerKept.refl _
        · exact .of_writes (writesRegistry_queueExcessActiveBalance queueOk)) compounded
    have one := foldlM_ok_rel LedgerKept LedgerKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        obtain ⟨_, _, _, rfl⟩ := queuePreActivation_writes ok
        exact LedgerKept.of_writes .of_eq)
      queuedOk
    have same := (one.trans two).1
    refine ⟨?_, rfl⟩
    simp only [nextWithdrawalIndexOrZero, same]
    rfl
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact ⟨rfl, rfl⟩
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    exact ⟨rfl, rfl⟩

/-- Advancing a slot across upgrades keeps the next withdrawal index and recorded withdrawals. -/
private theorem ledgerCarried_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) : LedgerCarried x.state y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  exact (LedgerKept.slot slotOk).carry.trans
    (processUpgrades_induction (forked := { fork := x.fork, state := advanced })
      (property := fun post => LedgerCarried advanced post.state)
      (fun before ok => before.trans (ledgerCarried_upgrade ok)) (LedgerKept.refl advanced).carry
      upgrades)

/-- What the withdrawals of a block do to the withdrawal index ledger. -/
private def ChargesIndices (s t : BeaconState preset fork) (capella : .shapella ≤ fork)
    (ws : Array Withdrawal) : Prop :=
  (t.nextWithdrawalIndex capella).toNat = (s.nextWithdrawalIndex capella).toNat + ws.size ∧
    ∀ (i : Nat) (w : Withdrawal), ws[i]? = some w →
      w.index.toNat = (s.nextWithdrawalIndex capella).toNat + i

/-- Applying expected withdrawals advances the next index and records them in Gloas. -/
private theorem chargesIndices_apply {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} (found : getExpectedWithdrawals s capella = .ok expected)
    (ok : applyExpectedWithdrawals s capella expected = .ok t) :
    ChargesIndices s t capella expected.withdrawals ∧ ∀ gloas : .glamsterdam ≤ fork,
      (t.payloadExpectedWithdrawals gloas).data = expected.withdrawals := by
  have index := getExpectedWithdrawals_index found
  refine ⟨⟨?_, fun i w read => ?_⟩, (applyExpectedWithdrawals_frame ok).2⟩
  · unfold applyExpectedWithdrawals at ok
    simp only [bind_ok_iff] at ok
    obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
      ok
    have one : applied.nextWithdrawalIndex = s.nextWithdrawalIndex := by
      unfold applyWithdrawals at appliedOk
      rw [← Array.foldlM_toList] at appliedOk
      exact foldlM_ok_rel (fun a b => b.nextWithdrawalIndex = a.nextWithdrawalIndex)
        (fun _ => rfl) (by intro _ _ _ one two; exact two.trans one) (fun _ _ _ ok => by
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
          · rfl
          · exact (LedgerKept.of_writes (writesRegistry_decreaseBalance lowered)).1) appliedOk
    have three : recorded.nextWithdrawalIndex = indexed.nextWithdrawalIndex := by
      rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    have four : swept.nextWithdrawalIndex = recorded.nextWithdrawalIndex := by
      have partials : ∀ x, x = (if electra : .pectra ≤ fork then
          updatePendingPartialWithdrawals recorded electra
            expected.processedPartialWithdrawalsCount else recorded) →
          x.nextWithdrawalIndex = recorded.nextWithdrawalIndex := by
        rintro x rfl
        split <;> rfl
      generalize (if electra : .pectra ≤ fork then
          updatePendingPartialWithdrawals recorded electra
            expected.processedPartialWithdrawalsCount else recorded) = x at sweptOk partials
      rw [← partials x rfl]
      split at sweptOk
      · simp only [updateNextWithdrawalBuilderIndex] at sweptOk
        split at sweptOk
        · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
          rw [sweptOk]
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at sweptOk
          obtain ⟨_, _, rfl⟩ := sweptOk
          rfl
      · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
        rw [sweptOk]
    have five : t.nextWithdrawalIndex = swept.nextWithdrawalIndex :=
      EpochFrameLaws.updateNextWithdrawalValidatorIndex_of
        (R := fun a b => b.nextWithdrawalIndex = a.nextWithdrawalIndex) (fun _ _ _ => rfl) last
    rw [five, four, three]
    cases back : expected.withdrawals.back? with
    | none =>
      have empty : expected.withdrawals = #[] := Array.back?_eq_none_iff.mp back
      delta updateNextWithdrawalIndex at indexedOk
      rw [back] at indexedOk
      obtain rfl := Except.ok.inj indexedOk
      rw [one, empty]
      rfl
    | some w =>
      delta updateNextWithdrawalIndex at indexedOk
      rw [back] at indexedOk
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at indexedOk
      obtain ⟨next, nextOk, rfl⟩ := indexedOk
      rw [Array.back?_eq_getElem?] at back
      obtain ⟨inside, read⟩ := Array.getElem?_eq_some_iff.mp back
      have last := index _ inside
      rw [read] at last
      simp only [liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at nextOk
      have unit : (1 : UInt64).toNat = 1 := rfl
      dsimp only
      omega
  · obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp read
    exact index i inside

/-- After the parent payload step, a full parent has its block hash as the latest one. -/
private theorem latestBlockHash_of_parentFull {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    {s t : BeaconState preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t)
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (s.latestExecutionPayloadBid gloas).blockHash) :
    t.latestBlockHash gloas = (s.latestExecutionPayloadBid gloas).blockHash := by
  rcases processParentExecutionPayload_ok ok with ⟨differs, -, -⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, -, rfl⟩
  · exact absurd full differs
  · rfl

/-- A withdrawal step with no withdrawals keeps the ledger. -/
private theorem LedgerKept.pays {s t : BeaconState preset fork} (same : LedgerKept s t)
    (capella : .shapella ≤ fork) : ChargesIndices s t capella #[] :=
  ⟨by rw [same.1]; rfl, fun i w read => by simp at read⟩

/-- The ledger law of one accepted block, from Capella on. -/
private theorem chargesIndices_block
    -- The execution engine, pre-state, post-state and accepted block.
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- Processing the block succeeds.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Before Gloas, the block charges the withdrawals of its own payload.
    (∀ during : .bellatrix ≤ fork ∧ fork < .glamsterdam,
      ChargesIndices s t capella ((block.body.executionPayload during).withdrawals capella).data) ∧
    -- From Gloas, a full parent charges the recorded list.
    ∀ gloas : .glamsterdam ≤ fork,
      ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (s.latestExecutionPayloadBid gloas).blockHash →
        ChargesIndices s t capella (t.payloadExpectedWithdrawals gloas).data) ∧
      -- An empty parent charges none and keeps the recorded withdrawals.
      ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
          (s.latestExecutionPayloadBid gloas).blockHash → ChargesIndices s t capella #[] ∧
        t.payloadExpectedWithdrawals gloas = s.payloadExpectedWithdrawals gloas) := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) capella
  obtain ⟨input, last, started, operated, synced, -, -, -⟩ :=
    processBlock_parts_of (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) ok
  have tail : LedgerKept last t := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ⟨rfl, rfl, rfl⟩
    · cases synced
      exact .refl _
  obtain ⟨run, rfl⟩ := started.exists_run
  obtain ⟨_, -, headed⟩ := processBlockHeader_eq run.headedOk
  have header : LedgerKept run.parented run.headed := by rw [headed]; exact ⟨rfl, rfl, rfl⟩
  have head : LedgerKept s run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact .parent (run.parentedOk gloas)
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _
  have vote : LedgerKept run.executed run.voted := by
    obtain ⟨revealed, eq⟩ := processRandao_eq run.revealedOk
    have one : LedgerKept run.executed run.revealed := by rw [eq]; exact ⟨rfl, rfl, rfl⟩
    refine one.trans ?_
    have voted := run.votedOk
    unfold processEth1Data at voted
    simp only at voted
    split at voted
    · obtain ⟨_, -, voted⟩ := bind_ok_iff.mp voted
      split at voted
      · rw [← Except.ok.inj voted]
        exact ⟨rfl, rfl, rfl⟩
      · rw [← Except.ok.inj voted]
        exact ⟨rfl, rfl, rfl⟩
    · cases voted
  obtain ⟨exec, execEq⟩ := processBlockExecution_ok (run.executedOk bellatrix)
  have after : exec.withdrawn.nextWithdrawalIndex = run.executed.nextWithdrawalIndex ∧
      exec.withdrawn.payloadExpectedWithdrawals = run.executed.payloadExpectedWithdrawals := by
    rw [execEq]
    exact ⟨rfl, rfl⟩
  have rest : LedgerKept run.executed t := vote.trans ((LedgerKept.operations operated).trans tail)
  have join {ws : Array Withdrawal} (paid : ChargesIndices run.headed exec.withdrawn capella ws) :
      ChargesIndices s t capella ws := by
    unfold ChargesIndices at paid ⊢
    rw [rest.1, ← after.1, ← (head.trans header).1]
    exact paid
  have moved := exec.withdrawnOk capella
  have kept : exec.withdrawn.latestBlockHash = run.headed.latestBlockHash :=
    (payloadInputs_processWithdrawals moved).latestBlockHash
  refine ⟨fun during => ?_, fun gloas => ?_⟩
  · obtain ⟨expected, found, same, applied⟩ := processWithdrawals_expected during.2 moved
    rw [same]
    exact join (chargesIndices_apply found applied).1
  have hash : run.headed.latestBlockHash = run.parented.latestBlockHash := by rw [headed]
  have bid := (head.trans header).2.2
  refine ⟨fun full => ?_, fun empty => ?_⟩
  · have known : isParentBlockFull run.headed gloas = true := by
      simp only [isParentBlockFull, beq_iff_eq]
      rw [bid, hash]
      exact latestBlockHash_of_parentFull (run.parentedOk gloas) full
    obtain ⟨expected, found, applied, recorded⟩ := processWithdrawals_recorded gloas known moved
    rw [rest.2.1, ← after.2, recorded]
    exact join (chargesIndices_apply found applied).1
  · obtain (⟨-, same⟩ | ⟨known, -⟩) := (processWithdrawals_eq_ok_iff_of_le gloas).mp moved
    · refine ⟨join (LedgerKept.pays (by rw [same]; exact .refl _) capella), ?_⟩
      rw [rest.2.1, ← after.2, same, (head.trans header).2.1]
    · exfalso
      obtain ⟨checked, -⟩ := processExecutionPayloadBid_ok (exec.bidOk gloas)
      have builds := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.2.2.1
      simp only [isParentBlockFull, beq_iff_eq] at known
      rw [kept, known, bid] at builds
      exact empty builds

/-- Converting array-indexed withdrawal payment into a consecutive list range. -/
private theorem ChargesIndices.list {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {ws : Array Withdrawal} (paid : ChargesIndices s t capella ws) :
    ws.toList.map (·.index.toNat) =
      List.range' (s.nextWithdrawalIndex capella).toNat ws.toList.length ∧
    (t.nextWithdrawalIndex capella).toNat =
      (s.nextWithdrawalIndex capella).toNat + ws.toList.length := by
  refine ⟨List.ext_getElem? fun i => ?_, by simpa using paid.1⟩
  by_cases inside : i < ws.size
  · have read := paid.2 i ws[i] (Array.getElem?_eq_getElem inside)
    simp [inside, read]
  · simp [inside]

/-- One step charges consecutive indices and updates the recorded Gloas withdrawals. -/
private theorem withdrawalLedger_step {x y : ForkedBeaconState preset}
    -- One slot step or one accepted block from `x` to `y`.
    (step : Step config checks x y) :
    -- The indices the step charges count up by one from the next index of `x`.
    (step.chargedWithdrawals).map (·.index.toNat) =
        List.range' (nextWithdrawalIndexOrZero x) step.chargedWithdrawals.length ∧
      -- The next withdrawal index advances by the number charged.
      nextWithdrawalIndexOrZero y =
        nextWithdrawalIndexOrZero x + step.chargedWithdrawals.length ∧
      -- The record is what the step charged, empty, or kept when the step charged none.
      (recordedList y = step.chargedWithdrawals ∨ recordedList y = [] ∨
        recordedList y = recordedList x ∧ step.chargedWithdrawals = []) := by
  cases step with
  | slot ok =>
    exact ⟨rfl, (ledgerCarried_slot ok).1, .inr (.inr ⟨(ledgerCarried_slot ok).2, rfl⟩)⟩
  | @block fork before after engine signed due ok =>
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
    by_cases capella : .shapella ≤ fork
    · have paid := chargesIndices_block capella blockRun.processedOk
      have result : blockRun.processed = blockRun.result := rfl
      rw [result, ← same] at paid
      obtain ⟨early, late⟩ := paid
      simp only [Step.chargedWithdrawals, nextWithdrawalIndexOrZero, recordedList, capella,
        ↓reduceDIte]
      split
      · rename_i gloas
        split
        · exact ⟨((late gloas).1 ‹_›).list.1, ((late gloas).1 ‹_›).list.2, .inl rfl⟩
        · obtain ⟨paid, same⟩ := (late gloas).2 ‹_›
          exact ⟨paid.list.1, paid.list.2, .inr (.inr ⟨by rw [same], rfl⟩)⟩
      · have paid := early ⟨Nat.le_trans (by decide) capella, Nat.lt_of_not_le ‹_›⟩
        exact ⟨paid.list.1, paid.list.2, .inr (.inl rfl)⟩
    · have no : ¬ .glamsterdam ≤ fork := fun gloas => capella (Nat.le_trans (by decide) gloas)
      simp [Step.chargedWithdrawals, nextWithdrawalIndexOrZero, recordedList, capella, no]

/-- Combined run induction for consecutive withdrawal indices and Gloas expected withdrawals. -/
private theorem withdrawalLedger_run
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- Charged withdrawal indices are consecutive from `first`'s next index.
    (run.stepList Step.chargedWithdrawals).map (·.index.toNat) =
        List.range' (nextWithdrawalIndexOrZero first)
          (run.stepList Step.chargedWithdrawals).length ∧
      -- The next withdrawal index advances by the number charged.
      nextWithdrawalIndexOrZero last =
        nextWithdrawalIndexOrZero first + (run.stepList Step.chargedWithdrawals).length ∧
      -- The Gloas record is a suffix of what the run charged, or kept with none charged.
      (recordedList last <:+ run.stepList Step.chargedWithdrawals ∨
        recordedList last = recordedList first ∧ run.stepList Step.chargedWithdrawals = []) := by
  induction run with
  | nil => exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  | snoc pre step ih =>
    obtain ⟨listed, reached, kept⟩ := withdrawalLedger_step step
    rw [ih.2.1] at listed reached
    simp only [Run.stepList, List.map_append, List.length_append]
    rw [ih.1, listed, List.range'_append_1]
    refine ⟨rfl, by omega, ?_⟩
    rcases kept with same | none | ⟨same, none⟩
    · exact .inl (same ▸ List.suffix_append _ _)
    · exact .inl (none ▸ List.nil_suffix)
    · rw [same, none, List.append_nil]
      exact ih.2.2

/-- A slot step keeps the withdrawals recorded for the next Gloas payload. -/
theorem payloadExpectedWithdrawals_advanceSlotAcross
    -- The forked states before and after the slot step.
    {x y : ForkedBeaconState preset}
    -- Both states are at Gloas or later.
    (one : .glamsterdam ≤ x.fork) (two : .glamsterdam ≤ y.fork)
    -- Advancing the slot across upgrades succeeds.
    (ok : advanceSlotAcross config checks x = .ok y) :
    -- The recorded expected withdrawals are unchanged.
    (y.state.payloadExpectedWithdrawals two).data =
      (x.state.payloadExpectedWithdrawals one).data :=
  Array.toList_inj.mp
    (by simpa only [recordedList, one, two, ↓reduceDIte] using (ledgerCarried_slot ok).2)

/-- From Gloas, an accepted block on an empty parent keeps the recorded expected withdrawals. -/
theorem payloadExpectedWithdrawals_applySignedBlock_of_parentEmpty
    -- The execution engine, the states before and after, the signed block and the validation flag.
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The block's bid does not build on the state's latest bid hash.
    (empty : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (before.latestExecutionPayloadBid gloas).blockHash)
    -- Applying the signed block succeeds.
    (ok : applySignedBlock config checks engine before signed validateResult = .ok after) :
    -- The recorded expected withdrawals are unchanged.
    after.payloadExpectedWithdrawals gloas = before.payloadExpectedWithdrawals gloas := by
  have capella : Base.Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
  have kept := (((chargesIndices_block capella blockRun.processedOk).2 gloas).2 empty).2
  have result : blockRun.processed = blockRun.result := rfl
  rw [result, ← same] at kept
  exact kept

/-- Along every run, the indices of all charged withdrawals count up by one from the start index.

So no index is charged twice, and none is skipped. -/
theorem Run.chargedWithdrawals_index
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The charged withdrawal indices are consecutive starting from `first`'s next index.
    (run.stepList Step.chargedWithdrawals).map (·.index.toNat) =
      List.range' (nextWithdrawalIndexOrZero first)
        (run.stepList Step.chargedWithdrawals).length :=
  (withdrawalLedger_run run).1

/-- A run ending before Capella charges no withdrawals. -/
theorem Run.chargedWithdrawals_eq_nil_of_lt_shapella
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is before Capella.
    (early : last.fork < .shapella)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- No withdrawals are charged along the run.
    run.stepList Step.chargedWithdrawals = [] := by
  have no : ¬ Base.Fork.shapella ≤ last.fork := Nat.not_le_of_lt early
  have zero : nextWithdrawalIndexOrZero last = 0 := dite_eq_right no
  exact List.eq_nil_of_length_eq_zero
    (Nat.eq_zero_of_add_eq_zero_left ((withdrawalLedger_run run).2.1.symm.trans zero))

/-- From Capella, the next withdrawal index advances by the number of charged withdrawals. -/
theorem Run.nextWithdrawalIndex_eq
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Capella or later.
    (capella : .shapella ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The ending next withdrawal index equals the starting index plus the count charged.
    (last.state.nextWithdrawalIndex capella).toNat =
      nextWithdrawalIndexOrZero first + (run.stepList Step.chargedWithdrawals).length := by
  rw [← (withdrawalLedger_run run).2.1]
  simp only [nextWithdrawalIndexOrZero, capella, ↓reduceDIte]

/-- From Gloas, the withdrawals recorded by the last state are a suffix of what the run charged.

Or the run charged nothing, and they are those that the starting state records at Gloas. -/
theorem Run.payloadExpectedWithdrawals_suffix
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Gloas or later.
    (gloas : .glamsterdam ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- Either the recorded withdrawals are a suffix of what the run charged,
    (last.state.payloadExpectedWithdrawals gloas).data.toList <:+
        run.stepList Step.chargedWithdrawals ∨
      -- or the run charged nothing and the recorded list is that of the starting Gloas state.
      run.stepList Step.chargedWithdrawals = [] ∧ ∃ before : .glamsterdam ≤ first.fork,
        (last.state.payloadExpectedWithdrawals gloas).data =
          (first.state.payloadExpectedWithdrawals before).data := by
  have kept := (withdrawalLedger_run run).2.2
  simp only [recordedList, gloas, ↓reduceDIte] at kept
  rcases kept with suffix | ⟨same, none⟩
  · exact .inl suffix
  split at same
  · exact .inr ⟨none, ‹_›, Array.toList_inj.mp same⟩
  · rw [same]
    exact .inl List.nil_suffix

/-! ## Queued builder withdrawals -/

/-- Whether a step is a block that builds on the payload of its parent, from Gloas on. -/
def Step.onFullParent {x y : ForkedBeaconState preset} : Step config checks x y → Bool
  | .slot _ => false
  | .block (fork := fork) (before := before) _ signed _ _ =>
    if gloas : .glamsterdam ≤ fork then
      -- A full parent: the bid builds on the hash of the latest bid.
      decide ((signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash)
    else false

/-- The number of blocks of a run that build on the payload of their parent, from Gloas on. -/
def Run.fullParentCount {first last : ForkedBeaconState preset} :
    Run config checks first last → Nat
  | .nil => 0
  | .snoc pre step => pre.fullParentCount + step.onFullParent.toNat

/-- A withdrawal pays an entry of the queue of builder withdrawals. -/
private def Pays (withdrawal : Withdrawal) (pending : BuilderPendingWithdrawal) : Prop :=
  withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
    withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount

/-- The loop pays the front of the queue, up to its limit, and keeps the withdrawals so far. -/
private theorem getBuilderWithdrawals_loop_front {prior : Array Withdrawal} {limit : UInt64} :
    -- The rest `queue`, the `withdrawals` so far, the `next` index and the count `processed`.
    ∀ (queue : List BuilderPendingWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat) {result : WithdrawalsPart},
    -- The loop over the queued builder withdrawals gives `result`.
    getBuilderWithdrawals.loop prior limit queue withdrawals next processed = .ok result →
      -- It reads the whole queue, or as many entries as places are left.
      result.processedCount = processed +
          min queue.length (limit.toNat - (prior.size + withdrawals.size)) ∧
        -- It keeps the withdrawals so far.
        (∀ withdrawal ∈ withdrawals.toList, withdrawal ∈ result.withdrawals.toList) ∧
        -- A withdrawal of the result pays each entry that it reads.
        ∀ i pending, queue[i]? = some pending → processed + i < result.processedCount →
          ∃ withdrawal ∈ result.withdrawals.toList, Pays withdrawal pending
  | [], _, _, _, _, computed => by
    simp only [getBuilderWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨by simp, fun _ member => member, fun _ _ found => by simp at found⟩
  | pending :: rest, withdrawals, _, processed, _, computed => by
    simp only [getBuilderWithdrawals.loop] at computed
    split at computed
    · rename_i reached
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      refine ⟨?_, fun _ member => member, fun _ _ _ inside => ?_⟩
      · rw [Nat.sub_eq_zero_of_le reached, Nat.min_zero, Nat.add_zero]
      · dsimp only at inside
        omega
    · rename_i below
      simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨count, kept, front⟩ := getBuilderWithdrawals_loop_front rest _ _ _ loopOk
      refine ⟨?_, fun withdrawal member => kept _ (by simp [member]),
        fun i entry found inside => ?_⟩
      · rw [count, Array.size_push, List.length_cons]
        omega
      · cases i with
        | zero =>
          rw [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨_, kept _ (by rw [Array.toList_push]
                               exact List.mem_append_right _ (List.mem_singleton_self _)),
            rfl, rfl, rfl⟩
        | succ i =>
          rw [List.getElem?_cons_succ] at found
          exact front i entry found (by omega)

/-- What a step does to the queue of builder withdrawals, with the withdrawals that it charges.

It appends entries, then drops the front entries that it reads, each paid by a charged one. -/
private def QueueMoves (before after : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (read : Nat) (charged : List Withdrawal) : Prop :=
  ∃ more, (after.builderPendingWithdrawals gloas).data.toList =
      ((before.builderPendingWithdrawals gloas).data.toList ++ more).drop
        (min ((before.builderPendingWithdrawals gloas).data.toList ++ more).length read) ∧
    ∀ i pending, i < read →
      ((before.builderPendingWithdrawals gloas).data.toList ++ more)[i]? = some pending →
        ∃ withdrawal ∈ charged, Pays withdrawal pending

/-- A slot appends to the queue of builder withdrawals, and reads none. -/
private theorem queueMoves_slot {gloas : .glamsterdam ≤ fork}
    {before after : BeaconState preset fork}
    (computed : advanceSlot config checks before = .ok after) :
    QueueMoves before after gloas 0 [] := by
  obtain ⟨_, cached, -, -, cachedFrame, ⟨-, rfl⟩ | ⟨-, pending, paid, -, early, paidOk, late⟩⟩ :=
    advanceSlot_builderSplit (gloas := gloas) computed
  · exact ⟨[], by simp [cachedFrame.withdrawals], fun _ _ none => absurd none (Nat.not_lt_zero _)⟩
  · obtain ⟨quorum, -, queue, -⟩ := processBuilderPendingPayments_spec paidOk
    rw [early.withdrawals, cachedFrame.withdrawals] at queue
    refine ⟨releasedPayments (pending.builderPendingPayments gloas).elements.toList
      preset.SLOTS_PER_EPOCH.toNat quorum, ?_, fun _ _ none => absurd none (Nat.not_lt_zero _)⟩
    rw [Nat.min_zero, List.drop_zero, congrFun late.withdrawals gloas]
    exact queue

/-- The payload of a parent appends to the queue of builder withdrawals. -/
private theorem processParentExecutionPayload_queue {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ∃ more, (after.builderPendingWithdrawals gloas).data.toList =
      (state.builderPendingWithdrawals gloas).data.toList ++ more := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, rfl⟩
  · exact ⟨[], (List.append_nil _).symm⟩
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  obtain ⟨-, -, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
  have kept := congrFun (withdrawals.trans frame.withdrawals) gloas
  dsimp only
  rw [kept]
  unfold settleParentPayment at settledOk
  split at settledOk
  · obtain ⟨_, -, queued⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp settledOk)
    exact ⟨_, queued⟩
  · dsimp only at settledOk
    split at settledOk <;> cases settledOk
    · exact ⟨_, Array.toList_push ..⟩
    · exact ⟨[], (List.append_nil _).symm⟩

/-- On a full parent, a block reads up to its limit from the front of the queue.

On an empty parent it keeps the queue. -/
private theorem queueMoves_block {gloas : .glamsterdam ≤ fork}
    {engine : ExecutionEngine preset fork} {before after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes `before` to `after`.
    (computed : processBlock config checks engine before block = .ok after) :
    -- On a full parent, it reads and charges up to the limit.
    ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash →
      QueueMoves before after gloas (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1)
        (after.payloadExpectedWithdrawals gloas).data.toList) ∧
    -- On an empty parent, it reads and charges none.
    ((block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
        (before.latestExecutionPayloadBid gloas).blockHash →
      QueueMoves before after gloas 0 []) := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, payload, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, -⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨_, _, withdrawn', _, parentOk', headedOk', withdrawnOk', -, -, recorded⟩ :=
    payloadExpectedWithdrawals_processBlock gloas computed
  obtain ⟨more, appended⟩ := processParentExecutionPayload_queue parentOk
  -- The header keeps the queue, and no step after the withdrawals changes it.
  obtain ⟨_, -, headedEq⟩ := processBlockHeader_eq headedOk
  have headedQueue : headed.builderPendingWithdrawals gloas =
      parented.builderPendingWithdrawals gloas := by rw [headedEq]
  have rest : after.builderPendingWithdrawals gloas =
      withdrawn.builderPendingWithdrawals gloas := by
    obtain ⟨_, biddedEq⟩ := processExecutionPayloadBid_eq biddedOk
    rw [syncedFrame.withdrawals, (PaymentCancel.processOperations operatedOk).withdrawals,
      votedFrame.withdrawals, biddedEq]
  have bid : headed.latestExecutionPayloadBid gloas = before.latestExecutionPayloadBid gloas := by
    rw [headedEq]
    exact congrFun (payloadInputs_processParentExecutionPayload parentOk).latestExecutionPayloadBid
      gloas
  refine ⟨fun full => ?_, fun empty => ?_⟩
  · have known : isParentBlockFull headed gloas = true := by
      simp only [isParentBlockFull, beq_iff_eq]
      have hash : headed.latestBlockHash = parented.latestBlockHash := by rw [headedEq]
      rw [bid, hash]
      exact latestBlockHash_of_parentFull parentOk full
    cases parentOk'.symm.trans parentOk
    cases headedOk'.symm.trans headedOk
    -- Both descriptions of the block read the same expected withdrawals.
    obtain ⟨expected, found, applied, -⟩ := processWithdrawals_recorded gloas known withdrawnOk
    obtain ⟨_, found', -, charged⟩ := processWithdrawals_recorded gloas known withdrawnOk'
    cases found'.symm.trans found
    obtain ⟨builders, _, _, _, _, _, _, _, count, _, _, _, whole, counted, buildersOk, -⟩ :=
      getExpectedWithdrawals_parts found
    have readOk := buildersOk gloas
    unfold getBuilderWithdrawals at readOk
    simp only [bind_ok_iff, ensure_ok_iff] at readOk
    obtain ⟨limit, limitOk, _, -, loopOk⟩ := readOk
    have room := room_of_subChecked limitOk
    obtain ⟨read, -, front⟩ := getBuilderWithdrawals_loop_front _ _ _ _ loopOk
    have limitEq : limit.toNat = preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 := by omega
    simp only [Array.size_empty, Nat.zero_add, Nat.add_zero, Nat.sub_zero, limitEq] at read front
    rw [headedQueue, appended] at read front
    refine ⟨more, ?_, fun i pending inside entry => ?_⟩
    · rw [rest, (applyExpectedWithdrawals_builderQueues gloas applied).2, headedQueue, appended,
        counted, read]
    · have below := (List.getElem?_eq_some_iff.mp entry).1
      obtain ⟨withdrawal, member, pays⟩ := front i pending entry (by omega)
      refine ⟨withdrawal, ?_, pays⟩
      rw [recorded, charged, whole]
      simp only [Array.toList_append, List.mem_append]
      exact .inl (.inl (.inl member))
  · obtain (⟨-, same⟩ | ⟨known, -⟩) := (processWithdrawals_eq_ok_iff_of_le gloas).mp withdrawnOk
    · refine ⟨more, ?_, fun _ _ none => absurd none (Nat.not_lt_zero _)⟩
      rw [Nat.min_zero, List.drop_zero, rest, same, headedQueue, appended]
    · obtain ⟨checked, -⟩ := processExecutionPayloadBid_ok biddedOk
      have builds := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.2.2.1
      simp only [isParentBlockFull, beq_iff_eq] at known
      rw [(payloadInputs_processWithdrawals withdrawnOk).latestBlockHash, known, bid] at builds
      exact absurd builds empty

/-- A withdrawal queued for a builder is charged once enough blocks build on a full parent.

Each such block charges up to `MAX_WITHDRAWALS_PER_PAYLOAD - 1` from the front of the queue.

The payload of that block must carry what it charges. -/
theorem Run.chargedWithdrawals_of_queued
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {first last : BeaconState preset fork}
    -- A run of slots and blocks inside that fork.
    (run : Run config checks ⟨fork, first⟩ ⟨fork, last⟩)
    {position : Nat} {pending : BuilderPendingWithdrawal}
    -- The first state queues the withdrawal `pending` at this position, counted from zero.
    (queued : (first.builderPendingWithdrawals gloas).data.toList[position]? = some pending)
    -- The blocks on a full parent have more places for queued withdrawals than that position.
    (enough : position <
      (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount) :
    -- The run charges a withdrawal that names the builder of the entry.
    ∃ withdrawal ∈ run.stepList Step.chargedWithdrawals,
      withdrawal.validatorIndex = convertBuilderIndexToValidatorIndex pending.builderIndex ∧
      -- It pays the amount of the entry to its fee recipient.
      withdrawal.address = pending.feeRecipient ∧ withdrawal.amount = pending.amount := by
  -- Until it is charged, the entry moves forward by the limit at each block on a full parent.
  suffices moves : ∀ {last : ForkedBeaconState preset} (run : Run config checks ⟨fork, first⟩ last)
      {state : BeaconState preset fork}, last = ⟨fork, state⟩ →
      (∃ withdrawal ∈ run.stepList Step.chargedWithdrawals, Pays withdrawal pending) ∨
        ∃ ahead, ahead + (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) * run.fullParentCount ≤
            position ∧
          (state.builderPendingWithdrawals gloas).data.toList[ahead]? = some pending by
    rcases moves run rfl with charged | ⟨ahead, below, -⟩
    · exact charged
    · omega
  intro last run
  induction run with
  | nil =>
    intro state same
    cases same
    exact .inr ⟨position, by simp [Run.fullParentCount], queued⟩
  | @snoc middle last pre step ih =>
    intro state same
    subst same
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      step.chainStep.fork_le (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    have stepMoves : ∃ read, read = (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) *
        step.onFullParent.toNat ∧ QueueMoves before state gloas read step.chargedWithdrawals := by
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
        exact ⟨0, by simp [Step.onFullParent], queueMoves_slot advancedOk⟩
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        have capella : Base.Fork.shapella ≤ _ := Nat.le_trans (by decide) gloas
        obtain ⟨full, empty⟩ := queueMoves_block (gloas := gloas) blockRun.processedOk
        dsimp only [Step.onFullParent, Step.chargedWithdrawals]
        simp only [capella, gloas, ↓reduceDIte]
        split
        · rename_i builds
          exact ⟨_, by simp [builds], full builds⟩
        · rename_i skips
          exact ⟨0, by simp [skips], empty skips⟩
    obtain ⟨read, readEq, more, queue, paid⟩ := stepMoves
    rw [Run.stepList, Run.fullParentCount, Nat.mul_add, ← readEq]
    rcases ih rfl with ⟨withdrawal, charged, pays⟩ | ⟨ahead, below, found⟩
    · exact .inl ⟨withdrawal, List.mem_append_left _ charged, pays⟩
    dsimp only at queue paid
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have still : ((before.builderPendingWithdrawals gloas).data.toList ++ more)[ahead]? =
        some pending := by rw [List.getElem?_append_left inside, found]
    by_cases reached : ahead < read
    · obtain ⟨withdrawal, charged, pays⟩ := paid ahead pending reached still
      exact .inl ⟨withdrawal, List.mem_append_right _ charged, pays⟩
    · refine .inr ⟨ahead - read, by omega, ?_⟩
      rw [queue, List.getElem?_drop, ← still]
      congr 1
      have := List.length_append (as := (before.builderPendingWithdrawals gloas).data.toList)
        (bs := more)
      omega

end EthLib.Consensus
