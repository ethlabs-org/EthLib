module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
public import EthLib.Consensus.Proofs.Transition.Totality.EpochExits
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadChain
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.PqExitRequests

/-!
# Proofs: the bounds of a run of slots, with parameters that grow per epoch

A run of slots needs bounds on each state it reaches, so that each epoch succeeds.

Fixed bounds cannot hold, since the rewards, the scores and the exit queue grow in each epoch.

So the bounds start from given values, and each epoch raises some of them by a fixed step.

One epoch keeps these bounds, one epoch further on, under conditions on the state before it.

A slot keeps them unchanged, since none of them reads the slot or the roots it caches.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- The bounds at the start of a run of slots. -/
structure RunStart where
  /-- A bound on the balances plus the pending deposits. -/
  supply : Nat
  /-- A bound on the sum of the effective balances. -/
  effective : Nat
  /-- A bound on the registry load, counted twice before Electra. -/
  load : Nat
  /-- A bound on the inactivity scores. -/
  scores : Nat
  /-- A bound on the end of the exit queue and on each exit epoch that is set. -/
  ceiling : Nat
  /-- A bound on the number of historical roots, and of historical summaries. -/
  history : Nat
  /-- A bound on the deposit churn carried to the next epoch. -/
  depositChurn : Nat
  /-- A bound on the exit churn carried to the next epoch. -/
  exitChurn : Nat
  /-- A bound on the consolidation churn carried to the next booking. -/
  consolidationChurn : Nat
  /-- A bound on the sum of the slashed balances. -/
  slashed : Nat
  /-- From Gloas, a bound on the builder pending withdrawals at the start. -/
  builderWithdrawals : UInt64
  /-- From Gloas, a bound on the builders at the start, beyond those that pending deposits make. -/
  builders : UInt64
  /-- From PQ, a bound on the preregistrations of validators. -/
  validatorPreregistrations : UInt64
  /-- From PQ, a bound on the preregistrations of builders. -/
  builderPreregistrations : UInt64

/-- The rise of the exit ceiling in one epoch.

It bounds the cost of the exits not yet started, plus one epoch.

That cost is at most the budget in increments plus the registry load.

Before Electra the rise is at most the registry size, which the load bounds too. -/
def RunStart.exitStep (preset : Preset) (start : RunStart) (budget : Nat) : Nat :=
  budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + start.load + 1

/-- The exit ceiling after some epochs of the run. -/
def RunStart.ceilingAt (preset : Preset) (start : RunStart) (budget elapsed : Nat) : Nat :=
  start.ceiling + elapsed * start.exitStep preset budget

/-- A bound on one exit churn, for a sum of the effective balances at most the budget. -/
def exitChurnBound (preset : Preset) (config : Config) (budget : Nat) : Nat :=
  config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat + budget + preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- A bound on one deposit churn, at every fork. -/
def depositChurnBound (config : Config) : Nat :=
  max config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- The bounds that a state of a run keeps, some epochs after its start.

Most bounds start from given values and rise by a fixed step in each epoch.

The budget bounds the sum of the effective balances, and sets the issuance of an epoch. -/
structure RunBounded (config : Config) (start : RunStart) (budget elapsed : Nat)
    (state : BeaconState preset fork) : Prop where
  /-- The balances plus the pending deposits grow by at most the issuance of each epoch. -/
  supply : balanceSum state + pendingDepositSum state ≤
    start.supply + elapsed * preset.epochIssuanceBeforeAltair budget
  /-- The effective balances stay within their start or a fixed ratio of the bound on the supply.

  It reads the bound on the supply, not the supply.

  The upgrade to Gloas can lower the supply. -/
  effective : effectiveBalanceSum state ≤ start.effective ∨
    -- The ratio comes from the hysteresis constants.
    --
    -- It is 4/3 on mainnet.
    --
    -- The bound says nothing when the downward multiplier is at least the quotient.
    --
    -- An epoch sets the effective balances within that ratio of the balances.
    --
    -- A slot does not change them.
    effectiveBalanceSum state *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
        preset.HYSTERESIS_QUOTIENT.toNat
  /-- The registry load, counted twice before Electra, does not grow. -/
  load : registryLoadFactor fork * registryLoad state ≤ start.load
  /-- Each inactivity score grows by at most the score bias in each epoch. -/
  scores : ∀ altair : .altair ≤ fork, ∀ score ∈ (state.inactivityScores altair).data,
    score.toNat ≤ start.scores + config.INACTIVITY_SCORE_BIAS.toNat * elapsed
  /-- Each exit epoch that is set is at most the exit ceiling. -/
  exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
    validator.exitEpoch.toNat ≤ start.ceilingAt preset budget elapsed
  /-- From Electra, the end of the exit queue is at most one past the exit ceiling. -/
  queue : ∀ electra : .pectra ≤ fork,
    (state.earliestExitEpoch electra).toNat ≤ start.ceilingAt preset budget elapsed + 1
  /-- From Electra, the end of the consolidation queue is at most the exit ceiling.

  A consolidation sets the exit epoch of its source to the end of this queue. -/
  consolidations : ∀ electra : .pectra ≤ fork,
    (state.earliestConsolidationEpoch electra).toNat ≤ start.ceilingAt preset budget elapsed
  /-- The historical roots gain at most one entry in each epoch, and none from Capella. -/
  roots : state.historicalRoots.data.size ≤ start.history + elapsed
  /-- From Capella, the historical summaries gain at most one entry in each epoch. -/
  summaries : ∀ capella : .shapella ≤ fork,
    (state.historicalSummaries capella).data.size ≤ start.history + elapsed
  /-- From Electra, the carried deposit churn grows by at most one churn in each epoch. -/
  depositChurn : ∀ electra : .pectra ≤ fork,
    (state.depositBalanceToConsume electra).toNat ≤
      start.depositChurn + elapsed * depositChurnBound config
  /-- From Electra, the carried exit churn is at most the larger of its start and one churn. -/
  exitChurn : ∀ electra : .pectra ≤ fork,
    (state.exitBalanceToConsume electra).toNat ≤
      max start.exitChurn (exitChurnBound preset config budget)
  /-- From Electra, the carried consolidation churn is at most its start or one churn.

  It is at most whichever of the two is larger. -/
  consolidationChurn : ∀ electra : .pectra ≤ fork,
    (state.consolidationBalanceToConsume electra).toNat ≤
      max start.consolidationChurn (consolidationChurnBound preset config budget)
  /-- From Electra, the pending consolidations number at most their limit. -/
  consolidationQueue : ∀ electra : .pectra ≤ fork,
    (state.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat
  /-- The sum of the slashed balances does not grow. -/
  slashed : slashedBalanceSum state ≤ start.slashed
  /-- From PQ the core entry budget is at most the largest PQ effective balance. -/
  coreEntry : CoreEntryWithin state
  -- From Gloas EIP-7688 makes the five lists below progressive, with no limit in their type.
  --
  -- A block adds at most one builder pending withdrawal and the cap of builder deposit requests.
  --
  -- It raises the slot of the latest block header by at least one.
  --
  -- So that slot bounds what the blocks added.
  /-- From Gloas, each epoch end adds at most `SLOTS_PER_EPOCH` builder pending withdrawals.

  Each block adds at most one.

  The upgrade to PQ adds at most twice `SLOTS_PER_EPOCH`, once. -/
  builderWithdrawals : ∀ gloas : .glamsterdam ≤ fork,
    (state.builderPendingWithdrawals gloas).data.size ≤ start.builderWithdrawals.toNat +
      elapsed * preset.SLOTS_PER_EPOCH.toNat + (state.latestBlockHeader.slot.toNat + 1) +
        if .pq ≤ fork then 2 * preset.SLOTS_PER_EPOCH.toNat else 0
  /-- From Gloas, the builders are at most their start, the load and the blocks' deposit requests.

  The upgrade to Gloas makes builders from pending deposits, which the load counts. -/
  builders : ∀ gloas : .glamsterdam ≤ fork,
    (state.builders gloas).data.size ≤ start.builders.toNat + start.load +
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat *
        (state.latestBlockHeader.slot.toNat + 1)
  /-- From Electra, the pending partial withdrawals number at most their limit.

  A request joins them only while their number is not the limit. -/
  partialWithdrawals : ∀ electra : .pectra ≤ fork,
    (state.pendingPartialWithdrawals electra).data.size ≤
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat
  /-- From PQ, the validator preregistrations are at most their start or `PREREGISTRATIONS_LIMIT`.

  They are at most whichever of the two is larger.

  A request joins them only while their number is below that limit. -/
  validatorPreregistrations : ∀ pq : .pq ≤ fork,
    (state.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤
      max start.validatorPreregistrations.toNat preset.PREREGISTRATIONS_LIMIT.toNat
  /-- From PQ, the builder preregistrations are at most their start or `PREREGISTRATIONS_LIMIT`.

  They are at most whichever of the two is larger. -/
  builderPreregistrations : ∀ pq : .pq ≤ fork,
    (state.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤
      max start.builderPreregistrations.toNat preset.PREREGISTRATIONS_LIMIT.toNat

/-- The consolidation churn a run carries fits the budget, when its start and the least churn do.

It is the weaker reading of the bound by the larger of its start and one consolidation churn. -/
theorem RunBounded.consolidationChurn_le_budget {config : Config} {start : RunStart}
    {budget elapsed : Nat} (holds : RunBounded config start budget elapsed state)
    (startLe : start.consolidationChurn ≤ budget)
    (least : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget) (electra : .pectra ≤ fork) :
    (state.consolidationBalanceToConsume electra).toNat ≤ budget := by
  refine (holds.consolidationChurn electra).trans (max_le startLe ?_)
  unfold consolidationChurnBound
  rw [Nat.max_eq_right increment]
  exact max_le (max_le least (Nat.div_le_self _ _)) (Nat.div_le_self _ _)

/-- The caching of a slot keeps the bounds of a run, with no more epochs. -/
theorem RunBounded.of_processSlot {config : Config} {start : RunStart} {budget elapsed : Nat}
    (holds : RunBounded config start budget elapsed state)
    (computed : processSlot state = .ok after) : RunBounded config start budget elapsed after := by
  -- The caching writes only the roots, the state root of the header and the availability bits.
  have header : after.latestBlockHeader.slot = state.latestBlockHeader.slot := by
    obtain ⟨_, _, written⟩ := processSlot_latestBlockHeader computed
    rw [written]
    split <;> rfl
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact ⟨holds.supply, holds.effective, holds.load, holds.scores, holds.exits, holds.queue,
    holds.consolidations, holds.roots, holds.summaries, holds.depositChurn, holds.exitChurn,
    holds.consolidationChurn, holds.consolidationQueue, holds.slashed, holds.coreEntry,
    fun gloas => by rw [header]; exact holds.builderWithdrawals gloas,
    fun gloas => by rw [header]; exact holds.builders gloas, holds.partialWithdrawals,
    holds.validatorPreregistrations,
    holds.builderPreregistrations⟩

/-- A new slot number keeps the bounds of a run, since none of them reads the slot. -/
theorem RunBounded.withSlot {config : Config} {start : RunStart} {budget elapsed : Nat}
    (holds : RunBounded config start budget elapsed state) (slot : Slot) :
    RunBounded config start budget elapsed { state with slot := slot } := by
  exact ⟨holds.supply, holds.effective, holds.load, holds.scores, holds.exits, holds.queue,
    holds.consolidations, holds.roots, holds.summaries, holds.depositChurn, holds.exitChurn,
    holds.consolidationChurn, holds.consolidationQueue, holds.slashed, holds.coreEntry,
    holds.builderWithdrawals, holds.builders, holds.partialWithdrawals,
    holds.validatorPreregistrations, holds.builderPreregistrations⟩

/-! ## The five lists without a type limit, across an epoch -/

/-- A step that keeps the builders, their withdrawals and the pending partial withdrawals.

It may only shrink the two lists of preregistrations. -/
structure ListsKept (state after : BeaconState preset fork) : Prop where
  headerSlot : after.latestBlockHeader.slot = state.latestBlockHeader.slot
  builders : after.builders = state.builders
  withdrawals : after.builderPendingWithdrawals = state.builderPendingWithdrawals
  partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals
  validatorPreregistrations : ∀ pq : .pq ≤ fork,
    (after.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤ (state.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size
  builderPreregistrations : ∀ pq : .pq ≤ fork,
    (after.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤ (state.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size

theorem ListsKept.refl (state : BeaconState preset fork) : ListsKept state state :=
  ⟨rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem ListsKept.trans {first second third : BeaconState preset fork}
    (one : ListsKept first second) (two : ListsKept second third) : ListsKept first third :=
  ⟨two.headerSlot.trans one.headerSlot, two.builders.trans one.builders,
    two.withdrawals.trans one.withdrawals,
    two.partials.trans one.partials,
    fun pq => (two.validatorPreregistrations pq).trans (one.validatorPreregistrations pq),
    fun pq => (two.builderPreregistrations pq).trans (one.builderPreregistrations pq)⟩

/-- A step that keeps the five lists keeps them in the relation. -/
theorem ListsKept.of_eq {state after : BeaconState preset fork}
    (headerSlot : after.latestBlockHeader.slot = state.latestBlockHeader.slot := by rfl)
    (builders : after.builders = state.builders := by rfl)
    (withdrawals : after.builderPendingWithdrawals = state.builderPendingWithdrawals := by rfl)
    (partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (validatorPreregistrations :
      after.validatorPreregistrations = state.validatorPreregistrations := by rfl)
    (builderPreregistrations :
      after.builderPreregistrations = state.builderPreregistrations := by rfl) :
    ListsKept state after :=
  ⟨headerSlot, builders, withdrawals, partials, fun _ => by rw [validatorPreregistrations],
    fun _ => by rw [builderPreregistrations]⟩

private theorem listsKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : ListsKept state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

private theorem listsKept_setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : ListsKept state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact .of_eq

private theorem listsKept_initiateValidatorExit {config : Config} {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : ListsKept state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact .refl _
  have removed : ListsKept state (removeValidatorPqRegistration state index) := .of_eq
  refine removed.trans (ListsKept.trans ?_
    (listsKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])))
  unfold exitQueue at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    exact .of_eq
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    exact .refl _

private theorem listsKept_addValidatorToRegistry {pubkey withdrawalCredentials amount}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    ListsKept state after := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact .of_eq
  split at computed
  · cases computed
    exact .of_eq
  · cases computed

/-- The relation satisfies the laws of the epoch steps.

The expiry of preregistrations only filters them. -/
private theorem listsEpochFrameLaws : EpochFrameLaws (@ListsKept preset fork) where
  refl := ListsKept.refl
  trans := ListsKept.trans
  setValidatorAt := fun set _ _ _ _ _ => listsKept_setValidatorAt set
  increaseBalance := fun computed => let ⟨_, set⟩ := increaseBalance_ok computed
    listsKept_setBalance set
  decreaseBalance := fun computed => let ⟨_, set⟩ := decreaseBalance_ok computed
    listsKept_setBalance set
  initiateValidatorExit := listsKept_initiateValidatorExit
  addValidatorToRegistry := fun computed _ => listsKept_addValidatorToRegistry computed
  eth1DataVotes _ _ := .of_eq
  inactivityScores _ _ := .of_eq
  slashings _ _ := .of_eq
  randaoMixes _ _ := .of_eq
  historicalRoots _ _ := .of_eq
  historicalSummaries _ _ := .of_eq
  participationRecords _ := .of_eq
  pendingDeposits _ _ _ := .of_eq
  pendingConsolidations _ _ := .of_eq
  syncCommittees _ _ _ := .of_eq
  proposerLookahead _ _ := .of_eq
  ptcWindow _ _ := .of_eq
  preregistrationExpiry _ _ := ⟨rfl, rfl, rfl, rfl, fun _ => by
      simp only [processPreregistrationExpiry, Array.size_filter_le],
    fun _ => by simp only [processPreregistrationExpiry, Array.size_filter_le]⟩
  bookConsolidation _ _ _ _ _ _ _ _ _ := .of_eq
  coreEntryBalance _ _ := .of_eq
  attestingSets _ _ := .of_eq

/-- The settlement of the payments adds at most `SLOTS_PER_EPOCH` builder pending withdrawals.

It keeps the other lists. -/
private theorem payments_lists {gloas : .glamsterdam ≤ fork}
    (computed : processBuilderPendingPayments state gloas = .ok after) :
    after.builders = state.builders ∧
      (after.builderPendingWithdrawals gloas).data.size ≤
        (state.builderPendingWithdrawals gloas).data.size + preset.SLOTS_PER_EPOCH.toNat ∧
      after.pendingPartialWithdrawals = state.pendingPartialWithdrawals ∧
      after.validatorPreregistrations = state.validatorPreregistrations ∧
      after.builderPreregistrations = state.builderPreregistrations ∧
      after.latestBlockHeader = state.latestBlockHeader := by
  unfold processBuilderPendingPayments at computed
  cases quorumOk : getBuilderPaymentQuorumThreshold state with
  | error => simp [quorumOk, bind, Except.bind] at computed
  | ok quorum =>
    simp only [quorumOk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp only [releasedPayments, Array.size_append, List.size_toArray, List.length_map]
    exact Nat.add_le_add_left ((List.length_filter_le _ _).trans (List.length_take_le _ _)) _

/-- An epoch adds at most `SLOTS_PER_EPOCH` builder pending withdrawals.

It keeps the builders and the pending partial withdrawals.

It may only shrink the preregistrations. -/
theorem processEpoch_lists {config : Config} {checks : SignatureChecks}
    (computed : processEpoch config checks state = .ok after) :
    (∀ gloas : .glamsterdam ≤ fork, after.builders gloas = state.builders gloas ∧
      (after.builderPendingWithdrawals gloas).data.size ≤
        (state.builderPendingWithdrawals gloas).data.size + preset.SLOTS_PER_EPOCH.toNat) ∧
    (∀ electra : .pectra ≤ fork,
      after.pendingPartialWithdrawals electra = state.pendingPartialWithdrawals electra) ∧
    (∀ pq : .pq ≤ fork,
      (after.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤
          (state.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ∧
        (after.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤
          (state.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size) ∧
    (.altair ≤ fork → after.latestBlockHeader.slot = state.latestBlockHeader.slot) := by
  by_cases altair : .altair ≤ fork
  case neg =>
    have early (stage : Fork) (later : Fork.altair ≤ stage) : ¬ stage ≤ fork :=
      fun h => altair (Nat.le_trans later h)
    exact ⟨fun gloas => absurd gloas (early _ (by decide)),
      fun electra => absurd electra (early _ (by decide)),
      fun pq => absurd pq (early _ (by decide)), fun later => absurd later altair⟩
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨pending, paid, rooted, pendingOk, paidOk, middle, tail⟩ :=
    listsEpochFrameLaws.processEpochAltair_paymentSplit computed
  obtain ⟨justified, justifiedOk, head⟩ := listsEpochFrameLaws.epochBeforePayments_split pendingOk
  have justifiedKept : ListsKept state justified := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedOk
    · exact .refl _
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact .of_eq (by rw [← rest]) (by rw [← rest]) (by rw [← rest]) (by rw [← rest])
        (by rw [← rest]) (by rw [← rest])
  have rotated : ListsKept rooted (processParticipationFlagUpdates rooted altair) := .of_eq
  have before := justifiedKept.trans head
  have after' := middle.trans (rotated.trans tail)
  -- The payments step touches only the builder withdrawals and the pending payments.
  have paidKept : ListsKept pending paid ∨ ∃ gloas : .glamsterdam ≤ fork,
      processBuilderPendingPayments pending gloas = .ok paid := by
    split at paidOk
    · exact .inr ⟨_, liftAccessor_ok.mp paidOk⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at paidOk
      exact .inl (paidOk ▸ .refl _)
  refine ⟨fun gloas => ?_, fun electra => ?_, fun pq => ?_, fun _ => ?_⟩
  rotate_left 3
  · rcases paidKept with kept | ⟨gloas', ok⟩
    · exact (before.trans (kept.trans after')).headerSlot
    · rw [after'.headerSlot, (payments_lists (gloas := gloas') ok).2.2.2.2.2, before.headerSlot]
  · rcases paidKept with kept | ⟨gloas', ok⟩
    · have whole := before.trans (kept.trans after')
      rw [whole.builders, whole.withdrawals]
      exact ⟨rfl, Nat.le_add_right _ _⟩
    · obtain ⟨builders, withdrawals, -, -, -, -⟩ := payments_lists (gloas := gloas') ok
      rw [after'.builders, builders, before.builders, after'.withdrawals]
      refine ⟨rfl, withdrawals.trans ?_⟩
      rw [before.withdrawals]
  · rcases paidKept with kept | ⟨gloas', ok⟩
    · rw [(before.trans (kept.trans after')).partials]
    · rw [after'.partials, (payments_lists (gloas := gloas') ok).2.2.1, before.partials]
  · have paidPre : (paid.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤
          (pending.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ∧
        (paid.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤
          (pending.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size := by
      rcases paidKept with kept | ⟨gloas', ok⟩
      · exact ⟨kept.validatorPreregistrations pq, kept.builderPreregistrations pq⟩
      · obtain ⟨-, -, -, validators, builders, -⟩ := payments_lists (gloas := gloas') ok
        rw [validators, builders]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    exact ⟨((after'.validatorPreregistrations pq).trans paidPre.1).trans
        (before.validatorPreregistrations pq),
      ((after'.builderPreregistrations pq).trans paidPre.2).trans
        (before.builderPreregistrations pq)⟩

/-! ## The five lists across a block -/

/-- A step adds at most `w` builder pending withdrawals and `b` builders.

It keeps the pending partial withdrawals and each list of preregistrations within a bound.

Each needs to be within that bound before the step.

For the preregistrations the bound is any one at least `PREREGISTRATIONS_LIMIT`. -/
structure ListsRise (w b : Nat) (state after : BeaconState preset fork) : Prop where
  withdrawals : ∀ gloas : .glamsterdam ≤ fork,
    (after.builderPendingWithdrawals gloas).data.size ≤
      (state.builderPendingWithdrawals gloas).data.size + w
  builders : ∀ gloas : .glamsterdam ≤ fork,
    (after.builders gloas).data.size ≤ (state.builders gloas).data.size + b
  partials : ∀ electra : .pectra ≤ fork,
    (state.pendingPartialWithdrawals electra).data.size ≤
        preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat →
      (after.pendingPartialWithdrawals electra).data.size ≤
        preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat
  validatorPreregistrations : ∀ (pq : .pq ≤ fork) (bound : Nat),
    preset.PREREGISTRATIONS_LIMIT.toNat ≤ bound →
    (state.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤ bound →
      (after.validatorPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤ bound
  builderPreregistrations : ∀ (pq : .pq ≤ fork) (bound : Nat),
    preset.PREREGISTRATIONS_LIMIT.toNat ≤ bound →
    (state.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤ bound →
      (after.builderPreregistrations (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)).data.size ≤ bound

namespace ListsRise

theorem trans {w b w' b' : Nat} {first second third : BeaconState preset fork}
    (one : ListsRise w b first second) (two : ListsRise w' b' second third) :
    ListsRise (w + w') (b + b') first third :=
  ⟨fun g => by have := one.withdrawals g; have := two.withdrawals g; omega,
    fun g => by have := one.builders g; have := two.builders g; omega,
    fun e within => two.partials e (one.partials e within),
    fun q n limit within => two.validatorPreregistrations q n limit
      (one.validatorPreregistrations q n limit within),
    fun q n limit within => two.builderPreregistrations q n limit
      (one.builderPreregistrations q n limit within)⟩

theorem mono {w b w' b' : Nat} {state after : BeaconState preset fork}
    (holds : ListsRise w b state after) (hw : w ≤ w') (hb : b ≤ b') :
    ListsRise w' b' state after :=
  ⟨fun g => (holds.withdrawals g).trans (by omega), fun g => (holds.builders g).trans (by omega),
    holds.partials, holds.validatorPreregistrations, holds.builderPreregistrations⟩

/-- A step that keeps the five lists. -/
theorem of_eq {state after : BeaconState preset fork}
    (builders : after.builders = state.builders := by rfl)
    (withdrawals : after.builderPendingWithdrawals = state.builderPendingWithdrawals := by rfl)
    (partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (validatorPreregistrations :
      after.validatorPreregistrations = state.validatorPreregistrations := by rfl)
    (builderPreregistrations :
      after.builderPreregistrations = state.builderPreregistrations := by rfl) :
    ListsRise 0 0 state after :=
  ⟨fun _ => by rw [withdrawals]; omega, fun _ => by rw [builders]; omega,
    fun _ within => by rw [partials]; exact within,
    fun _ _ _ within => by rw [validatorPreregistrations]; exact within,
    fun _ _ _ within => by rw [builderPreregistrations]; exact within⟩

theorem refl (state : BeaconState preset fork) : ListsRise 0 0 state state := of_eq

theorem of_kept {state after : BeaconState preset fork} (kept : ListsKept state after) :
    ListsRise 0 0 state after :=
  ⟨fun g => by rw [kept.withdrawals]; omega, fun g => by rw [kept.builders]; omega,
    fun _ within => by rw [kept.partials]; exact within,
    fun q _ _ within => (kept.validatorPreregistrations q).trans within,
    fun q _ _ within => (kept.builderPreregistrations q).trans within⟩

/-- A step that changes only the two registries' sizes as given, and keeps the rest. -/
theorem of_sizes {w b : Nat} {state after : BeaconState preset fork}
    (withdrawals : ∀ gloas : .glamsterdam ≤ fork,
      (after.builderPendingWithdrawals gloas).data.size ≤
        (state.builderPendingWithdrawals gloas).data.size + w)
    (builders : ∀ gloas : .glamsterdam ≤ fork,
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size + b)
    (partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rfl)
    (validatorPreregistrations :
      after.validatorPreregistrations = state.validatorPreregistrations := by rfl)
    (builderPreregistrations :
      after.builderPreregistrations = state.builderPreregistrations := by rfl) :
    ListsRise w b state after :=
  ⟨withdrawals, builders, fun _ within => by rw [partials]; exact within,
    fun _ _ _ within => by rw [validatorPreregistrations]; exact within,
    fun _ _ _ within => by rw [builderPreregistrations]; exact within⟩

/-- A fold whose each step keeps the lists keeps them. -/
theorem foldlM_zero {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ s x t, step s x = .ok t → ListsRise 0 0 s t) {items : List α}
    {state after : BeaconState preset fork}
    (computed : items.foldlM step state = .ok after) : ListsRise 0 0 state after :=
  foldlM_ok_rel (ListsRise 0 0) refl (fun one two => one.trans two) each computed

/-- A fold whose each step adds at most a given amount to each registry adds that many times it. -/
theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _} {w b : Nat}
    (each : ∀ s x t, step s x = .ok t → ListsRise w b s t) :
    ∀ {items : List α} {state after : BeaconState preset fork},
      items.foldlM step state = .ok after →
      ListsRise (items.length * w) (items.length * b) state after
  | [], _, _, computed => by
    cases computed
    simpa using refl _
  | x :: rest, state, after, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨middle, first, tail⟩ := bind_ok_iff.mp computed
    have := (each _ _ _ first).trans (foldlM each tail)
    exact this.mono (by simp [Nat.succ_mul]; omega) (by simp [Nat.succ_mul]; omega)

end ListsRise

private theorem listsKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : ListsKept state after :=
  let ⟨_, set⟩ := increaseBalance_ok computed
  listsKept_setBalance set

private theorem listsKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : ListsKept state after :=
  let ⟨_, set⟩ := decreaseBalance_ok computed
  listsKept_setBalance set

private theorem listsKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : ListsKept state after :=
  listsKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem listsKept_slashValidator {config : Config} {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ListsKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have marked : ListsKept run.marked { run.marked with slashings := run.slashings } := .of_eq
  have last : ListsKept run.last run.result := by
    unfold SlashValidatorRun.result
    split
    · exact .of_eq
    · exact .refl _
  exact (listsKept_initiateValidatorExit run.exitedOk).trans <|
    (listsKept_setValidator run.markedOk).trans <| marked.trans <|
    (listsKept_decreaseBalance run.loweredOk).trans <|
    (listsKept_increaseBalance run.raisedOk).trans <|
    (listsKept_increaseBalance run.lastOk).trans last

private theorem listsKept_processAttestation {config : Config} {checks : SignatureChecks}
    {parentSlot : Slot} {attestation : Attestation preset fork} (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ListsKept state after := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
  rw [written]
  have participation : ∀ current updated,
      ListsKept state (setEpochParticipation state current updated) := by
    intro current updated
    unfold setEpochParticipation
    split <;> exact .of_eq
  exact (participation _ _).trans ((listsKept_increaseBalance raisedOk).trans .of_eq)

private theorem listsKept_processSyncAggregate {config : Config} {checks : SignatureChecks}
    {during : .altair ≤ fork ∧ fork < .izar} {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    ListsKept state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine foldlM_ok_rel ListsKept ListsKept.refl ListsKept.trans
    (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact listsKept_decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (listsKept_increaseBalance step.raisedOk).trans (listsKept_increaseBalance step.paidOk)

/-- From Gloas, the operations of a block keep the five lists and the slot of the latest header. -/
private theorem listsKept_processOperations {config : Config} {checks : SignatureChecks}
    (gloas : .glamsterdam ≤ fork) {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ListsKept state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨opsRun, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [opsRun.result_eq_changed]
  have proposers := foldlM_ok_rel ListsKept ListsKept.refl ListsKept.trans
    (fun _ _ _ ok => listsKept_slashValidator (slashValidator_of_processProposerSlashing ok))
    opsRun.proposerSlashedOk
  have attesters := foldlM_ok_rel ListsKept ListsKept.refl ListsKept.trans
    (fun _ _ _ ok => foldlM_slashIfSlashable_rel ListsKept ListsKept.refl ListsKept.trans
      (fun _ _ slashed => listsKept_slashValidator slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok))
    opsRun.attesterSlashedOk
  have attested := foldlM_ok_rel ListsKept ListsKept.refl ListsKept.trans
    (fun _ _ _ ok => listsKept_processAttestation altair ok) opsRun.attestedOk
  have exited := foldlM_ok_rel ListsKept ListsKept.refl ListsKept.trans
    (fun _ _ _ ok => listsKept_initiateValidatorExit (processVoluntaryExit_initiates ok))
    opsRun.exitedOk
  have changed := foldlM_ok_rel ListsKept ListsKept.refl ListsKept.trans
    (fun _ _ _ ok => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
      exact listsKept_setValidator run.nextOk) opsRun.changedOk
  exact proposers.trans (attesters.trans (attested.trans (exited.trans changed)))

private theorem listsRise_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    ListsRise 0 0 state after := by
  unfold applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, finished, sweptOk, last⟩ :=
    computed
  -- Each withdrawal lowers a balance, of a validator or of a builder in place.
  have one : ListsRise 0 0 state applied := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    refine ListsRise.foldlM_zero (fun _ _ _ ok => ?_) appliedOk
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
    · exact ⟨fun _ => Nat.le_add_right _ _, fun _ => by simp [BeaconState.putBuilder],
        fun _ within => within, fun _ _ _ within => within, fun _ _ _ within => within⟩
    · exact .of_kept (listsKept_decreaseBalance lowered)
  have two : ListsRise 0 0 applied indexed :=
    EpochFrameLaws.updateNextWithdrawalIndex_of ListsRise.refl (fun _ _ => .of_eq) indexedOk
  -- From Gloas the queue of builder withdrawals drops the ones read.
  have three : ListsRise 0 0 indexed recorded := by
    split at recordedOk
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at recordedOk
      obtain ⟨_, written, rfl⟩ := recordedOk
      obtain ⟨_, rfl⟩ := updatePayloadExpectedWithdrawals_ok written
      exact ⟨fun _ => by simp [updateBuilderPendingWithdrawals], fun _ => Nat.le_add_right _ _,
        fun _ within => within, fun _ _ _ within => within, fun _ _ _ within => within⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at recordedOk
      exact recordedOk ▸ .refl _
  -- From Electra the queue of partial withdrawals drops the ones read.
  have four : ListsRise 0 0 recorded (if electra : .pectra ≤ fork then
      updatePendingPartialWithdrawals recorded electra expected.processedPartialWithdrawalsCount
    else recorded) := by
    split
    · exact ⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _,
        fun _ within => by simp only [updatePendingPartialWithdrawals, Array.size_extract]; omega,
        fun _ _ _ within => within, fun _ _ _ within => within⟩
    · exact .refl _
  have five : ∀ kept : BeaconState preset fork,
      (if gloas : .glamsterdam ≤ fork then
        updateNextWithdrawalBuilderIndex kept gloas expected.processedBuildersSweepCount
      else pure kept) = .ok finished → ListsRise 0 0 kept finished := by
    intro kept ok
    split at ok
    · unfold updateNextWithdrawalBuilderIndex at ok
      dsimp only at ok
      split at ok
      · cases ok
        exact .refl _
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, rfl⟩ := ok
        exact .of_eq
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ .refl _
  have six : ListsRise 0 0 finished after :=
    EpochFrameLaws.updateNextWithdrawalValidatorIndex_of (fun _ _ _ => .of_eq) last
  exact one.trans (two.trans (three.trans (four.trans ((five _ sweptOk).trans six))))

private theorem listsRise_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    ListsRise 0 0 state after :=
  processWithdrawals_of (ListsRise 0 0) (.refl _)
    (fun _ applied => listsRise_applyExpectedWithdrawals applied) computed

/-- Settling the parent payment adds at most one builder pending withdrawal. -/
private theorem listsRise_settleParentPayment {gloas : .glamsterdam ≤ fork}
    (computed : settleParentPayment state gloas = .ok after) :
    ListsRise 1 0 state after := by
  have frame := settleParentPayment_eq computed
  have size : (after.builderPendingWithdrawals gloas).data.size ≤
      (state.builderPendingWithdrawals gloas).data.size + 1 := by
    unfold settleParentPayment at computed
    split at computed
    · have set := liftAccessor_ok.mp computed
      unfold settleBuilderPayment at set
      split at set
      · cases set
        dsimp only
        split <;> simp
      · cases set
    · dsimp only at computed
      split at computed
      · cases computed
        simp
      · cases computed
        omega
  have builders : after.builders = state.builders := by rw [frame]
  have partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by rw [frame]
  have validators : after.validatorPreregistrations = state.validatorPreregistrations := by
    rw [frame]
  have buildersPre : after.builderPreregistrations = state.builderPreregistrations := by rw [frame]
  exact ⟨fun _ => size, fun _ => by rw [builders]; omega,
    fun _ within => by rw [partials]; exact within,
    fun _ _ _ within => by rw [validators]; exact within,
    fun _ _ _ within => by rw [buildersPre]; exact within⟩

theorem listsRise_addBuilderToRegistry {gloas : .glamsterdam ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey}
    {version : UInt8} {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    {xmssPubkey : XMSSPubkey}
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot
      xmssPubkey = .ok after) :
    ListsRise 0 1 state after := by
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed <;> cases computed
  · exact ⟨fun _ => Nat.le_add_right _ _, fun _ => by simp [BeaconState.putBuilder],
      fun _ within => within, fun _ _ _ within => within, fun _ _ _ within => within⟩
  · exact ⟨fun _ => Nat.le_add_right _ _, fun _ => by simp, fun _ within => within,
      fun _ _ _ within => within, fun _ _ _ within => within⟩

/-- A builder exit request keeps the size of the registry of builders. -/
private theorem listsRise_processBuilderExitRequest {config : Config}
    {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    ListsRise 0 0 state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact .refl _
  obtain ⟨_, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  exact ⟨fun _ => Nat.le_add_right _ _, fun _ => by simp [BeaconState.putBuilder],
    fun _ within => within, fun _ _ _ within => within, fun _ _ _ within => within⟩

/-- Using a builder preregistration only removes it. -/
private theorem listsRise_useBuilderPreregistration {request : BuilderDepositRequest}
    {used : BeaconState preset fork}
    (computed : useBuilderPreregistration state request = some used) :
    ListsRise 0 0 state used := by
  unfold useBuilderPreregistration at computed
  dsimp only at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact .refl _)
    | (cases computed; done)
    | (cases computed
       exact ⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ within => within,
        fun _ _ _ within => within, fun _ _ _ within => Array.size_filter_le.trans within⟩)

/-- A builder deposit request adds at most one builder. -/
private theorem listsRise_applyBuilderDepositRequest {config : Config} {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : applyBuilderDepositRequest config checks state gloas request = .ok after) :
    ListsRise 0 1 state after := by
  unfold applyBuilderDepositRequest at computed
  split at computed
  · split at computed
    · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      have first := listsRise_addBuilderToRegistry addedOk
      split at computed
      · obtain ⟨_, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp (liftAccessor_ok.mp computed)
        refine ListsRise.trans (w' := 0) (b' := 0) first ?_
        exact ⟨fun _ => Nat.le_add_right _ _, fun _ => by simp [BeaconState.putBuilder],
          fun _ within => within, fun _ _ _ within => within, fun _ _ _ within => within⟩
      · cases computed
        exact first
    · obtain ⟨valid, _, computed⟩ := bind_ok_iff.mp computed
      split at computed
      · exact listsRise_addBuilderToRegistry computed
      · cases computed
        exact (ListsRise.refl _).mono (le_refl _) (Nat.zero_le _)
  · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' split at computed
    all_goals first
      | (cases computed; done)
      | (cases computed
         exact ⟨fun _ => Nat.le_add_right _ _, fun _ => by simp [BeaconState.putBuilder],
           fun _ within => within, fun _ _ _ within => within, fun _ _ _ within => within⟩)

private theorem listsRise_processBuilderDepositRequest {config : Config}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork} {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    ListsRise 0 1 state after := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact (ListsRise.refl _).mono (le_refl _) (Nat.zero_le _)
  split at computed
  · rename_i used matched
    simpa using (listsRise_useBuilderPreregistration matched).trans
      (listsRise_applyBuilderDepositRequest computed)
  · cases computed
    exact (ListsRise.refl _).mono (le_refl _) (Nat.zero_le _)

private theorem size_appendWithinLimit {switch : Base.Fork} {α : Type} {limit : Nat}
    {list after : Serialization.Ssz.ForkList switch fork α limit} {item : α}
    (computed : appendWithinLimit list item = .ok after) :
    after.data.size = list.data.size + 1 := by
  unfold appendWithinLimit at computed
  split at computed
  · cases computed
    simp
  · cases computed

/-- A partial withdrawal joins the queue, and changes nothing else of the five lists. -/
private theorem requestPartialWithdrawal_lists {config : Config} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    ListsRise 0 0 state after ∨
      ((after.pendingPartialWithdrawals electra).data.size =
          (state.pendingPartialWithdrawals electra).data.size + 1 ∧
        after.builders = state.builders ∧
        after.builderPendingWithdrawals = state.builderPendingWithdrawals ∧
        after.validatorPreregistrations = state.validatorPreregistrations ∧
        after.builderPreregistrations = state.builderPreregistrations) := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, pending, appended, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact .inr ⟨size_appendWithinLimit appended, rfl, rfl, rfl, rfl⟩
  · cases computed
    exact .inl (.refl _)

/-- A withdrawal request keeps the pending partial withdrawals within their limit once they are.

A partial withdrawal joins them only while their number is not the limit. -/
private theorem listsRise_processWithdrawalRequest {config : Config} {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ListsRise 0 0 state after := by
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact .refl _)
    | exact .of_kept (listsKept_initiateValidatorExit (liftAccessor_ok.mp computed))
    | (rcases requestPartialWithdrawal_lists computed with kept | ⟨size, b, w, v, p⟩
       · exact kept
       refine ⟨fun _ => by rw [w]; omega, fun _ => by rw [b]; omega, fun e within => ?_,
         fun _ _ _ within => by rw [v]; exact within, fun _ _ _ within => by rw [p]; exact within⟩
       rw [size]
       simp_all
       omega)
    | cases computed

private theorem listsRise_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ListsRise 0 0 state after := by
  have recorded : ∀ s : BeaconState preset fork,
      ListsRise 0 0 s (recordDepositRequestsStart s request.index) := by
    intro s
    unfold recordDepositRequestsStart
    split
    · split <;> exact .of_eq
    · exact .refl _
  have appended : ∀ s : BeaconState preset fork, ListsRise 0 0 state s →
      (∃ pending, appendWithinLimit ((recordDepositRequestsStart s request.index).pendingDeposits
          electra) ⟨request.pubkey, request.withdrawalCredentials, request.amount,
            request.signature, state.slot⟩ = .ok pending ∧
        { recordDepositRequestsStart s request.index with pendingDeposits := fun _ => pending } =
          after) → ListsRise 0 0 state after := by
    rintro s first ⟨_, _, rfl⟩
    exact first.trans ((recorded s).trans .of_eq)
  have run := (processDepositRequest_success_iff electra request).mp computed
  dsimp only at run
  split at run
  · split at run
    · -- From PQ a request that names a legacy key changes nothing.
      subst run
      exact .refl _
    split at run
    · exact appended state (.refl _) run
    · split at run
      · refine appended _ ?_ run
        exact ⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _,
          fun _ within => within, fun _ _ _ within => Array.size_filter_le.trans within,
          fun _ _ _ within => within⟩
      · subst run
        exact .refl _
  · exact appended state (.refl _) run

private theorem listsKept_queueConsolidation {config : Config} {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : ListsRise 0 0 state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (ListsRise.of_eq (after := run.churn.result.1)).trans
    ((ListsRise.of_kept (listsKept_setValidator run.writtenOk)).trans .of_eq)

private theorem listsRise_processConsolidationRequest {config : Config}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ListsRise 0 0 state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    rw [show run.result = run.queued from rfl, written]
    exact (ListsRise.of_kept (listsKept_setValidator run.switchedOk)).trans .of_eq
  · exact listsKept_queueConsolidation queued

/-- A validator preregistration joins only while there are fewer than `PREREGISTRATIONS_LIMIT`. -/
private theorem listsRise_processValidatorPreregistrationRequest {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) request = .ok after) :
    ListsRise 0 0 state after := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact .refl _)
    | (cases computed; done)
    | (cases computed
       refine ⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ within => within,
         fun _ n limit _ => ?_, fun _ _ _ within => within⟩
       simp_all
       omega)

private theorem listsRise_processBuilderPreregistrationRequest {pq : .pq ≤ fork}
    {request : BuilderPreregistrationRequest}
    (computed : processBuilderPreregistrationRequest state (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) request = .ok after) :
    ListsRise 0 0 state after := by
  unfold processBuilderPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact .refl _)
    | (cases computed; done)
    | (cases computed
       refine ⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _, fun _ within => within,
         fun _ _ _ within => within, fun _ n limit _ => ?_⟩
       simp_all
       omega)

/-- The requests of a full parent up to the builder exits add at most its builder deposits.

They keep the other lists within their bounds. -/
private theorem listsRise_parentRequests {config : Config} {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    {settled deposited withdrawn consolidated builderDeposited exited : BeaconState preset fork}
    (depositsOk : requests.deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn)
    (consolidationsOk : requests.consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok consolidated)
    (buildersOk : (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) consolidated = .ok builderDeposited)
    (exitsOk : (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited) :
    ListsRise 0 preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat settled exited := by
  have deposits := ListsRise.foldlM_zero (fun _ _ _ ok => listsRise_processDepositRequest ok)
    depositsOk
  have withdrawals := ListsRise.foldlM_zero
    (fun _ _ _ ok => listsRise_processWithdrawalRequest ok) withdrawalsOk
  have consolidations := ListsRise.foldlM_zero
    (fun _ _ _ ok => listsRise_processConsolidationRequest ok) consolidationsOk
  have builders := ListsRise.foldlM (fun _ _ _ ok => listsRise_processBuilderDepositRequest ok)
    buildersOk
  have exits := ListsRise.foldlM_zero (fun _ _ _ ok => listsRise_processBuilderExitRequest ok)
    exitsOk
  have count : (requests.builderDeposits gloas).data.toList.length ≤
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
    simpa using (requests.builderDeposits gloas).bound
  exact ((deposits.trans withdrawals).trans ((consolidations.trans builders).trans exits)).mono
    (by omega) (by simp only [Nat.mul_one]; omega)

/-- The payload of the parent adds at most one builder pending withdrawal and its builder deposits.

It keeps the other lists within their bounds. -/
private theorem listsRise_processParentExecutionPayload {config : Config}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ListsRise 1 preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, -, _, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩ | ⟨-, pq, applied⟩
  · exact (ListsRise.refl _).mono (Nat.zero_le _) (Nat.zero_le _)
  · have tail := listsRise_parentRequests depositsOk withdrawalsOk consolidationsOk buildersOk
      exitsOk
    exact ((listsRise_settleParentPayment settledOk).trans
      (tail.trans (ListsRise.of_eq (state := _)))).mono (by omega) (by omega)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, preregisteredOk, builderPreregisteredOk, requestedOk, -, rfl⟩ :=
      applyParentExecutionPayload_ok_of_pq pq applied
    have tail := listsRise_parentRequests depositsOk withdrawalsOk consolidationsOk buildersOk
      exitsOk
    have preregistered := ListsRise.foldlM_zero
      (fun _ _ _ ok => listsRise_processValidatorPreregistrationRequest ok) preregisteredOk
    have builderPreregistered := ListsRise.foldlM_zero
      (fun _ _ _ ok => listsRise_processBuilderPreregistrationRequest ok) builderPreregisteredOk
    have requested := ListsRise.foldlM_zero (fun _ _ _ ok => by
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, initiated⟩
      · exact .refl _
      · exact .of_kept (listsKept_initiateValidatorExit initiated)) requestedOk
    exact ((listsRise_settleParentPayment settledOk).trans (tail.trans (preregistered.trans
      (builderPreregistered.trans (requested.trans (ListsRise.of_eq (state := _))))))).mono
      (by omega) (by omega)

/-- From Gloas, a block adds at most one builder pending withdrawal and its parent's deposits.

It keeps the other lists within their bounds.

It raises the slot of the latest block header by at least one. -/
theorem processBlock_lists {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (gloas : .glamsterdam ≤ fork)
    (computed : processBlock config checks engine state block = .ok after) :
    ListsRise 1 preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat state after ∧
      state.latestBlockHeader.slot.toNat + 1 ≤ after.latestBlockHeader.slot.toNat := by
  obtain ⟨parented, headed, withdrawn, bidded, revealed, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, revealedOk, votedOk, kept, operatedOk, synced⟩ :=
    processBlock_gloas_ok gloas computed
  have parent := listsRise_processParentExecutionPayload parentOk
  have header : ListsRise 0 0 parented headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact .of_eq
  have withdrawals := listsRise_processWithdrawals withdrawnOk
  have bid : ListsRise 0 0 withdrawn bidded := by
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq biddedOk
    exact .of_eq
  have randao : ListsRise 0 0 bidded revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq revealedOk
    exact .of_eq
  have vote : ListsRise 0 0 revealed voted := by
    by_cases before : fork < .hegota
    · obtain ⟨_, _, rest⟩ := processEth1Data_eq (votedOk before)
      rw [← rest]
      exact .of_eq
    · rw [kept (Nat.le_of_not_lt before)]
      exact .refl _
  have operations := ListsRise.of_kept (listsKept_processOperations gloas operatedOk)
  have tail : ListsRise 0 0 operated after := by
    split at synced
    · exact .of_kept (listsKept_processSyncAggregate synced)
    · simp only [pure, Except.pure, Except.ok.injEq] at synced
      subst synced
      exact .refl _
  refine ⟨(parent.trans (header.trans (withdrawals.trans (bid.trans (randao.trans (vote.trans
    (operations.trans tail))))))).mono (by omega) (by omega), ?_⟩
  -- The header takes the slot of the block, which is past that of the latest block.
  obtain ⟨parented', headed', withdrawn', _, _, parentOk', headedOk', withdrawnOk', biddedOk', -,
    headerAfter, -⟩ := processBlock_steps gloas computed
  have inputs := payloadInputs_processParentExecutionPayload parentOk'
  obtain ⟨-, newer, -⟩ := processBlockHeader_checks headedOk'
  obtain ⟨_, _, written⟩ := processBlockHeader_eq headedOk'
  have headedSlot : headed'.latestBlockHeader.slot = block.slot := by rw [written]
  rw [headerAfter, (payloadInputs_processExecutionPayloadBid biddedOk').latestBlockHeader,
    (payloadInputs_processWithdrawals withdrawnOk').latestBlockHeader, headedSlot]
  rw [inputs.latestBlockHeader] at newer
  exact UInt64.lt_iff_toNat_lt.mp newer

/-- One epoch keeps the bounds of a run, one epoch further on.

In those bounds the supply of the start is raised by `extra`.

That is what a PQ epoch may add beyond the issuance.

The conditions of the bound on the supply must hold on the state before it. -/
theorem RunBounded.of_processEpoch {config : Config} {checks : SignatureChecks}
    {start : RunStart} {budget elapsed extra : Nat}
    (holds : RunBounded config start budget elapsed state)
    -- The state before it must keep the invariant of the state transition.
    --
    -- The largest effective balances of the preset must be whole numbers of increments.
    (invariant : Invariant state) (aligned : MaxEffectiveBalancesAligned preset)
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must cover one increment and the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (sized : ParticipationMatches state) (resolved : PendingResolved state)
    -- The signers of the previous epoch must hold at most the total active balance.
    --
    -- No theorem derives that condition, which a run takes as an assumption.
    --
    -- Only the supply step before PQ reads it.
    (signers : fork < .pq → SignersWithinActive state)
    -- From PQ the epoch raises the supply by at most the issuance of the budget plus `extra`.
    --
    -- Together, the budget's issuance and `extra` cover a sum (`PqIssuanceFits`).
    --
    -- That sum is the slack issuance plus the smaller orbit bound.
    --
    -- Before PQ the signers bound it by the issuance alone.
    (pqSupply : .pq ≤ fork → balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget +
        extra)
    -- The current epoch plus one plus the seed lookahead must be at most the exit ceiling.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    -- The least churn must be at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest activation and exit churn must be at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The exit ceiling plus its step and the withdrawal delay must be below `2^64 - 1`.
    (exitRoom : start.ceilingAt preset budget elapsed + start.exitStep preset budget +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The bound on the carried exit churn plus three exit churns must be below `2^64`.
    (churnRoom : max start.exitChurn (exitChurnBound preset config budget) +
      3 * exitChurnBound preset config budget < 2 ^ 64)
    -- From PQ the registry updates read the exit churn from the current attesting set.
    --
    -- A run keeps the members of that set in the registry.
    (inRange : AttestingSetsInRange state)
    -- The caps of the preset are in order and each effective balance is within its cap.
    --
    -- So the attesting-set update keeps the core entry budget within a bound.
    --
    -- The bound is the largest PQ effective balance.
    (caps : CapOrder preset) (capped : EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    RunBounded config { start with supply := start.supply + extra } budget (elapsed + 1) after := by
  have loadLe := processEpoch_registryLoad_le computed
  have effectiveLe := processEpoch_effectiveBalanceSum_le invariant aligned computed
  have supplyLe : balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget +
        extra := by
    by_cases before : fork < .pq
    · exact (processEpoch_supply_le_of_signers within before increment perIncrement summed
        budgeted sized resolved (signers before) computed).trans (Nat.le_add_right _ _)
    · exact pqSupply (Nat.le_of_not_lt before)
  have rootsLe := processEpoch_historicalRoots_size_le computed
  have slashedLe := processEpoch_slashedBalanceSum_le computed
  -- The weight of the registry load is at least one, so the registry size is within the bound.
  have sizeLe : state.validators.data.size ≤ start.load :=
    (Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_left _ (one_le_registryLoadFactor fork)).trans holds.load)
  have budgetLe : effectiveBalanceSum state ≤ budget := (le_max_right _ _).trans budgeted
  -- The supply grows by at most the issuance of the budget.
  have supplyAfter : balanceSum after + pendingDepositSum after ≤
      start.supply + extra + (elapsed + 1) * preset.epochIssuanceBeforeAltair budget := by
    have := holds.supply
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have ceilingStep : start.ceilingAt preset budget (elapsed + 1) =
      start.ceilingAt preset budget elapsed + start.exitStep preset budget := by
    simp only [RunStart.ceilingAt, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have exitStepLe : state.validators.data.size + 1 ≤ start.exitStep preset budget := by
    exact Nat.add_le_add_right (sizeLe.trans (Nat.le_add_left _ _)) 1
  -- The exits of the epoch: from Electra through the exit queue, before it through the registry.
  have exits : (∀ electra : .pectra ≤ fork, ExitsAtMost electra
        (start.ceilingAt preset budget (elapsed + 1) + 1) after ∧
        (after.exitBalanceToConsume electra).toNat ≤
          max start.exitChurn (exitChurnBound preset config budget)) ∧
      ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
        validator.exitEpoch.toNat ≤ start.ceilingAt preset budget (elapsed + 1) := by
    by_cases electra : Fork.pectra ≤ fork
    · -- The cost of the exits is at most the budget in increments plus the registry load.
      have costLe : exitCost preset state + 1 ≤ start.exitStep preset budget :=
        calc exitCost preset state + 1
            ≤ effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
                state.validators.data.size + 1 := Nat.add_le_add_right (exitCost_le state) 1
          _ ≤ start.exitStep preset budget := by
            have := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) budgetLe
            unfold RunStart.exitStep
            omega
      have churnLe : exitChurnCeiling config state ≤ exitChurnBound preset config budget := by
        unfold exitChurnCeiling exitChurnBound
        omega
      have carriedLe := holds.exitChurn electra
      obtain ⟨bounded, churned⟩ := processEpoch_exits_of_electra electra computed within summed
        increment minimum maximum (ceiling := start.ceilingAt preset budget elapsed + 1)
        (by omega)
        ⟨holds.queue electra, fun validator member set => (holds.exits validator member set).trans
          (Nat.le_succ _)⟩ (by omega) (by omega) inRange (.of_processEpoch computed)
      -- The queue may sit one past the ceiling, which the slack of one epoch in the step absorbs.
      have narrowed := bounded.mono (high := start.ceilingAt preset budget (elapsed + 1))
        (by omega)
      refine ⟨fun _ => ⟨narrowed.mono (Nat.le_succ _), ?_⟩, narrowed.2⟩
      exact churned.trans (max_le carriedLe (churnLe.trans (le_max_right _ _)))
    · have widened := processEpoch_exits_of_lt_electra (Nat.lt_of_not_le electra) computed first
        holds.exits (by omega)
      exact ⟨fun electra' => absurd electra' electra, fun validator member set =>
        (widened validator member set).trans (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_, exits.2, fun electra => (exits.1 electra).1.1, fun electra => ?_, ?_,
    ?_, ?_, fun electra => (exits.1 electra).2,
    fun electra => by
      rw [congrFun (processEpoch_consolidation_eq computed).2 electra]
      exact holds.consolidationChurn electra,
    QueueCapped.processEpoch holds.consolidationQueue computed, slashedLe.trans holds.slashed,
    .of_processEpoch caps computed capped holds.coreEntry, fun gloas => ?_,
    fun gloas => by
      rw [((processEpoch_lists computed).1 gloas).1,
        (processEpoch_lists computed).2.2.2 (Nat.le_trans (by decide) gloas)]
      exact holds.builders gloas,
    fun electra => by
      rw [(processEpoch_lists computed).2.1 electra]; exact holds.partialWithdrawals electra,
    fun pq => ((processEpoch_lists computed).2.2.1 pq).1.trans (holds.validatorPreregistrations pq),
    fun pq => ((processEpoch_lists computed).2.2.1 pq).2.trans (holds.builderPreregistrations pq)⟩
  · exact supplyAfter
  · -- The effective balances follow the balances, which the bound on the supply covers.
    exact .inr (effectiveLe.trans (Nat.mul_le_mul_right _
      ((Nat.le_add_right _ _).trans supplyAfter)))
  · exact (Nat.mul_le_mul_left _ loadLe).trans holds.load
  · intro altair score member
    have := processEpoch_scoreBound altair (holds.scores altair) computed score member
    dsimp only
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · -- No step of an epoch moves the end of the consolidation queue.
    --
    -- The raised start has the ceiling of the start, since the ceiling does not read the supply.
    have raisedStep : RunStart.ceilingAt preset { start with supply := start.supply + extra }
        budget (elapsed + 1) =
          start.ceilingAt preset budget elapsed + start.exitStep preset budget :=
      ceilingStep
    rw [congrFun (processEpoch_consolidation_eq computed).1 electra, raisedStep]
    have := holds.consolidations electra
    omega
  · have := holds.roots
    dsimp only
    omega
  · intro capella
    have := processEpoch_historicalSummaries_size_le capella computed
    have := holds.summaries capella
    dsimp only
    omega
  · -- The cap of each fork is one of the two churns that the bound takes the larger of.
    intro electra
    have capLe : depositChurnCap config fork ≤ depositChurnBound config := by
      unfold depositChurnCap depositChurnBound
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    have := processEpoch_depositBalanceToConsume_le electra computed
    have := holds.depositChurn electra
    dsimp only
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · -- An epoch end adds at most `SLOTS_PER_EPOCH` builder pending withdrawals.
    have := ((processEpoch_lists computed).1 gloas).2
    have := holds.builderWithdrawals gloas
    have header := (processEpoch_lists computed).2.2.2 (Nat.le_trans (by decide) gloas)
    dsimp only
    rw [header, Nat.add_mul, Nat.one_mul]
    omega

end EthLib.Consensus
