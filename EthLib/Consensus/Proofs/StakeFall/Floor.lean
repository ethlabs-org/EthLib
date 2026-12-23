module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
public import EthLib.Consensus.Proofs.StakeFall.RunPath
import EthLib.Consensus.Proofs.Transition.SlotCap
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.IzarCapChange
import EthLib.Consensus.Proofs.Mutators
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BranchLedger
import Batteries.Data.UInt

/-!
# Proofs: the floor of a balance over one PQ epoch

A step records each pass that moves balances as a balance event (`Step.balanceEvents`).

From PQ, consider a position that is not yet withdrawable.

Three kinds of pass can lower its balance within an epoch.

- The penalty passes: the penalties of the rewards pass, its inactivity penalties and the slashings.
- The queue of partial withdrawals, which pays what was booked through the exit churn.
- The sweep, which leaves at least the stored maximum when it pays an excess.

An accepted threshold request sets the maximum at least as high as the current balance.

In a block, the smaller of the balance and the maximum falls by at most the charged debits.

At an epoch boundary the proof bounds the fall of the balance itself.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A slot starting at PQ runs no more upgrades. Only blocks can lower a stored maximum. -/
theorem slot_cap_le {s t : ForkedBeaconState preset} (pq : .pq ≤ s.fork)
    (ok : advanceSlotAcross config checks s = .ok t) (i : Nat) : capAt s i ≤ capAt t i := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_eq_of_pq (forked := ⟨s.fork, advanced⟩) pq upgraded]
  cases found : s.state.validators.data[i]? with
  | none => simp [capAt, found]
  | some v =>
    obtain ⟨w, read, same⟩ := slot_max_eq pq advancedOk i v found
    simp [capAt, found, read, same]

/-- A sweep threshold request cannot lower the smaller of the balance and the stored maximum.

Even a lower threshold must cover the balance when the request runs. -/
theorem sweepThreshold_floor {fork : Fork} {izar : .izar ≤ fork}
    {s t : BeaconState preset fork} {request : SetSweepThresholdRequest}
    (ok : processSetSweepThresholdRequest s izar request = .ok t) (i : Nat) :
    min (actualBalanceAt ⟨fork, s⟩ i) (capAt ⟨fork, s⟩ i) ≤
      min (actualBalanceAt ⟨fork, t⟩ i) (capAt ⟨fork, t⟩ i) := by
  have same : actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
    simp only [actualBalanceAt, IzarCapChange.balances_of_request ok]
  rcases request_cap ok i with kept | covered <;> omega

/-- A batch preserves the floor even when successive requests change the same validator. -/
theorem sweepThresholds_floor {fork : Fork} {izar : .izar ≤ fork}
    {s t : BeaconState preset fork} {requests : List SetSweepThresholdRequest}
    (ok : requests.foldlM (processSetSweepThresholdRequest · izar ·) s = .ok t) (i : Nat) :
    min (actualBalanceAt ⟨fork, s⟩ i) (capAt ⟨fork, s⟩ i) ≤
      min (actualBalanceAt ⟨fork, t⟩ i) (capAt ⟨fork, t⟩ i) := by
  induction requests generalizing s with
  | nil => cases ok; exact Nat.le_refl _
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, first, others⟩ := ok
    exact Nat.le_trans (sweepThreshold_floor first i) (ih others)

/-- From Izar the parent can change a maximum but keeps the balance and preserves its floor. -/
theorem parent_floor {fork : Fork} (izar : .izar ≤ fork) {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (paid : processParentExecutionPayload config checks s gloas body = .ok t) (i : Nat) :
    t.balances = s.balances ∧
      min (actualBalanceAt ⟨fork, s⟩ i) (capAt ⟨fork, s⟩ i) ≤
        min (actualBalanceAt ⟨fork, t⟩ i) (capAt ⟨fork, t⟩ i) := by
  obtain ⟨m, requests, balances, kept, r, batch, validators, result⟩ :=
    BlockLedger.processParentExecutionPayload_before_thresholds izar paid
  refine ⟨result.trans ((IzarCapChange.balances_of_requests batch).trans balances), ?_⟩
  cases found : s.validators.data[i]? with
  | none => simp [capAt, found]
  | some v =>
    obtain ⟨w, read, same⟩ := kept i v found
    simpa only [actualBalanceAt, capAt, validators, result, balances, found, read, Option.map_some,
      Option.getD_some, withdrawalMaxEffectiveBalance, izar, ↓reduceIte, same] using
      sweepThresholds_floor batch i

/-- The payload of the parent keeps a validator's record and its effective balance.

It needs no bound of the effective balance by the stored maximum, which Izar does not give.

The record cannot withdraw in full, as the premise on its later state says.
-/
private theorem processParentExecutionPayload_record_of_later {f : Fork}
    {s parented : BeaconState preset f} {gloas : .glamsterdam ≤ f}
    {body : BeaconBlockBody preset f}
    (computed : processParentExecutionPayload config checks s gloas body = .ok parented)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (laterAt : ∀ wp, parented.validators.data[v.toNat]? = some wp →
      getCurrentEpoch s < wp.withdrawableEpoch) :
    ∃ wp, parented.validators.data[v.toNat]? = some wp ∧
      wp.effectiveBalance = val.effectiveBalance ∧ getCurrentEpoch s < wp.withdrawableEpoch := by
  obtain ⟨kept, size⟩ := effectiveKept_parentPayload computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨wp, foundP⟩ : ∃ wp, parented.validators.data[v.toNat]? = some wp :=
    ⟨_, Array.getElem?_eq_getElem (by rw [size]; exact inside)⟩
  have effP : wp.effectiveBalance = val.effectiveBalance := by
    have same := kept v.toNat inside
    simp only [effectiveAt, foundP, found, Option.map_some, Option.getD_some] at same
    exact UInt64.toNat_inj.mp same
  exact ⟨wp, foundP, effP, laterAt wp foundP⟩

/-- What one recorded pass takes from position `i` as a penalty.

The penalty passes are the penalties and inactivity penalties of the rewards pass, and slashings.

The amount is read from the balances before and after the pass, as the step applies it. -/
def penaltyFall (i : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .penalties ∨ event.source = .inactivity ∨ event.source = .slashings then
    actualBalanceAt event.before i - actualBalanceAt event.after i
  else 0

/-- What a withdrawals pass pays position `i` from the queue of partial withdrawals.

Each entry of that queue was booked through the exit churn for at least what it pays. -/
def partialPaid (i : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .withdrawals then queuePaidOf event.before.state (UInt64.ofNat i) else 0

/-- What recorded passes charge position `i`: their penalties and their queued partial payments. -/
def charged (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => penaltyFall i e + partialPaid i e).sum

theorem charged_append (i : Nat) (one two : List (BalanceEvent preset)) :
    charged i (one ++ two) = charged i one + charged i two := by
  simp [charged, List.map_append, List.sum_append]

theorem charged_nil (i : Nat) : charged i ([] : List (BalanceEvent preset)) = 0 := rfl

/-- Events of a source that is neither a penalty nor a withdrawals pass charge nothing. -/
theorem charged_eq_zero {i : Nat} {events : List (BalanceEvent preset)}
    (free : ∀ e ∈ events, e.source ≠ .penalties ∧ e.source ≠ .inactivity ∧
      e.source ≠ .slashings ∧ e.source ≠ .withdrawals) :
    charged i events = 0 := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨one, two, three, four⟩ := free e List.mem_cons_self
    have rest := ih fun e' member => free e' (List.mem_cons_of_mem _ member)
    have fallZero : penaltyFall i e = 0 := by simp [penaltyFall, one, two, three]
    have paidZero : partialPaid i e = 0 := by simp [partialPaid, four]
    simp only [charged, List.map_cons, List.sum_cons] at rest ⊢
    omega

/-- A fold of recorded passes keeps the balance plus the charge from falling.

Each pass must keep the balance at `i` within what its own event charges. -/
theorem recordFold_floor {α : Type} {fork : Fork} (i : Nat) (source : BalanceSource)
    (limits : α → BeaconState preset fork → Except TransitionError (Nat × Nat))
    (action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork))
    (step : ∀ u x u', action u x = .ok u' → ∀ credit debit,
      actualBalanceAt ⟨fork, u⟩ i ≤ actualBalanceAt ⟨fork, u'⟩ i +
        (penaltyFall i ⟨source, ⟨fork, u⟩, ⟨fork, u'⟩, credit, debit⟩ +
          partialPaid i ⟨source, ⟨fork, u⟩, ⟨fork, u'⟩, credit, debit⟩))
    {items : List α} {pre post : BalanceReplay preset fork}
    (ok : items.foldlM (fun pre x => recordBalance source (limits x) (action · x) pre) pre =
      .ok post) :
    actualBalanceAt ⟨fork, pre.1⟩ i + charged i pre.2 ≤
      actualBalanceAt ⟨fork, post.1⟩ i + charged i post.2 := by
  refine foldlM_ok_invariant (fun p : BalanceReplay preset fork =>
    actualBalanceAt ⟨fork, pre.1⟩ i + charged i pre.2 ≤
      actualBalanceAt ⟨fork, p.1⟩ i + charged i p.2) ?_ (Nat.le_refl _) ok
  intro p x p' prior computed
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨credit, debit⟩, -, after, acted, rfl⟩ := computed
  have bound := step p.1 x after acted credit debit
  simp only [charged, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at prior bound ⊢
  omega

/-- A recorded slashing charges what it takes, so it keeps the balance plus the charge. -/
theorem slashings_step (i : Nat) {fork : Fork} (u u' : BeaconState preset fork)
    (credit debit : Nat) :
    actualBalanceAt ⟨fork, u⟩ i ≤ actualBalanceAt ⟨fork, u'⟩ i +
      (penaltyFall i ⟨.slashings, ⟨fork, u⟩, ⟨fork, u'⟩, credit, debit⟩ +
        partialPaid i ⟨.slashings, ⟨fork, u⟩, ⟨fork, u'⟩, credit, debit⟩) := by
  simp only [penaltyFall, partialPaid]
  simp only [reduceCtorEq, or_true, ↓reduceIte, Nat.add_zero]
  omega

/-- A pass that raises no balance at `i` keeps it without a charge. -/
theorem rises_step (i : Nat) {fork : Fork} {source : BalanceSource} {u u' : BeaconState preset fork}
    (rises : actualBalanceAt ⟨fork, u⟩ i ≤ actualBalanceAt ⟨fork, u'⟩ i) (credit debit : Nat) :
    actualBalanceAt ⟨fork, u⟩ i ≤ actualBalanceAt ⟨fork, u'⟩ i +
      (penaltyFall i ⟨source, ⟨fork, u⟩, ⟨fork, u'⟩, credit, debit⟩ +
        partialPaid i ⟨source, ⟨fork, u⟩, ⟨fork, u'⟩, credit, debit⟩) :=
  rises.trans (Nat.le_add_right _ _)


/-- A pass that lets no balance fall at `i` keeps the balance read there. -/
theorem actualBalanceAt_le_of_balanceRises {fork : Fork} {s t : BeaconState preset fork}
    {i : Nat} (rises : BalanceRises i s t) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  cases read : s.balances.data[i]? with
  | none => simp [actualBalanceAt, read]
  | some earlier =>
    obtain ⟨later, read', le⟩ := rises earlier read
    simpa [actualBalanceAt, read, read'] using UInt64.le_iff_toNat_le.mp le

/-- A pass that lowers no balance at `i` keeps the balance read there. -/
theorem actualBalanceAt_le_of_notLowered {fork : Fork} {s t : BeaconState preset fork}
    {i : Nat} (kept : BalanceNotLowered i s t) :
    actualBalanceAt ⟨fork, s⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  cases read : s.balances.data[i]? with
  | none => simp [actualBalanceAt, read]
  | some earlier =>
    obtain ⟨later, read', le⟩ := kept earlier read
    simpa [actualBalanceAt, read, read'] using UInt64.le_iff_toNat_le.mp le

/-- `block_floor` for a validator that cannot withdraw in full at the end of the block.

It need not exit after the epoch; a slashed one must. -/
theorem block_floor_of_withdrawable {fork : Fork} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (within : t.RegistryWithinLimit) (ordered : ExitsOrdered s)
    (computed : processBlock config checks engine s block = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok (t, events))
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    (L : Nat) (limit : L ≤ (withdrawalMaxEffectiveBalance preset fork val).toNat)
    -- Read after the block, it cannot withdraw in full in the epoch.
    --
    -- If it is slashed there, it also exits after the epoch.
    (unwithdrawn : ∀ w, t.validators.data[v.toNat]? = some w →
      getCurrentEpoch s < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch s < w.exitEpoch)) :
    min (actualBalanceAt ⟨fork, s⟩ v.toNat) L ≤
      min (actualBalanceAt ⟨fork, t⟩ v.toNat) (capAt ⟨fork, t⟩ v.toNat) +
        charged v.toNat events := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have notHeze : ¬ fork < .hegota := Nat.not_lt_of_le heze
  have notBefore : ¬ fork < .izar := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  -- The steps of the block, from PQ: no sync aggregate follows the operations.
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  obtain ⟨run, rfl⟩ := started.exists_run
  have notDuring : ¬(.altair ≤ fork ∧ fork < .izar) := fun during =>
    absurd during.2 (Nat.not_lt_of_le (Nat.le_trans (by decide) pq))
  simp only [notDuring, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst synced
  have paid := run.parentedOk gloas
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.headedOk
  obtain ⟨_, revealedEq⟩ := processRandao_eq run.revealedOk
  have inputSame : run.result.validators = run.executed.validators ∧
      run.result.balances = run.executed.balances := by
    rw [StateBeforeOperationsRun.result, run.votedSkipped heze, revealedEq]
    exact ⟨rfl, rfl⟩
  have inputValidators : run.result.validators = run.parented.validators := by
    rw [inputSame.1, processBlockExecution_validators (run.executedOk bellatrix), headedEq]
  have lifeTail : RegistryLifecycle run.parented last :=
    (RegistryLifecycle.of_data (congrArg (·.data) inputValidators)).trans
      (registryLifecycle_processOperations operatedOk)
  have livesTail : BlockLedger.Lives run.parented last :=
    BlockLedger.Lives.of_data_left (congrArg (·.data) inputValidators)
      (livesStep_processOperations operatedOk).1
  -- After the payload of the parent the record cannot withdraw in full in the epoch.
  have laterAt : ∀ wp, run.parented.validators.data[v.toNat]? = some wp →
      getCurrentEpoch s < wp.withdrawableEpoch := fun wp foundP => by
    have orderedP := (frame_processParentExecutionPayload paid).exitsOrdered ordered wp
      (Array.mem_of_getElem? foundP)
    by_cases far : wp.exitEpoch = FAR_FUTURE_EPOCH
    · -- An unassigned exit leaves the withdrawable epoch at the far future.
      have exitP : getCurrentEpoch s < wp.exitEpoch := by
        rw [far]
        exact UInt64.lt_of_lt_of_le later (UInt64.le_iff_toNat_le.mpr (by
          have bound := val.withdrawableEpoch.toNat_lt
          change _ ≤ 18446744073709551615
          omega))
      exact UInt64.lt_of_lt_of_le exitP orderedP
    · -- An assigned exit fixes the withdrawable epoch, which only a slashing raises.
      obtain ⟨wt, foundT, lifeT⟩ := lifeTail.validators v.toNat wp foundP
      obtain ⟨-, moved⟩ := (livesTail.later v.toNat wp wt foundP foundT).withdrawable far
      rcases moved with slashed | same
      · -- A slashed record exits after the epoch, and withdraws no earlier than it exits.
        have exitT := (unwithdrawn wt foundT).2 slashed
        rw [lifeT.exitEpoch far] at exitT
        exact UInt64.lt_of_lt_of_le exitT orderedP
      · rw [← same]
        exact (unwithdrawn wt foundT).1
  -- The payload of the parent keeps the floor and the record of the validator.
  obtain ⟨wp, foundP, -, laterP⟩ :=
    processParentExecutionPayload_record_of_later paid found laterAt
  have floorP := (parent_floor izar paid v.toNat).2
  simp only [capAt, found, foundP, Option.map_some, Option.getD_some] at floorP
  -- The sweep reads the new threshold. The later operations keep it.
  obtain ⟨w, foundT, same⟩ := BlockLedger.processOperations_maxEffectiveBalance gloas operatedOk
    (show run.result.validators.data[v.toNat]? = some wp by rw [inputValidators]; exact foundP)
  have capT : capAt ⟨fork, last⟩ v.toNat =
      (withdrawalMaxEffectiveBalance preset fork wp).toNat := by
    simp [capAt, foundT, withdrawalMaxEffectiveBalance, izar, same]
  have sizeP := (effectiveKept_parentPayload paid).2
  have slotP := (frame_processParentExecutionPayload paid).slot
  have headedWithin : run.headed.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [headedEq]
    exact (Nat.le_of_eq sizeP).trans ((frame_processBlock computed).registryGrows.trans within)
  have headedFound : run.headed.validators.data[v.toNat]? = some wp := by
    rw [headedEq]; exact foundP
  have headedLater : getCurrentEpoch run.headed < wp.withdrawableEpoch := by
    have same : getCurrentEpoch run.headed = getCurrentEpoch s := by
      rw [headedEq]
      simp only [getCurrentEpoch, slotP]
    rw [same]; exact laterP
  have headedBalance :
      actualBalanceAt ⟨fork, run.headed⟩ v.toNat = actualBalanceAt ⟨fork, run.parented⟩ v.toNat :=
    (congrArg (fun st => actualBalanceAt ⟨fork, st⟩ v.toNat) headedEq).trans rfl
  have executionFloor := processBlockExecution_floor headedWithin (run.executedOk bellatrix)
    headedFound headedLater (withdrawalMaxEffectiveBalance preset fork wp).toNat (.inr le_rfl)
  -- The replay of the block runs the same steps and records their passes.
  unfold gloasBlockBalanceReplay at replayed
  simp only [bind_ok_iff, notHeze, notBefore, ↓reduceDIte] at replayed
  obtain ⟨p1, p1ok, p2, p2ok, p3, p3ok, p4, p4ok, p5, p5ok, p6, p6ok, p7, p7ok, p8, p8ok,
    lastOk⟩ := replayed
  simp only [pure, Except.pure, Except.ok.injEq] at p5ok lastOk
  subst p5ok lastOk
  have parentedEq : p1.1 = run.parented :=
    Except.ok.inj ((parentBalanceReplay_parent p1ok).symm.trans paid)
  have parentFree : charged v.toNat p1.2 = 0 := charged_eq_zero fun e member => by
    rcases parentBalanceReplay_sources p1ok e member with none | excess
    · simp at none
    · simp [excess]
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at p2ok p4ok
  obtain ⟨h, hOk, rfl⟩ := p2ok
  rw [parentedEq, run.headedOk, Except.ok.injEq] at hOk
  subst hOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at p3ok
  obtain ⟨lim, -, e, eOk, rfl⟩ := p3ok
  rw [run.executedOk bellatrix, Except.ok.injEq] at eOk
  subst eOk
  obtain ⟨r, rOk, rfl⟩ := p4ok
  rw [run.revealedOk, Except.ok.injEq] at rOk
  subst rOk
  -- The operations: the slashings charge what they take, and attestations take nothing.
  have proposers := recordFold_floor v.toNat .slashings _ (processProposerSlashing config checks)
    (fun u _ u' _ credit debit => slashings_step v.toNat u u' credit debit) p6ok
  have attesters := recordFold_floor v.toNat .slashings _ (processAttesterSlashing config checks)
    (fun u _ u' _ credit debit => slashings_step v.toNat u u' credit debit) p7ok
  have attested := recordFold_floor v.toNat .rewards _
    (processAttestation config checks · s.latestBlockHeader.slot ·)
    (fun u _ u' acted credit debit => rises_step v.toNat
      (actualBalanceAt_le_of_balanceRises (balanceRises_processAttestation acted v.toNat))
      credit debit) p8ok
  -- The withdrawals event charges the queued partial payments of the block.
  have queued : ∀ credit debit, partialPaid v.toNat
      ⟨.withdrawals, ⟨fork, run.headed⟩, ⟨fork, run.executed⟩, credit, debit⟩ =
      queuePaidOf run.headed v := fun _ _ => by
    simp [partialPaid, UInt64.ofNat_toNat]
  have withdrawalsFree : ∀ credit debit, penaltyFall v.toNat
      ⟨.withdrawals, ⟨fork, run.headed⟩, ⟨fork, run.executed⟩, credit, debit⟩ = 0 :=
    fun _ _ => by simp [penaltyFall]
  have startCharge : charged v.toNat (p1.2 ++
      [⟨.withdrawals, ⟨fork, run.headed⟩, ⟨fork, run.executed⟩, lim.1, lim.2⟩]) =
      queuePaidOf run.headed v := by
    rw [charged_append, parentFree]
    simp only [charged, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, queued,
      withdrawalsFree]
    omega
  dsimp only at proposers attested
  rw [startCharge] at proposers
  have resultBalance : actualBalanceAt ⟨fork, run.revealed⟩ v.toNat =
      actualBalanceAt ⟨fork, run.executed⟩ v.toNat := by
    have := inputSame.2
    rw [StateBeforeOperationsRun.result, run.votedSkipped heze] at this
    simp only [actualBalanceAt, this]
  rw [headedBalance] at executionFloor
  have minLe := Nat.min_le_left (queuePaidOf run.headed v)
    ((withdrawalMaxEffectiveBalance preset fork wp).toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
  omega

/-- From PQ, a block keeps the floor of a validator that cannot withdraw in full.

The floor is the smaller of its balance before the block and an amount `L` within its cap.

After the block, its balance plus what the block's recorded passes charge it is at least the floor.

It must exit after the epoch, read after the block. -/
theorem block_floor {fork : Fork} (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (within : t.RegistryWithinLimit) (ordered : ExitsOrdered s)
    (computed : processBlock config checks engine s block = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok (t, events))
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    (L : Nat) (limit : L ≤ (withdrawalMaxEffectiveBalance preset fork val).toNat)
    (exiting : ∀ w, t.validators.data[v.toNat]? = some w → getCurrentEpoch s < w.exitEpoch) :
    min (actualBalanceAt ⟨fork, s⟩ v.toNat) L ≤
      min (actualBalanceAt ⟨fork, t⟩ v.toNat) (capAt ⟨fork, t⟩ v.toNat) + charged v.toNat events :=
  block_floor_of_withdrawable pq within ordered computed replayed found later L limit
    fun w read => ⟨UInt64.lt_of_lt_of_le (exiting w read)
      ((frame_processBlock computed).exitsOrdered ordered w (Array.mem_of_getElem? read)),
      fun _ => exiting w read⟩

/-- One recorded pass keeps the balance plus the charge from falling, if the pass itself does. -/
theorem record_floor {fork : Fork} (i : Nat) (source : BalanceSource)
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork}
    (ok : recordBalance source limits action pre = .ok post)
    (step : ∀ u', action pre.1 = .ok u' → ∀ credit debit,
      actualBalanceAt ⟨fork, pre.1⟩ i ≤ actualBalanceAt ⟨fork, u'⟩ i +
        (penaltyFall i ⟨source, ⟨fork, pre.1⟩, ⟨fork, u'⟩, credit, debit⟩ +
          partialPaid i ⟨source, ⟨fork, pre.1⟩, ⟨fork, u'⟩, credit, debit⟩)) :
    actualBalanceAt ⟨fork, pre.1⟩ i + charged i pre.2 ≤
      actualBalanceAt ⟨fork, post.1⟩ i + charged i post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, -, after, acted, rfl⟩ := ok
  have bound := step after acted credit debit
  simp only [charged, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at bound ⊢
  omega

/-- The rewards pass charges its penalties, so it keeps the balance plus the charge. -/
theorem replayRewards_floor {fork : Fork} (i : Nat) {pre post : BalanceReplay preset fork}
    (ok : replayRewards (config := config) pre = .ok post) :
    actualBalanceAt ⟨fork, pre.1⟩ i + charged i pre.2 ≤
      actualBalanceAt ⟨fork, post.1⟩ i + charged i post.2 := by
  refine replayRewards_induction (config := config) (fun p : BalanceReplay preset fork =>
      actualBalanceAt ⟨fork, pre.1⟩ i + charged i pre.2 ≤
        actualBalanceAt ⟨fork, p.1⟩ i + charged i p.2)
    (fun prior computed => ?_) (@fun source pre' _ _ _ penalty prior computed => ?_)
    (Nat.le_refl _) ok
  · refine prior.trans (record_floor i .rewards computed fun u' raised credit debit => ?_)
    have credited := actualBalanceAt_increaseBalance (liftAccessor_ok.mp raised) i
    exact rises_step i (by rw [credited]; omega) credit debit
  · refine prior.trans (record_floor i _ computed fun u' lowered credit debit => ?_)
    have charge : penaltyFall i ⟨source, ⟨fork, pre'.1⟩, ⟨fork, u'⟩, credit, debit⟩ =
        actualBalanceAt ⟨fork, pre'.1⟩ i - actualBalanceAt ⟨fork, u'⟩ i := by
      rcases penalty with rfl | rfl <;> simp [penaltyFall]
    rw [charge]
    omega

/-- An update of an effective balance within its cap lowers it by at most two amounts.

They are how far the balance it reads lies below it, and one increment less one Gwei.

A rise of the balance past the upward band only raises it, since the increment is within that band.
-/
theorem update_fall (bands : preset.IncrementWithinUpwardBand)
    {largest balance effective result : Gwei} (capped : effective ≤ largest)
    (computed : updatedEffectiveBalance preset largest balance effective = .ok result) :
    effective.toNat ≤ result.toNat +
      (effective.toNat + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) - balance.toNat) := by
  have cap := UInt64.le_iff_toNat_le.mp capped
  rcases updatedEffectiveBalance_split computed with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
  · omega
  · rw [UInt64.toNat_min, toNat_rounded]
    have remainder := Nat.mod_lt balance.toNat bands.1
    have band := bands.2
    generalize balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = r at *
    omega

/-- From Electra, the pending consolidations are one pass over the queue. -/
theorem pendingConsolidations_pass {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (ok : processPendingConsolidations s electra = .ok t) :
    ∃ result, passPendingConsolidations (getCurrentEpoch s + 1) s
        (s.pendingConsolidations electra).data.toList = .ok result ∧
      t.balances = result.1.balances := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i next nextOk
  have added := liftAccessor_ok.mp nextOk
  rw [liftArith, mapError_ok_iff, Base.Uint64.addChecked_ok_iff] at added
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (Base.Uint64.toNat_add_of_lt added.1).symm)
  split at ok
  · cases ok
  rename_i result passed
  cases ok
  exact ⟨result, passed, rfl⟩

/-- From PQ, the slot that ends an epoch: the floor of a balance, and the fall of an effective one.

Take a validator at the last state `z` of an epoch that exits after the next epoch starts.

Its balance after the slot, plus the charges of the slot's recorded passes, is at least its balance.

Its effective balance after the slot is at least its old value less three amounts.

They are an increment less one Gwei, and the charges of the slot's recorded passes.

The third is how far its effective balance lies above its balance at `z`, if it does. -/
private theorem boundary_step {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (ordered : ExitsOrdered y.state)
    (matched : BalancesMatch y.state)
    {i : Nat} {old : Validator} (found : z.state.validators.data[i]? = some old)
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch) :
    actualBalanceAt z i ≤ actualBalanceAt y i + charged i events ∧
      (preset.IncrementWithinUpwardBand →
        min (min (actualBalanceAt z i) (capAt z i)) old.effectiveBalance.toNat ≤
          effectiveAt y i + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) + charged i events) := by
  have capLe := slot_cap_le pq ok i
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have yEq : y = ⟨z.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  obtain ⟨cachedSlotWrites, cachedEq⟩ := processSlot_ok run.cachedOk
  -- The slot ends the epoch, so the epoch transition runs.
  obtain ⟨last, epochOk⟩ | ⟨inside, -⟩ := epochIfLast_cases run.epochedOk
  swap
  · have same := nextSlot_epoch_of_inside run.next_toNat inside
    rw [yEq, advancedEq] at next
    simp only [getCurrentEpoch_toNat] at next
    omega
  obtain ⟨middle, updated, recorded, replayOk, updateOk, validatorsEq, balancesEq, beforeOk⟩ :=
    epochBalanceReplay_result_before run.cached run.epoched epochOk
  obtain ⟨crossings, crossingOk, -⟩ := upgradeBalanceReplay_bounded upgraded
  have stepEvents := Step.balanceEvents_epoch_slot ok run.cachedOk run.liftedNextOk last replayOk
    advancedOk crossingOk
  have eventsEq : events = recorded ++ crossings := Except.ok.inj (replayed.symm.trans stepEvents)
  have crossingsFree : charged i crossings = 0 := charged_eq_zero fun e member => by
    have crossed := upgradeBalanceReplay_crossing crossingOk e member
    simp [crossed]
  obtain ⟨reset, deposited, ep, depositedOk, consolidatedOk, recordedEq⟩ :=
    funding_epoch_site beforeOk replayOk
  -- The validator at the replay's end, and the state after the slot.
  subst yEq
  have yValidators : advanced.validators = updated.validators := by
    rw [advancedEq]; exact validatorsEq.symm
  have yBalances : advanced.balances = middle.balances := by
    rw [advancedEq]; exact balancesEq.symm
  -- The stages before the payments keep the registry's lifecycle and each effective balance.
  have lifeMiddle : RegistryLifecycle run.cached middle := by
    rw [epochBeforePayments_eq_run] at beforeOk
    exact (EpochTrace.run_ok_iff.mp beforeOk).transport RegistryLifecycle .refl
      (fun a b => a.trans b) fun _ _ _ _ step =>
        (EpochStage.action_cases.mp step).registryLifecycle_atFork
  have cachedFound : run.cached.validators.data[i]? = some old := by
    rw [cachedEq]; exact found
  obtain ⟨vm, foundMid, -⟩ := lifeMiddle.validators i old cachedFound
  have keptMid : effectiveAt ⟨z.fork, middle⟩ i = effectiveAt ⟨z.fork, run.cached⟩ i := by
    obtain ⟨c, kept, raised⟩ := effectiveKept_epochBeforePayments beforeOk
    exact (raised.2 i).2.trans (kept i (Array.getElem?_eq_some_iff.mp cachedFound).1)
  have effMid : vm.effectiveBalance = old.effectiveBalance := by
    simp only [effectiveAt, foundMid, cachedFound, Option.map_some, Option.getD_some] at keptMid
    exact UInt64.toNat_inj.mp keptMid
  -- The update reads the balance at the replay's end.
  have lifeUpdate := registryLifecycle_processEffectiveBalanceUpdates updateOk
  have insideMid := (Array.getElem?_eq_some_iff.mp foundMid).1
  obtain ⟨balanceMid, ownedMid⟩ : ∃ b, middle.balances.data[i]? = some b := by
    refine ⟨_, Array.getElem?_eq_getElem ?_⟩
    have sizes := matched
    have grows := lifeUpdate.size_le
    unfold BalancesMatch at sizes
    simp only [yValidators, yBalances] at sizes
    omega
  obtain ⟨eff', atUpdated, effOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap updateOk foundMid ownedMid
  have capY : capAt ⟨z.fork, advanced⟩ i =
      (withdrawalMaxEffectiveBalance preset z.fork vm).toNat := by
    have izar : .izar ≤ z.fork := Nat.le_trans (by decide) pq
    simp [capAt, yValidators, atUpdated, withdrawalMaxEffectiveBalance, izar]
  have effY : effectiveAt ⟨z.fork, advanced⟩ i = eff'.toNat := by
    simp [effectiveAt, yValidators, atUpdated]
  have balMid : actualBalanceAt ⟨z.fork, middle⟩ i = balanceMid.toNat := by
    simp [actualBalanceAt, ownedMid]
  -- The validator at `y` has the withdrawable epoch it had at every stage of the epoch.
  have atY : advanced.validators.data[i]? = some { vm with effectiveBalance := eff' } := by
    rw [yValidators]; exact atUpdated
  have laterY : (getCurrentEpoch advanced).toNat < vm.withdrawableEpoch.toNat :=
    UInt64.lt_iff_toNat_lt.mp (unwithdrawn { vm with effectiveBalance := eff' } atY)
  -- The floor: the balance at `z` reaches the replay's end, less what the passes charge.
  have floor : actualBalanceAt z i ≤ actualBalanceAt ⟨z.fork, middle⟩ i + charged i recorded := by
    have electra : .pectra ≤ z.fork := Nat.le_trans (by decide) pq
    -- The six stages before the pending deposits: only the rewards and slashings move balances.
    have cachedBalance : actualBalanceAt z i = actualBalanceAt ⟨z.fork, run.cached⟩ i := by
      rw [cachedEq]; rfl
    have justifiedBalance := (ep.justifiedOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.1
    have scoredBalance := (ep.scoredOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.1
    have rewarded := replayRewards_floor (config := config) i ep.replay
    have registeredBalance := processRegistryUpdates_balances ep.registeredOk
    have resetBalance := (ep.resetOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.1
    have lifeReset : RegistryLifecycle run.cached reset :=
      ep.trace.transport RegistryLifecycle .refl (fun a b => a.trans b) fun _ _ _ _ step =>
        (EpochStage.action_cases.mp step).registryLifecycle_atFork
    have slotReset : reset.slot = run.cached.slot :=
      ep.trace.transport (fun a b : BeaconState preset z.fork => b.slot = a.slot) (fun _ => rfl)
        (fun {_ _ _} one two => two.trans one) fun _ _ _ _ step =>
          (EpochStage.action_cases.mp step).slot_eq
    obtain ⟨vr, foundReset, -⟩ := lifeReset.validators i old cachedFound
    -- The pending deposits raise no balance less.
    have depositedEdge := depositedOk
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedEdge
    have deposits := (processPendingDepositsAtFork_balanceNotLowered depositedEdge
      (Array.getElem?_eq_some_iff.mp foundReset).1).2.1
    have slotDeposited : deposited.slot = reset.slot := depositedOk.slot_eq
    -- The pending consolidations take nothing from a validator that cannot yet withdraw.
    have consolidatedEdge := consolidatedOk
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at consolidatedEdge
    obtain ⟨result, passed, middleBalances⟩ := pendingConsolidations_pass consolidatedEdge
    have kept := (processPendingConsolidations_kept consolidatedEdge).1.2.2 i
    have waiting : ∀ c ∈ (deposited.pendingConsolidations electra).data.toList,
        c.sourceIndex.toNat = i → ∀ w, deposited.validators.data[i]? = some w →
          getCurrentEpoch deposited + 1 < w.withdrawableEpoch := by
      intro c _ _ w read
      rw [foundMid, read, Option.map_some, Option.map_some, Option.some.injEq] at kept
      have sameW : vm.withdrawableEpoch = w.withdrawableEpoch := by
        have read := congrArg Validator.withdrawableEpoch kept
        exact read
      have epochDeposited : getCurrentEpoch deposited = getCurrentEpoch z.state := by
        simp only [getCurrentEpoch, slotDeposited, slotReset, cachedEq]
      rw [epochDeposited, ← sameW]
      have small := (getCurrentEpoch z.state).toNat_lt
      have advancedEpoch : (getCurrentEpoch advanced).toNat = (getCurrentEpoch z.state).toNat + 1 :=
        next
      have bounded := (getCurrentEpoch advanced).toNat_lt
      refine UInt64.lt_iff_toNat_lt.mpr ?_
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega
    have consolidations :=
      passPendingConsolidations_balanceNotLowered_of_waiting passed waiting
    have depositsLe := actualBalanceAt_le_of_notLowered deposits
    have consolidationsLe : actualBalanceAt ⟨z.fork, deposited⟩ i ≤
        actualBalanceAt ⟨z.fork, middle⟩ i := by
      have le := actualBalanceAt_le_of_notLowered consolidations
      simpa only [actualBalanceAt, middleBalances] using le
    rw [recordedEq]
    simp only [electra, ↓reduceDIte, charged_append] at rewarded ⊢
    simp only [charged, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at rewarded ⊢
    simp only [penaltyFall, partialPaid, reduceCtorEq, or_true, or_false,
      ↓reduceIte, Nat.add_zero] at rewarded ⊢
    simp only [actualBalanceAt, justifiedBalance, scoredBalance, registeredBalance,
      resetBalance] at cachedBalance rewarded depositsLe consolidationsLe ⊢
    omega
  have yBalance : actualBalanceAt ⟨z.fork, advanced⟩ i = actualBalanceAt ⟨z.fork, middle⟩ i := by
    simp only [actualBalanceAt, yBalances]
  rw [eventsEq, charged_append, crossingsFree]
  refine ⟨by rw [yBalance]; omega, fun bands => ?_⟩
  rw [capY] at capLe
  rw [balMid] at floor
  rw [effY]
  rcases updatedEffectiveBalance_split effOk with ⟨same, -⟩ | ⟨rounded, -⟩
  · rw [same, effMid]; omega
  · rw [rounded, UInt64.toNat_min, toNat_rounded, effectiveBalanceUpdateCap]
    have := Nat.mod_lt balanceMid.toNat bands.1
    omega

/-- From PQ, the slot that ends an epoch lowers an effective balance by a charged amount.

Take a validator at the last state `z` of an epoch that exits after the next epoch starts.

Its effective balance after the slot is at least its old value less three amounts.

They are an increment less one Gwei, and the charges of the slot's recorded passes.

The third is how far its effective balance lies above its balance at `z`, if it does. -/
theorem boundary_fall {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    (bands : preset.IncrementWithinUpwardBand)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (ordered : ExitsOrdered y.state)
    (matched : BalancesMatch y.state)
    {i : Nat} {old : Validator} (found : z.state.validators.data[i]? = some old)
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch) :
    min (min (actualBalanceAt z i) (capAt z i)) old.effectiveBalance.toNat ≤
      effectiveAt y i + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) + charged i events :=
  (boundary_step ok pq next replayed ordered matched found
    (fun w read =>
      UInt64.lt_of_lt_of_le (stays w read) (ordered w (Array.mem_of_getElem? read)))).2 bands

/-- From PQ, the slot that ends an epoch keeps the floor of a balance.

Take a validator at the last state `z` of an epoch that exits after the next epoch starts.

Its balance after the slot, plus the charges of the slot's recorded passes, is at least its balance.

The pending consolidations pay out only a source that can withdraw, and so has exited. -/
theorem boundary_floor {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (ordered : ExitsOrdered y.state)
    (matched : BalancesMatch y.state)
    {i : Nat} {old : Validator} (found : z.state.validators.data[i]? = some old)
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch) :
    actualBalanceAt z i ≤ actualBalanceAt y i + charged i events :=
  (boundary_step ok pq next replayed ordered matched found
    (fun w read =>
      UInt64.lt_of_lt_of_le (stays w read) (ordered w (Array.mem_of_getElem? read)))).1

/-- `boundary_floor` for a validator that cannot withdraw in full at `y`, exited or not. -/
theorem boundary_floor_of_withdrawable {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (ordered : ExitsOrdered y.state)
    (matched : BalancesMatch y.state)
    {i : Nat} {old : Validator} (found : z.state.validators.data[i]? = some old)
    (unwithdrawn : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch) :
    actualBalanceAt z i ≤ actualBalanceAt y i + charged i events :=
  (boundary_step ok pq next replayed ordered matched found unwithdrawn).1

end EthLib.Consensus.StakeFall
