module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import Batteries.Data.UInt

/-!
# Proofs: the floor of a balance over one PQ epoch

A step records each pass that moves balances as a balance event (`Step.balanceEvents`).

From PQ, the balance of a validator falls within an epoch only through three kinds of pass.

- The penalty passes: the penalties of the rewards pass, its inactivity penalties and the slashings.
- The queue of partial withdrawals, which pays what was booked through the exit churn.
- The sweep and the switch to compounding credentials, which leave at least the effective balance.

So the smaller of the balance and the effective balance falls by at most what the first two take.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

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

/-- From PQ, a block keeps the floor of a validator that cannot withdraw in full.

The floor is the smaller of its balance and its effective balance before the block.

After the block, its balance plus what the block's recorded passes charge it is at least the floor.

It must exit after the epoch, read after the block, and stay within its own cap. -/
theorem block_floor {fork : Fork} (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (caps : CapOrder preset) (within : t.RegistryWithinLimit) (ordered : ExitsOrdered s)
    (computed : processBlock config checks engine s block = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok (t, events))
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    (capped : val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork val)
    (exiting : ∀ w, t.validators.data[v.toNat]? = some w → getCurrentEpoch s < w.exitEpoch) :
    min (actualBalanceAt ⟨fork, s⟩ v.toNat) val.effectiveBalance.toNat ≤
      actualBalanceAt ⟨fork, t⟩ v.toNat + charged v.toNat events := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have notHeze : ¬ fork < .hegota := Nat.not_lt_of_le heze
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  -- The steps of the block, from PQ: no sync aggregate follows the operations.
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  obtain ⟨run, rfl⟩ := started.exists_run
  have notDuring : ¬(.altair ≤ fork ∧ fork < .pq) := fun during => notBefore during.2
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
  -- The payload of the parent keeps the floor and the record of the validator.
  obtain ⟨wp, foundP, effP, laterP, -, floorP⟩ :=
    processParentExecutionPayload_floor caps ordered paid lifeTail found later capped exiting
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
    headedFound headedLater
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
  rw [effP] at executionFloor
  rw [headedBalance] at executionFloor
  have minLe := Nat.min_le_left (queuePaidOf run.headed v)
    (val.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
  omega

end EthLib.Consensus.StakeFall
