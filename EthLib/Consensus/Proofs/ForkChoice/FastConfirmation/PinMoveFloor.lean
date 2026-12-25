module

public import EthLib.Consensus.Proofs.StakeFall.Floor
import EthLib.Consensus.Proofs.Transition.SlotCap
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Mutators
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BranchLedger
import Batteries.Data.UInt
import all EthLib.Consensus.Proofs.StakeFall.Floor

/-!
# The floor of a balance over a block, for a slashed validator that exits early

`block_floor_of_withdrawable` asks a slashed validator to exit after the epoch.

A core member can be slashed and still exit within the pin's window.

It can't withdraw in full there, so a block keeps its floor too.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A block keeps the floor of a validator that can't withdraw in full in the epoch.

It may be slashed and exited, before the block or by it.

No late registration of the parent payload may name it, since that takes the whole balance. -/
theorem block_floor_of_later {fork : Fork} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (within : t.RegistryWithinLimit) (ordered : ExitsOrdered s)
    (computed : processBlock config checks engine s block = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok (t, events))
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    -- The amount `L` is at most the largest effective balance of `val`.
    (L : Nat) (limit : L ≤ (maxEffectiveBalanceAtFork preset fork val).toNat)
    -- An exit that the block assigns comes after the epoch.
    (fresh : ∀ w, t.validators.data[v.toNat]? = some w → val.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH → getCurrentEpoch s < w.exitEpoch)
    -- Unless `val` is slashed, no late registration of the parent payload names its key.
    (unnamed : val.slashed = false → (block.body.parentExecutionRequests
      (Nat.le_trans (by decide) pq)).NoLateRegistration val.pubkey) :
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
  have lives := BlockLedger.lives_processParentExecutionPayload paid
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
    · by_cases unset : val.exitEpoch = FAR_FUTURE_EPOCH
      · -- The payload assigned the exit, and the rest of the block keeps it.
        obtain ⟨wt, foundT, lifeT⟩ := lifeTail.validators v.toNat wp foundP
        have exitT := fresh wt foundT unset (by rw [lifeT.exitEpoch far]; exact far)
        rw [lifeT.exitEpoch far] at exitT
        exact UInt64.lt_of_lt_of_le exitT orderedP
      · -- An assigned exit fixes the withdrawable epoch, which only a slashing raises.
        exact UInt64.lt_of_lt_of_le later
          ((lives.later v.toNat val wp found foundP).withdrawable unset).1
  -- The payload of the parent keeps the floor and the record of the validator.
  obtain ⟨wp, foundP, -, laterP⟩ :=
    processParentExecutionPayload_record_of_later paid found laterAt
  have floorP := (parent_floor izar paid v.toNat fun u read => by
    obtain rfl := Option.some.inj (found.symm.trans read)
    exact unnamed).2
  simp only [capAt, found, foundP, Option.map_some, Option.getD_some] at floorP
  -- The sweep reads the stored maximum. The later operations keep it.
  obtain ⟨w, foundT, same⟩ := BlockLedger.processOperations_maxEffectiveBalance gloas operatedOk
    (show run.result.validators.data[v.toNat]? = some wp by rw [inputValidators]; exact foundP)
  have capT : capAt ⟨fork, last⟩ v.toNat =
      (maxEffectiveBalanceAtFork preset fork wp).toNat := by
    simp [capAt, foundT, maxEffectiveBalanceAtFork, izar, same]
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
    headedFound headedLater (maxEffectiveBalanceAtFork preset fork wp).toNat (.inr le_rfl)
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
    ((maxEffectiveBalanceAtFork preset fork wp).toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
  omega

end EthLib.Consensus.StakeFall
