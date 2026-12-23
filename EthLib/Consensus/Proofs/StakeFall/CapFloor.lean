module

public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.SlotCap

/-!
# Proofs: a lowered maximum stays at or above some balance

A threshold request is refused when its threshold is below the validator's balance.

So a floor of the balances along a run is also a floor of the stored maximum.

Only a maximum that already lies below the floor at the start can end below it.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A batch of requests keeps a maximum, or sets it at or above the balance before the batch. -/
theorem sweepThresholds_cap {fork : Fork} {izar : .izar ≤ fork} {s t : BeaconState preset fork}
    {requests : List SetSweepThresholdRequest}
    (ok : requests.foldlM (processSetSweepThresholdRequest · izar ·) s = .ok t) (i : ℕ) :
    capAt ⟨fork, t⟩ i = capAt ⟨fork, s⟩ i ∨
      actualBalanceAt ⟨fork, s⟩ i ≤ capAt ⟨fork, t⟩ i := by
  induction requests generalizing s with
  | nil => cases ok; exact .inl rfl
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, first, others⟩ := ok
    have one : actualBalanceAt ⟨fork, mid⟩ i = actualBalanceAt ⟨fork, s⟩ i ∧
        (capAt ⟨fork, mid⟩ i = capAt ⟨fork, s⟩ i ∨
          actualBalanceAt ⟨fork, s⟩ i ≤ capAt ⟨fork, mid⟩ i) := by
      unfold processSetSweepThresholdRequest at first
      simp only [bind, Except.bind, pure, Except.pure] at first
      repeat' first | split at first | contradiction | (cases first; exact ⟨rfl, .inl rfl⟩)
      have read := ‹liftAccessor (getBalance s _) = _›
      rw [liftAccessor, mapError_ok_iff, getBalance_eq_ok_iff] at read
      rw [liftAccessor, mapError_ok_iff] at first
      obtain ⟨_, rfl⟩ := setValidator_ok first
      refine ⟨rfl, ?_⟩
      simp only [capAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set]
      split
      · subst i
        right
        simp only [actualBalanceAt, read, Option.map_some, Option.getD_some,
          withdrawalMaxEffectiveBalance, izar, ↓reduceIte]
        exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (by assumption))
      · exact .inl rfl
    rcases ih others with same | above
    · rw [same]
      exact one.2
    · exact .inr (one.1 ▸ above)

/-- A block keeps a stored maximum, or sets it at or above the balance before the block. -/
theorem processBlock_cap {fork : Fork} {s t : BeaconState preset fork} (izar : .izar ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t)
    {i : ℕ} (inside : i < s.validators.data.size) :
    capAt ⟨fork, t⟩ i = capAt ⟨fork, s⟩ i ∨
      actualBalanceAt ⟨fork, s⟩ i ≤ capAt ⟨fork, t⟩ i := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  obtain ⟨run, rfl⟩ := started.exists_run
  have notDuring : ¬ (.altair ≤ fork ∧ fork < .izar) := fun h => Nat.not_lt_of_le izar h.2
  simp only [notDuring, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst t
  have paid := run.parentedOk gloas
  obtain ⟨m, requests, balances, kept, r, batch, validators, -, -⟩ :=
    BlockLedger.processParentExecutionPayload_before_thresholds izar paid
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w, read, same⟩ := kept i _ found
  have start : capAt ⟨fork, m⟩ i = capAt ⟨fork, s⟩ i := by
    simp [capAt, read, found, withdrawalMaxEffectiveBalance, izar, same]
  have balance : actualBalanceAt ⟨fork, m⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
    simp only [actualBalanceAt, balances]
  obtain ⟨wp, atP, -⟩ :=
    (registryLifecycle_processParentExecutionPayload_atFork paid).validators i _ found
  obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
  obtain ⟨_, revealed⟩ := processRandao_eq run.revealedOk
  -- The steps between the payload and the operations keep the registry.
  have input : run.result.validators = run.parented.validators := by
    rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_trans (by decide) izar),
      revealed, processBlockExecution_validators (run.executedOk (Nat.le_trans (by decide) izar)),
      headed]
  obtain ⟨v, atV, eq⟩ := BlockLedger.processOperations_maxEffectiveBalance gloas operated
    (show run.result.validators.data[i]? = some wp by rw [input]; exact atP)
  have finish : capAt ⟨fork, last⟩ i = capAt ⟨fork, r⟩ i := by
    simp [capAt, ← validators, atV, atP, withdrawalMaxEffectiveBalance, izar, eq]
  rw [finish, ← start, ← balance]
  exact sweepThresholds_cap batch i

/-- **A floor of the balances along a run from PQ is a floor of the stored maximum.**

Only a maximum that starts below the floor can end below it. -/
theorem _root_.EthLib.Consensus.Run.min_cap_floor_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {i : ℕ}
    (inside : i < x.state.validators.data.size) {floor : ℕ}
    (funded : ∀ (m : ForkedBeaconState preset) (pre : Run config checks x m)
      (post : Run config checks m y), pre.append post = run → floor ≤ actualBalanceAt m i) :
    min (capAt x i) floor ≤ capAt y i := by
  induction run with
  | nil => exact Nat.min_le_left _ _
  | @snoc m u pre step ih =>
    have late := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have within := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    have prior := ih fun n before after cut => funded n before (after.snoc step) (by
      rw [← cut]; rfl)
    have balance := funded m pre (Run.nil.snoc step) rfl
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have same : capAt u i = capAt m i := by
        rw [processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) late upgraded]
        obtain ⟨_, atEnd, same⟩ :=
          slot_max_eq late advancedOk i _ (Array.getElem?_eq_getElem within)
        simp [capAt, atEnd, Array.getElem?_eq_getElem within, same]
      rw [same]
      exact prior
    | block engine signed due ok =>
      rcases processBlock_cap (Nat.le_trans (by decide) late) (applySignedBlock_ok ok).2.1 within
        with same | above
      · rw [same]
        exact prior
      · exact (Nat.min_le_right _ _).trans (balance.trans above)

end EthLib.Consensus.StakeFall
