module

public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.StakeFall.RunPath
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.SlotCap

/-!
# Proofs: a validator with an exit keeps its stored maximum

A threshold request is refused once the validator has an exit epoch.

So from then on the maximum is fixed.

An update sets the effective balance at most to the maximum.

So the effective balance stays within the larger of the maximum and its old value.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Requests keep every exit epoch, and the maximum of each validator that has one. -/
theorem sweepThresholds_exited {fork : Fork} {izar : .izar ≤ fork} {s t : BeaconState preset fork}
    {requests : List SetSweepThresholdRequest}
    (ok : requests.foldlM (processSetSweepThresholdRequest · izar ·) s = .ok t)
    {i : ℕ} {v : Validator} (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.maxEffectiveBalance = v.maxEffectiveBalance) := by
  induction requests generalizing s v with
  | nil => cases ok; exact ⟨v, found, rfl, fun _ => rfl⟩
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, first, others⟩ := ok
    have none : mid = s → ∃ w, mid.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
        (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.maxEffectiveBalance = v.maxEffectiveBalance) := by
      rintro rfl
      exact ⟨v, found, rfl, fun _ => rfl⟩
    have one : ∃ w, mid.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
        (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.maxEffectiveBalance = v.maxEffectiveBalance) := by
      unfold processSetSweepThresholdRequest at first
      simp only [bind, Except.bind, pure, Except.pure] at first
      repeat' first | split at first | contradiction | (cases first; exact none rfl)
      rename_i position _ _ index converted _ unexited _ _ _ _ _ _ _ _ _
      simp only [liftAccessor, liftArith, mapError_ok_iff, Uint64.ofNatChecked_ok_iff]
        at converted
      rw [liftAccessor, mapError_ok_iff] at first
      obtain ⟨_, rfl⟩ := setValidator_ok first
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set]
      split
      · rename_i same
        -- The request names this validator, so it has no exit.
        have here : position.val = i := by rw [← same, converted.2]
        have named : s.validators.data[position] = v := by
          rw [← here, Array.getElem?_eq_getElem position.isLt] at found
          exact Option.some.inj found
        have open_ : v.exitEpoch = FAR_FUTURE_EPOCH := by
          rw [← named]
          simpa using unexited
        exact ⟨_, rfl, by simp [named], fun set => absurd open_ set⟩
      · exact ⟨v, found, rfl, fun _ => rfl⟩
    obtain ⟨u, atMid, exit, cap⟩ := one
    obtain ⟨w, atEnd, exit', cap'⟩ := ih others atMid
    exact ⟨w, atEnd, exit'.trans exit, fun set => (cap' (exit ▸ set)).trans (cap set)⟩

/-- A block keeps the maximum of a validator that has an exit before it. -/
theorem processBlock_exited_cap {fork : Fork} {s t : BeaconState preset fork}
    (izar : .izar ≤ fork) {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t)
    {i : ℕ} {v : Validator} (found : s.validators.data[i]? = some v)
    (set : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    capAt ⟨fork, t⟩ i = capAt ⟨fork, s⟩ i := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  obtain ⟨run, rfl⟩ := started.exists_run
  have notDuring : ¬ (.altair ≤ fork ∧ fork < .izar) := fun h => Nat.not_lt_of_le izar h.2
  simp only [notDuring, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst t
  have paid := run.parentedOk gloas
  obtain ⟨m, requests, -, kept, r, batch, validators, -, -⟩ :=
    BlockLedger.processParentExecutionPayload_before_thresholds izar paid
  obtain ⟨w, read, same⟩ := kept i _ found
  obtain ⟨wr, atR, exitR, capR⟩ := sweepThresholds_exited batch read
  obtain ⟨wp, atP, life⟩ :=
    (registryLifecycle_processParentExecutionPayload_atFork paid).validators i _ found
  have sameP : wp = wr := by
    rw [validators, atR] at atP
    exact (Option.some.inj atP).symm
  -- The payload keeps the exit, so it was set when the requests ran.
  have setM : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [← exitR, ← sameP, life.exitEpoch set]
    exact set
  obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
  obtain ⟨_, revealed⟩ := processRandao_eq run.revealedOk
  have input : run.result.validators = run.parented.validators := by
    rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_trans (by decide) izar),
      revealed, processBlockExecution_validators (run.executedOk (Nat.le_trans (by decide) izar)),
      headed]
  obtain ⟨z, atV, eq⟩ := BlockLedger.processOperations_maxEffectiveBalance gloas operated
    (show run.result.validators.data[i]? = some wp by rw [input]; exact atP)
  simp [capAt, atV, found, withdrawalMaxEffectiveBalance, izar, eq, sameP, capR setM, same]

/-- **From PQ, a validator with an exit keeps its maximum along a run.**

Its effective balance stays within the larger of that maximum and its first value. -/
theorem _root_.EthLib.Consensus.Run.exited_cap_effective {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {i : ℕ} {v : Validator}
    (found : x.state.validators.data[i]? = some v) (set : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    capAt y i = capAt x i ∧ effectiveAt y i ≤ max (capAt x i) (effectiveAt x i) := by
  induction run with
  | nil => exact ⟨rfl, Nat.le_max_right _ _⟩
  | @snoc m u pre step ih =>
    have late := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨cap, effective⟩ := ih
    obtain ⟨w, atM, life⟩ :=
      (pre.registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators i _ found
    have setM : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      rw [life.exitEpoch set]
      exact set
    have within : i < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp atM).1
    have same : capAt u i = capAt m i := by
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        rw [processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) late upgraded]
        obtain ⟨_, atEnd, same⟩ := slot_max_eq late advancedOk i _ atM
        simp [capAt, atEnd, atM, same]
      | block engine signed due ok =>
        exact processBlock_exited_cap (Nat.le_trans (by decide) late) (applySignedBlock_ok ok).2.1
          atM setM
    refine ⟨same.trans cap, ?_⟩
    rcases step_effective step late within with kept | low
    · rw [kept]
      exact effective
    · rw [same, cap] at low
      exact (low.trans (Nat.min_le_right _ _)).trans (Nat.le_max_left _ _)

end EthLib.Consensus.StakeFall
