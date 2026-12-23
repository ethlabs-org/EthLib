module

public import EthLib.Consensus.Proofs.StakeFall.CapRaises
public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BlockLedger

/-!
# Proofs: how many stored maxima a run inside one epoch moves

Only the threshold requests of a parent payload write a stored maximum.

A block runs one such payload, and a slot has at most one block.

So the maxima that move inside an epoch number at most its slots times the requests of a payload.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A block moves at most as many stored maxima as its parent payload can carry requests. -/
theorem processBlock_capsMoved {fork : Fork} {s t : BeaconState preset fork} (izar : .izar ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ moved : Finset ℕ,
      moved.card ≤ preset.MAX_SET_SWEEP_THRESHOLD_REQUESTS_PER_PAYLOAD.toNat ∧
      ∀ i < s.validators.data.size, i ∉ moved → capAt ⟨fork, t⟩ i = capAt ⟨fork, s⟩ i := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  obtain ⟨run, rfl⟩ := started.exists_run
  have notDuring : ¬ (.altair ≤ fork ∧ fork < .izar) := fun h => Nat.not_lt_of_le izar h.2
  simp only [notDuring, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst t
  have paid := run.parentedOk gloas
  obtain ⟨m, requests, -, kept, r, batch, validators, -, few⟩ :=
    BlockLedger.processParentExecutionPayload_before_thresholds izar paid
  refine ⟨capsMoved m r, (sweepThresholds_capsMoved batch).2.trans few, fun i inside still => ?_⟩
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w, read, same⟩ := kept i _ found
  -- Off the moved positions, the requests keep the stored maximum.
  have batchSame : (m.validators.data[i]?).map Validator.maxEffectiveBalance =
      (r.validators.data[i]?).map Validator.maxEffectiveBalance := by
    by_contra moved
    exact still (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp read).1, moved⟩)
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
  rw [← validators, read, atP, Option.map_some, Option.map_some, Option.some.injEq] at batchSame
  simp [capAt, atV, found, withdrawalMaxEffectiveBalance, izar, eq, ← batchSame, same]

/-- **A run inside one epoch moves at most one stored maximum per request of its blocks.** -/
theorem _root_.EthLib.Consensus.Run.exists_capsMoved {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (izar : .izar ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∃ moved : Finset ℕ,
      moved.card ≤
        run.blockCount * preset.MAX_SET_SWEEP_THRESHOLD_REQUESTS_PER_PAYLOAD.toNat ∧
      ∀ i < x.state.validators.data.size, i ∉ moved → capAt y i = capAt x i := by
  refine Run.induction_of_same_epoch
    (motive := fun z pre => ∃ moved : Finset ℕ,
      moved.card ≤
        pre.blockCount * preset.MAX_SET_SWEEP_THRESHOLD_REQUESTS_PER_PAYLOAD.toNat ∧
      ∀ i < x.state.validators.data.size, i ∉ moved → capAt z i = capAt x i)
    ⟨∅, Nat.zero_le _, fun _ _ _ => rfl⟩ ?_ ?_ run same
  · intro f s t engine signed due ok pre held
    obtain ⟨before, few, kept⟩ := held
    have late := Nat.le_trans izar (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨now, one, still⟩ := processBlock_capsMoved late (applySignedBlock_ok ok).2.1
    refine ⟨before ∪ now, ?_, fun i inside off => ?_⟩
    · have union := Finset.card_union_le before now
      rw [Run.blockCount, Nat.add_mul, Nat.one_mul]
      omega
    · rw [Finset.notMem_union] at off
      exact (still i (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))
        off.2).trans (kept i inside off.1)
  · intro middle last cached next pre ok lastEq cachedOk _ held
    obtain ⟨moved, few, kept⟩ := held
    refine ⟨moved, few, fun i inside off => Eq.trans ?_ (kept i inside off)⟩
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    subst lastEq
    rfl

/-- **Inside one epoch at most `SLOTS_PER_EPOCH` payloads of requests move a stored maximum.**

On mainnet that is `32 * 16 = 512` validators.

It covers the positions of the registry at the start, which is what the rise bound asks for. -/
theorem _root_.EthLib.Consensus.Run.exists_capsMoved_epoch {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (izar : .izar ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    ∃ moved : Finset ℕ,
      moved.card ≤ preset.SLOTS_PER_EPOCH.toNat *
        preset.MAX_SET_SWEEP_THRESHOLD_REQUESTS_PER_PAYLOAD.toNat ∧
      ∀ i < x.state.validators.data.size, i ∉ moved → capAt y i = capAt x i := by
  obtain ⟨moved, few, kept⟩ := run.exists_capsMoved izar same
  have blocks := run.blockCount_le_epochs positive
  rw [same, Nat.add_sub_cancel_left, Nat.one_mul] at blocks
  exact ⟨moved, few.trans (Nat.mul_le_mul_right _ blocks), kept⟩

end EthLib.Consensus.StakeFall
