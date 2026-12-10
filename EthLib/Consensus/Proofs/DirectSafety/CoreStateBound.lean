module

public import EthLib.Consensus.Proofs.DirectSafety.CoreStateDrift
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# Proofs: the drift of a window state at PQ is at most `driftPq`

From PQ the drift of a state `y` against `x` reads cores (r1015 §4c, step 2).

This file reads the sets of `y` from the sets of `x` or from the window's updates.

It then sums the bounds of `CoreDrift` and `CoreStateDrift` into `driftPq`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- A late window state reads its current and previous sets from the window's updates.

Take a state `y` that a run from the source reaches at an epoch `t` from `c + 2`.

A state `result` at `t - 1` on the run reads for its next epoch what `y` reads for `t`.

`y` also reads a set for its previous epoch. -/
theorem Run.sets_late {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source y : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, y⟩)
    (late : (getCurrentEpoch source).toNat + 2 ≤ (getCurrentEpoch y).toNat) :
    ∃ (result : BeaconState preset fork) (current previous : AttestingSet preset),
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, result⟩) ∧
      Nonempty (Run config checks ⟨fork, result⟩ ⟨fork, y⟩) ∧
      (getCurrentEpoch result).toNat + 1 = (getCurrentEpoch y).toNat ∧
      getAttestingSet result pq (getCurrentEpoch result + 1) = .ok current ∧
      getAttestingSet y pq (getCurrentEpoch y) = .ok current ∧
      getAttestingSet y pq (getPreviousEpoch y) = .ok previous := by
  obtain ⟨mid, slotRun, update, next, -, midEpoch, -, -, updated, updateEpoch,
    -, tailSets, resultEpoch, reached, ⟨rest⟩⟩ :=
    Run.update_of_epoch_lt pq run (E := (getCurrentEpoch y).toNat - 2) (by omega)
      (by dsimp only; omega)
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨previousEpoch, epoch, read, written, previousNat, epochNat, readOk, writtenOk, -, -⟩ :=
    processAttestingSetUpdate_removed lookahead edge (churn := 2 ^ 64)
      fun limit _ => Nat.le_of_lt limit.toNat_lt
  have updateNat : (getCurrentEpoch update).toNat = (getCurrentEpoch y).toNat - 2 := by
    rw [updateEpoch, midEpoch]
  have fits := (getCurrentEpoch y).toNat_lt
  have resultNext : getCurrentEpoch slotRun.result + 1 = epoch :=
    UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one, resultEpoch, epochNat, Nat.mod_eq_of_lt (by omega)]
      omega)
  have currentEq : getCurrentEpoch y = epoch :=
    UInt64.toNat_inj.mp (by omega)
  have previousEq : getPreviousEpoch y = previousEpoch :=
    UInt64.toNat_inj.mp (by rw [getPreviousEpoch_toNat]; omega)
  -- The run from the result keeps both reads: the update at `t - 1` writes `t + 1`.
  have kept (e : Epoch) (other : e.toNat % 3 ≠ ((getCurrentEpoch y).toNat + 1) % 3) :=
    Run.getAttestingSet_kept lookahead three rest pq pq
      (hi := (getCurrentEpoch y).toNat) (e := e)
      (fun _ low _ => by dsimp only at low; omega) le_rfl
  have keptCurrent := kept (getCurrentEpoch y) (by omega)
  have keptPrevious := kept (getPreviousEpoch y) (by rw [getPreviousEpoch_toNat]; omega)
  dsimp only at keptCurrent keptPrevious
  have unwritten := getAttestingSet_processAttestingSetUpdate_of_ne lookahead three edge
    (e := getPreviousEpoch y) (by rw [getPreviousEpoch_toNat]; omega)
  refine ⟨slotRun.result, written, read, reached, ⟨rest⟩, by omega, ?_, ?_, ?_⟩
  · rw [resultNext, tailSets, writtenOk]
  · rw [keptCurrent, tailSets, currentEq, writtenOk]
  · rw [keptPrevious, tailSets, unwritten, previousEq, readOk]

/-- A member of a core is a member of its attesting set. -/
theorem mem_members_of_core {set : AttestingSet preset} {v : ValidatorIndex}
    (member : v ∈ set.core.data.toList) : v ∈ set.members := by
  simpa [AttestingSet.members, List.mem_mergeSort] using
    (Or.inl member : v ∈ set.core.data.toList ∨ v ∈ set.orbit.data.toList)

/-- The removed part of the source's core at a window state.

Take a state `y` that a run from the source reaches at an epoch `t` by `high + 1`.

`y` reads a core for `t`.

The members of the source's cores of `c` and `c + 1` outside it weigh little at the source.

They weigh at most the window's loss budget.

Each also pays its fall cap. -/
theorem Run.coreRemoved_at {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source y : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, y⟩) {now next : AttestingSet preset}
    (nowOk : getAttestingSet source pq (getCurrentEpoch source) = .ok now)
    (nextOk : getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    {high opening churn : ℕ} {departed : ℕ → ℕ} {fallOf : ValidatorIndex → ℕ}
    (opened : (source.coreEntryBalance pq).toNat ≤ opening)
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed)
    (falls : RunKeyFallUpTo config checks source high fallOf)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    ∃ current : AttestingSet preset,
      getAttestingSet y pq (getCurrentEpoch y) = .ok current ∧
      stake (fun v => balanceAt source v.toNat)
          ((now.core.data.toList.toFinset.filter (· ∈ next.core.data.toList)).filter
            (· ∉ current.core.data.toList)) ≤
        opening + (high + 1 - (getCurrentEpoch source).toNat) * churn +
          2 * ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch source).toNat),
            departed ((getCurrentEpoch source).toNat + i) +
          ∑ v ∈ (now.core.data.toList.toFinset.filter (· ∈ next.core.data.toList)).filter
              (· ∉ current.core.data.toList), fallCap source fallOf v := by
  set K := now.core.data.toList.toFinset.filter (· ∈ next.core.data.toList) with hK
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  have fits := (getCurrentEpoch source).toNat_lt
  -- Before `c + 2` the state reads the source's own sets.
  have early (current : AttestingSet preset) (inside : ∀ v ∈ K, v ∈ current.core.data.toList)
      (ok : getAttestingSet y pq (getCurrentEpoch y) = .ok current) :
      ∃ current : AttestingSet preset,
        getAttestingSet y pq (getCurrentEpoch y) = .ok current ∧
        stake (fun v => balanceAt source v.toNat) (K.filter (· ∉ current.core.data.toList)) ≤
          opening + (high + 1 - (getCurrentEpoch source).toNat) * churn +
            2 * ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch source).toNat),
              departed ((getCurrentEpoch source).toNat + i) +
            ∑ v ∈ K.filter (· ∉ current.core.data.toList), fallCap source fallOf v := by
    have empty : K.filter (· ∉ current.core.data.toList) = ∅ :=
      Finset.filter_false_of_mem fun v member out => out (inside v member)
    refine ⟨current, ok, ?_⟩
    rw [empty]
    simp [stake]
  have kept (e : Epoch) (high' : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch source).toNat + 1)
      (other : ∀ E, (getCurrentEpoch source).toNat ≤ E → E + 1 ≤ (getCurrentEpoch y).toNat →
        e.toNat % 3 ≠ (E + 2) % 3) :=
    Run.getAttestingSet_kept lookahead three run pq pq (hi := (getCurrentEpoch y).toNat) (e := e)
      other le_rfl
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch source).toNat + 1) with
    atC | later
  · have eq : getCurrentEpoch y = getCurrentEpoch source := UInt64.toNat_inj.mp (by omega)
    have read := kept (getCurrentEpoch y) (by omega) (fun _ _ _ => by omega)
    dsimp only at read
    exact early now (fun v member => List.mem_toFinset.mp (Finset.mem_filter.mp member).1)
      (read.trans (by rw [eq, nowOk]))
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch source).toNat + 2) with
    atNext | late
  · have yFits := (getCurrentEpoch y).toNat_lt
    have sum : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    have eq : getCurrentEpoch y = getCurrentEpoch source + 1 :=
      UInt64.toNat_inj.mp (by omega)
    have read := kept (getCurrentEpoch y) (by omega) (fun _ _ _ => by omega)
    dsimp only at read
    exact early next (fun v member => (Finset.mem_filter.mp member).2)
      (read.trans (by rw [eq, nextOk]))
  -- From `c + 2` the state reads the core of a state at `t - 1`, which step 1 bounds.
  obtain ⟨result, current, -, ⟨reach⟩, ⟨-⟩, resultEpoch, resultOk, currentOk, -⟩ :=
    Run.sets_late lookahead three pq run late
  obtain ⟨state, same, bound⟩ := Run.coreRemoved_carry_le lookahead pq reach churns departs
    falls (K := K)
    (fun v member => mem_sourceCore pq nowOk (List.mem_toFinset.mp (Finset.mem_filter.mp member).1))
    (fun set ok v member => by
      rw [nextOk] at ok
      obtain rfl := Except.ok.inj ok
      exact (Finset.mem_filter.mp member).2)
    (by dsimp only; omega)
  cases same
  have step := bound current resultOk
  have count : (getCurrentEpoch result).toNat - (getCurrentEpoch source).toNat ≤
      high + 1 - (getCurrentEpoch source).toNat := by omega
  have churned := Nat.mul_le_mul_right churn count
  have summed : ∑ i ∈ Finset.range
      ((getCurrentEpoch result).toNat - (getCurrentEpoch source).toNat),
        departed ((getCurrentEpoch source).toNat + i) ≤
      ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch source).toNat),
        departed ((getCurrentEpoch source).toNat + i) :=
    Finset.sum_le_sum_of_subset fun i member =>
      Finset.mem_range.mpr ((Finset.mem_range.mp member).trans_le count)
  exact ⟨current, currentOk, by omega⟩

end EthLib.Consensus.Models.Network
