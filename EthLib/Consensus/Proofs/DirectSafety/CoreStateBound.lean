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

/-- An early window state reads its first sets from the source.

At `c` no update has run, so `y` reads the source's sets of `c` and `c - 1`. -/
theorem Run.sets_atSource {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source y : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, y⟩)
    (atSource : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat) :
    getAttestingSet y pq (getCurrentEpoch y) = getAttestingSet source pq (getCurrentEpoch source) ∧
      getAttestingSet y pq (getPreviousEpoch y) =
        getAttestingSet source pq (getPreviousEpoch source) := by
  have eq : getCurrentEpoch y = getCurrentEpoch source := UInt64.toNat_inj.mp atSource
  have previousEq : getPreviousEpoch y = getPreviousEpoch source := by
    unfold getPreviousEpoch
    rw [eq]
  have kept (e : Epoch) := Run.getAttestingSet_kept lookahead three run pq pq
    (hi := (getCurrentEpoch y).toNat) (e := e) (fun _ low high => by dsimp only at low; omega)
    le_rfl
  have current := kept (getCurrentEpoch y)
  have previous := kept (getPreviousEpoch y)
  dsimp only at current previous
  rw [current, previous, eq, previousEq]
  exact ⟨rfl, rfl⟩

/-- A window state at `c + 1` reads the source's sets of `c + 1` and `c`.

The only update before it, at `c`, writes `c + 2`. -/
theorem Run.sets_atNext {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source y : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, y⟩)
    (atNext : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + 1) :
    getAttestingSet y pq (getCurrentEpoch y) =
        getAttestingSet source pq (getCurrentEpoch source + 1) ∧
      getAttestingSet y pq (getPreviousEpoch y) =
        getAttestingSet source pq (getCurrentEpoch source) := by
  have fits := (getCurrentEpoch y).toNat_lt
  have previousNat := getPreviousEpoch_toNat y
  have sum : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  have eq : getCurrentEpoch y = getCurrentEpoch source + 1 := UInt64.toNat_inj.mp (by omega)
  have previousEq : getPreviousEpoch y = getCurrentEpoch source :=
    UInt64.toNat_inj.mp (by omega)
  have current := Run.getAttestingSet_kept lookahead three run pq pq
    (hi := (getCurrentEpoch y).toNat) (e := getCurrentEpoch y)
    (fun _ low high => by dsimp only at low; omega) le_rfl
  have previous := Run.getAttestingSet_kept lookahead three run pq pq
    (hi := (getCurrentEpoch y).toNat) (e := getPreviousEpoch y)
    (fun _ low high => by dsimp only at low; omega) le_rfl
  dsimp only at current previous
  rw [current, previous, eq, previousEq]
  exact ⟨rfl, rfl⟩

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
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch source).toNat + 1) with
    atC | later
  · exact early now (fun v member => List.mem_toFinset.mp (Finset.mem_filter.mp member).1)
      ((Run.sets_atSource lookahead three pq run (by omega)).1.trans nowOk)
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch source).toNat + 2) with
    atNext | late
  · exact early next (fun v member => (Finset.mem_filter.mp member).2)
      ((Run.sets_atNext lookahead three pq run (by omega)).1.trans nextOk)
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

/-- **The reference loss of a window state from PQ (r1015 §4c, step 2).**

Take a state `y` that a run from the source `x` reaches by `high + 1`.

The keys of `x` must be distinct, and its sets inside its registry.

`x` reads its cores of `c` and `c + 1`.

The loss is at most the core turnover at `c + 1`, the window's loss budget and the fall mass. -/
theorem Run.referenceLoss_le_pq {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, y⟩) (uniqueX : PubkeysDistinct x)
    (inRange : AttestingSetsInRange x) {now next : AttestingSet preset}
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (nextOk : getAttestingSet x pq (getCurrentEpoch x + 1) = .ok next)
    {high opening churn fall : ℕ} {departed : ℕ → ℕ} {fallOf : ValidatorIndex → ℕ}
    (opened : (x.coreEntryBalance pq).toNat ≤ opening)
    (churns : RunCoreChurnUpTo config checks x high churn)
    (departs : RunCoreDepartedUpTo config checks x high departed)
    (fallsIn : RunKeyFallUpTo config checks x high fallOf)
    (falls : RunKeyFallReachedUpTo config checks x high fallOf)
    (mass : KeyMassOn (· ∈ sourceCore x) fallOf fall)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    DirectSafety.referenceLoss ⟨fork, x⟩ ⟨fork, y⟩ ≤
      coreTurnoverNext x + opening + (high + 1 - (getCurrentEpoch x).toNat) * churn +
        2 * ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch x).toNat),
          departed ((getCurrentEpoch x).toNat + i) + fall := by
  classical
  obtain ⟨current, currentOk, removed⟩ := Run.coreRemoved_at lookahead three pq run nowOk nextOk
    opened churns departs fallsIn within
  obtain ⟨kept, distinct⟩ := validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
  have loss := DirectSafety.referenceLoss_le_core pq uniqueX (distinct uniqueX) kept nowOk
    currentOk fun i member => inRange pq _ now nowOk i (mem_members_of_core member)
  set N := now.core.data.toList.toFinset with hN
  set K := N.filter (· ∈ next.core.data.toList) with hK
  -- An index of `N` outside the current core left at `c + 1`, or later from `K`.
  have covered : N.filter (· ∉ current.core.data.toList) ⊆
      N.filter (· ∉ next.core.data.toList) ∪ K.filter (· ∉ current.core.data.toList) := by
    intro v member
    simp only [K, Finset.mem_union, Finset.mem_filter] at member ⊢
    tauto
  have split := (stake_mono (w := fun v : ValidatorIndex => balanceAt x v.toNat) covered).trans
    (stake_union_le _ _)
  have turnover : coreTurnoverNext x =
      stake (fun v => balanceAt x v.toNat) (N.filter (· ∉ next.core.data.toList)) := by
    simp only [coreTurnoverNext, pq, ↓reduceDIte, nowOk, nextOk, N]
  -- The falls of the kept and the removed indices are disjoint, inside the source's core.
  have kept' : ∑ v ∈ N.filter (· ∈ current.core.data.toList),
      (effectiveBalanceNat x v - effectiveBalanceNat y v) ≤
      ∑ v ∈ N.filter (· ∈ current.core.data.toList), fallOf v :=
    Finset.sum_le_sum fun v member => falls y ⟨run⟩ within v
      (mem_sourceCore pq nowOk (List.mem_toFinset.mp (Finset.mem_filter.mp member).1))
  have capped : ∑ v ∈ K.filter (· ∉ current.core.data.toList), fallCap x fallOf v ≤
      ∑ v ∈ K.filter (· ∉ current.core.data.toList), fallOf v :=
    Finset.sum_le_sum fun v _ => Nat.min_le_left _ _
  have disjoint : Disjoint (K.filter (· ∉ current.core.data.toList))
      (N.filter (· ∈ current.core.data.toList)) :=
    Finset.disjoint_left.mpr fun v one two =>
      (Finset.mem_filter.mp one).2 (Finset.mem_filter.mp two).2
  have total := mass (K.filter (· ∉ current.core.data.toList) ∪
      N.filter (· ∈ current.core.data.toList)) fun v member => by
    rcases Finset.mem_union.mp member with one | two
    · exact mem_sourceCore pq nowOk (List.mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp one).1).1)
    · exact mem_sourceCore pq nowOk (List.mem_toFinset.mp (Finset.mem_filter.mp two).1)
  rw [Finset.sum_union disjoint] at total
  rw [← turnover] at split
  dsimp only at loss
  omega

/-- From PQ, the source's previous core outside its current core, at its weights.

It is `y`'s boundary when `y` is at the source's epoch. -/
def coreBoundaryAt (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    match getAttestingSet source pq (getPreviousEpoch source),
      getAttestingSet source pq (getCurrentEpoch source) with
    | .ok previous, .ok now =>
      stake (fun v => balanceAt source v.toNat)
        {v ∈ previous.core.data.toList.toFinset | v ∉ now.core.data.toList}
    | _, _ => 0
  else 0

/-- From PQ, the source's core of `c + 1` outside its core of `c`, at its weights.

These entered at the update at `c - 1`, before the window. -/
def coreInTurnoverNext (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    match getAttestingSet source pq (getCurrentEpoch source),
      getAttestingSet source pq (getCurrentEpoch source + 1) with
    | .ok now, .ok next =>
      stake (fun v => balanceAt source v.toNat)
        {v ∈ next.core.data.toList.toFinset | v ∉ now.core.data.toList}
    | _, _ => 0
  else 0

/-- A set read at the source weighs at a later state at most its weight there plus rise caps. -/
theorem RunKeyRiseUpTo.stake_source_le {config : Config} {checks : SignatureChecks}
    {source y : BeaconState preset fork} {high : ℕ} {riseOf : ValidatorIndex → ℕ}
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, y⟩)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) {S : Finset ValidatorIndex}
    (cored : ∀ v ∈ S, CoreKeyAt y v) :
    stake (effectiveBalanceNat y) S ≤
      stake (fun v => balanceAt source v.toNat) S + ∑ v ∈ S, riseOf v := by
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  have raised := rises.stake_le ⟨⟨.nil⟩, by omega⟩ ⟨run⟩ within cored
  have weights : stake (effectiveBalanceNat source) S =
      stake (fun v => balanceAt source v.toNat) S := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

/-- **The boundary of a window state, every epoch (r1015 §4c, step 2).**

Take a state `y` that a run from the source reaches by `high + 1`.

The source reads its cores of `c - 1`, `c` and `c + 1`.

`y` reads cores for its epoch and the one before.

Its previous core outside its current one weighs at `y` at most the largest of three cases' bounds.

Each member also pays its rise cap. -/
theorem Run.boundarySet_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, y⟩) {before now next : AttestingSet preset}
    (beforeOk : getAttestingSet x pq (getPreviousEpoch x) = .ok before)
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (nextOk : getAttestingSet x pq (getCurrentEpoch x + 1) = .ok next)
    {high opening churn dmax : ℕ} {departed : ℕ → ℕ} {riseOf : ValidatorIndex → ℕ}
    (openings : RunCoreOpeningUpTo config checks x high opening)
    (churns : RunCoreChurnUpTo config checks x high churn)
    (departs : RunCoreDepartedUpTo config checks x high departed)
    (bounded : ∀ e, (getCurrentEpoch x).toNat ≤ e → e ≤ high → departed e ≤ dmax)
    (rises : RunKeyRiseUpTo config checks x high riseOf)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    ∃ current previous : AttestingSet preset,
      getAttestingSet y pq (getCurrentEpoch y) = .ok current ∧
      getAttestingSet y pq (getPreviousEpoch y) = .ok previous ∧
      stake (effectiveBalanceNat y)
          (previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList)) ≤
        max (max (coreTurnoverNext x) (coreBoundaryAt x)) (opening + churn + 2 * dmax) +
          ∑ v ∈ previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList),
            riseOf v := by
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  have fits := (getCurrentEpoch y).toNat_lt
  have previousNat := getPreviousEpoch_toNat y
  have previousNatX := getPreviousEpoch_toNat x
  -- A set that `x` reads and `y` reads as its previous core costs its weight at `x` plus rise.
  have early (previous current : AttestingSet preset)
      (currentOk : getAttestingSet y pq (getCurrentEpoch y) = .ok current)
      (previousOk : getAttestingSet y pq (getPreviousEpoch y) = .ok previous)
      (atX : stake (fun v => balanceAt x v.toNat)
          (previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList)) ≤
        max (coreTurnoverNext x) (coreBoundaryAt x)) :
      ∃ current previous : AttestingSet preset,
        getAttestingSet y pq (getCurrentEpoch y) = .ok current ∧
        getAttestingSet y pq (getPreviousEpoch y) = .ok previous ∧
        stake (effectiveBalanceNat y)
            (previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList)) ≤
          max (max (coreTurnoverNext x) (coreBoundaryAt x)) (opening + churn + 2 * dmax) +
            ∑ v ∈ previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList),
              riseOf v := by
    refine ⟨current, previous, currentOk, previousOk, ?_⟩
    have raised := rises.stake_source_le run within
      (S := previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList))
      fun v member => by
        simp only [CoreKeyAt, pq, ↓reduceDIte]
        exact .inr ⟨previous, previousOk, List.mem_toFinset.mp (Finset.mem_filter.mp member).1⟩
    have := le_max_left (max (coreTurnoverNext x) (coreBoundaryAt x)) (opening + churn + 2 * dmax)
    omega
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch x).toNat + 1) with atC | later
  · -- At `c`, `y` reads the source's sets of `c - 1` and `c`.
    obtain ⟨readCurrent, readPrevious⟩ := Run.sets_atSource lookahead three pq run (by omega)
    refine early before now (readCurrent.trans nowOk) (readPrevious.trans beforeOk) ?_
    have atX : coreBoundaryAt x = stake (fun v => balanceAt x v.toNat)
        (before.core.data.toList.toFinset.filter (· ∉ now.core.data.toList)) := by
      simp only [coreBoundaryAt, pq, ↓reduceDIte, beforeOk, nowOk]
    have := le_max_right (coreTurnoverNext x) (coreBoundaryAt x)
    omega
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch x).toNat + 2) with
    atNext | late
  · -- At `c + 1`, `y` reads the source's sets of `c` and `c + 1`.
    obtain ⟨readCurrent, readPrevious⟩ := Run.sets_atNext lookahead three pq run (by omega)
    refine early now next (readCurrent.trans nextOk) (readPrevious.trans nowOk) ?_
    have atX : coreTurnoverNext x = stake (fun v => balanceAt x v.toNat)
        (now.core.data.toList.toFinset.filter (· ∉ next.core.data.toList)) := by
      simp only [coreTurnoverNext, pq, ↓reduceDIte, nowOk, nextOk]
    have := le_max_left (coreTurnoverNext x) (coreBoundaryAt x)
    omega
  -- From `c + 2` the update at `t - 2` removed them.
  obtain ⟨-, current, previous, -, -, -, -, currentOk, previousOk⟩ :=
    Run.sets_late lookahead three pq run late
  refine ⟨current, previous, currentOk, previousOk, ?_⟩
  have bound := Run.boundary_le lookahead three pq run openings churns departs rises late within
    currentOk previousOk
  have := bounded ((getCurrentEpoch y).toNat - 2) (by omega) (by omega)
  have := le_max_right (max (coreTurnoverNext x) (coreBoundaryAt x)) (opening + churn + 2 * dmax)
  omega

/-- The entrants of a window state, every epoch.

Take a state `y` that a run from the source reaches by `high + 1`.

`y` reads a core for its epoch.

Its members outside the source's cores of `c` and `c + 1` entered in the window.

Their weights fit the window's entry budget.

At `y` each weighs at most its weight plus its rise cap. -/
theorem Run.coreEntered_at {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, y⟩) {now next : AttestingSet preset}
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (nextOk : getAttestingSet x pq (getCurrentEpoch x + 1) = .ok next)
    {high opening churn : ℕ} {departed : ℕ → ℕ} {riseOf : ValidatorIndex → ℕ}
    (opened : (x.coreEntryBalance pq).toNat ≤ opening)
    (churns : RunCoreChurnUpTo config checks x high churn)
    (departs : RunCoreDepartedUpTo config checks x high departed)
    (rises : RunKeyRiseUpTo config checks x high riseOf)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    ∃ (current : AttestingSet preset) (ω : ValidatorIndex → ℕ),
      getAttestingSet y pq (getCurrentEpoch y) = .ok current ∧
      ∑ v ∈ current.core.data.toList.toFinset.filter
          (fun v => v ∉ next.core.data.toList ∧ v ∉ now.core.data.toList), ω v ≤
        opening + (high + 1 - (getCurrentEpoch x).toNat) * churn +
          ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch x).toNat),
            departed ((getCurrentEpoch x).toNat + i) ∧
      ∀ v ∈ current.core.data.toList, v ∉ next.core.data.toList →
        effectiveBalanceNat y v ≤ ω v + riseOf v := by
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  have fits := (getCurrentEpoch y).toNat_lt
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch x).toNat + 1) with atC | later
  · -- At `c` the core is the source's, so no member is new.
    refine ⟨now, effectiveBalanceNat y,
      (Run.sets_atSource lookahead three pq run (by omega)).1.trans nowOk, ?_,
      fun v _ _ => by omega⟩
    have empty : now.core.data.toList.toFinset.filter
        (fun v => v ∉ next.core.data.toList ∧ v ∉ now.core.data.toList) = ∅ :=
      Finset.filter_false_of_mem fun v member out => out.2 (List.mem_toFinset.mp member)
    rw [empty]
    simp
  rcases Nat.lt_or_ge (getCurrentEpoch y).toNat ((getCurrentEpoch x).toNat + 2) with
    atNext | late
  · -- At `c + 1` the core is the source's of `c + 1`.
    refine ⟨next, effectiveBalanceNat y,
      (Run.sets_atNext lookahead three pq run (by omega)).1.trans nextOk, ?_,
      fun v member out => absurd member out⟩
    have empty : next.core.data.toList.toFinset.filter
        (fun v => v ∉ next.core.data.toList ∧ v ∉ now.core.data.toList) = ∅ :=
      Finset.filter_false_of_mem fun v member out => out.1 (List.mem_toFinset.mp member)
    rw [empty]
    simp
  -- From `c + 2` the entrant sum of a state at `t - 1` bounds them.
  obtain ⟨result, current, -, ⟨reach⟩, ⟨rest⟩, resultEpoch, resultOk, currentOk, -⟩ :=
    Run.sets_late lookahead three pq run late
  obtain ⟨state, same, ω, bound, risen⟩ := Run.coreEntered_carry_le lookahead pq reach churns
    departs rises (B := next.core.data.toList.toFinset)
    (fun set ok v member => by
      rw [nextOk] at ok
      obtain rfl := Except.ok.inj ok
      exact List.mem_toFinset.mpr member)
    (by dsimp only; omega)
  cases same
  have step := bound current resultOk
  refine ⟨current, ω, currentOk, ?_, fun v member out =>
    risen y ⟨rest⟩ within current resultOk v member (fun inside => out
      (List.mem_toFinset.mp inside)) ?_⟩
  · have sub : ∑ v ∈ current.core.data.toList.toFinset.filter
        (fun v => v ∉ next.core.data.toList ∧ v ∉ now.core.data.toList), ω v ≤
        ∑ v ∈ current.core.data.toList.toFinset.filter (· ∉ next.core.data.toList.toFinset),
          ω v :=
      Finset.sum_le_sum_of_subset fun v member => by
        simp only [Finset.mem_filter, List.mem_toFinset] at member ⊢
        exact ⟨member.1, member.2.1⟩
    have count : (getCurrentEpoch result).toNat - (getCurrentEpoch x).toNat ≤
        high + 1 - (getCurrentEpoch x).toNat := by omega
    have churned := Nat.mul_le_mul_right churn count
    have summed : ∑ i ∈ Finset.range ((getCurrentEpoch result).toNat - (getCurrentEpoch x).toNat),
          departed ((getCurrentEpoch x).toNat + i) ≤
        ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch x).toNat),
          departed ((getCurrentEpoch x).toNat + i) :=
      Finset.sum_le_sum_of_subset fun i member =>
        Finset.mem_range.mpr ((Finset.mem_range.mp member).trans_le count)
    omega
  · simp only [CoreKeyAt, pq, ↓reduceDIte]
    exact .inl ⟨current, currentOk, member⟩

/-- A member of a core that a state reads for its epoch or the one before is one of its core keys.
-/
theorem coreKeyAt_of_mem (pq : .pq ≤ fork) {y : BeaconState preset fork}
    {current previous : AttestingSet preset}
    (currentOk : getAttestingSet y pq (getCurrentEpoch y) = .ok current)
    (previousOk : getAttestingSet y pq (getPreviousEpoch y) = .ok previous) {v : ValidatorIndex}
    (member : v ∈ current.core.data.toList ++ previous.core.data.toList) : CoreKeyAt y v := by
  simp only [CoreKeyAt, pq, ↓reduceDIte]
  rcases List.mem_append.mp member with inCurrent | inPrevious
  · exact .inl ⟨current, currentOk, inCurrent⟩
  · exact .inr ⟨previous, previousOk, inPrevious⟩

/-- **The reference gain of a window state from PQ (r1015 §4c, step 2).**

Take a state `y` that a run from the source `x` reaches by `high + 1`.

The keys of `x` must be distinct, and its sets inside its registry.

`x` reads its cores of `c - 1`, `c` and `c + 1`.

The gain is at most the in-turnover at `c + 1`, the window's entry budget and the boundary bound.

It also charges the rise mass twice. -/
theorem Run.referenceGain_le_pq {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, y⟩) (uniqueX : PubkeysDistinct x)
    (inRange : AttestingSetsInRange x) {before now next : AttestingSet preset}
    (beforeOk : getAttestingSet x pq (getPreviousEpoch x) = .ok before)
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (nextOk : getAttestingSet x pq (getCurrentEpoch x + 1) = .ok next)
    {high opening churn dmax rise : ℕ} {departed : ℕ → ℕ} {riseOf : ValidatorIndex → ℕ}
    (opened : (x.coreEntryBalance pq).toNat ≤ opening)
    (openings : RunCoreOpeningUpTo config checks x high opening)
    (churns : RunCoreChurnUpTo config checks x high churn)
    (departs : RunCoreDepartedUpTo config checks x high departed)
    (bounded : ∀ e, (getCurrentEpoch x).toNat ≤ e → e ≤ high → departed e ≤ dmax)
    (rises : RunKeyRiseUpTo config checks x high riseOf)
    (mass : KeyMassOn (fun v => ∃ y', ReachedUpTo config checks x y' high ∧ CoreKeyAt y' v)
      riseOf rise)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    DirectSafety.referenceGain ⟨fork, x⟩ ⟨fork, y⟩ ≤
      coreInTurnoverNext x + opening + (high + 1 - (getCurrentEpoch x).toNat) * churn +
        ∑ i ∈ Finset.range (high + 1 - (getCurrentEpoch x).toNat),
          departed ((getCurrentEpoch x).toNat + i) +
        max (max (coreTurnoverNext x) (coreBoundaryAt x)) (opening + churn + 2 * dmax) +
          2 * rise := by
  classical
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  obtain ⟨current, ω, currentOk, entered, risen⟩ := Run.coreEntered_at lookahead three pq run
    nowOk nextOk opened churns departs rises within
  obtain ⟨current', previous, currentOk', previousOk, boundary⟩ := Run.boundarySet_le lookahead
    three pq run beforeOk nowOk nextOk openings churns departs bounded rises within
  rw [currentOk] at currentOk'
  obtain rfl := Except.ok.inj currentOk'
  obtain ⟨kept, distinct⟩ := validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
  have rangeY := run.attestingSetsInRange inRange
  have gain := DirectSafety.referenceGain_le_core pq uniqueX (distinct uniqueX) kept
    run.slashedPersistence nowOk currentOk previousOk
    (fun i member => inRange pq _ now nowOk i (mem_members_of_core member))
    (fun i member => by
      rcases List.mem_append.mp member with one | two
      · exact rangeY pq _ current currentOk i (mem_members_of_core one)
      · exact rangeY pq _ previous previousOk i (mem_members_of_core two))
  dsimp only at gain
  have reached (v : ValidatorIndex) (member : v ∈ current.core.data.toList ++
      previous.core.data.toList) : ∃ y', ReachedUpTo config checks x y' high ∧ CoreKeyAt y' v :=
    ⟨y, ⟨⟨run⟩, within⟩, coreKeyAt_of_mem pq currentOk previousOk member⟩
  set Y := (current.core.data.toList ++ previous.core.data.toList).toFinset with hY
  set Q := current.core.data.toList.toFinset.filter
    (fun v => v ∉ next.core.data.toList ∧ v ∉ now.core.data.toList) with hQ
  set T := current.core.data.toList.toFinset.filter
    (fun v => v ∈ next.core.data.toList ∧ v ∉ now.core.data.toList) with hT
  set P := previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList) with hP
  set S := Y.filter (· ∈ now.core.data.toList) with hS
  -- The new members of `y`'s recent cores are entrants, in-turnover or boundary.
  have covered : Y.filter (· ∉ now.core.data.toList) ⊆ Q ∪ T ∪ P := by
    intro v member
    simp only [Y, Q, T, P, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
      List.mem_append] at member ⊢
    tauto
  have split := (stake_mono (w := effectiveBalanceNat y) covered).trans
    ((stake_union_le _ _).trans (Nat.add_le_add_right (stake_union_le Q T) _))
  have entrants : stake (effectiveBalanceNat y) Q ≤ ∑ v ∈ Q, ω v + ∑ v ∈ Q, riseOf v := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v member => by
      simp only [Q, Finset.mem_filter, List.mem_toFinset] at member
      exact risen v member.1 member.2.1
  have inTurnover : stake (effectiveBalanceNat y) T ≤ coreInTurnoverNext x + ∑ v ∈ T, riseOf v := by
    have raised := rises.stake_source_le run within (S := T) fun v member => by
      simp only [T, Finset.mem_filter, List.mem_toFinset] at member
      exact coreKeyAt_of_mem pq currentOk previousOk (List.mem_append_left _ member.1)
    have atX : coreInTurnoverNext x = stake (fun v => balanceAt x v.toNat)
        {v ∈ next.core.data.toList.toFinset | v ∉ now.core.data.toList} := by
      simp only [coreInTurnoverNext, pq, ↓reduceDIte, nowOk, nextOk]
    have sub : stake (fun v => balanceAt x v.toNat) T ≤ coreInTurnoverNext x := by
      rw [atX]
      exact stake_mono fun v member => by
        simp only [T, Finset.mem_filter, List.mem_toFinset] at member ⊢
        exact member.2
    omega
  have keptRise : ∑ v ∈ S, (effectiveBalanceNat y v - effectiveBalanceNat x v) ≤
      ∑ v ∈ S, riseOf v :=
    Finset.sum_le_sum fun v member => rises.1 x y ⟨⟨.nil⟩, by omega⟩ ⟨run⟩ within v
      (coreKeyAt_of_mem pq currentOk previousOk
        (List.mem_toFinset.mp (Finset.mem_filter.mp member).1))
  -- The entrants, the in-turnover and the kept keys are disjoint core keys of `y`.
  have disjointQT : Disjoint Q T := Finset.disjoint_left.mpr fun v one two =>
    (Finset.mem_filter.mp one).2.1 (Finset.mem_filter.mp two).2.1
  have disjointS : Disjoint (Q ∪ T) S := Finset.disjoint_left.mpr fun v one two => by
    have inNow := (Finset.mem_filter.mp two).2
    rcases Finset.mem_union.mp one with q | t
    · exact (Finset.mem_filter.mp q).2.2 inNow
    · exact (Finset.mem_filter.mp t).2.2 inNow
  have first := mass (Q ∪ T ∪ S) fun v member => by
    apply reached
    simp only [Q, T, S, Y, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
      List.mem_append] at member ⊢
    tauto
  rw [Finset.sum_union disjointS, Finset.sum_union disjointQT] at first
  have second := mass P fun v member => by
    apply reached
    simp only [P, Finset.mem_filter, List.mem_toFinset] at member
    exact List.mem_append_right _ member.1
  have qSub : ∑ v ∈ Q, ω v ≤ ∑ v ∈ current.core.data.toList.toFinset.filter
      (fun v => v ∉ next.core.data.toList ∧ v ∉ now.core.data.toList), ω v := le_rfl
  omega

/-- **The PQ drift budget of a window (r1015 §4c, form #14/7603357187).**

It reads the source `x` at epoch `c` and the window's reserves up to `high`.

With `E = high + 1 - c` and `D` the departed shares of the window's `E` epochs:
- the loss is the core turnover at `c + 1`, the opening, `E` churns, twice `D` and the fall;
- the gain is the in-turnover at `c + 1`, the opening, `E` churns, `D` and `B`, with two rises;
- the boundary is `B` and the rise.

The boundary bound `B` is the largest of three cases: the turnover, `x`'s boundary, one update.

The drift weighs loss, gain and boundary two, one and two. -/
def driftPq (x : BeaconState preset fork) (high opening churn dmax fall rise : ℕ)
    (departed : ℕ → ℕ) : ℕ :=
  let E := high + 1 - (getCurrentEpoch x).toNat
  let D := ∑ i ∈ Finset.range E, departed ((getCurrentEpoch x).toNat + i)
  let B := max (max (coreTurnoverNext x) (coreBoundaryAt x)) (opening + churn + 2 * dmax)
  2 * (coreTurnoverNext x + opening + E * churn + 2 * D + fall) +
    (coreInTurnoverNext x + opening + E * churn + D + B + 2 * rise) + 2 * (B + rise)

/-- **The drift of a window state from PQ is at most `driftPq` (r1015 §4c, step 2).**

Take a state `y` that a run from `x` reaches by `high + 1`, from PQ.

The seed lookahead is one epoch, and the ring holds three sets.

The keys of `x` are distinct, and its sets lie in its registry.

`x` reads its cores of `c - 1`, `c` and `c + 1`.

The reserves bound the openings, churns, departed shares, falls and rises of the window.

The falls and rises are caps per key with masses `fall` and `rise`. -/
theorem Run.stateDrift_le_driftPq {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, y⟩) (uniqueX : PubkeysDistinct x)
    (inRange : AttestingSetsInRange x) {before now next : AttestingSet preset}
    (beforeOk : getAttestingSet x pq (getPreviousEpoch x) = .ok before)
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (nextOk : getAttestingSet x pq (getCurrentEpoch x + 1) = .ok next)
    {high opening churn dmax fall rise : ℕ} {departed : ℕ → ℕ}
    {fallOf riseOf : ValidatorIndex → ℕ}
    (opened : (x.coreEntryBalance pq).toNat ≤ opening)
    (openings : RunCoreOpeningUpTo config checks x high opening)
    (churns : RunCoreChurnUpTo config checks x high churn)
    (departs : RunCoreDepartedUpTo config checks x high departed)
    (bounded : ∀ e, (getCurrentEpoch x).toNat ≤ e → e ≤ high → departed e ≤ dmax)
    (fallsIn : RunKeyFallUpTo config checks x high fallOf)
    (falls : RunKeyFallReachedUpTo config checks x high fallOf)
    (fallMass : KeyMassOn (· ∈ sourceCore x) fallOf fall)
    (rises : RunKeyRiseUpTo config checks x high riseOf)
    (riseMass : KeyMassOn (fun v => ∃ y', ReachedUpTo config checks x y' high ∧ CoreKeyAt y' v)
      riseOf rise)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    DirectSafety.stateDrift ⟨fork, x⟩ ⟨fork, y⟩ ≤
      driftPq x high opening churn dmax fall rise departed := by
  have loss := Run.referenceLoss_le_pq lookahead three pq run uniqueX inRange nowOk nextOk opened
    churns departs fallsIn falls fallMass within
  have gain := Run.referenceGain_le_pq lookahead three pq run uniqueX inRange beforeOk nowOk
    nextOk opened openings churns departs bounded rises riseMass within
  obtain ⟨current, previous, currentOk, previousOk, boundary⟩ := Run.boundarySet_le lookahead
    three pq run beforeOk nowOk nextOk openings churns departs bounded rises within
  obtain ⟨-, distinct⟩ := validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
  have rangeY := run.attestingSetsInRange inRange
  have stakeY := DirectSafety.boundaryStake_le_core pq (distinct uniqueX) currentOk previousOk
    fun i member => rangeY pq _ previous previousOk i (mem_members_of_core member)
  have boundaryRise := riseMass
    (previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList))
    fun v member => ⟨y, ⟨⟨run⟩, within⟩, coreKeyAt_of_mem pq currentOk previousOk
      (List.mem_append_right _ (List.mem_toFinset.mp (Finset.mem_filter.mp member).1))⟩
  unfold DirectSafety.stateDrift driftPq
  dsimp only at stakeY ⊢
  omega

end EthLib.Consensus.Models.Network
