module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the core turnover of a window up to a horizon

From PQ the direct-safety drift reads the core (r1015 §4c).

`CoreWindow` bounds what the updates of a near window remove from the source's voters.

This file reads the same run reserves up to any horizon.

Each update spends the entry budget it opens with, so the budget left at its end opens the next.

So one update's bound keeps both budgets, and their sum over a window telescopes.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- An update input that a run from the source reaches by the epoch `high`.

`UpdateInputWithin` is the near window, `high = epoch source + 2`. -/
def UpdateInputUpTo (config : Config) (checks : SignatureChecks)
    (source update : BeaconState preset fork) (high : ℕ) : Prop :=
  ∃ (state : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks state) (next : _),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ high ∧
    processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
    EpochStage.action config checks .attestingSetUpdate update = .ok next

/-- An assumption on the runs from a source: each update by `high` has at most `churn` churn. -/
def RunCoreChurnUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high churn : ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    ∀ limit, getCoreEntryChurnLimit config update = .ok limit → limit.toNat ≤ churn

/-- An assumption on the runs from a source: core stake leaving the candidates at each update.

At an update by `high` it is at most the update's `departed` share.

The share is a function of the update's epoch, so the window sums it. -/
def RunCoreDepartedUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (departed : ℕ → ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    ∀ (pq : .pq ≤ fork) (previous : AttestingSet preset),
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous →
      stake (effectiveBalanceNat update)
          (previous.core.data.toList.toFinset.filter
            (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤
        departed (getCurrentEpoch update).toNat

/-- An assumption on the runs from a source: its window voters lose at most `fall` by each update.

It reads the update inputs up to `high`. -/
def RunUpdateFallUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high fall : ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    balanceDrift source update (windowVoters source) ≤ fall

/-- One update up to the horizon removes at most what its budget allows, at its own weights.

The bound keeps the entry budget it opens with and the one it leaves.

Its share is that opening, its churn and twice its departed stake. -/
private theorem UpdateInputUpTo.removed_carry_update_le {config : Config}
    {checks : SignatureChecks} (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    {churn : ℕ} {departed : ℕ → ℕ}
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed) :
    ∃ (after : BeaconState preset fork) (previous written : AttestingSet preset),
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      getAttestingSet after pq (getCurrentEpoch update + 2) = .ok written ∧
      (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
      ∀ S : Finset ValidatorIndex, (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (effectiveBalanceNat update) (S.filter (· ∉ written.core.data.toList)) +
            (after.coreEntryBalance pq).toNat ≤
          (update.coreEntryBalance pq).toNat + churn +
            2 * departed (getCurrentEpoch update).toNat := by
  have kept := input
  obtain ⟨-, -, next, -, -, -, -, actionOk⟩ := kept
  have edge := EpochStage.action_cases.mp actionOk
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨previousEpoch, epoch, previous, written, previousNat, epochNat, previousOk, writtenOk,
    -, removed⟩ := processAttestingSetUpdate_removed lookahead edge (churns update input)
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  -- The epochs it reads and writes are the current one plus one and plus two.
  have previousEq : previousEpoch = getCurrentEpoch update + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, previousNat, Nat.mod_eq_of_lt (by omega)]
  have epochEq : epoch = getCurrentEpoch update + 2 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, epochNat, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  subst previousEq epochEq
  refine ⟨next, previous, written, actionOk, previousOk, writtenOk, fits,
    fun S inside => ?_⟩
  have bound := removed S inside
  have gone := departs update input pq previous previousOk
  -- The voters of `S` that left the candidates are departed core stake.
  have leftLe : stake (effectiveBalanceNat update)
      (S.filter (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤
      stake (effectiveBalanceNat update) (previous.core.data.toList.toFinset.filter
        (leftCandidates update (getCurrentEpoch update + 2) · = true)) :=
    Finset.sum_le_sum_of_subset fun v member => by
      obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (inside v inS), gone⟩
  omega

/-- One update up to the horizon removes from the source's voters at most what its budget allows.

The bound keeps the entry budget it opens with and the one it leaves.

Its share is that opening, its churn, twice its departed stake and the fall. -/
theorem UpdateInputUpTo.removed_carry_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    {churn fall : ℕ} {departed : ℕ → ℕ}
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed)
    (falls : RunUpdateFallUpTo config checks source high fall) :
    ∃ (after : BeaconState preset fork) (previous written : AttestingSet preset),
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      getAttestingSet after pq (getCurrentEpoch update + 2) = .ok written ∧
      (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
      ∀ S : Finset ValidatorIndex, S ⊆ windowVoters source →
        (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) +
            (after.coreEntryBalance pq).toNat ≤
          (update.coreEntryBalance pq).toNat + churn +
            2 * departed (getCurrentEpoch update).toNat + fall := by
  obtain ⟨after, previous, written, actionOk, previousOk, writtenOk, fits, removed⟩ :=
    input.removed_carry_update_le lookahead pq churns departs
  refine ⟨after, previous, written, actionOk, previousOk, writtenOk, fits,
    fun S voters inside => ?_⟩
  have bound := removed S inside
  have carried := stake_le_add_drift source update (S.filter (· ∉ written.core.data.toList))
  have dropped := (balanceDrift_mono source update
    ((Finset.filter_subset (· ∉ written.core.data.toList) S).trans voters)).trans
      (falls update input)
  have weights : stake (effectiveBalanceNat source) (S.filter (· ∉ written.core.data.toList)) =
      stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

/-! ## The loss side of a window

A per-update total of falls sums once per update over a window.

The removals of different updates are disjoint, so a cap per key sums once. -/

/-- From PQ, the source's core of its current epoch, the FFG voters it reads.

It is empty before PQ, or when the source cannot read that set. -/
def sourceCore (source : BeaconState preset fork) : Finset ValidatorIndex :=
  if pq : .pq ≤ fork then
    match getAttestingSet source pq (getCurrentEpoch source) with
    | .ok set => set.core.data.toList.toFinset
    | .error _ => ∅
  else ∅

/-- A member of a core that the source reads for its current epoch is in `sourceCore`. -/
theorem mem_sourceCore (pq : .pq ≤ fork) {source : BeaconState preset fork}
    {set : AttestingSet preset}
    (held : getAttestingSet source pq (getCurrentEpoch source) = .ok set)
    {v : ValidatorIndex} (member : v ∈ set.core.data.toList) : v ∈ sourceCore source := by
  simp [sourceCore, pq, held, member]

/-- An assumption on the runs from a source: each source core member falls by at most `fallOf`.

It reads every update input up to `high`, against the source's effective balance.

Only the core of `c` counts, so a mass on `fallOf` charges no other voter.

Step 1 reads only these inputs; `RunKeyFallReachedUpTo` adds the reached states for step 2. -/
def RunKeyFallUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (fallOf : ValidatorIndex → ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    ∀ v ∈ sourceCore source,
      effectiveBalanceNat source v - effectiveBalanceNat update v ≤ fallOf v

/-- An assumption on the runs from a source: each source core member falls by at most `fallOf`.

It reads every state reached by `high + 1`, against the source's effective balance.

The reference loss of step 2 charges the fall at such a state. -/
def RunKeyFallReachedUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (fallOf : ValidatorIndex → ℕ) : Prop :=
  ∀ later, Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, later⟩) →
    (getCurrentEpoch later).toNat ≤ high + 1 →
    ∀ v ∈ sourceCore source,
      effectiveBalanceNat source v - effectiveBalanceNat later v ≤ fallOf v

/-- The part of a voter's fall cap that its stake at the source can pay. -/
def fallCap (source : BeaconState preset fork) (fallOf : ValidatorIndex → ℕ)
    (v : ValidatorIndex) : ℕ :=
  min (fallOf v) (balanceAt source v.toNat)

/-- Source core members weigh at the source at most their weight at an update plus their caps.
-/
theorem RunKeyFallUpTo.stake_le {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork} {high : ℕ} {fallOf : ValidatorIndex → ℕ}
    (falls : RunKeyFallUpTo config checks source high fallOf)
    (input : UpdateInputUpTo config checks source update high)
    {S : Finset ValidatorIndex} (voters : S ⊆ sourceCore source) :
    stake (fun v => balanceAt source v.toNat) S ≤
      stake (effectiveBalanceNat update) S + ∑ v ∈ S, fallCap source fallOf v := by
  unfold stake fallCap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have cap := falls update input v (voters member)
  rw [← effectiveBalanceNat_eq_balanceAt]
  omega

/-- One update up to the horizon, as `removed_carry_le`, with the fall capped per key.

The removed voters pay their own caps, up to their stake at the source. -/
theorem UpdateInputUpTo.removed_carry_keys_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    {churn : ℕ} {departed : ℕ → ℕ} {fallOf : ValidatorIndex → ℕ}
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed)
    (falls : RunKeyFallUpTo config checks source high fallOf) :
    ∃ (after : BeaconState preset fork) (previous written : AttestingSet preset),
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      getAttestingSet after pq (getCurrentEpoch update + 2) = .ok written ∧
      (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
      ∀ S : Finset ValidatorIndex, S ⊆ sourceCore source →
        (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) +
            (after.coreEntryBalance pq).toNat ≤
          (update.coreEntryBalance pq).toNat + churn +
            2 * departed (getCurrentEpoch update).toNat +
            ∑ v ∈ S.filter (· ∉ written.core.data.toList), fallCap source fallOf v := by
  obtain ⟨after, previous, written, actionOk, previousOk, writtenOk, fits, removed⟩ :=
    input.removed_carry_update_le lookahead pq churns departs
  refine ⟨after, previous, written, actionOk, previousOk, writtenOk, fits,
    fun S voters inside => ?_⟩
  have bound := removed S inside
  have carried := falls.stake_le input
    ((Finset.filter_subset (· ∉ written.core.data.toList) S).trans voters)
  omega

/-- From PQ a step keeps the sets and the core entry budget, or runs its epoch's update.

In the second case the step is the slot into the next epoch, and it ends at the slot's result.

The update input holds the sets and the budget of the state before the step.

The state after the step holds the sets and the budget that the update leaves. -/
theorem Step.coreUpdate_cases {config : Config} {checks : SignatureChecks} (pq : .pq ≤ fork)
    {m : BeaconState preset fork} {last : ForkedBeaconState preset}
    (step : Step config checks ⟨fork, m⟩ last) :
    ∃ n : BeaconState preset fork, last = ⟨fork, n⟩ ∧
      ((getCurrentEpoch n = getCurrentEpoch m ∧
          (∀ e, getAttestingSet n pq e = getAttestingSet m pq e) ∧
          n.coreEntryBalance = m.coreEntryBalance) ∨
        ∃ (slotRun : AdvanceSlotRun config checks m) (update next : BeaconState preset fork),
          processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
          EpochTrace (EpochStage.action config checks)
            (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
          EpochStage.action config checks .attestingSetUpdate update = .ok next ∧
          getCurrentEpoch update = getCurrentEpoch m ∧
          (∀ e, getAttestingSet update pq e = getAttestingSet m pq e) ∧
          update.coreEntryBalance = m.coreEntryBalance ∧
          (∀ e, getAttestingSet n pq e = getAttestingSet next pq e) ∧
          n.coreEntryBalance = next.coreEntryBalance ∧
          (getCurrentEpoch n).toNat = (getCurrentEpoch m).toNat + 1 ∧ n = slotRun.result) := by
  obtain ⟨f, n⟩ := last
  have forkEq : f = fork := Run.fork_eq_of_pq (Run.nil.snoc step) pq
  subst f
  refine ⟨n, rfl, ?_⟩
  cases step with
  | block engine signed due computed =>
    -- A block keeps the slot, every set read and the budget.
    obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
    have nEq : n = blockRun.processed := same
    subst nEq
    have frame := frame_processBlock blockRun.processedOk
    have sets : SetsKept m blockRun.processed := setsKept_processBlock blockRun.processedOk
    refine .inl ⟨?_, fun e => sets.getAttestingSet_eq pq e,
      processBlock_coreEntryBalance blockRun.processedOk⟩
    simp only [getCurrentEpoch, frame.slot]
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    cases processUpgrades_eq_of_pq (forked := ⟨_, advanced⟩) pq upgraded
    obtain ⟨slotRun, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
    have cachedSlot : slotRun.cached.slot = m.slot := by rw [cachedEq]
    have cached : SetsKept m slotRun.cached := by rw [cachedEq]; exact .of_eq
    have cachedBudget : slotRun.cached.coreEntryBalance = m.coreEntryBalance := by
      rw [cachedEq]
    have nextSlot := slotRun.next_toNat
    have resultEpoch := getCurrentEpoch_toNat slotRun.result
    have midEpoch := getCurrentEpoch_toNat m
    have resultSlot : slotRun.result.slot = slotRun.next := rfl
    have resultSets : SetsKept slotRun.epoched slotRun.result := .of_eq
    rw [resultSlot, nextSlot, Nat.succ_div] at resultEpoch
    obtain ⟨divides, epochedOk⟩ | ⟨notLast, same⟩ := epochIfLast_cases slotRun.epochedOk
    · -- The slot ends the epoch, so the epoch runs its update.
      have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
      obtain ⟨update, next, head, updated, tail⟩ :=
        processEpoch_cut .attestingSetUpdate epochedOk
      have headSets : SetsKept slotRun.cached update :=
        head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
          fun k member _ _ ok => setsKept_epochStage (fun same => by
            subst same; exact absurd member (by decide)) ok
      have slot := (stepKeeps_epochTrace altair head).2.1
      have tailSets : SetsKept next slotRun.epoched :=
        tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
          fun k member _ _ ok => setsKept_epochStage (fun same => by
            subst same; exact absurd member (by decide)) ok
      have headBudget : CoreKept slotRun.cached update := coreKept_epochTrace (by decide) head
      have tailBudget : CoreKept next slotRun.epoched := coreKept_epochTrace (by decide) tail
      have dvd : preset.SLOTS_PER_EPOCH.toNat ∣ m.slot.toNat + 1 := by
        rw [← nextSlot]
        apply Nat.dvd_of_mod_eq_zero
        have := congrArg UInt64.toNat divides
        rwa [UInt64.toNat_mod] at this
      simp only [dvd, ↓reduceIte] at resultEpoch
      refine .inr ⟨slotRun, update, next, epochedOk, head, updated, ?_, fun e => ?_,
        headBudget.trans cachedBudget, fun e => ?_, tailBudget, by omega, rfl⟩
      · simp only [getCurrentEpoch, slot, cachedSlot]
      · rw [headSets.getAttestingSet_eq, cached.getAttestingSet_eq]
      · rw [resultSets.getAttestingSet_eq, tailSets.getAttestingSet_eq]
    · -- Otherwise the slot keeps the epoch, the sets and the budget.
      have notDivides : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ m.slot.toNat + 1 := by
        rw [← nextSlot]
        intro divides
        apply notLast
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_mod]
        exact Nat.mod_eq_zero_of_dvd divides
      simp only [notDivides, ↓reduceIte, Nat.add_zero] at resultEpoch
      refine .inl ⟨UInt64.toNat_inj.mp (by omega), fun e => ?_, ?_⟩
      · rw [resultSets.getAttestingSet_eq, same, cached.getAttestingSet_eq]
      · show slotRun.epoched.coreEntryBalance = _
        rw [same, cachedBudget]

/-- **The loss side of a window from PQ (r1015 §4c, step 1).**

The fork is at least PQ, and the seed lookahead is one epoch (`MIN_SEED_LOOKAHEAD = 1`).

Take a state that a run from the source reaches by `high + 1`.

`K` is a set of the source's core of `c`, each in every core that the source reads for `c + 1`.

Take the core that the state reads for its next epoch.

The voters of `K` outside it weigh at the source at most a bound.

The bound is the source's entry budget, the churns, twice the departed shares and their fall caps.

The budget the state keeps counts against the bound, so the budgets telescope.

A voter that comes back to the core leaves the set, and its stake pays its cap back. -/
theorem Run.coreRemoved_carry_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source : BeaconState preset fork} {last : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, source⟩ last) {high churn : ℕ} {departed : ℕ → ℕ}
    {fallOf : ValidatorIndex → ℕ}
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed)
    (falls : RunKeyFallUpTo config checks source high fallOf)
    {K : Finset ValidatorIndex} (voters : K ⊆ sourceCore source)
    (core : ∀ set, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok set →
      ∀ v ∈ K, v ∈ set.core.data.toList)
    (within : (getCurrentEpoch last.state).toNat ≤ high + 1) :
    ∃ state : BeaconState preset fork, last = ⟨fork, state⟩ ∧
      ∀ set, getAttestingSet state pq (getCurrentEpoch state + 1) = .ok set →
        stake (fun v => balanceAt source v.toNat) (K.filter (· ∉ set.core.data.toList)) +
            (state.coreEntryBalance pq).toNat ≤
          (source.coreEntryBalance pq).toNat +
            ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat) * churn +
            2 * ∑ i ∈ Finset.range
                ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat),
              departed ((getCurrentEpoch source).toNat + i) +
            ∑ v ∈ K.filter (· ∉ set.core.data.toList), fallCap source fallOf v := by
  induction run with
  | nil =>
    refine ⟨source, rfl, fun set ok => ?_⟩
    have empty : K.filter (· ∉ set.core.data.toList) = ∅ :=
      Finset.filter_false_of_mem fun v member out => out (core set ok v member)
    rw [empty]
    simp [stake]
  | @snoc middle last pre step ih =>
    have up := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    obtain ⟨m, rfl, bound⟩ := ih (by omega)
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    dsimp only at low
    obtain ⟨n, rfl, kept | crossed⟩ := Step.coreUpdate_cases pq step
    · -- The step keeps the epoch, the sets and the budget.
      obtain ⟨epochEq, sets, budget⟩ := kept
      refine ⟨n, rfl, fun set ok => ?_⟩
      rw [epochEq, sets] at ok
      rw [epochEq, budget]
      exact bound set ok
    · -- The step runs the update of `m`'s epoch.
      obtain ⟨slotRun, update, next, epochOk, head, updated, updateEpoch, headSets, headBudget,
        tailSets, tailBudget, nEpoch, -⟩ := crossed
      dsimp only at within
      have input : UpdateInputUpTo config checks source update high :=
        ⟨m, slotRun, next, ⟨pre⟩, by omega, epochOk, head, updated⟩
      obtain ⟨after, previous, written, actionOk, previousOk, writtenOk, fits, removed⟩ :=
        input.removed_carry_keys_le lookahead pq churns departs falls
      obtain rfl : after = next := Except.ok.inj (actionOk.symm.trans updated)
      rw [updateEpoch, headSets] at previousOk
      rw [updateEpoch] at writtenOk fits removed
      rw [headBudget] at removed
      -- The state after the step reads the written set as its next one.
      have nNext : getCurrentEpoch n + 1 = getCurrentEpoch m + 2 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one,
          show (2 : UInt64).toNat = 2 from rfl, nEpoch, Nat.mod_eq_of_lt (by omega)]
      refine ⟨n, rfl, fun set ok => ?_⟩
      rw [tailSets, nNext, writtenOk] at ok
      obtain rfl := Except.ok.inj ok
      -- Out of the core before the update, or removed by it.
      let R := K.filter (· ∉ previous.core.data.toList)
      let S := K.filter (· ∈ previous.core.data.toList)
      let X := S.filter (· ∉ written.core.data.toList)
      have before : stake (fun v => balanceAt source v.toNat) R +
          (m.coreEntryBalance pq).toNat ≤
          (source.coreEntryBalance pq).toNat +
            ((getCurrentEpoch m).toNat - (getCurrentEpoch source).toNat) * churn +
            2 * ∑ i ∈ Finset.range
                ((getCurrentEpoch m).toNat - (getCurrentEpoch source).toNat),
              departed ((getCurrentEpoch source).toNat + i) +
            ∑ v ∈ R, fallCap source fallOf v :=
        bound previous previousOk
      have spent : stake (fun v => balanceAt source v.toNat) X +
          (after.coreEntryBalance pq).toNat ≤
          (m.coreEntryBalance pq).toNat + churn + 2 * departed (getCurrentEpoch m).toNat +
            ∑ v ∈ X, fallCap source fallOf v :=
        removed S ((Finset.filter_subset _ _).trans voters)
          fun v member => (Finset.mem_filter.mp member).2
      have split : K.filter (· ∉ written.core.data.toList) =
          R.filter (· ∉ written.core.data.toList) ∪ X := by
        ext v
        simp only [R, S, X, Finset.mem_union, Finset.mem_filter]
        tauto
      have disjoint : Disjoint (R.filter (· ∉ written.core.data.toList)) X :=
        Finset.disjoint_left.mpr fun v inR inX =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp inR).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp inX).1).2
      -- A voter of `R` back in the core pays its cap back from its stake.
      have back : ∑ v ∈ R.filter (¬ · ∉ written.core.data.toList), fallCap source fallOf v ≤
          stake (fun v => balanceAt source v.toNat)
            (R.filter (¬ · ∉ written.core.data.toList)) :=
        Finset.sum_le_sum fun v _ => Nat.min_le_right _ _
      have stakeSplit := Finset.sum_filter_add_sum_filter_not R (· ∉ written.core.data.toList)
        (fun v => balanceAt source v.toNat)
      have capSplit := Finset.sum_filter_add_sum_filter_not R (· ∉ written.core.data.toList)
        (fallCap source fallOf)
      have union := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
        (R.filter (· ∉ written.core.data.toList)) X
      have count : (getCurrentEpoch m).toNat + 1 - (getCurrentEpoch source).toNat =
          (getCurrentEpoch m).toNat - (getCurrentEpoch source).toNat + 1 := by omega
      have lastEpoch : (getCurrentEpoch source).toNat +
          ((getCurrentEpoch m).toNat - (getCurrentEpoch source).toNat) =
          (getCurrentEpoch m).toNat := by omega
      rw [split, Finset.sum_union disjoint, tailBudget, nEpoch, count, Finset.sum_range_succ,
        lastEpoch, Nat.succ_mul]
      unfold stake at union before back spent ⊢
      beta_reduce at union before back spent stakeSplit capSplit ⊢
      omega

end EthLib.Consensus.Models.Network
