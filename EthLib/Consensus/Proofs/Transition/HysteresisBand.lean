module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotentialSteps
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the upward band within a PQ epoch

At the first state of an epoch, the effective balance update bounds each balance.

Each balance is at most the upward band above its effective balance.

This holds below the cap that the update applied.

Within the epoch the effective balances stay, and a balance rises only in a block.

So at each later state of the epoch, the balance is at most the effective balance plus two terms.

They are the upward band and what the blocks since the first state raised it by.

From PQ a block raises a balance only in these writes of spec [dd4341ea7]:

- `process_attestation` pays the proposer of the slot (gloas/beacon-chain.md:2474).
- `slash_validator` pays the proposer and the whistleblower (gloas/beacon-chain.md:1570–1576).
  The whistleblower is the proposer unless one is given.
  No slashing operation of a block gives one.
- PQ `process_block` runs no sync aggregate (_features/pq/beacon-chain.md:2007–2025).

Every other write of a block lowers a balance or keeps it.

[dd4341ea7]: https://github.com/ethlabs-org/consensus-specs/tree/dd4341ea717ab5ec208bd69ca220f9208b1080a1/specs
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The rise of the balance at a position in a step, if the step is a block; zero for a slot. -/
def Step.blockGain {x y : ForkedBeaconState preset} (i : Nat) :
    Step config checks x y → Nat
  | .slot _ => 0
  | .block .. => actualBalanceAt y i - actualBalanceAt x i

/-- The rise of the balance at a position over the block steps of a run.

Each block step adds the amount by which it raises the balance; a slot step adds nothing. -/
def Run.blockGain {x : ForkedBeaconState preset} (i : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre step => pre.blockGain i + step.blockGain i

/-- From PQ, a slot step that keeps the epoch keeps the registry and the balances. -/
private theorem slot_keeps {x y : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    (ok : advanceSlotAcross config checks x = .ok y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.validators.data = x.state.validators.data ∧
      y.state.balances.data = x.state.balances.data := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  -- No upgrade follows PQ.
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  rcases epochIfLast_cases run.epochedOk with ⟨boundary, _⟩ | ⟨_, epoched⟩
  · -- A step to the first slot of an epoch moves the epoch on by one.
    have next := nextSlot_epoch_of_boundary run.next_toNat boundary
    have epochs := congrArg UInt64.toNat same
    simp only [getCurrentEpoch_toNat] at epochs
    change run.next.toNat / _ = _ at epochs
    omega
  · obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
    change run.epoched.validators.data = x.state.validators.data ∧
      run.epoched.balances.data = x.state.balances.data
    rw [epoched, cached]
    exact ⟨rfl, rfl⟩

/-- From PQ, along a run within one epoch, a first-state position keeps its effective balance.

Its balance rises by at most the block gain. -/
private theorem kept_of_run {e : ForkedBeaconState preset} (pq : .pq ≤ e.fork) {i : Nat}
    (inside : i < e.state.validators.data.size) :
    ∀ {s : ForkedBeaconState preset} (run : Run config checks e s),
      getCurrentEpoch s.state = getCurrentEpoch e.state →
      i < s.state.validators.data.size ∧ effectiveAt s i = effectiveAt e i ∧
        actualBalanceAt s i ≤ actualBalanceAt e i + run.blockGain i
  | _, .nil, _ => ⟨inside, rfl, by simp [Run.blockGain]⟩
  | _, .snoc (middle := middle) pre step, within => by
    have before := currentEpoch_le_of_chainSteps pre.chainSteps
    have after := step.chainStep.currentEpoch_le
    have mid : getCurrentEpoch middle.state = getCurrentEpoch e.state :=
      UInt64.le_antisymm (within ▸ after) before
    obtain ⟨midInside, midEffective, midBalance⟩ := kept_of_run pq inside pre mid
    have forkMid : .pq ≤ middle.fork :=
      Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    cases step with
    | slot ok =>
      obtain ⟨validators, balances⟩ := slot_keeps forkMid ok (within.trans mid.symm)
      refine ⟨by rw [validators]; exact midInside, ?_, ?_⟩
      · unfold effectiveAt at midEffective ⊢
        rw [validators]
        exact midEffective
      · unfold actualBalanceAt at midBalance ⊢
        rw [balances]
        simpa only [Run.blockGain, Step.blockGain, Nat.add_zero] using midBalance
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have grows := (frame_processBlock blockRun.processedOk).registryGrows
      have effective := effectiveKept_processBlock blockRun.processedOk i midInside
      refine ⟨Nat.lt_of_lt_of_le midInside grows, effective.trans midEffective, ?_⟩
      simp only [Run.blockGain, Step.blockGain]
      omega

/-- From PQ, within the epoch of its first state, a balance stays within a bound.

The bound is the upward band of its effective balance, plus what the blocks since then raised it by.

The band holds at the first state, below the cap that the update applied there.

A frozen validator has its effective balance as that cap, so it is left out. -/
theorem Run.balance_le_band_of_epochStart {e s : ForkedBeaconState preset} (pq : .pq ≤ e.fork)
    (run : Run config checks e s) (within : getCurrentEpoch s.state = getCurrentEpoch e.state)
    {i : Nat} {v w : Validator} {b : Gwei} (band : UpdateHysteresisAt e.state i)
    (atStart : e.state.validators.data[i]? = some v)
    (below : v.effectiveBalance < effectiveBalanceCapOf e.state pq i.toUInt64 v)
    (found : s.state.validators.data[i]? = some w) (read : s.state.balances.data[i]? = some b) :
    w.effectiveBalance = v.effectiveBalance ∧
      b.toNat ≤ w.effectiveBalance.toNat + preset.upwardBand + run.blockGain i := by
  have inside := (Array.getElem?_eq_some_iff.mp atStart).1
  obtain ⟨-, effective, balance⟩ := kept_of_run pq inside run within
  simp only [effectiveAt, found, atStart, Option.map_some, Option.getD_some] at effective
  have same : w.effectiveBalance = v.effectiveBalance := UInt64.toNat_inj.mp effective
  refine ⟨same, ?_⟩
  simp only [actualBalanceAt, read, Option.map_some, Option.getD_some] at balance
  rw [same]
  -- At the first state, the balance is within the band, or the position has no balance.
  cases startRead : e.state.balances.data[i]? with
  | none =>
    simp only [startRead, Option.map_none, Option.getD_none] at balance
    omega
  | some start =>
    simp only [startRead, Option.map_some, Option.getD_some] at balance
    have up := (band v start atStart startRead).1 (by simpa only [pq, ↓reduceDIte] using below)
    omega

/-- The number of block steps of a run whose block names a position as its proposer. -/
def Run.proposedCount {x : ForkedBeaconState preset} (i : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre (.slot _) => pre.proposedCount i
  | _, .snoc pre (.block _ signed _ _) =>
    pre.proposedCount i + if i = signed.message.proposerIndex.toNat then 1 else 0

/-- The effective balances of the slashed validators of a state. -/
def slashedEffectiveSum {fork : Fork} (state : BeaconState preset fork) : Nat :=
  ∑ i ∈ Finset.range state.validators.data.size with
      ((state.validators.data[i]?).map (·.slashed)).getD false, balanceAt state i

/-- The whistleblower share of the slashed validators of a state.

It is their effective balances over the whistleblower quotient of the fork. -/
def whistleblowerShare {fork : Fork} (state : BeaconState preset fork) : Nat :=
  slashedEffectiveSum state / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- A block raises the slashed effective balances by at least those of the newly slashed. -/
private theorem slashedEffectiveSum_block {fork : Fork} {a b : BeaconState preset fork}
    (effective : EffectiveKept a b)
    (persists : SlashedPersistence a b) :
    slashedEffectiveSum a + ∑ j ∈ (Finset.range b.validators.data.size).filter (fun j =>
        (a.validators.data[j]?).all (·.slashed = false) ∧
          (b.validators.data[j]?).any (·.slashed = true)), effectiveAt ⟨fork, b⟩ j ≤
      slashedEffectiveSum b := by
  unfold slashedEffectiveSum
  set old := (Finset.range a.validators.data.size).filter
    (fun i => ((a.validators.data[i]?).map (·.slashed)).getD false)
  set fresh := (Finset.range b.validators.data.size).filter (fun j =>
    (a.validators.data[j]?).all (·.slashed = false) ∧
      (b.validators.data[j]?).any (·.slashed = true))
  set now := (Finset.range b.validators.data.size).filter
    (fun i => ((b.validators.data[i]?).map (·.slashed)).getD false)
  -- The old slashed validators keep their effective balances.
  have same : ∑ i ∈ old, balanceAt a i = ∑ i ∈ old, balanceAt b i := by
    refine Finset.sum_congr rfl fun i member => ?_
    have inside := Finset.mem_range.mp (Finset.mem_filter.mp member).1
    exact (effective i inside).symm
  have disjoint : Disjoint old fresh := by
    rw [Finset.disjoint_left]
    intro i inOld inFresh
    have flag := (Finset.mem_filter.mp inOld).2
    have unflag := (Finset.mem_filter.mp inFresh).2.1
    cases found : a.validators.data[i]? with
    | none => simp [found] at flag
    | some v => simp_all
  have covered : old ∪ fresh ⊆ now := by
    intro i member
    rcases Finset.mem_union.mp member with inOld | inFresh
    · obtain ⟨inside, flag⟩ := Finset.mem_filter.mp inOld
      cases found : a.validators.data[i]? with
      | none => simp [found] at flag
      | some v =>
        simp only [found, Option.map_some, Option.getD_some] at flag
        obtain ⟨w, later, marked⟩ := persists i v found flag
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Array.getElem?_eq_some_iff.mp later).1, by simp [later, marked]⟩
    · obtain ⟨inside, -, flag⟩ := Finset.mem_filter.mp inFresh
      refine Finset.mem_filter.mpr ⟨inside, ?_⟩
      cases found : b.validators.data[i]? with
      | none => simp [found] at flag
      | some w => simpa [found] using flag
  calc ∑ i ∈ old, balanceAt a i + ∑ j ∈ fresh, effectiveAt ⟨fork, b⟩ j
      = ∑ i ∈ old ∪ fresh, balanceAt b i := by
        rw [same, Finset.sum_union disjoint]
        rfl
    _ ≤ ∑ i ∈ now, balanceAt b i :=
        Finset.sum_le_sum_of_subset_of_nonneg covered fun _ _ _ => Nat.zero_le _

/-- From PQ, within the epoch of its first state, a run's blocks raise a balance by a bounded sum.

The bound is `c` for each block that the position proposes, plus the last whistleblower share. -/
theorem Run.blockGain_le_of_blockBound (c : Nat) {e s : ForkedBeaconState preset}
    (run : Run config checks e s)
    -- `c` bounds the proposer credit of each block step of the run.
    (bound : ∀ {fork : Fork} {a b : BeaconState preset fork} {engine : ExecutionEngine preset fork}
      {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, a⟩ = false}
      {ok : applySignedBlock config checks engine a signed true = .ok b},
      run.Contains (Step.block engine signed due ok) → ∀ i, actualBalanceAt ⟨fork, b⟩ i ≤
        actualBalanceAt ⟨fork, a⟩ i +
          if i = signed.message.proposerIndex.toNat then c + newlySlashedShare a b else 0)
    (pq : .pq ≤ e.fork) (within : getCurrentEpoch s.state = getCurrentEpoch e.state) (i : Nat) :
    run.blockGain i ≤ run.proposedCount i * c + whistleblowerShare s.state := by
  -- The whistleblower shares of the blocks sum to at most the share of their numerators.
  suffices strong : ∀ {s : ForkedBeaconState preset} (run : Run config checks e s),
      (∀ {fork : Fork} {a b : BeaconState preset fork} {engine : ExecutionEngine preset fork}
        {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, a⟩ = false}
        {ok : applySignedBlock config checks engine a signed true = .ok b},
        run.Contains (Step.block engine signed due ok) → ∀ i, actualBalanceAt ⟨fork, b⟩ i ≤
          actualBalanceAt ⟨fork, a⟩ i +
            if i = signed.message.proposerIndex.toNat then c + newlySlashedShare a b else 0) →
      getCurrentEpoch s.state = getCurrentEpoch e.state →
      ∃ fl numer : Nat, run.blockGain i ≤ run.proposedCount i * c + fl ∧
        fl ≤ numer / (parameters preset s.fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ∧
        slashedEffectiveSum e.state + numer ≤ slashedEffectiveSum s.state ∧ s.fork = e.fork by
    obtain ⟨fl, numer, gain, share, total, -⟩ := strong run bound within
    have := Nat.div_le_div_right
      (c := (parameters preset s.fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
      (show numer ≤ slashedEffectiveSum s.state by omega)
    unfold whistleblowerShare
    omega
  intro s run
  induction run with
  | nil => exact fun _ _ => ⟨0, 0, by simp [Run.blockGain, Run.proposedCount], Nat.zero_le _,
      by omega, rfl⟩
  | @snoc middle last prior step ih =>
    intro bound within
    have before := currentEpoch_le_of_chainSteps prior.chainSteps
    have after := step.chainStep.currentEpoch_le
    have mid : getCurrentEpoch middle.state = getCurrentEpoch e.state :=
      UInt64.le_antisymm (within ▸ after) before
    obtain ⟨fl, numer, gain, share, total, forkMid⟩ :=
      ih (fun member => bound (.earlier member step)) mid
    have pqMid : .pq ≤ middle.fork := forkMid ▸ pq
    cases step with
    | slot ok =>
      obtain ⟨validators, -⟩ := slot_keeps pqMid ok (within.trans mid.symm)
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp ok
      have forkEq := congrArg ForkedBeaconState.fork
        (processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) pqMid upgraded)
      have sumEq : slashedEffectiveSum last.state = slashedEffectiveSum middle.state := by
        unfold slashedEffectiveSum balanceAt
        rw [validators]
      refine ⟨fl, numer, ?_, ?_, by omega, forkEq.trans forkMid⟩
      · simpa only [Run.blockGain, Step.blockGain, Run.proposedCount, Nat.add_zero] using gain
      · rw [forkEq]; exact share
    | @block fork prev _ engine signed due ok =>
      have rise := bound (.last prior _) i
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      simp only [ApplySignedBlockRun.result] at rise
      have frame := frame_processBlock blockRun.processedOk
      have grew := slashedEffectiveSum_block
        (effectiveKept_processBlock blockRun.processedOk) (.of_frame frame)
      -- The block adds its newly slashed validators to the numerator.
      obtain ⟨fresh, shareEq, freshGrew⟩ : ∃ fresh, newlySlashedShare prev blockRun.processed =
          fresh / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ∧
          slashedEffectiveSum prev + fresh ≤ slashedEffectiveSum blockRun.processed :=
        ⟨_, rfl, grew⟩
      rw [shareEq] at rise
      dsimp only at rise share total ⊢
      have step : actualBalanceAt ⟨fork, blockRun.processed⟩ i -
          actualBalanceAt ⟨fork, prev⟩ i ≤ if i = signed.message.proposerIndex.toNat then
            c + fresh / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0 := by
        split_ifs at rise ⊢ <;> omega
      refine ⟨fl + fresh / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat,
        numer + fresh, ?_, Nat.le_trans (Nat.add_le_add_right share _)
          Nat.div_add_div_le_add_div,
          by change _ ≤ slashedEffectiveSum blockRun.processed; omega, forkMid⟩
      simp only [Run.blockGain, Step.blockGain, Run.proposedCount, ApplySignedBlockRun.result]
      by_cases proposer : i = signed.message.proposerIndex.toNat
      · simp only [eq_true proposer, ↓reduceIte, Nat.add_mul, Nat.one_mul] at step ⊢
        omega
      · simp only [eq_false proposer, ↓reduceIte, Nat.add_zero] at step ⊢
        omega

/-- From PQ, within the epoch of its first state, the blocks of a run from genesis raise a balance.

They raise it by at most the credit bound for each block that the position proposes.

The whistleblower share at the last state comes on top. -/
theorem Run.blockGain_le_creditBound {g e : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g e) (pq : .pq ≤ e.fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) {budget leavers : Nat}
    {s : ForkedBeaconState preset} (run : Run config checks e s)
    -- Before each block step of the run, the base reward total `T'` reads.
    --
    -- It lies between one increment and `budget`.
    --
    -- The validators whose flags the block changes hold at most `2 T' + leavers` increments.
    --
    -- They count once per epoch whose flags change.
    (guards : ∀ {fork : Fork} {a b : BeaconState preset fork}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
      {due : upgradeDue config ⟨fork, a⟩ = false}
      {ok : applySignedBlock config checks engine a signed true = .ok b},
      run.Contains (Step.block engine signed due ok) → ∀ altair : .altair ≤ fork,
      ∃ total perIncrement : Gwei, getBaseRewardTotal config a = .ok total ∧
        getBaseRewardPerIncrement preset total = .ok perIncrement ∧
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat ∧ total.toNat ≤ budget ∧
        setterIncrements altair a b * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          2 * total.toNat + leavers)
    (within : getCurrentEpoch s.state = getCurrentEpoch e.state) (i : Nat) :
    run.blockGain i ≤
      run.proposedCount i * preset.creditBound budget leavers + whistleblowerShare s.state := by
  refine run.blockGain_le_of_blockBound _ (fun {fork a b engine signed due ok} member => ?_)
    pq within i
  -- The run before the block reaches its state from `e`.
  obtain ⟨head, -, -⟩ := run.contains_split _ member
  have pqFork : .pq ≤ fork := Nat.le_trans pq (fork_le_of_chainSteps head.chainSteps)
  obtain ⟨_, _, totalOk, perOk, floor, funded, covered⟩ :=
    guards member (Nat.le_trans (by decide) pqFork)
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  exact processBlock_balance_le_creditBound pqFork apart
    (reachable_balancesMatch (pre.append head) genesis) blockRun.processedOk positive totalOk
    perOk floor funded covered

/-- From PQ, within the epoch of its first state, a balance stays within a bound.

The bound is the upward band of its effective balance, plus two terms.

They are the credit bound per block that the position proposes, and the last whistleblower share.
-/
theorem Run.balance_le_band_creditBound {g e : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g e) (pq : .pq ≤ e.fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) {budget leavers : Nat}
    {s : ForkedBeaconState preset} (run : Run config checks e s)
    -- Before each block step of the run, the base reward total `T'` reads.
    --
    -- It lies between one increment and `budget`.
    --
    -- The validators whose flags the block changes hold at most `2 T' + leavers` increments.
    --
    -- They count once per epoch whose flags change.
    (guards : ∀ {fork : Fork} {a b : BeaconState preset fork}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
      {due : upgradeDue config ⟨fork, a⟩ = false}
      {ok : applySignedBlock config checks engine a signed true = .ok b},
      run.Contains (Step.block engine signed due ok) → ∀ altair : .altair ≤ fork,
      ∃ total perIncrement : Gwei, getBaseRewardTotal config a = .ok total ∧
        getBaseRewardPerIncrement preset total = .ok perIncrement ∧
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat ∧ total.toNat ≤ budget ∧
        setterIncrements altair a b * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          2 * total.toNat + leavers)
    (within : getCurrentEpoch s.state = getCurrentEpoch e.state)
    {i : Nat} {v w : Validator} {b : Gwei} (band : UpdateHysteresisAt e.state i)
    (atStart : e.state.validators.data[i]? = some v)
    (below : v.effectiveBalance < effectiveBalanceCapOf e.state pq i.toUInt64 v)
    (found : s.state.validators.data[i]? = some w) (read : s.state.balances.data[i]? = some b) :
    w.effectiveBalance = v.effectiveBalance ∧
      b.toNat ≤ w.effectiveBalance.toNat + preset.upwardBand +
        run.proposedCount i * preset.creditBound budget leavers + whistleblowerShare s.state := by
  obtain ⟨same, held⟩ :=
    run.balance_le_band_of_epochStart pq within band atStart below found read
  have gain := Run.blockGain_le_creditBound genesis pre pq apart positive run guards within i
  exact ⟨same, by omega⟩

end EthLib.Consensus
