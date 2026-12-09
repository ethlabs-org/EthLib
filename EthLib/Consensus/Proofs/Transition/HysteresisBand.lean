module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the upward band within a PQ epoch

At the first state of an epoch, the update of the effective balances leaves each balance at
most the upward band above its effective balance, below the cap that the update applied.

Within the epoch the effective balances stay, and a balance rises only in a block. So at each
later state of the epoch the balance is at most the effective balance, plus the upward band,
plus what the blocks since the first state raised it by.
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

/-- From PQ, along a run within one epoch, a position of the first state keeps its effective
balance, and its balance rises by at most the block gain. -/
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

/-- From PQ, within the epoch of its first state, a balance stays within the upward band of its
effective balance, plus what the blocks since then raised it by.

The band holds at the first state, below the cap that the update applied there. A frozen
validator has its effective balance as that cap, so it is left out. -/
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

/-- The base rewards of the validators active at the previous or the current epoch of a state.

They read the base reward total of the state. -/
def recentBaseSum (config : Config) {fork : Fork} (state : BeaconState preset fork) : Nat :=
  ∑ i ∈ Finset.range state.validators.data.size with
      (isActiveAt state (getPreviousEpoch state) i || isActiveAt state (getCurrentEpoch state) i),
    ((getBaseReward state ((getBaseRewardTotal config state).toOption.getD 0)
      (UInt64.ofNat i)).toOption.getD 0).toNat

/-- From Altair, the base rewards of the recent validators are at most the whole increments of
the registry times the base reward of one increment at the base reward total `T`:
`(Σ b / inc) · (inc · BRF / √T)`. -/
theorem recentBaseSum_le {fork : Fork} (altair : .altair ≤ fork) (state : BeaconState preset fork)
    (fits : state.validators.data.size ≤ 2 ^ 64) :
    recentBaseSum config state ≤
      effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
          ((getBaseRewardTotal config state).toOption.getD 0).toNat.sqrt) := by
  set per := preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
    ((getBaseRewardTotal config state).toOption.getD 0).toNat.sqrt
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  -- Each base reward is at most the whole increments of its validator times `per`.
  have each : ∀ j ∈ Finset.range state.validators.data.size,
      ((getBaseReward state ((getBaseRewardTotal config state).toOption.getD 0)
        (UInt64.ofNat j)).toOption.getD 0).toNat ≤ balanceAt state j / inc * per := by
    intro j member
    have inside := Finset.mem_range.mp member
    have index : (UInt64.ofNat j).toNat = j :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le inside fits)
    have found : state.validators.data[(UInt64.ofNat j).toNat]? =
        some state.validators.data[j] := by
      rw [index]; exact Array.getElem?_eq_getElem inside
    cases computed : getBaseReward state ((getBaseRewardTotal config state).toOption.getD 0)
        (UInt64.ofNat j) with
    | error _ => simp [Except.toOption]
    | ok base =>
      have le := toNat_getBaseReward_le altair computed found
      simp only [Except.toOption, Option.getD_some]
      simpa only [balanceAt, Array.getElem?_eq_getElem inside, Option.map_some,
        Option.getD_some] using le
  -- The whole increments of the recent validators are at most those of the registry.
  have whole : ∑ j ∈ Finset.range state.validators.data.size, balanceAt state j / inc ≤
      effectiveBalanceSum state / inc := by
    have sum : effectiveBalanceSum state =
        ∑ j ∈ Finset.range state.validators.data.size, balanceAt state j := by
      rw [effectiveBalanceSum_eq_sum_range, ← List.sum_toFinset _ List.nodup_range]
      congr 1
      ext
      simp
    rw [sum]
    rcases Nat.eq_zero_or_pos inc with zero | pos
    · simp [zero]
    · refine (Nat.le_div_iff_mul_le pos).mpr ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _
  unfold recentBaseSum
  calc _ ≤ ∑ j ∈ Finset.range state.validators.data.size with
          (isActiveAt state (getPreviousEpoch state) j ||
            isActiveAt state (getCurrentEpoch state) j), balanceAt state j / inc * per :=
        Finset.sum_le_sum fun j member => each j (Finset.mem_of_mem_filter j member)
    _ ≤ ∑ j ∈ Finset.range state.validators.data.size, balanceAt state j / inc * per :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.zero_le _
    _ = (∑ j ∈ Finset.range state.validators.data.size, balanceAt state j / inc) * per := by
        rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ whole

/-- The whistleblower share of the slashed validators of a state: their effective balances over
the whistleblower quotient of the fork. -/
def whistleblowerShare {fork : Fork} (state : BeaconState preset fork) : Nat :=
  (∑ i ∈ Finset.range state.validators.data.size with
      ((state.validators.data[i]?).map (·.slashed)).getD false, balanceAt state i) /
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- From PQ, within the epoch of its first state, a balance stays within the upward band of its
effective balance, plus the base rewards of one epoch and the whistleblower share.

The base rewards are those of the validators active at the previous or the current epoch of the
later state; the blocks of the epoch credit their proposers at most these. The whistleblower share
is that of the validators slashed at the later state. -/
theorem Run.balance_le_band_of_epochStart_credited {e s : ForkedBeaconState preset}
    (pq : .pq ≤ e.fork) (run : Run config checks e s)
    (within : getCurrentEpoch s.state = getCurrentEpoch e.state)
    (matched : BalancesMatch e.state) (exits : ExitsOrdered e.state)
    {i : ValidatorIndex} {v w : Validator} {b : Gwei} (band : UpdateHysteresisAt e.state i.toNat)
    (atStart : e.state.validators.data[i.toNat]? = some v)
    (below : v.effectiveBalance < effectiveBalanceCapOf e.state pq i v)
    (found : s.state.validators.data[i.toNat]? = some w)
    (read : s.state.balances.data[i.toNat]? = some b) :
    w.effectiveBalance = v.effectiveBalance ∧
      b.toNat ≤ w.effectiveBalance.toNat + preset.upwardBand + recentBaseSum config s.state +
        whistleblowerShare s.state := by
  have inside := (Array.getElem?_eq_some_iff.mp atStart).1
  obtain ⟨-, effective, -⟩ := kept_of_run pq inside run within
  simp only [effectiveAt, found, atStart, Option.map_some, Option.getD_some] at effective
  have same : w.effectiveBalance = v.effectiveBalance := UInt64.toNat_inj.mp effective
  refine ⟨same, ?_⟩
  have forkS : .pq ≤ s.fork := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  obtain ⟨-, credited, pc, deposit, -, -, -, up, off, noDeposit, sumPc, -⟩ :=
    run.balanceCorrections_of_same_epoch within matched exits
  -- From PQ no sync aggregate runs and no block credits a deposit.
  have rise := up i
  simp only [show ¬(Fork.altair ≤ s.fork ∧ s.fork < .pq) from fun h => absurd h.2
    (Nat.not_lt_of_ge forkS), ↓reduceIte, Nat.mul_zero, Nat.add_zero,
    noDeposit (Nat.le_trans (by decide) forkS) i] at rise sumPc
  have own : pc i ≤ ∑ v ∈ credited, pc v := by
    by_cases member : i ∈ credited
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) member
    · rw [(off i member).1]; exact Nat.zero_le _
  simp only [actualBalanceAt, read, Option.map_some, Option.getD_some] at rise
  rw [same]
  have total : b.toNat ≤ actualBalanceAt e i.toNat + recentBaseSum config s.state +
      whistleblowerShare s.state := by
    unfold recentBaseSum whistleblowerShare
    unfold actualBalanceAt
    omega
  -- At the first state, the balance is within the band, or the position has no balance.
  cases startRead : e.state.balances.data[i.toNat]? with
  | none =>
    simp only [actualBalanceAt, startRead, Option.map_none, Option.getD_none] at total
    omega
  | some start =>
    simp only [actualBalanceAt, startRead, Option.map_some, Option.getD_some] at total
    have cast : i.toNat.toUInt64 = i := UInt64.ofNat_toNat
    have up := (band v start atStart startRead).1 (by
      simpa only [pq, ↓reduceDIte, cast] using below)
    omega

end EthLib.Consensus
