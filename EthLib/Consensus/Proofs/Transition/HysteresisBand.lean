module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the upward band within a PQ epoch

At the first state of an epoch, the update of the effective balances leaves each balance at
most the upward band above its effective balance, below the cap that the update applied.

Within the epoch the effective balances stay, and a balance rises only in a block. So at each
later state of the epoch the balance is at most the effective balance, plus the upward band,
plus what the blocks since the first state raised it by.

From PQ a block raises a balance only in these writes of spec [dd4341ea7]:

- `process_attestation` pays the proposer of the slot (gloas/beacon-chain.md:2474).
- `slash_validator` pays the proposer and the whistleblower, which is the proposer unless one is
  given (gloas/beacon-chain.md:1570–1576); no slashing operation of a block gives one.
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

/-- The whistleblower share of the slashed validators of a state: their effective balances over
the whistleblower quotient of the fork. -/
def whistleblowerShare {fork : Fork} (state : BeaconState preset fork) : Nat :=
  (∑ i ∈ Finset.range state.validators.data.size with
      ((state.validators.data[i]?).map (·.slashed)).getD false, balanceAt state i) /
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

end EthLib.Consensus
