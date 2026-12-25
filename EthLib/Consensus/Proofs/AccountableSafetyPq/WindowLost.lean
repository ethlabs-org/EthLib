module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.StakeFall.Window

/-!
# What the total active stake of a window can lose

`WindowLost` bounds the steady stake at `x` by the total at `y`, the rewards and the slashings.

This module proves its parts.

- `keptBeforeFlags_late`: from half the slashings vector on, the kept stake is 0.
- `steady_floor`: a key active at `y` keeps its floor at `x`, less its charges and one band.
- `steady_stayers_le`: the keys of a set that stay active fit the total at `y`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From half the slashings vector on, the kept stake is 0.**

A correlation penalty can land in such a window, and the floor does not price it. -/
theorem keptBeforeFlags_late {o : StakeSeen} {W A : Nat}
    (late : preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ W) :
    keptBeforeFlags config preset o W A = 0 := by
  unfold keptBeforeFlags
  simp only [late, ↓reduceIte]

/-- **From PQ, a key active at `y` keeps its floor at `x`, less its charges and one band.**

The floor is the smallest of its effective balance, its balance and its cap at `x`.

No hysteresis is assumed at `x`.

If the run stays in the epoch of `x`, the effective balance does not move.

Otherwise the last epoch starts at a state `n` within the bands.

Up to `n` the smaller of balance and cap falls only by the charges (`run_floor`).

At `n` the effective balance is at least that, less the upward band, or it is at its cap.

It stays until `y`. -/
theorem steady_floor {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (within : y.state.RegistryWithinLimit) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    {i : Nat} (inside : i < x.state.validators.data.size)
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch) :
    min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i)) ≤
      effectiveAt y i + charged i events + preset.upwardBand := by
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  by_cases same : (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat
  · -- Inside one epoch the effective balance is kept.
    have kept : effectiveAt y i = effectiveAt x i :=
      tail.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp same) i inside
    rw [kept]
    omega
  · -- The last epoch starts at `n`, which a PQ slot enters.
    obtain ⟨z, n, pre, ok, rest, split, zEpoch, nEpoch⟩ :=
      tail.cross_split ((getCurrentEpoch y.state).toNat - 1) (by omega) (by omega)
    subst split
    have forkZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have crossing : getCurrentEpoch z.state < getCurrentEpoch n.state :=
      UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hysteresis := hysteresis_of_pq_boundary ok forkZ bands crossing
    -- The events up to `n` are a prefix of the events of the tail.
    obtain ⟨before, beforeOk, initial⟩ :=
      Run.balanceEvents_prefix (pre.snoc (.slot ok)) rest high events replayed
    have charges : charged i before ≤ charged i events := by
      obtain ⟨more, rfl⟩ := initial
      rw [charged_append]
      exact Nat.le_add_right _ _
    have floor := run_floor genesis history (pre.snoc (.slot ok)) rest pq caps within inside stays
      (Nat.le_refl (capAt x i)) (by omega) beforeOk
    -- At `n` the balance is within the upward band of the effective balance, below the cap.
    have reachN : Run config checks g n := (history.append pre).snoc (.slot ok)
    have matched := (reachN.invariant genesis.invariant).balancesMatch
    have keptY : effectiveAt y i = effectiveAt n i :=
      rest.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp (by omega)) i
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps
          (pre.snoc (Step.slot ok : Step config checks z n)).chainSteps))
    rw [keptY]
    by_cases below : effectiveAt n i < capAt n i
    · have up := actualBalanceAt_le_of_hysteresis hysteresis matched below
      omega
    · omega

/-- A set of positions active at `y` holds at most the raw active stake at `y`. -/
theorem sum_le_activeStakeSum {y : ForkedBeaconState preset} (S : Finset Nat)
    (active : ∀ i ∈ S, activeAt y i) :
    ∑ i ∈ S, effectiveAt y i ≤ activeStakeSum y := by
  unfold activeStakeSum
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset (fun i member => ?_)
  have activeY := active i member
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, activeY⟩
  unfold activeAt at activeY
  cases found : y.state.validators.data[i]? with
  | none => simp [found] at activeY
  | some w => exact (Array.getElem?_eq_some_iff.mp found).1

/-- **The keys of a set at `x` that stay active fit the total at `y`.**

Each keeps its floor at `x`, less its charges and one upward band. -/
theorem steady_stayers_le {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (within : y.state.RegistryWithinLimit) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (S : Finset Nat) (inside : ∀ i ∈ S, i < x.state.validators.data.size)
    {total : Gwei} (totalOk : getTotalActiveStake y.state = .ok total) :
    ∑ i ∈ S.filter (fun i => activeAt y i),
        min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i)) ≤
      total.toNat + ∑ i ∈ S.filter (fun i => activeAt y i), charged i events +
        (S.filter (fun i => activeAt y i)).card * preset.upwardBand := by
  have each : ∀ i ∈ S.filter (fun i => activeAt y i),
      min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i)) ≤
        effectiveAt y i + charged i events + preset.upwardBand := by
    intro i member
    obtain ⟨inS, activeY⟩ := Finset.mem_filter.mp member
    refine steady_floor genesis history tail pq caps bands within cover replayed (inside i inS)
      fun w read => ?_
    simp only [activeAt, read, Option.any_some, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at activeY
    exact activeY.2
  have summed := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at summed
  have atY := sum_le_activeStakeSum (S.filter (fun i => activeAt y i))
    (fun i member => (Finset.mem_filter.mp member).2)
  have read := getTotalActiveStake_eq_activeStake (s := y) totalOk
  unfold activeStake at read
  omega

end EthLib.Consensus.DirectSafety
