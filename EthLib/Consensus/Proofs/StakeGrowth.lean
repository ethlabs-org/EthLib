module

public import EthLib.Consensus.Proofs.StakeChurn
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Sqrt

/-!
# Proofs: the ceiling on the attesting stake of a window

At Izar the churn limits read the stake of the attesting set, core plus orbit.

The ceiling over a window is a fixed point of what the stake can add over its epochs.

This module defines that growth and the ceiling as arithmetic on what a state shows at its start.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- What a state shows at the start of a window, in Gwei, that the growth of the stake reads.

None of these is a premise. Each is a function of the state. -/
structure StakeObserved where
  /-- The largest core stake of the current epoch and the next one, which the ring holds. -/
  openingCore : Nat
  /-- The rise that effective balances can make without funding, over the registry. -/
  latent : Nat
  /-- The core entry budget that the state carries. -/
  bank : Nat
  /-- The deposit balance that the state carries to process. -/
  depositCarry : Nat
  /-- The stake of the sources of the consolidations that are queued. -/
  queuedConsolidations : Nat
  /-- The consolidation balance that the state carries to consume. -/
  consolidationCarry : Nat
  /-- A bound on the rewards of an epoch that the flag rewards of the members do not cover.

  They are the proposer share of the orbit attestations and the scaled rewards of the orbit.

  They grow with the count of candidates, so a bound needs a floor on the total stake. -/
  scaledRewards : Nat

/-- The largest attesting stake: a full core and a full orbit, at the Izar cap. -/
def ringCapacity (config : Config) (preset : Preset) : Nat :=
  (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- What the members of a set of stake `A` earn in one epoch, at most.

It is the bound `Preset.pqEpochIssuance` states. -/
def memberIssuanceAt (preset : Preset) (A : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt A + 2) * 56 / 64

/-- What the whistleblower rewards of slashings add to a proposer in one epoch, at most.

A block slashes at most half the attester slashing signatures and all the proposer slashings.

Each slashed validator pays its effective balance over the whistleblower quotient, at most Izar's.
-/
def slashingRewardsPerEpoch (preset : Preset) : Nat :=
  preset.SLOTS_PER_EPOCH.toNat * (preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2 +
    preset.MAX_PROPOSER_SLASHINGS.toNat) *
    (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)

/-- What the attesting stake can reach over `W` epochs, when the churn limits read a stake `A`.

- The opening core, a full orbit at the Izar cap, and the observed terms of the state.
- One more Izar cap, for the overshoot of a consolidation booked after the start.
- Each epoch, the entries, the top-ups and the consolidations that their churns let in.
- Each epoch, the rewards of the members, of slashings, and the bound on the scaled rewards. -/
def stakeGrowth (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  o.openingCore + config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      o.latent + o.bank + o.depositCarry + o.queuedConsolidations + o.consolidationCarry +
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    W * (exitChurnAt config preset (UInt64.ofNat A) +
      activationChurnAt config preset (UInt64.ofNat A) +
      consolidationChurnAt config preset (UInt64.ofNat A)) +
    W * (memberIssuanceAt preset A + slashingRewardsPerEpoch preset + o.scaledRewards)

/-- The ceiling on the attesting stake over `W` epochs.

It is the least `A` at most the ring capacity that the growth at `A` does not pass.

It is the ring capacity exactly when there is no such `A`, and that fallback is always a ceiling.

It happens when the opening stake leaves no room below the capacity, or `W` is too long.

On the reference core of 14,680,064 ETH it needs `W` of more than 13,173 epochs, about 58 days. -/
noncomputable def stakeCeiling (config : Config) (preset : Preset) (o : StakeObserved)
    (W : Nat) : Nat := by
  classical
  exact if h : ∃ A, A ≤ ringCapacity config preset ∧ stakeGrowth config preset o W A ≤ A then
    Nat.find h else ringCapacity config preset

/-! ## Without wrapping -/

/-- A stake below `2^64` keeps its value as a `Gwei`. -/
theorem toNat_ofNat_stake {A : Nat} (fits : A < 2 ^ 64) : (UInt64.ofNat A).toNat = A :=
  UInt64.toNat_ofNat_of_lt fits

/-- The growth does not shrink as the stake read grows, while the stakes fit a `Gwei`. -/
theorem stakeGrowth_mono (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat)
    {A A' : Nat} (le : A ≤ A') (fits : A' < 2 ^ 64) :
    stakeGrowth config preset o W A ≤ stakeGrowth config preset o W A' := by
  have lower : (UInt64.ofNat A).toNat ≤ (UInt64.ofNat A').toNat := by
    rw [toNat_ofNat_stake (Nat.lt_of_le_of_lt le fits), toNat_ofNat_stake fits]
    exact le
  have exit := exitChurnAt_mono (preset := preset) config lower
  have activation := activationChurnAt_mono (preset := preset) config lower
  have consolidation := consolidationChurnAt_mono (preset := preset) config lower
  have root : memberIssuanceAt preset A ≤ memberIssuanceAt preset A' := by
    unfold memberIssuanceAt
    exact Nat.div_le_div_right (Nat.mul_le_mul_right 56
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt le) 2)))
  unfold stakeGrowth
  have first := Nat.mul_le_mul_left W
    (Nat.add_le_add (Nat.add_le_add exit activation) consolidation)
  have second := Nat.mul_le_mul_left W
    (Nat.add_le_add_right (Nat.add_le_add_right root (slashingRewardsPerEpoch preset))
      o.scaledRewards)
  omega

/-! ## The two cases of the ceiling -/

/-- The ceiling is at most the ring capacity. -/
theorem stakeCeiling_le (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat) :
    stakeCeiling config preset o W ≤ ringCapacity config preset := by
  classical
  unfold stakeCeiling
  split
  · rename_i h
    exact (Nat.find_spec h).1
  · exact Nat.le_refl _

/-- Either the ceiling is a stake that the growth does not pass, or it is the ring capacity.

In the second case no stake up to the ring capacity has that property. -/
theorem stakeCeiling_spec (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat) :
    stakeGrowth config preset o W (stakeCeiling config preset o W) ≤
        stakeCeiling config preset o W ∨
      (stakeCeiling config preset o W = ringCapacity config preset ∧
        ∀ A, A ≤ ringCapacity config preset → A < stakeGrowth config preset o W A) := by
  classical
  unfold stakeCeiling
  split
  · rename_i h
    exact .inl (Nat.find_spec h).2
  · rename_i none
    refine .inr ⟨rfl, fun A le => ?_⟩
    by_contra not
    exact none ⟨A, le, Nat.le_of_not_lt not⟩

/-- The ceiling is the least stake up to the ring capacity that the growth does not pass. -/
theorem stakeCeiling_le_of_growth {config : Config} {preset : Preset} {o : StakeObserved}
    {W A : Nat}
    (le : A ≤ ringCapacity config preset) (held : stakeGrowth config preset o W A ≤ A) :
    stakeCeiling config preset o W ≤ A := by
  classical
  unfold stakeCeiling
  have h : ∃ A, A ≤ ringCapacity config preset ∧ stakeGrowth config preset o W A ≤ A :=
    ⟨A, le, held⟩
  simp only [h, ↓reduceDIte]
  exact Nat.find_min' h ⟨le, held⟩

/-- When the growth at the ring capacity does not pass it, the ceiling is not the fallback.

The ring capacity is then a stake that the growth does not pass, so the least one is below it. -/
theorem stakeCeiling_growth_le {config : Config} {preset : Preset} {o : StakeObserved} {W : Nat}
    (held : stakeGrowth config preset o W (ringCapacity config preset) ≤
      ringCapacity config preset) :
    stakeGrowth config preset o W (stakeCeiling config preset o W) ≤
      stakeCeiling config preset o W := by
  rcases stakeCeiling_spec config preset o W with held' | ⟨_, none⟩
  · exact held'
  · exact absurd (none _ (Nat.le_refl _)) (Nat.not_lt_of_le held)

/-- The ceiling fits a `Gwei` when the ring capacity does. -/
theorem stakeCeiling_lt (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat)
    (fits : ringCapacity config preset < 2 ^ 64) :
    stakeCeiling config preset o W < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (stakeCeiling_le config preset o W) fits

/-- If the ceiling is at least `C`, it is at least each `B` that the growth at `C` reaches.

The `B` must be at most the ring capacity, since the fallback is the ring capacity. -/
theorem le_stakeCeiling_of_growth {config : Config} {preset : Preset} {o : StakeObserved}
    {W B C : Nat}
    (fits : ringCapacity config preset < 2 ^ 64)
    (below : C ≤ stakeCeiling config preset o W) (step : B ≤ stakeGrowth config preset o W C)
    (le : B ≤ ringCapacity config preset) : B ≤ stakeCeiling config preset o W := by
  rcases stakeCeiling_spec config preset o W with held | ⟨capacity, -⟩
  · have mono := stakeGrowth_mono config preset o W below
      (Nat.lt_of_le_of_lt (stakeCeiling_le config preset o W) fits)
    omega
  · omega

/-- The ceiling is at least the growth at a stake of 0, or the ring capacity. -/
theorem le_stakeCeiling_zero {config : Config} {preset : Preset} {o : StakeObserved} {W : Nat}
    (fits : ringCapacity config preset < 2 ^ 64)
    (le : stakeGrowth config preset o W 0 ≤ ringCapacity config preset) :
    stakeGrowth config preset o W 0 ≤ stakeCeiling config preset o W :=
  le_stakeCeiling_of_growth fits (Nat.zero_le _) (Nat.le_refl _) le

/-- The growth applied `k` times from a stake of 0, each step cut at the ring capacity.

It rises toward the ceiling from below, so a value of it is a lower bound on the ceiling. -/
def growthIter (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    min (ringCapacity config preset)
      (stakeGrowth config preset o W (growthIter config preset o W k))

/-- Each value of `growthIter` is at most the ceiling. -/
theorem growthIter_le_stakeCeiling {config : Config} {preset : Preset} {o : StakeObserved} {W : Nat}
    (fits : ringCapacity config preset < 2 ^ 64) :
    ∀ k, growthIter config preset o W k ≤ stakeCeiling config preset o W
  | 0 => Nat.zero_le _
  | k + 1 =>
    le_stakeCeiling_of_growth fits (growthIter_le_stakeCeiling fits k) (Nat.min_le_right _ _)
      (Nat.min_le_left _ _)

end EthLib.Consensus
