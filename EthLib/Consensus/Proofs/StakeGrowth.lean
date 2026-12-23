module

public import EthLib.Consensus.Proofs.StakeChurn
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Sqrt

/-!
# Proofs: the ceiling on the attesting stake of a window

At Izar the churn limits read the stake of the attesting set, core plus orbit.

The ceiling over a window is a fixed point of what the stake can add over its epochs.

This module defines that growth and the ceiling as arithmetic on what a state shows at its start.

**The ceiling is conditional.**

No theorem shows that a run from genesis stays below `stakeCeiling`.

Its bound needs the growth at each state of the window, which is open.

That is the five bounds of `total_le_stakeGrowth_of_parts`, with `stakeFloor` below the total.

No function yet reads a `StakeObserved` from a state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- What a state shows at the start of a window, in Gwei, that the growth of the stake reads.

Each is meant to be read from the state, but no function does that yet.

A bound that uses a value of this type holds for that value, not yet for a state. -/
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
  /-- The effective balance of the validators that are unslashed and not yet withdrawable. -/
  slashable : Nat
  /-- The effective balance of the unslashed members of the core. -/
  coreUnslashed : Nat
  /-- What the exit queue holds for core members.

  It counts the pending partial withdrawals and the exit balance carried. -/
  exitBacklog : Nat
  /-- What the unslashed core members hold above what backs them at `x`.

  A member counts its effective balance minus the least of its balance and its stored maximum.

  A payout or a lowered threshold can leave this gap.

  A later update closes it for no charge.

  `openingSweepExcess` counts only members whose effective balance is above their stored maximum.

  This term also counts a member whose effective balance is above its balance, after a payout. -/
  coreGap : Nat
  /-- The largest inactivity score. -/
  maxScore : Nat
  /-- The count of the candidates for the orbit. -/
  candidates : Nat

/-- The largest attesting stake: a full core and a full orbit, at the Izar cap. -/
def ringCapacity (config : Config) (preset : Preset) : Nat :=
  (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- What the rewards of every validator add in one epoch, at most, for any total below `2^64`.

It is the bound `Preset.pqEpochIssuance` states. -/
def memberIssuanceAt (preset : Preset) (A : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt A + 2) * 56 / 64

/-- What the whistleblower rewards of slashings pay in the window, at most, paid once.

A validator is slashed once, and the payment is its effective balance over the quotient.

The balance is at most the rest of the terms plus the rewards, since a reward can be slashed later.

Then `R * q ≤ B + R` gives `R ≤ B / (q - 1)`. -/
def slashingRewards (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  (o.slashable + o.latent + o.depositCarry + o.queuedConsolidations + o.consolidationCarry +
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    W * (activationChurnAt config preset (UInt64.ofNat A) +
      consolidationChurnAt config preset (UInt64.ofNat A) + memberIssuanceAt preset (2 ^ 64))) /
    (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1)

/-- What the unslashed core at `x` keeps of its stake after the inactivity penalties of the window.

A score rises by at most the bias in an epoch.

A penalty is the stake times the score over the bias times the quotient. -/
def coreKept (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat) : Nat :=
  o.coreUnslashed *
      (config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat -
        min (W * o.maxScore + config.INACTIVITY_SCORE_BIAS.toNat * (W * (W + 1) / 2))
          (config.INACTIVITY_SCORE_BIAS.toNat *
            preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)) /
    (config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)

/-- The core's stake that remains before the penalties of the rewards pass, a bound from below.

The core members stay active until they exit, and the exits that the window allows are bounded.

Each member loses at most the inactivity penalty, the initial slashing penalty and a rounding.

It also loses the gap that `x` shows between its effective balance and what backs it.

The exits, the partial withdrawals and the consolidations that leave the core are bounded by churn.

A window of half the slashing vector or more has floor 0.

After a long leak before `x` the floor is 0 too. -/
def stakeBeforeFlags (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  if preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ W then 0 else
  coreKept config preset o W -
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * config.CORE_SIZE.toNat -
    o.coreUnslashed / preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat -
    o.coreGap - o.exitBacklog - W * exitChurnAt config preset (UInt64.ofNat A) -
    (o.queuedConsolidations + o.consolidationCarry +
      W * consolidationChurnAt config preset (UInt64.ofNat A)) -
    2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- The stake of the core at `x` that the window can displace, at most.

An entrant into a full core displaces the lowest-ranked member, at twice its balance of the budget.

So the displaced balance is at most half of the entry budget that the window can spend. -/
def displacedStake (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  (o.bank + W * exitChurnAt config preset (UInt64.ofNat A)) / 2

/-- The count of the candidates for the orbit in the window, at most.

It adds the members of the core, since a displaced member becomes a candidate. -/
def candidatesAt (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  config.CORE_SIZE.toNat + o.candidates +
    (o.depositCarry + W * activationChurnAt config preset (UInt64.ofNat A)) /
      preset.MIN_ACTIVATION_BALANCE.toNat

/-- What the source and target penalties of the rewards pass take from the core, at most.

A member that misses a flag pays its base reward times the flag's weight over 64.

The base reward is its stake times the factor over the root of the total.

A displaced member can be drawn into the orbit.

It then pays that penalty times the candidates over the orbit size.

The two orbits that the opening state fixes can hold members of the core, in one pass each.

Each holds at most the orbit size times the Izar cap.

So its scaled penalty is the cap times the candidates, since the orbit size cancels.

The total stays above half of the floor, which the penalties themselves must not cut. -/
def flagPenalties (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  (W * o.coreUnslashed * preset.BASE_REWARD_FACTOR.toNat +
      W * displacedStake config preset o W A * preset.BASE_REWARD_FACTOR.toNat *
        candidatesAt config preset o W A / config.ORBIT_SIZE.toNat +
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * preset.BASE_REWARD_FACTOR.toNat *
        candidatesAt config preset o W A) /
    Nat.sqrt (stakeBeforeFlags config preset o W A / 2)

/-- A floor on the total active stake over the window, read from the unslashed core at `x`.

It is the stake before the penalties of the rewards pass, less those penalties.

It is 0 when those penalties would cut the total to half of that stake, or the root is 0. -/
def stakeFloor (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  if Nat.sqrt (stakeBeforeFlags config preset o W A / 2) = 0 ∨
      stakeBeforeFlags config preset o W A / 2 < flagPenalties config preset o W A then 0
  else stakeBeforeFlags config preset o W A - flagPenalties config preset o W A

/-- What the rewards of the members add in one epoch, at most, from the floor on the total.

A base reward per increment is the factor over the root of the total.

So the root of the floor bounds it.

Members earn at most their stake times it.

An orbit member's rewards, and the proposer's share, scale by the candidates over the orbit.

Without a root of the floor the bound is `2^64`, which no growth fits. -/
def memberRewards (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  let root := Nat.sqrt (stakeFloor config preset o W A)
  let candidates := candidatesAt config preset o W A
  if root = 0 then 2 ^ 64 else
    min (2 ^ 64) ((A + candidates * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) *
      preset.BASE_REWARD_FACTOR.toNat / root)

/-- What the attesting stake can reach over `W` epochs, when the churn limits read a stake `A`.

- The opening core, a full orbit at the Izar cap, and the observed terms of the state.
- One more Izar cap, for the overshoot of a consolidation booked after the start.
- Each epoch, the entries, the top-ups and the consolidations that their churns let in.
- Each epoch, the rewards of the members, from the floor on the total.
- Once, the whistleblower rewards of slashings. -/
def stakeGrowth (config : Config) (preset : Preset) (o : StakeObserved) (W A : Nat) : Nat :=
  o.openingCore + config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      o.latent + o.bank + o.depositCarry + o.queuedConsolidations + o.consolidationCarry +
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    W * (exitChurnAt config preset (UInt64.ofNat A) +
      activationChurnAt config preset (UInt64.ofNat A) +
      consolidationChurnAt config preset (UInt64.ofNat A)) +
    W * memberRewards config preset o W A + slashingRewards config preset o W A

/-- The ceiling on the attesting stake over `W` epochs.

It is the least `A` at most the ring capacity that the growth at `A` does not pass.

If there is none, it is the ring capacity, and that fallback is a ceiling too.

The least `A` can also be the ring capacity, so the capacity is not always the fallback.

The fallback happens when the opening stake leaves no room below the capacity.

It also happens when `W` is too long, or a long leak before `x` collapses the floor.

It bounds the stake of a run only under a proof of the growth at each state of the window.

That proof is open (see the header of this module). -/
noncomputable def stakeCeiling (config : Config) (preset : Preset) (o : StakeObserved)
    (W : Nat) : Nat := by
  classical
  exact if h : ∃ A, A ≤ ringCapacity config preset ∧ stakeGrowth config preset o W A ≤ A then
    Nat.find h else ringCapacity config preset

/-! ## What a total at a state of the window must be shown to fit -/

/-- **The total at a state fits the growth if its five parts fit their terms.**

The parts are the opening core with a full orbit and the rise without funding.

They are also the entries into the core and the credits of deposits and consolidations.

The last part is the rewards.

The growth at `A` reads the churn limits at `A`, so it needs `A` to bound each earlier total.

That is the hypothesis of the first-failure induction. -/
theorem total_le_stakeGrowth_of_parts {config : Config} {preset : Preset} {o : StakeObserved}
    {W A total opening rise entries credits rewards : Nat}
    (parts : total ≤ opening + rise + entries + credits + rewards)
    (core : opening ≤ o.openingCore + config.ORBIT_SIZE.toNat *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (latent : rise ≤ o.latent)
    (entered : entries ≤ o.bank + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      W * exitChurnAt config preset (UInt64.ofNat A))
    (credited : credits ≤ o.depositCarry + o.queuedConsolidations + o.consolidationCarry +
      W * (activationChurnAt config preset (UInt64.ofNat A) +
        consolidationChurnAt config preset (UInt64.ofNat A)))
    (paid : rewards ≤ W * memberRewards config preset o W A +
      slashingRewards config preset o W A) :
    total ≤ stakeGrowth config preset o W A := by
  unfold stakeGrowth
  rw [Nat.mul_add, Nat.mul_add] at *
  omega

/-! ## Without wrapping -/

/-- A stake below `2^64` keeps its value as a `Gwei`. -/
theorem toNat_ofNat_stake {A : Nat} (fits : A < 2 ^ 64) : (UInt64.ofNat A).toNat = A :=
  UInt64.toNat_ofNat_of_lt fits

/-- The floor before the penalties of the rewards pass does not grow with the stake read. -/
theorem stakeBeforeFlags_anti (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat)
    {A A' : Nat} (le : A ≤ A') (fits : A' < 2 ^ 64) :
    stakeBeforeFlags config preset o W A' ≤ stakeBeforeFlags config preset o W A := by
  have lower : (UInt64.ofNat A).toNat ≤ (UInt64.ofNat A').toNat := by
    rw [toNat_ofNat_stake (Nat.lt_of_le_of_lt le fits), toNat_ofNat_stake fits]
    exact le
  have exit := Nat.mul_le_mul_left W (exitChurnAt_mono (preset := preset) config lower)
  have consolidation :=
    Nat.mul_le_mul_left W (consolidationChurnAt_mono (preset := preset) config lower)
  unfold stakeBeforeFlags
  split <;> omega

/-- The floor does not grow with the stake read, while the stakes fit a `Gwei`. -/
theorem stakeFloor_anti (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat)
    {A A' : Nat} (le : A ≤ A') (fits : A' < 2 ^ 64) :
    stakeFloor config preset o W A' ≤ stakeFloor config preset o W A := by
  have base := stakeBeforeFlags_anti config preset o W le fits
  have root := Nat.sqrt_le_sqrt (Nat.div_le_div_right (c := 2) base)
  unfold stakeFloor
  by_cases cut : Nat.sqrt (stakeBeforeFlags config preset o W A' / 2) = 0 ∨
      stakeBeforeFlags config preset o W A' / 2 < flagPenalties config preset o W A'
  · simp only [cut, ↓reduceIte]
    exact Nat.zero_le _
  · have positive : 0 < Nat.sqrt (stakeBeforeFlags config preset o W A' / 2) := by omega
    have flags : flagPenalties config preset o W A ≤ flagPenalties config preset o W A' := by
      have lower : (UInt64.ofNat A).toNat ≤ (UInt64.ofNat A').toNat := by
        rw [toNat_ofNat_stake (Nat.lt_of_le_of_lt le fits), toNat_ofNat_stake fits]
        exact le
      have exit := exitChurnAt_mono (preset := preset) config lower
      have activation := activationChurnAt_mono (preset := preset) config lower
      have displaced : displacedStake config preset o W A ≤ displacedStake config preset o W A' :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left W exit) _)
      have count : candidatesAt config preset o W A ≤ candidatesAt config preset o W A' :=
        Nat.add_le_add_left (Nat.div_le_div_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left W activation) _)) _
      have scaled : W * displacedStake config preset o W A * preset.BASE_REWARD_FACTOR.toNat *
              candidatesAt config preset o W A / config.ORBIT_SIZE.toNat ≤
          W * displacedStake config preset o W A' * preset.BASE_REWARD_FACTOR.toNat *
              candidatesAt config preset o W A' / config.ORBIT_SIZE.toNat :=
        Nat.div_le_div_right
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left W displaced)) count)
      have opening : 2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * preset.BASE_REWARD_FACTOR.toNat *
          candidatesAt config preset o W A ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat *
          preset.BASE_REWARD_FACTOR.toNat * candidatesAt config preset o W A' :=
        Nat.mul_le_mul_left _ count
      have numerator : W * o.coreUnslashed * preset.BASE_REWARD_FACTOR.toNat +
            W * displacedStake config preset o W A * preset.BASE_REWARD_FACTOR.toNat *
              candidatesAt config preset o W A / config.ORBIT_SIZE.toNat +
            2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * preset.BASE_REWARD_FACTOR.toNat *
              candidatesAt config preset o W A ≤
          W * o.coreUnslashed * preset.BASE_REWARD_FACTOR.toNat +
            W * displacedStake config preset o W A' * preset.BASE_REWARD_FACTOR.toNat *
              candidatesAt config preset o W A' / config.ORBIT_SIZE.toNat +
            2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * preset.BASE_REWARD_FACTOR.toNat *
              candidatesAt config preset o W A' := by omega
      unfold flagPenalties
      exact Nat.le_trans (Nat.div_le_div_right numerator) (Nat.div_le_div_left root positive)
    have half : stakeBeforeFlags config preset o W A' / 2 ≤
        stakeBeforeFlags config preset o W A / 2 := Nat.div_le_div_right base
    have kept : ¬(Nat.sqrt (stakeBeforeFlags config preset o W A / 2) = 0 ∨
        stakeBeforeFlags config preset o W A / 2 < flagPenalties config preset o W A) := by
      omega
    simp only [cut, kept, ↓reduceIte]
    omega

/-- The rewards bound does not shrink as the stake read grows, while the stakes fit a `Gwei`. -/
theorem memberRewards_mono (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat)
    {A A' : Nat} (le : A ≤ A') (fits : A' < 2 ^ 64) :
    memberRewards config preset o W A ≤ memberRewards config preset o W A' := by
  have lower : (UInt64.ofNat A).toNat ≤ (UInt64.ofNat A').toNat := by
    rw [toNat_ofNat_stake (Nat.lt_of_le_of_lt le fits), toNat_ofNat_stake fits]
    exact le
  have floor := Nat.sqrt_le_sqrt (stakeFloor_anti config preset o W le fits)
  have activation := activationChurnAt_mono (preset := preset) config lower
  unfold memberRewards
  simp only
  by_cases small : Nat.sqrt (stakeFloor config preset o W A') = 0
  · simp only [small, ↓reduceIte]
    split <;> first | exact Nat.le_refl _ | exact Nat.min_le_left _ _
  · have large : Nat.sqrt (stakeFloor config preset o W A) ≠ 0 := by omega
    simp only [small, large, ↓reduceIte]
    refine Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) ?_⟩
    have count : candidatesAt config preset o W A ≤ candidatesAt config preset o W A' :=
      Nat.add_le_add_left (Nat.div_le_div_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left W activation) _)) _
    have scaled := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat count
    exact Nat.div_le_div
      (Nat.mul_le_mul_right _ (by omega)) floor (by omega)

/-- The slashing rewards bound does not shrink as the stake read grows. -/
theorem slashingRewards_mono (config : Config) (preset : Preset) (o : StakeObserved) (W : Nat)
    {A A' : Nat} (le : A ≤ A') (fits : A' < 2 ^ 64) :
    slashingRewards config preset o W A ≤ slashingRewards config preset o W A' := by
  have lower : (UInt64.ofNat A).toNat ≤ (UInt64.ofNat A').toNat := by
    rw [toNat_ofNat_stake (Nat.lt_of_le_of_lt le fits), toNat_ofNat_stake fits]
    exact le
  have activation := activationChurnAt_mono (preset := preset) config lower
  have consolidation := consolidationChurnAt_mono (preset := preset) config lower
  unfold slashingRewards
  apply Nat.div_le_div_right
  have := Nat.mul_le_mul_left W (Nat.add_le_add_right (Nat.add_le_add activation consolidation)
    (memberIssuanceAt preset (2 ^ 64)))
  omega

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
  have rewards := Nat.mul_le_mul_left W (memberRewards_mono config preset o W le fits)
  have slashing := slashingRewards_mono config preset o W le fits
  unfold stakeGrowth
  have first := Nat.mul_le_mul_left W
    (Nat.add_le_add (Nat.add_le_add exit activation) consolidation)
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
