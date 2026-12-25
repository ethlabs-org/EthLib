module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
public import EthLib.Consensus.Proofs.RingGrowth

/-!
# The parts of the ceiling on the attesting stake

`ringCeiling` bounds the attesting stake of a window if some facts about runs hold.

This module states them as propositions.

**None of them is proved here.**

- `RingSplit`: the ring's stake is the ring at `x`, what entered and what was credited.
- `RingFunded`: what the ring's members were credited.
- `SeatsUplifted`: the candidates per orbit seat.
- `WindowPaid`: the rewards and the whistleblower payments.
- `TotalFloored`: a floor on the total active stake, which the rewards read.

`ringStake_le_growth` derives the growth bound from them.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- `TailCeiling` of `WindowExits`, copied for this check only. -/
def TailCeiling {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) : Prop :=
  (∀ {m : ForkedBeaconState preset} (pre : Run config checks x m) (post : Run config checks m u),
    pre.append post = tail →
      ∀ total, getTotalActiveBalance m.state = .ok total → total.toNat ≤ A.toNat) ∧
  (∀ {fork : Fork} {mid update : BeaconState preset fork},
    Models.Network.Run.UpdateAt tail mid update →
    ∀ total, getTotalActiveBalance update = .ok total → total.toNat ≤ A.toNat)

/-- `TailCeiling` for each part of a run that ends before the run does.

The end is left out, since its bound is what the parts prove.

Every churn that a later total reads was read at such a part. -/
def BoundedBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail → TailCeiling pre A

/-- The total active stake is at least `T` at each state of a run before its end. -/
def FlooredBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (T : Nat) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat

/-- The positions of the attesting set of the current epoch. -/
def ringPositions (y : ForkedBeaconState preset) (pq : .pq ≤ y.fork) : Finset Nat :=
  corePositions y pq (getCurrentEpoch y.state) ∪ orbitPositions y pq (getCurrentEpoch y.state)

/-- A statement on each tail from a PQ state of a run from genesis.

It may assume the ceiling only before the end of the tail. -/
def OnWindow (config : Config) (checks : SignatureChecks) (preset : Preset)
    (claim : ∀ {x y : ForkedBeaconState preset} (_ : Run config checks x y)
      (_ : .pq ≤ x.fork) (_ : .pq ≤ y.fork) (_ : Nat) (_ : Nat) (_ : List (BalanceEvent preset)),
      Prop) : Prop :=
  ∀ {g x y : ForkedBeaconState preset}, Genesis config checks g → Run config checks g x →
    ∀ (tail : Run config checks x y) (px : .pq ≤ x.fork) (py : .pq ≤ y.fork) (high A : Nat)
      (events : List (BalanceEvent preset)),
      A < 2 ^ 64 → (getCurrentEpoch y.state).toNat ≤ high + 1 →
      tail.balanceEvents high = .ok events → BoundedBefore tail (UInt64.ofNat A) →
      claim tail px py (high + 1 - (getCurrentEpoch x.state).toNat) A events

/-- **S2.** The total of a later state splits into the ring at `x`, entrants and credits. -/
def RingSplit (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py W A events =>
    ∑ i ∈ ringPositions y py, effectiveAt y i ≤
      (stakeSeen config x px).ring + preset.upwardBand * config.CORE_SIZE.toNat +
        entriesWithin config preset (stakeSeen config x px) W A +
        ∑ i ∈ ringPositions y py, credits i events

/-- The credits of the events of one source, over all keys. -/
def creditsOf (source : BalanceSource) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.credits else 0).sum

/-- **S3.** The ring's members gain at most deposits, consolidations and what is newly paid.

A source moves at most its booked price, the upward band and its own credits since the booking.

Along a chain, each credit goes back to the booking or the credit that paid it.

The booked amounts are read by the epoch of the consolidation queue, not by the time of booking.

A source can pass on what it earned, and it has left the ring by then.

So a reward counts once, for the source or for a member. -/
def RingFunded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py W A events =>
    ∑ i ∈ ringPositions y py, credits i events ≤
      fundedWithin config preset (stakeSeen config x px) W A +
        creditsOf .rewards events + creditsOf .slashings events

/-- **S4.** The orbit of each later epoch has at most this many candidates per seat. -/
def SeatsUplifted (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py W _ _ =>
    ∀ epoch set, getAttestingSet y.state py epoch = .ok set →
      set.orbitCandidateCount.toNat ≤
        upliftWithin config preset (stakeSeen config x px) W * set.orbit.data.size

/-- **S5, S6.** Rewards and whistleblower payments, given a floor `T` on the total.

The root of the floor must pass what rewards on earlier rewards use up. -/
def WindowPaid (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} tail px _ W A events =>
    let o := stakeSeen config x px
    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →
      creditsOf .rewards events ≤
          paidWithin config preset o W A (Nat.sqrt T) ∧
        creditsOf .slashings events ≤
          slashingWithin config preset o W A (Nat.sqrt T)

/-- **S7.** The total active stake stays above the floor, for every divisor from 2 on. -/
def TotalFloored (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px _ W A _ =>
    ∀ d, 2 ≤ d → ∀ total, getBaseRewardTotal config y.state = .ok total →
      totalFloor config preset d (stakeSeen config x px) W A ≤ total.toNat

/-- **The parts fit the growth**, at a state whose earlier totals stay above the floor. -/
theorem ringStake_le_growth (split : Split config checks preset)
    (funded : Funded config checks preset) (paid : Paid config checks preset)
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    (py : .pq ≤ y.fork) {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events) (bounded : BoundedBefore tail (UInt64.ofNat A))
    (total : ∑ i ∈ ringPositions y py, effectiveAt y i < 2 ^ 64)
    (floor : FlooredBefore tail (totalFloor config preset floorDivisor (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A)) :
    ∑ i ∈ ringPositions y py, effectiveAt y i ≤
      ringGrowth config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A := by
  have one := split genesis shared tail px py high A events fits cover replayed bounded
  have two := funded genesis shared tail px py high A events fits cover replayed bounded
  by_cases enough : rootSpend config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) <
      Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A)
  · obtain ⟨three, four⟩ :=
      paid genesis shared tail px py high A events fits cover replayed bounded _ enough floor
    unfold ringGrowth
    dsimp only at one two three four ⊢
    omega
  · -- Without enough root the growth passes every total.
    have full : paidWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A
        (Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A)) = 2 ^ 64 := by
      unfold paidWithin
      exact ite_eq_left (Nat.le_of_not_lt enough)
    unfold ringGrowth
    dsimp only
    omega

end EthLib.Consensus.DirectSafety
