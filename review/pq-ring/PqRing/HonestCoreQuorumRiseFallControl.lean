import PqRing.HonestCoreQuorumLightControl
import EthLib.Consensus.Proofs.StakeFall.Window
import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing

/-!
# Mainnet figures of the honest core quorum with its rise and fall

This is the control of pq-orbit-swarm task 457.

With `R` and `F` discharged, `quorum_of_genesis_top` charges `K' + 10R + 6F` beyond twice the core.

`K' = 5a + 5C + 3 · top` is task 458's charge (`HonestCoreQuorumLightControl.charge`).

Both `R` and `F` contain the band `CORE_SIZE · windowTerm`, 10,752 ETH on mainnet.

Each theorem below decides the margin with `R` and `F` at that band alone, at per mille brackets.

Task 459's terms are zero unless a theorem prices them, and `x` is the first state of an epoch.

They are arithmetic witnesses, not reached states.
-/

namespace EthLib.Consensus.HonestCoreQuorumRiseFallControl

open Base HonestCoreQuorumLightControl

/-- The band that `R` and `F` each charge: `CORE_SIZE · windowTerm` from `Config.mainnet`. -/
def band : Nat :=
  Config.mainnet.CORE_SIZE.toNat * StakeFall.windowTerm Preset.mainnet

/-- The charge beyond twice the core, with `R = F = band`, for carry `a` and top stake `top`. -/
def driftCharge (a top : Nat) : Nat :=
  charge a top + 10 * band + 6 * band

/-- **For a core of 32 ETH validators the bound gives no honest share at the carry bound.**

The band is 10,752 ETH. With no carry the core needs 96.8% honest stake (968 meets, 967 does not).

With the carry at 2,048 ETH it needs 98.3%. At the carry bound the bound gives no share. -/
theorem drift_core_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    let B := c * w
    let top := slotMembers c * w
    -- The band.
    band = 10752 * 10 ^ 9 ∧
      -- The least share with no carry.
      meets 968 B (driftCharge 0 top) = true ∧ meets 967 B (driftCharge 0 top) = false ∧
      -- The least share at a carry of 2,048 ETH.
      meets 983 B (driftCharge (2048 * 10 ^ 9) top) = true ∧
      meets 982 B (driftCharge (2048 * 10 ^ 9) top) = false ∧
      -- No share at the carry bound.
      meets 1000 B (driftCharge carryBound top) = false := by
  decide +kernel

#print axioms drift_core_mainnet

/-- **A fully honest 32 ETH core has 22,528 ETH of slack at no carry.**

So it meets the margin only while `5a + 10 X_R + 6 X_F ≤ 22,528 ETH`. -/
theorem drift_core_slack :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    3 * (c * w) = 2 * (c * w) + driftCharge 0 (slotMembers c * w) + 22528 * 10 ^ 9 := by
  decide +kernel

#print axioms drift_core_slack

/-- **A capped core needs 70.4% honest stake with no carry, and 70.5% at the carry bound.** -/
theorem drift_capped_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let B := c * w
    let top := slotMembers c * w
    -- The least share with no carry.
    meets 704 B (driftCharge 0 top) = true ∧ meets 703 B (driftCharge 0 top) = false ∧
      -- The least share at the carry bound.
      meets 705 B (driftCharge carryBound top) = true ∧
      meets 704 B (driftCharge carryBound top) = false := by
  decide +kernel

#print axioms drift_capped_mainnet

/-- **Task 459's penalty price over the window, `Pen = 2 · epochPenaltyPrice E O … 2`, in ETH.**

The base-reward total is 34 million ETH and the scores start at zero.

`E` bounds any `CORE_SIZE` positions, so it is `CORE_SIZE · MAX_EFFECTIVE_BALANCE_IZAR`.

`O` bounds their weight in the previous orbit: zero, the orbit at 32 ETH or at the cap, or `E`.

The orbit uplift `U` is 1,036, about 1.06 million candidates on 1,024 seats.

With the orbit at 32 ETH, `6 · Pen` is within the 32 ETH core's slack of 22,528 ETH.

With the orbit at the cap, the headline, it is above it, at 23,406 ETH.

So it is at `O = E`, the plain `_card` form. -/
theorem penalty_price_mainnet :
    let pen (E O : Nat) := 2 * epochPenaltyPrice Preset.mainnet Config.mainnet E O
      (34000000 * 10 ^ 9) 1036 0 2 / 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let E := Config.mainnet.CORE_SIZE.toNat * cap
    let orbit := Config.mainnet.ORBIT_SIZE.toNat
    -- The price in ETH at each weight of the previous orbit.
    pen E 0 = 40 ∧ pen E (orbit * 32 * 10 ^ 9) = 55 ∧ pen E (orbit * cap) = 3901 ∧
      -- At the `_card` form, and whether six prices fit the slack of 22,528 ETH.
      pen E E = 27067 ∧ 6 * 55 ≤ 22528 ∧ 22528 < 6 * 3901 := by
  decide +kernel

#print axioms penalty_price_mainnet

/-- Task 459's headline window penalty price in Gwei, `Pen = 2 · epochPenaltyPrice E O … 2`.

`E` is `CORE_SIZE` caps and `O` the orbit at the cap, at the inputs of `penalty_price_mainnet`. -/
def penHeadline : Nat :=
  2 * epochPenaltyPrice Preset.mainnet Config.mainnet
    (Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (Config.mainnet.ORBIT_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (34000000 * 10 ^ 9) 1036 0 2

/-- **The headline penalty price is 3,901,156,385,886 Gwei**, about 3,901.16 ETH. -/
theorem penHeadline_eq : penHeadline = 3901156385886 := by
  decide +kernel

#print axioms penHeadline_eq

/-- **With task 459's proposer price in `R`, the bound gives a 32 ETH core no share.**

`B` charges the window's flag credits at task 459's two-epoch price, 7,533.27 ETH.

That is the price of `Run.stepSum_le_window_orbit` for the union of four orbits.

`proposerWindow_mainnet` decides it.

The four-orbit size assumes that `Orb` covers the tail's orbits with `4 · ORBIT_SIZE` positions.

That coverage is an input of `Run.stepSum_le_window_orbit`, not proved here.

The window has no slashing, so `B` has no whistleblower part.

`R` charges `B` ten times, and `F` charges the headline penalty price `penHeadline` six times.

That price is about 3,901.16 ETH, charged in full in Gwei.

Even with no carry, no honest share of a 32 ETH core meets it.

A capped core needs 70.4%, and 70.5% at the carry bound. -/
theorem proposer_price_mainnet :
    -- The charge with both prices, then the core size and the two balances.
    let priced (a top : Nat) := driftCharge a top + 10 * 7533271973888 + 6 * penHeadline
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    -- The proposer price, from its source.
    (2 + 2) * proposerListMainnet 4 / 448 = 7533271973888 ∧
      -- A 32 ETH core has no share, even with no carry.
      meets 1000 (c * w) (priced 0 (slotMembers c * w)) = false ∧
      -- A core at the cap with no carry.
      meets 704 (c * cap) (priced 0 (slotMembers c * cap)) = true ∧
      meets 703 (c * cap) (priced 0 (slotMembers c * cap)) = false ∧
      -- A core at the cap at the carry bound.
      meets 705 (c * cap) (priced carryBound (slotMembers c * cap)) = true ∧
      meets 704 (c * cap) (priced carryBound (slotMembers c * cap)) = false :=
  ⟨proposerWindow_mainnet.1, by rw [penHeadline_eq]; decide +kernel⟩

#print axioms proposer_price_mainnet

/-- **A sensitivity at 1,518.01 ETH of block rewards: a 32 ETH core gets no share.**

That holds even with no carry.

Task 492 reprices the proposer term per epoch over attesting-set members.

Its arithmetic gives 1,518.01 ETH over the two-epoch window, against task 459's 7,533.27 ETH.

That is the figure of `proposerTight_mainnet`.

`B` stands for the block rewards in `Cred`. The row takes it at that figure, and the rest as zero.

A capped core needs 70.4%, and 70.5% at the carry bound. -/
theorem proposer_price_492 :
    -- The charge with both prices, then the core size and the two balances.
    let priced (a top : Nat) := driftCharge a top + 10 * 1518006697984 + 6 * penHeadline
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    -- A 32 ETH core has no share, even with no carry.
    meets 1000 (c * w) (priced 0 (slotMembers c * w)) = false ∧
      -- A core at the cap with no carry.
      meets 704 (c * cap) (priced 0 (slotMembers c * cap)) = true ∧
      meets 703 (c * cap) (priced 0 (slotMembers c * cap)) = false ∧
      -- A core at the cap at the carry bound.
      meets 705 (c * cap) (priced carryBound (slotMembers c * cap)) = true ∧
      meets 704 (c * cap) (priced carryBound (slotMembers c * cap)) = false := by
  rw [penHeadline_eq]
  decide +kernel

#print axioms proposer_price_492

end EthLib.Consensus.HonestCoreQuorumRiseFallControl
