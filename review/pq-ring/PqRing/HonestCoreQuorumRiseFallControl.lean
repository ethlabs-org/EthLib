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

Task 459's terms are taken as zero, and `x` is the first state of an epoch.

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

/-- **A core of 32 ETH validators fails at every honest share at the carry bound.**

The band is 10,752 ETH. With no carry the core needs 95.7% honest stake (957 meets, 956 does not).

With the carry at 512 ETH it needs 96.0%. At the carry bound even a fully honest core fails. -/
theorem drift_core_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    let B := c * w
    let top := slotMembers c * w
    band = 10752 * 10 ^ 9 ∧
      meets 957 B (driftCharge 0 top) = true ∧ meets 956 B (driftCharge 0 top) = false ∧
      meets 960 B (driftCharge (512 * 10 ^ 9) top) = true ∧
      meets 959 B (driftCharge (512 * 10 ^ 9) top) = false ∧
      meets 1000 B (driftCharge carryBound top) = false := by
  decide +kernel

#print axioms drift_core_mainnet

/-- **A fully honest 32 ETH core has 30,208 ETH of slack at no carry.**

So it meets the margin only while `5a + 10 X_R + 6 X_F ≤ 30,208 ETH`. -/
theorem drift_core_slack :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    3 * (c * w) = 2 * (c * w) + driftCharge 0 (slotMembers c * w) + 30208 * 10 ^ 9 := by
  decide +kernel

#print axioms drift_core_slack

/-- **A capped core needs 70.7% honest stake with no carry, and 70.8% at the carry bound.** -/
theorem drift_capped_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 2048 * 10 ^ 9
    let B := c * w
    let top := slotMembers c * w
    meets 707 B (driftCharge 0 top) = true ∧ meets 706 B (driftCharge 0 top) = false ∧
      meets 708 B (driftCharge carryBound top) = true ∧
      meets 707 B (driftCharge carryBound top) = false := by
  decide +kernel

#print axioms drift_capped_mainnet

/-- **Task 459's penalty price over the window, `Pen = 2 · epochPenaltyPrice … 2`, in whole ETH.**

The base-reward total is 34 million ETH and the scores start at zero.

The eligible weight `E` is the 32 ETH core's stake or `CORE_SIZE` validators at the cap.

The orbit uplift `U` is 1, or 1,036 for about 1.06 million candidates on 1,024 seats.

At `K · MAX_EFFECTIVE_BALANCE_ELECTRA` and `U = 1,036`, `6 · Pen` is above the 32 ETH slack. -/
theorem penalty_price_mainnet :
    let pen (E U : Nat) := 2 * epochPenaltyPrice Preset.mainnet Config.mainnet E
      (34000000 * 10 ^ 9) U 0 2 / 10 ^ 9
    let core := Config.mainnet.CORE_SIZE.toNat
    pen (core * 32 * 10 ^ 9) 1036 = 105 ∧ pen (core * 2048 * 10 ^ 9) 1 = 10 ∧
      pen (core * 2048 * 10 ^ 9) 1036 = 6766 ∧ 30208 < 6 * 6766 := by
  decide +kernel

#print axioms penalty_price_mainnet

end EthLib.Consensus.HonestCoreQuorumRiseFallControl
