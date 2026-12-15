import EthLib.Consensus.Proofs.HonestCoreQuorumBand
import EthLib.Consensus.Proofs.StakeFall.Window

/-!
# Mainnet figures of the honest core quorum, with each member's movement charged once

This is the control of pq-orbit-swarm task 471.

`table` decides the smallest honest count of a core that meets each margin, from `Config.mainnet`.

The sizes are `CORE_SIZE = 7,168` and `N = 256` slot members, from `Config.mainnet`.

The churn cap `cc` is `coreEntryChurnCap`, 512 ETH, and the band `w` is `StakeFall.windowTerm`,
1.5 ETH, both read from `Config.mainnet` and `Preset.mainnet`.

Every member of the core weighs the same, 32 ETH or the cap, and `h` of the members are honest.

The old margin is `quorum_of_genesis_top`'s with `R = F = CORE_SIZE · w`, task 457's band.

It is `2B + 5E + 5·cc + 3·top + 10R + 6F ≤ 3H`.

The new margin is `quorum_of_genesis_band`'s with `d v = δmax = w` for every member.

It is `2B + 2(E + cc) + 3·top + 2(w·(CORE_SIZE − h) + CORE_SIZE·w) + w·h + 2·N·w ≤ 3H`.

Both take `R`, `F` and `d` from the band alone; the members' balance changes add to them.

They are arithmetic witnesses, not reached states.

`coefficients` shows the new margin's per-member coefficients are needed, on the quorum itself.
-/

namespace EthLib.Consensus.HonestCoreQuorumBandControl

open Base

/-- The core size, the slot members, the churn cap and the band, from the mainnet config. -/
def c : Nat := Config.mainnet.CORE_SIZE.toNat

/-- The members of a slot's committees: `⌈(CORE_SIZE + ORBIT_SIZE) / 32⌉`. -/
def slotN : Nat :=
  (Config.mainnet.CORE_SIZE.toNat + Config.mainnet.ORBIT_SIZE.toNat +
    (Preset.mainnet.SLOTS_PER_EPOCH.toNat - 1)) / Preset.mainnet.SLOTS_PER_EPOCH.toNat

/-- `coreEntryChurnCap` on mainnet. -/
def cc : Nat := Models.Network.coreEntryChurnCap Config.mainnet Preset.mainnet

/-- The per-member band, `StakeFall.windowTerm` on mainnet. -/
def w : Nat := StakeFall.windowTerm Preset.mainnet

/-- Whether `h` honest members of a core of members at `eb` meet the old margin at carry `E`. -/
def oldMeets (eb E h : Nat) : Bool :=
  let B := c * eb
  let top := slotN * eb
  let R := c * w
  decide (2 * B + 5 * E + 5 * cc + 3 * top + 10 * R + 6 * R ≤ 3 * (h * eb))

/-- Whether `h` honest members of a core of members at `eb` meet the new margin at carry `E`. -/
def newMeets (eb E h : Nat) : Bool :=
  let B := c * eb
  let top := slotN * eb
  decide (2 * B + 2 * (E + cc) + 3 * top +
      (2 * (w * (c - h) + c * w) + w * h + 2 * (slotN * w)) ≤ 3 * (h * eb))

/-- **The smallest honest counts, old and new, at carry 0, 512 ETH and the bound of 6,144 ETH.**

A 32 ETH core needs 6,854 and 6,880 of 7,168 members under the old margin (95.62%, 95.98%).

At the carry bound no honest count meets it.

Under the new margin it needs 5,417, 5,428 and 5,543 (75.57%, 75.73%, 77.33%).

A core at the cap needs 5,064, 5,064 and 5,069 under the old margin (70.65%, 70.65%, 70.72%).

It needs 5,041, 5,041 and 5,043 under the new one (70.33%, 70.33%, 70.35%). -/
theorem table :
    let e := 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    c = 7168 ∧ slotN = 256 ∧ cc = 512 * e ∧ w = 1500000000 ∧ cap = 2048 * e ∧
      oldMeets (32 * e) 0 6854 = true ∧ oldMeets (32 * e) 0 6853 = false ∧
      oldMeets (32 * e) (512 * e) 6880 = true ∧ oldMeets (32 * e) (512 * e) 6879 = false ∧
      oldMeets (32 * e) (6144 * e) 7168 = false ∧
      newMeets (32 * e) 0 5417 = true ∧ newMeets (32 * e) 0 5416 = false ∧
      newMeets (32 * e) (512 * e) 5428 = true ∧ newMeets (32 * e) (512 * e) 5427 = false ∧
      newMeets (32 * e) (6144 * e) 5543 = true ∧ newMeets (32 * e) (6144 * e) 5542 = false ∧
      oldMeets cap 0 5064 = true ∧ oldMeets cap 0 5063 = false ∧
      oldMeets cap (512 * e) 5064 = true ∧ oldMeets cap (512 * e) 5063 = false ∧
      oldMeets cap (6144 * e) 5069 = true ∧ oldMeets cap (6144 * e) 5068 = false ∧
      newMeets cap 0 5041 = true ∧ newMeets cap 0 5040 = false ∧
      newMeets cap (512 * e) 5041 = true ∧ newMeets cap (512 * e) 5040 = false ∧
      newMeets cap (6144 * e) 5043 = true ∧ newMeets cap (6144 * e) 5042 = false := by
  decide +kernel

/-- **The new coefficients are needed: 2 for a non-honest rise, 1 for an honest fall.**

The quorum is `2·S(C) ≤ 3·S(H \ T)`, here a core of an honest member at 3 and another at 1.

It holds with a slack of 1.

A rise of 1 of the other member breaks it, so a rise must cost more than the slack: twice it.

A fall of 2 of the honest member breaks it, and a fall of 1 does not: once it.

An honest member in `T` rising by `m` adds `2m` to the left and nothing to the right, so the
three times its first hop's rise that `charge_le` allows is one more than it needs. -/
theorem coefficients :
    let quorum (core honestOut : Nat) : Bool := decide (2 * core ≤ 3 * honestOut)
    quorum (3 + 1) 3 = true ∧ 3 * 3 - 2 * (3 + 1) = 1 ∧
      quorum (3 + 2) 3 = false ∧
      quorum (2 + 1) 2 = true ∧ quorum (1 + 1) 1 = false := by
  decide +kernel

#print axioms table
#print axioms coefficients

end EthLib.Consensus.HonestCoreQuorumBandControl
