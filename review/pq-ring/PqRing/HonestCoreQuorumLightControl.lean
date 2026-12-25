import EthLib.Consensus.Proofs.HonestCoreQuorumLight

/-!
# Mainnet figures of the honest core quorum for light cores

This is the control of pq-orbit-swarm task 458.

`quorum_of_genesis_top` charges, beyond twice the core, `K' = 5a + 5C + 3 · top + 10R + 6F`.

Here `a` is the carry at `x`, `C` the entry churn cap, and `top` the largest stake of `N` members.

With no rise and no fall, an honest share `h` meets it when `(3h − 2) · B ≥ K'`, for core stake `B`.

Each theorem below decides that inequality on numbers, at per mille brackets.

The sizes are read from `Config.mainnet`: `CORE_SIZE = 7,168`, `ORBIT_SIZE = 1,024` (fb56b74f1).

The former-size rows, `CORE_SIZE = 6,144` and `ORBIT_SIZE = 2,048`, are historical and use literals.

`topStake_le_mul` gives `top ≤ N · 32 ETH` for a core whose weights are at most 32 ETH.

They are arithmetic witnesses, not reached states.
-/

namespace EthLib.Consensus.HonestCoreQuorumLightControl

open Base

/-- The charge beyond twice the core, at no rise and no fall, for carry `a` and top stake `top`. -/
def charge (a top : Nat) : Nat :=
  5 * a + 5 * Models.Network.coreEntryChurnCap Config.mainnet Preset.mainnet + 3 * top

/-- The members of a slot's committees on mainnet: `⌈(CORE_SIZE + ORBIT_SIZE) / 32⌉`. -/
def slotMembers (core : Nat) : Nat :=
  (core + Config.mainnet.ORBIT_SIZE.toNat + (Preset.mainnet.SLOTS_PER_EPOCH.toNat - 1)) /
    Preset.mainnet.SLOTS_PER_EPOCH.toNat

/-- The cap form's charge (task 429), at no rise and no fall, for carry `a` and cap stake `top`. -/
def capCharge (a top : Nat) : Nat :=
  2 * a + 2 * Models.Network.coreEntryChurnCap Config.mainnet Preset.mainnet + 3 * top

/-- The carry bound of task 396, `3 · MAX_EFFECTIVE_BALANCE_IZAR`: 24,576 ETH on mainnet. -/
def carryBound : Nat :=
  3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- Whether an honest share of `p` per mille of core stake `B` meets the charge `K`. -/
def meets (p B K : Nat) : Bool :=
  decide (2000 * B + 1000 * K ≤ 3 * p * B)

/-- **A core of 32 ETH validators at `CORE_SIZE = 7,168`, read from `Config.mainnet`.**

With no carry it needs 71.8% honest stake (718 per mille meets, 717 does not).

With the carry at its bound of `3 · 8,192 ETH` it needs 89.6%. -/
theorem light_core_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    let B := c * w
    let top := slotMembers c * w
    -- The sizes and the carry bound.
    c = 7168 ∧ Config.mainnet.ORBIT_SIZE.toNat = 1024 ∧ carryBound = 24576 * 10 ^ 9 ∧
      -- The least share with no carry.
      meets 718 B (charge 0 top) = true ∧ meets 717 B (charge 0 top) = false ∧
      -- The least share at the carry bound.
      meets 896 B (charge carryBound top) = true ∧
      meets 895 B (charge carryBound top) = false := by
  decide +kernel

#print axioms light_core_mainnet

/-- **Former size: a core of 32 ETH validators at `CORE_SIZE = 6,144`, `ORBIT_SIZE = 2,048`.**

Those were the sizes before pq-orbit fb56b74f1; this row is historical arithmetic on literal sizes.

The churn cap and the carry bound are today's.

With no carry it needs 72.6%, and with the carry at its bound 93.5%. -/
theorem light_core_6144 :
    let c := 6144
    let w := 32 * 10 ^ 9
    let B := c * w
    let top := (c + 2048 + 31) / 32 * w
    -- The least share with no carry.
    meets 726 B (charge 0 top) = true ∧ meets 725 B (charge 0 top) = false ∧
      -- The least share at the carry bound.
      meets 935 B (charge carryBound top) = true ∧
      meets 934 B (charge carryBound top) = false := by
  decide +kernel

#print axioms light_core_6144

/-- **A mixed core, 10% of its members at the cap and the rest at 32 ETH.**

The capped members outnumber a slot's members, so the top stake is `N` members at the cap.

At `CORE_SIZE = 7,168` no honest share meets either charge, even with no carry.

The same holds at the former size `CORE_SIZE = 6,144` (literal).

So both forms help only a core whose heaviest `N` members are light. -/
theorem mixed_core_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let heavy := c / 10
    let B := heavy * cap + (c - heavy) * (32 * 10 ^ 9)
    let top := slotMembers c * cap
    -- The capped members fill a whole slot.
    c = 7168 ∧ slotMembers c ≤ heavy ∧
      -- Full honesty meets neither charge.
      meets 1000 B (charge 0 top) = false ∧ meets 1000 B (capCharge 0 top) = false ∧
      -- Nor does it at the former size.
      (let c' := 6144
       let heavy' := c' / 10
       let B' := heavy' * cap + (c' - heavy') * (32 * 10 ^ 9)
       let top' := (c' + 2048 + 31) / 32 * cap
       meets 1000 B' (charge 0 top') = false ∧ meets 1000 B' (capCharge 0 top') = false) := by
  decide +kernel

#print axioms mixed_core_mainnet

end EthLib.Consensus.HonestCoreQuorumLightControl
