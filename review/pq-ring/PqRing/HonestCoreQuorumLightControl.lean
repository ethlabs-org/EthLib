import EthLib.Consensus.Proofs.HonestCoreQuorumLight

/-!
# Mainnet figures of the honest core quorum for light cores

This is the control of pq-orbit-swarm task 458.

`quorum_of_genesis_top` charges, beyond twice the core, `K' = 5a + 5C + 3 · top + 10R + 6F`.

Here `a` is the carry at `x`, `C` the entry churn cap, and `top` the largest stake of `N` members.

With no rise and no fall, an honest share `h` meets it when `(3h − 2) · B ≥ K'`, for core stake `B`.

Each theorem below decides that inequality on numbers, at per mille brackets.

The sizes are read from `Config.mainnet` (`CORE_SIZE = 6,144`, `ORBIT_SIZE = 2,048` in this base).

The rows at `CORE_SIZE = 7,168` use that size as a literal.

The port of pq-orbit fb56b74f1 has not landed.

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

/-- Whether an honest share of `p` per mille of core stake `B` meets the charge `K`. -/
def meets (p B K : Nat) : Bool :=
  decide (2000 * B + 1000 * K ≤ 3 * p * B)

/-- **A core of 32 ETH validators at `CORE_SIZE = 6,144`, read from `Config.mainnet`.**

With no carry it needs 71.3% honest stake (713 per mille meets, 712 does not).

With the carry at its bound of `3 · 2,048 ETH` it needs 76.5%. -/
theorem light_core_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := 32 * 10 ^ 9
    let B := c * w
    let top := slotMembers c * w
    c = 6144 ∧
      meets 713 B (charge 0 top) = true ∧ meets 712 B (charge 0 top) = false ∧
      meets 765 B (charge (6144 * 10 ^ 9) top) = true ∧
      meets 764 B (charge (6144 * 10 ^ 9) top) = false := by
  decide +kernel

#print axioms light_core_mainnet

/-- **A core of 32 ETH validators at `CORE_SIZE = 7,168`** (pq-orbit fb56b74f1, not yet ported).

With no carry it needs 70.7%, and with the carry at its bound 75.1%. -/
theorem light_core_7168 :
    let c := 7168
    let w := 32 * 10 ^ 9
    let B := c * w
    let top := (c + 1024 + 31) / 32 * w
    meets 707 B (charge 0 top) = true ∧ meets 706 B (charge 0 top) = false ∧
      meets 751 B (charge (6144 * 10 ^ 9) top) = true ∧
      meets 750 B (charge (6144 * 10 ^ 9) top) = false := by
  decide +kernel

#print axioms light_core_7168

/-- **A mixed core, 10% of its members at the cap and the rest at 32 ETH.**

The capped members outnumber a slot's members, so the top stake is `N` members at the cap.

At `CORE_SIZE = 6,144` from `Config.mainnet` no honest share meets either charge, with no carry.

At `CORE_SIZE = 7,168` it needs 98.1% with no carry and 98.7% at the carry bound.

There the cap form of `quorum_of_genesis` needs 98.1% and 98.3%, so it charges less.

So the source weights help only a core whose heaviest `N` members are light. -/
theorem mixed_core_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    let heavy := c / 10
    let B := heavy * cap + (c - heavy) * (32 * 10 ^ 9)
    let top := slotMembers c * cap
    c = 6144 ∧ slotMembers c ≤ heavy ∧ meets 1000 B (charge 0 top) = false ∧
      meets 1000 B (capCharge 0 top) = false ∧
      (let c' := 7168
       let heavy' := c' / 10
       let B' := heavy' * cap + (c' - heavy') * (32 * 10 ^ 9)
       let top' := (c' + 1024 + 31) / 32 * cap
       meets 981 B' (charge 0 top') = true ∧ meets 980 B' (charge 0 top') = false ∧
         meets 987 B' (charge (6144 * 10 ^ 9) top') = true ∧
         meets 986 B' (charge (6144 * 10 ^ 9) top') = false ∧
         meets 981 B' (capCharge 0 top') = true ∧ meets 980 B' (capCharge 0 top') = false ∧
         meets 983 B' (capCharge (6144 * 10 ^ 9) top') = true ∧
         meets 982 B' (capCharge (6144 * 10 ^ 9) top') = false) := by
  decide +kernel

#print axioms mixed_core_mainnet

end EthLib.Consensus.HonestCoreQuorumLightControl
