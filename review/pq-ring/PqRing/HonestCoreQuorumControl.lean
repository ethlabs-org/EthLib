import EthLib.Consensus.Proofs.HonestCoreQuorum

/-!
# Some last-slot charge of the honest core quorum cannot be dropped

This is the control of pq-orbit-swarm task 429.

`quorum_of_x` asks a margin at `x` beyond twice the core and the update budget.

It also counts three times the stake of the last slot's committee members, `3NM`.

`last_slot_term_needed` is an arithmetic separator on mainnet sizes, read from `Config.mainnet`.

Take a full core of `CORE_SIZE` members at `MAX_EFFECTIVE_BALANCE_IZAR`, and `h` honest members.

Then `3h` meets the sketch's margin, twice the core plus twice the carry bound and the churn cap.

Yet removing four honest members, as the committees of one slot can, leaves less than two thirds.

So a margin with no last-slot charge does not give the premise of `plausible_liveness_pq`.

It does not show that the whole `3NM` term is needed.

It is a witness on numbers, not a reached state.

`honestCoreMargin_mainnet` checks only the constants that the PQ-FORK figures use.
-/

namespace EthLib.Consensus.HonestCoreQuorumControl

open Base

/-- **Without the last slot's term the margin does not give the quorum.**

With `c = CORE_SIZE`, `w = MAX_EFFECTIVE_BALANCE_IZAR` and `h = ⌊2c/3⌋ + 3` honest members:

- `3hw ≥ 2cw + 2(3w + coreEntryChurnCap)`, the sketch's margin with the carry below `3w`;
- `3(h - 4)w < 2cw`, so four honest members in the last slot's committees break the quorum.

The core and orbit sizes are read from `Config.mainnet`. -/
theorem last_slot_term_needed :
    let c := Config.mainnet.CORE_SIZE.toNat
    let w := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let h := 2 * c / 3 + 3
    2 * (c * w) + 2 * (3 * w + Models.Network.coreEntryChurnCap Config.mainnet Preset.mainnet) ≤
        3 * (h * w) ∧
      ¬ 2 * (c * w) ≤ 3 * ((h - 4) * w) := by
  decide +kernel

#print axioms last_slot_term_needed

/-- **The mainnet margin of `quorum_of_genesis`, with no rise or fall.**

The slot's committees hold `N = ⌈(CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH⌉ = 256` members.

The margin beyond twice the core is `2(3w + coreEntryChurnCap) + 3Nw`, with `w` the cap.

That is 6,344,704 ETH, of which 6,291,456 ETH is the last slot's term.

At the sizes of this base, `CORE_SIZE = 7,168` and `ORBIT_SIZE = 1,024`. -/
theorem honestCoreMargin_mainnet :
    let c := Config.mainnet.CORE_SIZE.toNat
    let o := Config.mainnet.ORBIT_SIZE.toNat
    let slots := Preset.mainnet.SLOTS_PER_EPOCH.toNat
    let w := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let n := (c + o + (slots - 1)) / slots
    -- The core size, the orbit size and the members of a slot.
    c = 7168 ∧ o = 1024 ∧ n = 256 ∧
      -- The whole margin beyond twice the core.
      2 * (3 * w + Models.Network.coreEntryChurnCap Config.mainnet Preset.mainnet) + 3 * (n * w) =
        6344704 * 10 ^ 9 ∧
      -- The last slot's part of it.
      3 * (n * w) = 6291456 * 10 ^ 9 := by
  decide +kernel

#print axioms honestCoreMargin_mainnet

end EthLib.Consensus.HonestCoreQuorumControl
