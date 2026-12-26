import PqRing.HonestCoreQuorumRiseFallControl
import PqRing.HonestCoreQuorumBandControl
import EthLib.Consensus.Proofs.AccountableSafetyPq.ProposerCreditTight

/-!
# Mainnet figures of the band form of the honest core quorum, read along the run

This is the control of pq-orbit-swarm task 497.

`table` and `table_492` decide the smallest honest count meeting `quorum_of_genesis_band_sums`.

The window term is `w = StakeFall.windowTerm`, 1.5 ETH, once per member and direction, not `2w`.

`upOf_le` bounds the two-hop rise by three rises to the end of a run, each with one window term.

They run from `x`, from `s`, and from `x` to `s`; the two hops' rises sum to one of them, or to 0.

A rise in both hops telescopes to the rise from `x`, and a rise in one hop is that hop's rise.

`downOf_le` does the same for the fall, so the band does not add up across the two hops.

Task 471's `d = 2w` bounds `natDist`, which charges a rise in one hop and a fall in the other.

An honest member in the committees pays its rise three times and its fall once, four terms.

They are arithmetic witnesses, not reached states.
-/

namespace EthLib.Consensus.HonestCoreQuorumBandSumsControl

open Base HonestCoreQuorumBandControl

/-- Whether `h` honest members of a core at `eb` meet the margin at carry `E`.

`B` is the proposer term, charged three times, and `Pen` the penalty term, charged once.

`Cred`, `Par`, `openingSurplus` and `positionsDeficit` are zero.

`B` is a proposer price alone, so the whistleblower part is zero: nothing is newly slashed. -/
def meets (B Pen eb E h : Nat) : Bool :=
  decide (2 * (c * eb) + 2 * (E + cc) + 3 * (slotN * eb) +
    w * (2 * ((c - h) + c) + h + 3 * slotN) + 3 * B + Pen ≤ 3 * (h * eb))

/-- **The figures the tables take, from their sources, in Gwei.**

`B` is 7,533.27 ETH (`proposerWindow_mainnet`) or task 492's 1,518.01 ETH (`proposerTight_mainnet`).

`Pen` is `penHeadline`, about 3,901.16 ETH. -/
theorem sources :
    (2 + 2) * proposerListMainnet 4 / 448 = 7533271973888 ∧
      4 * proposerAttestingList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 1036 / 448 = 1518006697984 ∧
      HonestCoreQuorumRiseFallControl.penHeadline = 3901156385886 :=
  ⟨proposerWindow_mainnet.1, proposerTight_mainnet.2.2.2.2.1,
    HonestCoreQuorumRiseFallControl.penHeadline_eq⟩

/-- **With task 459's proposer price, a 32 ETH core needs 79.85% honest stake at no carry.**

`B` is task 459's two-epoch price over four orbits, 7,533.27 ETH (`proposerWindow_mainnet`).

The four-orbit size assumes that `Orb` covers the tail's orbits with `4 · ORBIT_SIZE` positions.

It also needs no position newly slashed on any qualifying tail, so the whistleblower part is zero.

`Pen` is the headline penalty price `penHeadline`, about 3,901.16 ETH.

The 32 ETH core needs 5,724, 5,766 and 6,229 of 7,168 members.

Those are for a carry of 0, 2,048 ETH and 24,576 ETH.

That is 79.85%, 80.44% and 86.90%.

A capped core needs 5,038, 5,038 and 5,040 (70.28%, 70.28%, 70.31%). -/
theorem table :
    let e := 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let B := (2 + 2) * proposerListMainnet 4 / 448
    let Pen := HonestCoreQuorumRiseFallControl.penHeadline
    -- The cap that the capped rows use.
    cap = 8192 * e ∧
      -- A 32 ETH core: the least honest count at each carry, and one less fails.
      meets B Pen (32 * e) 0 5724 = true ∧ meets B Pen (32 * e) 0 5723 = false ∧
      meets B Pen (32 * e) (2048 * e) 5766 = true ∧ meets B Pen (32 * e) (2048 * e) 5765 = false ∧
      meets B Pen (32 * e) (24576 * e) 6229 = true ∧
      meets B Pen (32 * e) (24576 * e) 6228 = false ∧
      -- A core at the cap: the least honest count at each carry.
      meets B Pen cap 0 5038 = true ∧ meets B Pen cap 0 5037 = false ∧
      meets B Pen cap (2048 * e) 5038 = true ∧ meets B Pen cap (2048 * e) 5037 = false ∧
      meets B Pen cap (24576 * e) 5040 = true ∧ meets B Pen cap (24576 * e) 5039 = false := by
  obtain ⟨hB, -, hPen⟩ := sources
  rw [hB, hPen]
  decide +kernel

/-- **A sensitivity assuming `BlockCreditWithin x 1518006697984`: a 32 ETH core needs 77.27%.**

The figure is `Run.proposerCredits_le_attesting_cap` over two epochs at `U = 1,036`, 1,518.01 ETH.

That bounds actual reward events, while `BlockCreditWithin` bounds task 457's `flagCredit`.

The proved comparison is `credit ≤ flagCredit`, so this price is not yet a producer of the premise.

It assumes the premise directly, so it does not use task 459's four-orbit coverage.

Read as a proposer price alone, it takes no position newly slashed.

The bound of `flagCredit` by this price is task 504's.

The 32 ETH core needs 5,539, 5,581 and 6,043 members at carry 0, 2,048 ETH and 24,576 ETH.

That is 77.27%, 77.86% and 84.31%.

A capped core needs 5,037, 5,037 and 5,039 (70.27%, 70.27%, 70.30%). -/
theorem table_492 :
    let e := 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let B := 4 * proposerAttestingList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 1036 / 448
    let Pen := HonestCoreQuorumRiseFallControl.penHeadline
    -- A 32 ETH core: the least honest count at each carry, and one less fails.
    meets B Pen (32 * e) 0 5539 = true ∧ meets B Pen (32 * e) 0 5538 = false ∧
      meets B Pen (32 * e) (2048 * e) 5581 = true ∧ meets B Pen (32 * e) (2048 * e) 5580 = false ∧
      meets B Pen (32 * e) (24576 * e) 6043 = true ∧
      meets B Pen (32 * e) (24576 * e) 6042 = false ∧
      -- A core at the cap: the least honest count at each carry.
      meets B Pen cap 0 5037 = true ∧ meets B Pen cap 0 5036 = false ∧
      meets B Pen cap (2048 * e) 5037 = true ∧ meets B Pen cap (2048 * e) 5036 = false ∧
      meets B Pen cap (24576 * e) 5039 = true ∧ meets B Pen cap (24576 * e) 5038 = false := by
  obtain ⟨-, hB492, hPen⟩ := sources
  rw [hB492, hPen]
  decide +kernel

#print axioms sources
#print axioms table
#print axioms table_492

end EthLib.Consensus.HonestCoreQuorumBandSumsControl
