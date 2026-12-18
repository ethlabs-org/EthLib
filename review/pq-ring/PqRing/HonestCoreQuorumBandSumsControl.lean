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

`B` is 1,883.32 ETH (`proposerWindow_mainnet`) or task 492's 379.50 ETH (`proposerTight_mainnet`).

`Pen` is `penHeadline`, about 975.29 ETH. -/
theorem sources :
    (2 + 2) * proposerListMainnet 4 / 448 = 1883317993472 ∧
      4 * proposerAttestingList (2048 * 10 ^ 9) (2048 * 10 ^ 9) 1036 / 448 = 379501674496 ∧
      HonestCoreQuorumRiseFallControl.penHeadline = 975289095954 :=
  ⟨proposerWindow_mainnet.1, proposerTight_mainnet.2.2.2.2.1,
    HonestCoreQuorumRiseFallControl.penHeadline_eq⟩

/-- **With task 459's proposer price, a 32 ETH core needs 76.58% honest stake at no carry.**

`B` is task 459's two-epoch price over four orbits, 1,883.32 ETH (`proposerWindow_mainnet`).

The four-orbit size assumes that `Orb` covers the tail's orbits with `4 · ORBIT_SIZE` positions.

It also needs no position newly slashed on any qualifying tail, so the whistleblower part is zero.

`Pen` is the headline penalty price `penHeadline`, about 975.29 ETH.

The 32 ETH core needs 5,489, 5,500 and 5,615 of 7,168 members at carry 0, 512 ETH and 6,144 ETH.

That is 76.58%, 76.73% and 78.33%.

A capped core needs 5,042, 5,043 and 5,044 (70.34%, 70.35%, 70.37%). -/
theorem table :
    let e := 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    let B := (2 + 2) * proposerListMainnet 4 / 448
    let Pen := HonestCoreQuorumRiseFallControl.penHeadline
    cap = 2048 * e ∧
      meets B Pen (32 * e) 0 5489 = true ∧ meets B Pen (32 * e) 0 5488 = false ∧
      meets B Pen (32 * e) (512 * e) 5500 = true ∧ meets B Pen (32 * e) (512 * e) 5499 = false ∧
      meets B Pen (32 * e) (6144 * e) 5615 = true ∧
      meets B Pen (32 * e) (6144 * e) 5614 = false ∧
      meets B Pen cap 0 5042 = true ∧ meets B Pen cap 0 5041 = false ∧
      meets B Pen cap (512 * e) 5043 = true ∧ meets B Pen cap (512 * e) 5042 = false ∧
      meets B Pen cap (6144 * e) 5044 = true ∧ meets B Pen cap (6144 * e) 5043 = false := by
  obtain ⟨hB, -, hPen⟩ := sources
  rw [hB, hPen]
  decide +kernel

/-- **The price at which `blockCreditWithin_of_attesting` gives `BlockCreditWithin` on mainnet.**

The base-reward floor is `T` = 34,000,000 ETH and the orbit uplift `U` = 1,036.

It is the `B` of `table_492`: 379,501,674,496 Gwei, task 492's two-epoch attesting price. -/
theorem price_492 :
    4 * ((Config.mainnet.CORE_SIZE.toNat * capRewardAt Preset.mainnet (34000000 * 10 ^ 9) +
        Config.mainnet.ORBIT_SIZE.toNat *
          (max 1036 1 * capRewardAt Preset.mainnet (34000000 * 10 ^ 9))) *
        flagWeightTotal Fork.pq) / 448 =
      4 * proposerAttestingList (2048 * 10 ^ 9) (2048 * 10 ^ 9) 1036 / 448 := by
  decide +kernel

/-- **With task 492's proposer price, a 32 ETH core needs 75.93% honest stake at no carry.**

`blockCreditWithin_of_attesting` gives `BlockCreditWithin` at this `B` (`price_492`), 379.50 ETH.

It holds under task 492's `floor` (`T` = 34,000,000 ETH) and `uplift` (`U` = 1,036) on the tail.

It also needs `RingWindow` and no position newly slashed, so the whistleblower part is zero.

It does not need task 459's four-orbit coverage.

The 32 ETH core needs 5,443, 5,453 and 5,569 members at carry 0, 512 ETH and 6,144 ETH.

That is 75.93%, 76.07% and 77.69%.

A capped core needs 5,042, 5,042 and 5,044 (70.34%, 70.34%, 70.37%). -/
theorem table_492 :
    let e := 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    let B := 4 * proposerAttestingList (2048 * 10 ^ 9) (2048 * 10 ^ 9) 1036 / 448
    let Pen := HonestCoreQuorumRiseFallControl.penHeadline
    meets B Pen (32 * e) 0 5443 = true ∧ meets B Pen (32 * e) 0 5442 = false ∧
      meets B Pen (32 * e) (512 * e) 5453 = true ∧ meets B Pen (32 * e) (512 * e) 5452 = false ∧
      meets B Pen (32 * e) (6144 * e) 5569 = true ∧
      meets B Pen (32 * e) (6144 * e) 5568 = false ∧
      meets B Pen cap 0 5042 = true ∧ meets B Pen cap 0 5041 = false ∧
      meets B Pen cap (512 * e) 5042 = true ∧ meets B Pen cap (512 * e) 5041 = false ∧
      meets B Pen cap (6144 * e) 5044 = true ∧ meets B Pen cap (6144 * e) 5043 = false := by
  obtain ⟨-, hB492, hPen⟩ := sources
  rw [hB492, hPen]
  decide +kernel

#print axioms sources
#print axioms table
#print axioms table_492
#print axioms price_492

end EthLib.Consensus.HonestCoreQuorumBandSumsControl
