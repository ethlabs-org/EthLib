import PqRing.HonestCoreQuorumRiseFallControl
import PqRing.HonestCoreQuorumBandControl
import EthLib.Consensus.Proofs.AccountableSafetyPq.ProposerCreditTight
import EthLib.Consensus.Proofs.CoreCredits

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

`table_coreCredits` does the same with the credits of `coreCreditPrice`, which a run bounds.

They are arithmetic witnesses, not reached states.
-/

namespace EthLib.Consensus.HonestCoreQuorumBandSumsControl

open Base HonestCoreQuorumBandControl

/-- Whether `h` honest members of a core at `eb` meet the margin at carry `E`.

`B` is the credit term, charged three times, and `Pen` the penalty term, charged once.

`Par` is zero, and so are the surplus below the maximum and the deficit at `x`.

At the first state of an epoch of a run from genesis those two are zero.

`quorum_of_genesis_band_sums_of_coreCredits_of_epochStart` proves that.

In `table` and `table_492` `B` is a proposer price alone, so there nothing is newly slashed.

In `table_coreCredits` it is all of `coreCreditPrice`, with the slashing rewards. -/
def meets (B Pen eb E h : Nat) : Bool :=
  decide (2 * (c * eb) + 2 * (E + cc) + 3 * (slotN * eb) +
    w * (2 * ((c - h) + c) + h + 3 * slotN) + 3 * B + Pen ≤ 3 * (h * eb))

/-- **`meets` gives the margin of the quorum from the first state of an epoch.**

`C` is a full core of members at `eb` each, and `H` its honest part.

The conclusion is the `margin` of `quorum_of_genesis_band_sums_of_coreCredits_of_epochStart`.

There `B` is the credits, `Pen` the penalties, and the partial withdrawals are zero.

This is arithmetic only: that `B` and `Pen` bound a run is a premise of the quorum. -/
theorem margin_of_meets {weight : ValidatorIndex → Nat} {C H : Finset ValidatorIndex}
    {B Pen eb E : Nat} (part : H ⊆ C) (size : C.card = c) (equal : ∀ v ∈ C, weight v = eb)
    (enough : meets B Pen eb E H.card = true) :
    2 * Models.stake weight C + 2 * (E + cc) + 3 * topStake weight C slotN +
      (w * (2 * ((C \ H).card + c) + H.card + 3 * slotN) + 3 * B + Pen) ≤
        3 * Models.stake weight H := by
  -- A set of core members holds `eb` for each of them.
  have held : ∀ S ⊆ C, Models.stake weight S = S.card * eb := fun S sub => by
    unfold Models.stake
    rw [Finset.sum_congr rfl fun v member => equal v (sub member), Finset.sum_const, smul_eq_mul]
  have top : topStake weight C slotN ≤ slotN * eb := by
    unfold topStake
    refine Finset.sup_le fun S member => ?_
    obtain ⟨sub, small⟩ := Finset.mem_filter.mp member
    rw [held S (Finset.mem_powerset.mp sub)]
    exact Nat.mul_le_mul_right _ small
  rw [held C (Finset.Subset.refl C), held H part, size, Finset.card_sdiff_of_subset part, size]
  simp only [meets, decide_eq_true_eq] at enough
  omega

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

/-- **Sensitivity, 1518006697984 Gwei of block rewards: a 32 ETH core needs 77.27%.**

The figure is `Run.proposerCredits_le_attesting_cap` over two epochs at `U = 1,036`, 1,518.01 ETH.

That theorem bounds the rewards that a run's blocks pay, which are a part of `Cred`.

The row takes the figure as given, and the rest of `Cred` as zero.

So it counts no reward for a slashing.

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

/-- The credits that `coreCreditPrice` charges, for a slashing term `slash`, in Gwei.

`queued` sources with reserves of `due` in all can withdraw by epoch `x + 2`.

The deposit churn left over at `x` is zero, and the orbits have 1,036 candidates a seat. -/
def credited (members queued due slash : Nat) : Nat :=
  windowRewardPrice Preset.mainnet Config.mainnet (34000000 * 10 ^ 9) 1036 2 (members + queued) +
    slash + (2 * depositChurnCap Config.mainnet .pq + due)

/-- The rewards that `coreCreditPrice` charges at 34 million ETH of total stake, in Gwei. -/
theorem rewards_mainnet :
    windowRewardPrice Preset.mainnet Config.mainnet (34000000 * 10 ^ 9) 1036 2 (14336 + 100) =
        6863458050094 ∧
      windowRewardPrice Preset.mainnet Config.mainnet (34000000 * 10 ^ 9) 1036 2 (7680 + 100) =
        6830338698822 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [windowRewardPrice, blockRewardPrice, epochRewardPrice, flagRewardPrice, capRewardAt,
    root]
  decide +kernel

/-- **With its credits bounded on the run, a 32 ETH core needs 80.25% or 86.82% honest stake.**

`coreCreditsWithin_card` charges 7,680 slashed validators at the cap, which is 15,360 ETH.

The core then needs 6,223 of 7,168 members, 86.82%.

`coreCreditsWithin_of_reserves` charges the 7,680 largest reserves of the registry at `x`.

If those are 32 ETH each, the core needs 5,752 members, 80.25%.

If they add up to 34 million ETH, it needs 6,006, 83.79%.

That sum is an example, not a ceiling.

100 consolidation sources with reserves of 1,000 ETH in all can withdraw by epoch `x + 2`.

The entry budget and the deposit churn left over at `x` are zero, as in the first cell of `table`.

A core at the cap needs 5,040 members, 70.31%, with each slashed validator at the cap.

The other two cases do not apply to it: its members alone hold more than 34 million ETH. -/
theorem table_coreCredits :
    -- The units and the penalty price are those of `table`.
    let e := 10 ^ 9
    let cap := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let Pen := HonestCoreQuorumRiseFallControl.penHeadline
    -- The credits with each slashed validator at the cap.
    let atCap := credited 14336 100 (1000 * e) (maxSlashedInWindow Preset.mainnet * (cap / 4096))
    -- With the 7,680 largest reserves at 32 ETH each.
    let at32 := credited 14336 100 (1000 * e)
      ((7680 * (32 * e) + credited 7680 100 (1000 * e) 0) / 4095)
    -- With those reserves adding up to 34 million ETH.
    let atAll := credited 14336 100 (1000 * e)
      ((34000000 * e + credited 7680 100 (1000 * e) 0) / 4095)
    -- A 32 ETH core: the least honest count, and one less fails.
    meets atCap Pen (32 * e) 0 6223 = true ∧ meets atCap Pen (32 * e) 0 6222 = false ∧
      meets at32 Pen (32 * e) 0 5752 = true ∧ meets at32 Pen (32 * e) 0 5751 = false ∧
      meets atAll Pen (32 * e) 0 6006 = true ∧ meets atAll Pen (32 * e) 0 6005 = false ∧
      -- A core at the cap: the least honest count, and one less fails.
      meets atCap Pen cap 0 5040 = true ∧ meets atCap Pen cap 0 5039 = false ∧
      -- Its members alone hold more than the sum of the third case.
      34000000 * e < c * cap := by
  obtain ⟨-, -, hPen⟩ := sources
  obtain ⟨one, two⟩ := rewards_mainnet
  simp only [credited, one, two, hPen]
  decide +kernel

#print axioms sources
#print axioms margin_of_meets
#print axioms table
#print axioms table_492
#print axioms table_coreCredits

end EthLib.Consensus.HonestCoreQuorumBandSumsControl
