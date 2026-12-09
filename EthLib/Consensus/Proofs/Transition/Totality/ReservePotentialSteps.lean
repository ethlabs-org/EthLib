module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.BlockCredits
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
import Mathlib.Tactic.Ring

/-!
# Proofs: the reserve potential across upgrades and blocks

The reserve potential is zero before PQ.

The upgrades of a slot can reach PQ, and then the potential is at most the start bound.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The upgrades of a slot raise the reserve potential by at most the start bound.

Before PQ the potential is zero.

At the first PQ state it is at most the start bound, by `reservePotential_le_start`.

That bound reads the size, funding, pending queue and churn of the state reached.

The start bound also holds the proposer rewards of the upgrade's unqueued exits. -/
theorem reservePotential_processUpgrades {budget active high : Nat} {chained : Bool}
    {x y : ForkedBeaconState preset} (_ok : processUpgrades config checks x = .ok y)
    (within : y.state.RegistryWithinLimit)
    (funded : stakeSum y.state + pendingDepositSum y.state ≤ budget)
    (distinct : ∀ electra : .pectra ≤ y.fork,
      ((y.state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (carried : ∀ electra : .pectra ≤ y.fork,
      (y.state.consolidationBalanceToConsume electra).toNat ≤ budget)
    (queued : ∀ electra : .pectra ≤ y.fork,
      (y.state.pendingConsolidations electra).data.size ≤
        preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) :
    preset.reservePotential config budget active high chained y.state ≤
      preset.reservePotential config budget active high chained x.state +
        preset.reserveStart config budget active high chained (getCurrentEpoch y.state).toNat :=
  (reservePotential_le_start within funded distinct carried queued).trans (Nat.le_add_left _ _)


/-! ## The balances of a PQ block -/

/-- The whistleblower and proposer share of the validators that a step newly slashes.

It sums the effective balances after the step of the positions unslashed before and slashed after.

It divides that sum by the whistleblower quotient of the fork. -/
def newlySlashedShare {fork : Fork} (s t : BeaconState preset fork) : Nat :=
  (∑ j ∈ (Finset.range t.validators.data.size).filter (fun j =>
      (s.validators.data[j]?).all (·.slashed = false) ∧
        (t.validators.data[j]?).any (·.slashed = true)),
    effectiveAt ⟨fork, t⟩ j) / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- A sum of quotients is at most the quotient of the sum. -/
private theorem sum_div_le {ι : Type} (S : Finset ι) (f : ι → Nat) (q : Nat) :
    ∑ x ∈ S, f x / q ≤ (∑ x ∈ S, f x) / q := by
  rcases Nat.eq_zero_or_pos q with rfl | positive
  · simp
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => Nat.div_mul_le_self _ _

/-- From PQ, a block raises a balance only at its proposer.

The proposer gains at most a credit and the share of the validators the block newly slashes.

The credit is that of the attestations, which the flags it sets weigh.

The mixes must span more than the seed lookahead plus two epochs.

Then every read of the proposer agrees. -/
theorem processBlock_balance_rise_le {fork : Fork} (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (matched : BalancesMatch s)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ credit : Nat,
      (∀ (altair : .altair ≤ fork) (base : Nat → Nat) (count : Nat), 2 ^ 64 ≤ count →
        BlockCredits.Reads s base → (∀ i, s.validators.data.size ≤ i → base i = 0) →
        credit * BlockCredits.proposerDenominator + recentFlagSum s altair base count ≤
          recentFlagSum t altair base count) ∧
      ∀ i : Nat, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
        if i = block.proposerIndex.toNat then credit + newlySlashedShare s t else 0 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨paid, conv, slashed, keys, sync, other, slash, deposit, proposer, credit, share,
    ledger, -, -, credited, undeposited, keysCount, -, -, newly, syncs, -, noShare, -,
    flagged, -, -, -⟩ := BlockCredits.block_balances matched ok
  refine ⟨credit, flagged, fun i => ?_⟩
  split
  · rename_i atProposer
    subst atProposer
    have up := ledger.up block.proposerIndex
    have syncZero : sync block.proposerIndex = 0 := by
      have bound := (syncs altair).1 block.proposerIndex
      have none : ¬ fork < .pq := Nat.not_lt_of_le pq
      simp only [syncSeats, none, ↓reduceDIte, Nat.zero_mul] at bound
      omega
    have depositZero : deposit block.proposerIndex = 0 := by
      have empty : keys = ∅ := by
        simp only [electra, ↓reduceIte] at keysCount
        exact Finset.card_eq_zero.mp (Nat.le_zero.mp keysCount)
      exact undeposited _ (by simp [empty])
    have whistle : ∑ x ∈ slashed, effectiveAt ⟨fork, t⟩ x.toNat /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤ newlySlashedShare s t := by
      refine (sum_div_le _ _ _).trans (Nat.div_le_div_right ?_)
      have mapped : ∑ x ∈ slashed, effectiveAt ⟨fork, t⟩ x.toNat =
          ∑ j ∈ slashed.map ⟨UInt64.toNat, fun a b same => UInt64.toNat_inj.mp same⟩,
            effectiveAt ⟨fork, t⟩ j := by
        rw [Finset.sum_map]
        rfl
      rw [mapped]
      apply Finset.sum_le_sum_of_subset
      intro j member
      obtain ⟨x, mem, rfl⟩ := Finset.mem_map.mp member
      obtain ⟨before, later, found, flag⟩ := newly x mem
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      change x.toNat ∈ _
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨inside, ?_, by simp [found, flag]⟩
      cases old : s.validators.data[x.toNat]? with
      | none => simp
      | some v => simp [before v old]
    have bounded := credited block.proposerIndex
    simp only [Pi.add_apply] at up
    have share0 := noShare pq
    split at bounded <;> omega
  · rename_i notProposer
    -- Any other validator is not raised by the block.
    have frame := frame_processBlock ok
    have size := processBlock_validators_size pq ok
    by_cases inside : i < s.validators.data.size
    · obtain ⟨validator, found⟩ : ∃ v, s.validators.data[i]? = some v :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      have held : i < s.balances.data.size := by rw [matched]; exact inside
      have notRaised := balanceNotRaised_processBlock apart ok found held (Ne.symm notProposer)
        (fun during => absurd during.2 (Nat.not_lt_of_le pq))
        (fun before => absurd (Nat.lt_of_lt_of_le before (by decide)) (Nat.not_lt_of_le pq))
      cases later : t.balances.data[i]? with
      | none => simp [actualBalanceAt, later]
      | some b =>
        obtain ⟨earlier, atS, le⟩ := notRaised b later
        simp only [actualBalanceAt, later, atS, Option.map_some, Option.getD_some, Nat.add_zero]
        exact UInt64.le_iff_toNat_le.mp le
    · have matchedT : BalancesMatch t := frame.balancesMatch matched
      have absent : t.balances.data[i]? = none := by
        apply Array.getElem?_eq_none_iff.mpr
        unfold BalancesMatch at matchedT
        omega
      simp [actualBalanceAt, absent]


/-! ## The attestation credit of a block -/

/-- The flags of one epoch at a position, before and after a step, differ. -/
def flagsChanged {fork : Fork} (p q : EpochParticipation preset fork) (j : Nat) : Nat :=
  if q.data[j]? = p.data[j]? then 0 else 1

/-- The increments of effective balance of the validators whose flags a step changes.

A validator whose flags change in both recent epochs counts twice. -/
def setterIncrements {fork : Fork} (altair : .altair ≤ fork) (s t : BeaconState preset fork) :
    Nat :=
  ∑ j ∈ Finset.range s.validators.data.size,
    (flagsChanged (s.previousEpochParticipation altair) (t.previousEpochParticipation altair) j +
      flagsChanged (s.currentEpochParticipation altair) (t.currentEpochParticipation altair) j) *
      (effectiveAt ⟨fork, s⟩ j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- The flags of one epoch weigh more after a step only at the positions that changed. -/
private theorem flagSumOf_le_changed {fork : Fork} (base : Nat → Nat) (count : Nat)
    (p q : EpochParticipation preset fork) :
    flagSumOf base count q ≤
      flagSumOf base count p + ∑ j ∈ Finset.range count, flagsChanged p q j * (base j * 54) := by
  unfold flagSumOf
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      Finset.sum_range_succ]
    have step : ((q.data[n]?).map (flagValue · (base n))).getD 0 ≤
        ((p.data[n]?).map (flagValue · (base n))).getD 0 + flagsChanged p q n * (base n * 54) := by
      unfold flagsChanged
      split
      · rename_i same
        rw [same]
        omega
      · cases found : q.data[n]? with
        | none => simp
        | some flags =>
          have := flagValue_le flags (base n)
          simp only [Option.map_some, Option.getD_some]
          omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

/-- The base reward of each position, read at a state with a base reward per increment. -/
private def baseRead {fork : Fork} (s : BeaconState preset fork) (perIncrement : Nat) (j : Nat) :
    Nat :=
  effectiveAt ⟨fork, s⟩ j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement

/-- From Altair, a block's attestation credit is at most `54 / 448` of the changed flags' rewards.

The base reward per increment is the one the state reads. -/
theorem credit_le_setterIncrements {fork : Fork} (altair : .altair ≤ fork)
    {s t : BeaconState preset fork} {config : Config} {total perIncrement : Gwei}
    (totalOk : getBaseRewardTotal config s = .ok total)
    (perOk : getBaseRewardPerIncrement preset total = .ok perIncrement) {credit : Nat}
    (flagged : ∀ (base : Nat → Nat) (count : Nat), 2 ^ 64 ≤ count →
      BlockCredits.Reads s base → (∀ i, s.validators.data.size ≤ i → base i = 0) →
      credit * BlockCredits.proposerDenominator + recentFlagSum s altair base count ≤
        recentFlagSum t altair base count) :
    credit * 448 ≤ 54 * perIncrement.toNat * setterIncrements altair s t := by
  let base := baseRead s perIncrement.toNat
  let count := 2 ^ 64 + s.validators.data.size
  have reads : BlockCredits.Reads s base := by
    intro index total' reward _ totalOk' rewardOk
    obtain ⟨config', totalOk'⟩ := totalOk'
    -- The total does not read the configuration.
    have sameTotal : total' = total := by
      have same : getBaseRewardTotal config' s = getBaseRewardTotal config s := rfl
      rw [same, totalOk] at totalOk'
      exact (Except.ok.inj totalOk').symm
    subst sameTotal
    obtain ⟨validator, found, value⟩ := getBaseReward_eq_mul_of_altair altair perOk rewardOk
    simp [base, baseRead, effectiveAt, found, value]
  have outside : ∀ i, s.validators.data.size ≤ i → base i = 0 := by
    intro i far
    simp [base, baseRead, effectiveAt, Array.getElem?_eq_none_iff.mpr far]
  have rose := flagged base count (by omega) reads outside
  have previous := flagSumOf_le_changed base count (s.previousEpochParticipation altair)
    (t.previousEpochParticipation altair)
  have current := flagSumOf_le_changed base count (s.currentEpochParticipation altair)
    (t.currentEpochParticipation altair)
  unfold recentFlagSum at rose
  have denominator : BlockCredits.proposerDenominator = 448 := by decide
  rw [denominator] at rose
  -- Past the registry every base reward is zero.
  have trim (p q : EpochParticipation preset fork) :
      ∑ j ∈ Finset.range count, flagsChanged p q j * (base j * 54) =
        ∑ j ∈ Finset.range s.validators.data.size, flagsChanged p q j * (base j * 54) := by
    rw [show count = s.validators.data.size + 2 ^ 64 by omega, Finset.sum_range_add]
    have zero : ∑ j ∈ Finset.range (2 ^ 64),
        flagsChanged p q (s.validators.data.size + j) *
          (base (s.validators.data.size + j) * 54) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [outside _ (Nat.le_add_right _ _)]; simp
    rw [zero, Nat.add_zero]
  rw [trim] at previous current
  have total_le : (∑ j ∈ Finset.range s.validators.data.size,
        flagsChanged (s.previousEpochParticipation altair) (t.previousEpochParticipation altair) j *
          (base j * 54)) +
      (∑ j ∈ Finset.range s.validators.data.size,
        flagsChanged (s.currentEpochParticipation altair) (t.currentEpochParticipation altair) j *
          (base j * 54)) =
      54 * perIncrement.toNat * setterIncrements altair s t := by
    rw [← Finset.sum_add_distrib, setterIncrements, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [base, baseRead]
    generalize flagsChanged (s.previousEpochParticipation altair)
      (t.previousEpochParticipation altair) j = a
    generalize flagsChanged (s.currentEpochParticipation altair)
      (t.currentEpochParticipation altair) j = b
    generalize effectiveAt ⟨fork, s⟩ j / preset.EFFECTIVE_BALANCE_INCREMENT.toNat = e
    generalize perIncrement.toNat = r
    ring
  generalize flagSumOf base count (s.previousEpochParticipation altair) = sp at rose previous
  generalize flagSumOf base count (s.currentEpochParticipation altair) = sc at rose current
  generalize flagSumOf base count (t.previousEpochParticipation altair) = tp at rose previous
  generalize flagSumOf base count (t.currentEpochParticipation altair) = tc at rose current
  generalize (∑ j ∈ Finset.range s.validators.data.size,
    flagsChanged (s.previousEpochParticipation altair) (t.previousEpochParticipation altair) j *
      (base j * 54)) = A at previous total_le
  generalize (∑ j ∈ Finset.range s.validators.data.size,
    flagsChanged (s.currentEpochParticipation altair) (t.currentEpochParticipation altair) j *
      (base j * 54)) = B at current total_le
  rw [← total_le]
  have sum := Nat.add_le_add previous current
  have : credit * 448 + (sp + sc) ≤ (sp + sc) + (A + B) := by
    refine rose.trans (sum.trans (Nat.le_of_eq ?_))
    rw [Nat.add_add_add_comm]
  exact Nat.le_of_add_le_add_right (by rwa [Nat.add_comm (sp + sc)] at this)

end EthLib.Consensus
