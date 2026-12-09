module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.BlockCredits
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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
  (reservePotential_le_start within (Nat.le_trans funded (by omega)) distinct carried queued).trans
    (Nat.le_add_left _ _)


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


/-! ## The credit of a block, from the stake that set flags -/

/-- A bound on the credit of one block, at a budget, for leavers of stake at most `leavers`.

The flags of a block are set by validators in the curve, or by validators that left it.

Those left at the last epoch boundary, with stake at most `leavers`. -/
def Preset.creditBound (preset : Preset) (budget leavers : Nat) : Nat :=
  54 * preset.BASE_REWARD_FACTOR.toNat *
      (2 * Nat.sqrt budget + leavers / Nat.sqrt preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 8) /
    448 + 1

/-- From the stake that set flags, the attestation credit of a block is at most its bound.

The curve `T'` is the base reward total of the state, between one increment and the budget.

The validators whose flags the block changes hold at most `2 T'` plus the leavers' stake.

Each counts once per epoch in which its flags change. -/
theorem credit_le_creditBound {total perIncrement : Gwei} {credit setters budget leavers : Nat}
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (floor : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat)
    (funded : total.toNat ≤ budget)
    (perOk : getBaseRewardPerIncrement preset total = .ok perIncrement)
    (weighed : credit * 448 ≤ 54 * perIncrement.toNat * setters)
    (covered : setters * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ 2 * total.toNat + leavers) :
    credit ≤ preset.creditBound budget leavers := by
  unfold Preset.creditBound
  -- The base reward per increment is `inc · BRF / √T'`.
  simp only [getBaseRewardPerIncrement, liftArith, Except.mapError, bind, Except.bind] at perOk
  split at perOk
  · cases perOk
  rename_i quotient quotientOk
  simp only [Except.ok.injEq] at perOk
  subst perOk
  split at quotientOk
  · cases quotientOk
  rename_i product productOk
  obtain ⟨-, productValue⟩ := Uint64.mulChecked_ok_iff.mp productOk
  obtain ⟨-, quotientValue⟩ := Uint64.divChecked_ok_iff.mp quotientOk
  rw [Uint64.toNat_integerSquareroot] at quotientValue
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set factor := preset.BASE_REWARD_FACTOR.toNat
  set T := total.toNat
  set r := Nat.sqrt T
  have rootInc : Nat.sqrt inc ≤ r := Nat.sqrt_le_sqrt floor
  have rootPos : 0 < Nat.sqrt inc := Nat.sqrt_pos.mpr positive
  have rPos : 0 < r := Nat.lt_of_lt_of_le rootPos rootInc
  have rootBudget : r ≤ Nat.sqrt budget := Nat.sqrt_le_sqrt funded
  -- `T < (r + 1)^2`, so `T / r ≤ r + 2`.
  have below : T < (r + 1) * (r + 1) := Nat.lt_succ_sqrt T
  have ratio : T / r ≤ r + 2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul rPos).mpr
    nlinarith
  -- The credit times 448 is at most `54 · BRF · (2 T' + L) / √T'` and its rounding.
  have per : quotient.toNat * setters ≤ factor * (2 * T + leavers) / r + factor := by
    rw [quotientValue, productValue]
    have step : inc * factor / r * setters ≤ inc * factor * setters / r := by
      apply (Nat.le_div_iff_mul_le rPos).mpr
      calc inc * factor / r * setters * r = inc * factor / r * r * setters := by ring
        _ ≤ inc * factor * setters := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have scaled : inc * factor * setters ≤ factor * (2 * T + leavers) := by
      rw [show inc * factor * setters = factor * (setters * inc) by ring]
      exact Nat.mul_le_mul_left _ covered
    have := Nat.div_le_div_right (c := r) scaled
    omega
  have split : factor * (2 * T + leavers) / r ≤
      factor * (2 * (T / r) + leavers / r + 3) := by
    have whole : factor * (2 * T + leavers) / r ≤ factor * ((2 * T + leavers) / r + 1) := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul rPos).mpr
      have below := Nat.lt_div_mul_add (a := 2 * T + leavers) rPos
      rcases Nat.eq_zero_or_pos factor with zero | factorPos
      · rw [zero]; simp; exact rPos
      · nlinarith
    have parts : (2 * T + leavers) / r ≤ 2 * (T / r) + leavers / r + 2 := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul rPos).mpr
      have a := Nat.lt_div_mul_add (a := T) rPos
      have b := Nat.lt_div_mul_add (a := leavers) rPos
      nlinarith
    exact whole.trans (Nat.mul_le_mul_left _ (by omega))
  have leaversLe : leavers / r ≤ leavers / Nat.sqrt inc := Nat.div_le_div_left rootInc rootPos
  have total' : quotient.toNat * setters ≤
      factor * (2 * Nat.sqrt budget + leavers / Nat.sqrt inc + 8) := by
    have : factor * (2 * (T / r) + leavers / r + 3) + factor ≤
        factor * (2 * Nat.sqrt budget + leavers / Nat.sqrt inc + 8) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have bound : credit * 448 ≤ 54 * factor * (2 * Nat.sqrt budget + leavers / Nat.sqrt inc + 8) := by
    calc credit * 448 ≤ 54 * quotient.toNat * setters := weighed
      _ = 54 * (quotient.toNat * setters) := by ring
      _ ≤ 54 * (factor * (2 * Nat.sqrt budget + leavers / Nat.sqrt inc + 8)) :=
        Nat.mul_le_mul_left _ total'
      _ = _ := by ring
  have := (Nat.le_div_iff_mul_le (by decide : 0 < 448)).mpr bound
  omega


/-- From PQ, a block raises a balance only at its proposer.

It raises it by at most the credit bound and the newly slashed share.

The curve `T'` that the state reads is between one increment and the budget.

The validators whose flags the block changes hold at most `2 T'` plus the leavers' stake. -/
theorem processBlock_balance_le_creditBound {fork : Fork} (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} {total perIncrement : Gwei} {budget leavers : Nat}
    (matched : BalancesMatch s) (ok : processBlock config checks engine s block = .ok t)
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (totalOk : getBaseRewardTotal config s = .ok total)
    (perOk : getBaseRewardPerIncrement preset total = .ok perIncrement)
    (floor : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat)
    (funded : total.toNat ≤ budget)
    (covered : setterIncrements (Nat.le_trans (by decide) pq) s t *
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ 2 * total.toNat + leavers) (i : Nat) :
    actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i +
      if i = block.proposerIndex.toNat then
        preset.creditBound budget leavers + newlySlashedShare s t else 0 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨credit, flagged, rise⟩ := processBlock_balance_rise_le pq apart matched ok
  have weighed := credit_le_setterIncrements altair totalOk perOk (flagged altair)
  have bounded := credit_le_creditBound positive floor funded perOk weighed covered
  have at_ := rise i
  split at at_ <;> split <;> omega


/-! ## The block step of the potential -/

/-- A block uses up the block of its slot: one block fewer is still to come. -/
theorem blocksLeft_processBlock {fork : Fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork} (high : Nat)
    (ok : processBlock config checks engine s block = .ok t) :
    blocksLeft high t + 1 = blocksLeft high s := by
  obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot ok
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock ok
  have slot := (frame_processBlock ok).slot
  unfold blocksLeft
  rw [slot, header]
  have before : s.latestBlockHeader.slot ≠ s.slot := by
    intro same
    rw [same, atSlot] at newer
    exact absurd newer (UInt64.lt_irrefl _)
  simp only [atSlot, ↓reduceIte, before]


/-- A sum over a list of the first positions is the sum over their range. -/
private theorem list_sum_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A step that keeps the slot, the size, the effective balances and the assigned exits is bounded.

It raises the live stake by at most what it raises the balances.

Each balance after is at most the balance before plus a gain at its position. -/
theorem liveStake_le_of_gains {fork : Fork} {s t : BeaconState preset fork} (gain : Nat → Nat)
    (slot : t.slot = s.slot) (size : t.validators.data.size = s.validators.data.size)
    (matched : BalancesMatch s) (effective : EffectiveKept s t) (life : RegistryLifecycle s t)
    (raised : ∀ i, actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i + gain i) :
    liveStake t ≤ liveStake s + ∑ i ∈ Finset.range s.validators.data.size, gain i := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  unfold liveStake
  rw [size, list_sum_range, list_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i member => ?_
  have inside := Finset.mem_range.mp member
  obtain ⟨v, found⟩ : ∃ v, s.validators.data[i]? = some v := ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨w, later, lifecycle⟩ := life.validators i v found
  have held : i < s.balances.data.size := by rw [matched]; exact inside
  obtain ⟨b, balance⟩ : ∃ b, s.balances.data[i]? = some b := ⟨_, Array.getElem?_eq_getElem held⟩
  have sameEB : w.effectiveBalance.toNat = v.effectiveBalance.toNat := by
    have := effective i inside
    simpa [effectiveAt, later, found] using this
  have rise := raised i
  simp only [actualBalanceAt, balance, Option.map_some, Option.getD_some] at rise
  unfold liveStakeAt
  rw [later, found, balance, epoch]
  cases after : t.balances.data[i]? with
  | none => exact Nat.zero_le _
  | some c =>
    simp only [after, Option.map_some, Option.getD_some] at rise
    simp only
    split
    · rename_i liveAfter
      have liveBefore : (getCurrentEpoch s).toNat ≤ v.exitEpoch.toNat := by
        by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
        · have below := (getCurrentEpoch s).toNat_lt
          have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
          rw [far, top]
          omega
        · rw [← lifecycle.exitEpoch far]; exact liveAfter
      simp only [liveBefore, ↓reduceIte]
      rw [sameEB]
      omega
    · exact Nat.zero_le _


/-- With the leavers' bound of the run, the credit bound is the block issuance. -/
theorem creditBound_leaverBound (config : Config) (budget registry : Nat) :
    preset.creditBound budget (Preset.leaverBound preset config budget registry) =
      preset.blockIssuance config budget registry := rfl

/-- The form of the block step: a block pays its charge from the allowance of its slot.

The block uses up that allowance, so the credit form takes no further `block` term.

Only the deposits of the block are credited on top. -/
theorem reserveInner_processBlock_of_charge {fork : Fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} {budget registry high credit deposits : Nat}
    {chained : Bool} (ok : processBlock config checks engine s block = .ok t)
    (charge : reserveCharge config budget high t ≤
      reserveCharge config budget high s +
        (preset.reserveAllowance config budget registry chained).block +
        preset.depositCredit deposits) :
    preset.reserveInner config budget registry high chained credit t ≤
      preset.reserveInner config budget registry high chained credit s +
        preset.depositCredit deposits := by
  have left := blocksLeft_processBlock (config := config) (checks := checks) high ok
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    unfold getCurrentEpoch
    rw [(frame_processBlock ok).slot]
  unfold Preset.reserveInner
  rw [epoch, ← left, Nat.add_mul, Nat.one_mul]
  omega

end EthLib.Consensus
