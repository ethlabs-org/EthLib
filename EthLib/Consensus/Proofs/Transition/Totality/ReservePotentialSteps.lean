module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.BlockCredits
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.EligibilityAppended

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

end EthLib.Consensus
