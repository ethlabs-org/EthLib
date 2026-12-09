module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
public import EthLib.Consensus.Proofs.Transition.Totality.Supply
public import EthLib.Consensus.Proofs.Transition.EpochUpdates

/-!
# Proofs: the reserve potential of a state

From PQ the reserve rewards pay the reserve of the previous epoch at the rate of the curve.

`reserveIssuanceAt_le_wave` splits the issuance of an epoch into a steady bound and a wave.

The wave is the reserve that leaves the curve, at the largest rate.

This module defines a potential that pays both, one state at a time.

The charge of a state is the stake that can still leave the curve.

It counts each validator not yet exited, at the larger of its balance and its effective balance.

It adds the pending deposits, and the lift that each pending consolidation can still give.

The issuance of one unit of departing stake at the largest rate is `κ`, below one on mainnet.

The potential scales the charge and the credits that new issuance may still bring by `κ / (1 - κ)`.

It adds a steady allowance for each epoch left.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## The charge -/

/-- The larger of the balance and the effective balance of the validator at a position.

It is zero once the validator has exited by the current epoch. -/
def liveStakeAt (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    if (getCurrentEpoch state).toNat ≤ v.exitEpoch.toNat then
      max v.effectiveBalance.toNat b.toNat
    else 0
  | _, _ => 0

/-- The stake of the validators not yet exited, each at its balance or its effective balance. -/
def liveStake (state : BeaconState preset fork) : Nat :=
  ((List.range state.validators.data.size).map (liveStakeAt state)).sum

/-- The lift that a pending consolidation from the validator at a position can still give.

The pass moves the smaller of the balance and the effective balance of the source.

That effective balance is at most its cap.

It is also at most the larger of the two at any earlier state, as hysteresis follows the balance.
-/
def pendingLiftAt (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    min (max v.effectiveBalance.toNat b.toNat) (getMaxEffectiveBalance preset v).toNat
  | _, _ => 0

/-- From Electra, the lifts of the pending consolidations, by their sources. -/
def pendingLifts (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      pendingLiftAt state pending.sourceIndex.toNat).sum
  else 0

/-- The charge of a state: the stake that can still leave the curve. -/
def reserveCharge (state : BeaconState preset fork) : Nat :=
  liveStake state + pendingDepositSum state + pendingLifts state

/-! ## The potential -/

/-- What new issuance may add to the charge at each step, and the steady issuance of an epoch. -/
structure ReserveAllowance where
  /-- The stake that one block may credit, in Gwei. -/
  block : Nat
  /-- The stake that one epoch transition may credit, besides its reserve rewards, in Gwei. -/
  epoch : Nat
  /-- The steady bound of the curve and the rounding at each epoch boundary, in Gwei. -/
  steady : Nat

/-- A bound on the rewards that one block pays its proposer and its sync committee.

The curve is at most the budget.

The proposer earns a share of the flag rewards of two epochs.

The sync committee earns a share of the base rewards of one slot. -/
def Preset.blockIssuance (preset : Preset) (budget : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt budget + 2) * 2 * (8 + 2) /
    (64 * preset.SLOTS_PER_EPOCH.toNat) + 1

/-- The allowance of a run with a budget, from preset limits.

The flag rewards of an epoch are at most the issuance bound of the curve.

A pending source counts its rewards in its own stake and in its lift, so each counts twice.

A consolidation booking adds at most the upward band of hysteresis to the lift of its source. -/
def Preset.reserveAllowance (preset : Preset) (budget : Nat) : ReserveAllowance where
  block := 2 * preset.blockIssuance budget +
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat * preset.upwardBand
  epoch := 2 * preset.epochIssuance budget
  steady := preset.epochIssuance budget + preset.rateCeiling + 2

/-- The numerator of the scale of the potential: the largest rate times the flag weights. -/
def Preset.reserveScaleNum (preset : Preset) : Nat :=
  preset.rateCeiling * 54

/-- The denominator of the scale: `64` increments, less the numerator.

So the scale is the issuance rate `κ` of departing stake over `1 - κ`. -/
def Preset.reserveScaleDen (preset : Preset) : Nat :=
  64 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat - preset.reserveScaleNum

/-- The steady allowance of one epoch, scaled by `1 / (1 - κ)` and rounded up. -/
def Preset.reserveSteady (preset : Preset) (a : ReserveAllowance) : Nat :=
  a.steady * (64 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) / preset.reserveScaleDen + 1

/-- The blocks still to come through epoch `high`.

The block of the current slot counts until it is applied.

`process_block_header` sets the slot of the latest header to that of the block.

`process_slot` changes only its state root.

So the two slots agree exactly when the block of the slot has been applied. -/
def blocksLeft (high : Nat) (state : BeaconState preset fork) : Nat :=
  (high + 1) * preset.SLOTS_PER_EPOCH.toNat - state.slot.toNat +
    if state.latestBlockHeader.slot = state.slot then 0 else 1

/-- From PQ, the reserve potential of a state for a run through epoch `high` with a budget.

It is the steady allowance of each epoch left, and the scaled charge with the credits left.

Before PQ there is no reserve, and it is zero. -/
def Preset.reservePotential (preset : Preset) (budget high : Nat)
    (state : BeaconState preset fork) : Nat :=
  if .pq ≤ fork then
    (high + 1 - (getCurrentEpoch state).toNat) *
        preset.reserveSteady (preset.reserveAllowance budget) +
      (reserveCharge state + blocksLeft high state * (preset.reserveAllowance budget).block +
        (high + 1 - (getCurrentEpoch state).toNat) * (preset.reserveAllowance budget).epoch) *
        preset.reserveScaleNum / preset.reserveScaleDen
  else 0

/-! ## The start bound -/

/-- A sum over the positions of a list read in step with a second list. -/
private theorem sum_zipWith_eq_range {α β : Type} (f : α → β → Nat) :
    ∀ (first : List α) (second : List β),
      (first.zipWith f second).sum = ((List.range first.length).map fun i =>
        match first[i]?, second[i]? with
        | some a, some b => f a b
        | _, _ => 0).sum
  | [], _ => rfl
  | a :: rest, [] => by
    rw [List.zipWith_nil_right, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro x member
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
    simp
  | a :: rest, b :: others => by
    have ih := sum_zipWith_eq_range f rest others
    rw [List.zipWith_cons_cons, List.sum_cons, ih, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, List.getElem?_cons_zero]
    congr 1

/-- The stake of the validators not yet exited is at most the stake of all of them. -/
theorem liveStake_le_stakeSum : liveStake state ≤ stakeSum state := by
  unfold liveStake stakeSum
  rw [sum_zipWith_eq_range, Array.length_toList]
  apply List.sum_le_sum
  intro i _
  unfold liveStakeAt
  simp only [Array.getElem?_toList]
  split
  · rename_i v b hv hb
    rw [hv, hb]
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · split <;> simp_all

/-- A sum over distinct positions is at most the sum over all positions below a bound.

The term must be zero from the bound on. -/
private theorem sum_nodup_le_range (f : Nat → Nat) (n : Nat) (past : ∀ i, n ≤ i → f i = 0) :
    ∀ l : List Nat, l.Nodup → (l.map f).sum ≤ ((List.range n).map f).sum := by
  intro l distinct
  rw [← List.sum_toFinset f distinct, ← List.sum_toFinset f (List.nodup_range)]
  calc (l.toFinset).sum f = (l.toFinset.filter (· < n)).sum f := by
        rw [Finset.sum_filter_of_ne]
        intro i _ nonzero
        by_contra outside
        exact nonzero (past i (Nat.le_of_not_lt outside))
    _ ≤ (List.range n).toFinset.sum f := by
        apply Finset.sum_le_sum_of_subset
        intro i member
        simp only [Finset.mem_filter] at member
        simpa using member.2

/-- With distinct sources, the pending lifts are at most the stake of all the validators. -/
theorem pendingLifts_le_stakeSum
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup) :
    pendingLifts state ≤ stakeSum state := by
  unfold pendingLifts
  split
  · rename_i electra
    have mapped : ((state.pendingConsolidations electra).data.toList.map fun pending =>
        pendingLiftAt state pending.sourceIndex.toNat) =
        (((state.pendingConsolidations electra).data.toList.map
          (·.sourceIndex.toNat)).map (pendingLiftAt state)) := by
      rw [List.map_map]
      rfl
    rw [mapped]
    refine (sum_nodup_le_range _ state.validators.data.size (fun i past => ?_) _
      (distinct electra)).trans ?_
    · unfold pendingLiftAt
      rw [Array.getElem?_eq_none (by omega)]
    · unfold stakeSum
      rw [sum_zipWith_eq_range, Array.length_toList]
      apply List.sum_le_sum
      intro i _
      unfold pendingLiftAt
      simp only [Array.getElem?_toList]
      split
      · rename_i v b hv hb
        rw [hv, hb]
        exact Nat.min_le_left _ _
      · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The bound on the reserve potential of a state at epoch `cur` for a run through `high`. -/
def Preset.reserveStart (preset : Preset) (budget high cur : Nat) : Nat :=
  (high + 1 - cur) * preset.reserveSteady (preset.reserveAllowance budget) +
    (2 * budget + ((high + 1) * preset.SLOTS_PER_EPOCH.toNat -
        cur * preset.SLOTS_PER_EPOCH.toNat + 1) * (preset.reserveAllowance budget).block +
      (high + 1 - cur) * (preset.reserveAllowance budget).epoch) *
      preset.reserveScaleNum / preset.reserveScaleDen

/-- The reserve potential of a state funded by a budget is at most the start bound at its epoch.

The pending consolidations must have distinct sources. -/
theorem reservePotential_le_start {budget high : Nat}
    (funded : stakeSum state + pendingDepositSum state ≤ budget)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup) :
    preset.reservePotential budget high state ≤
      preset.reserveStart budget high (getCurrentEpoch state).toNat := by
  unfold Preset.reservePotential Preset.reserveStart
  split
  · have live := liveStake_le_stakeSum (state := state)
    have lifts := pendingLifts_le_stakeSum distinct
    have charge : reserveCharge state ≤ 2 * budget := by
      unfold reserveCharge
      omega
    -- The slot is at least the first slot of its epoch.
    have first : (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
        state.slot.toNat := by
      rw [getCurrentEpoch_toNat]
      exact Nat.div_mul_le_self _ _
    have blocks : blocksLeft high state ≤ (high + 1) * preset.SLOTS_PER_EPOCH.toNat -
        (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat + 1 := by
      unfold blocksLeft
      split <;> omega
    have scaled := Nat.mul_le_mul_right (preset.reserveAllowance budget).block blocks
    refine Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)) _
    omega
  · exact Nat.zero_le _

end EthLib.Consensus
