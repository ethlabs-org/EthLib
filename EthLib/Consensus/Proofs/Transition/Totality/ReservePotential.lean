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

/-! ## The room of the consolidation queue -/

/-- A bound on the consolidation churn of an epoch whose active stake is at most the budget.

Before Gloas the churn is at most the balance churn.

From Gloas it is the share of the stake under `CONSOLIDATION_CHURN_LIMIT_QUOTIENT`. -/
def consolidationChurnEnvelope (config : Config) (budget : Nat) : Nat :=
  max
    (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (budget / config.CHURN_LIMIT_QUOTIENT.toNat))
    (budget / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)

/-- The stake a queue can still land in the window from `low` to `high`, at a churn per epoch.

A queue whose earliest open epoch is before the window opens a fresh churn at each of its epochs.

One churn more covers a queue past the window. -/
def queueRoom (earliest left churn low high : Nat) : Nat :=
  if earliest < low then (high + 1 - low) * churn + churn
  else if earliest ≤ high then left + (high - earliest) * churn + churn
  else churn

/-- The room of a queue is at most one churn for each epoch of the window, plus one and its rest.
-/
theorem queueRoom_le (earliest left churn low high : Nat) :
    queueRoom earliest left churn low high ≤ (high + 1 - low) * churn + churn + left := by
  unfold queueRoom
  split
  · omega
  · split
    · have : (high - earliest) * churn ≤ (high + 1 - low) * churn :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · omega

/-- From Electra, the room of the consolidation queue in the window through `high`.

A booking spends it by the effective balance of its source, if that source exits in the window.

Before Electra there is no queue. -/
def consolidationRoom (config : Config) (budget high : Nat)
    (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    queueRoom (state.earliestConsolidationEpoch electra).toNat
      (state.consolidationBalanceToConsume electra).toNat
      (consolidationChurnEnvelope config budget) ((getCurrentEpoch state).toNat + 1) high
  else 0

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

A source that exits after `high` lifts its target only after the window, and counts nothing. -/
def pendingLiftAt (high : Nat) (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    if v.exitEpoch.toNat ≤ high then
      min (max v.effectiveBalance.toNat b.toNat) (getMaxEffectiveBalance preset v).toNat
    else 0
  | _, _ => 0

/-- From Electra, the lifts of the pending consolidations, by their sources. -/
def pendingLifts (high : Nat) (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      pendingLiftAt high state pending.sourceIndex.toNat).sum
  else 0

/-- Twice the share of a whistleblower and a proposer in the slashing of a validator.

It is the larger of its balance and its effective balance over `WHISTLEBLOWER_REWARD_QUOTIENT`.

It is zero for a validator slashed or exited.

It counts twice, since a consolidation booking can lift the gain of a whistleblower again.

A slashing pays at most half of it, and an update of the effective balance does not change it. -/
def slashShareAt (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    if !v.slashed && (getCurrentEpoch state).toNat ≤ v.exitEpoch.toNat then
      2 * (max v.effectiveBalance.toNat b.toNat /
        preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    else 0
  | _, _ => 0

/-- The shares of the slashings that can still happen. -/
def slashShares (state : BeaconState preset fork) : Nat :=
  ((List.range state.validators.data.size).map (slashShareAt state)).sum

/-- The charge of a state for the window through `high`.

It is the stake that can still leave the curve and the shares of the slashings to come.

It adds the room of the consolidation queue. -/
def reserveCharge (config : Config) (budget high : Nat) (state : BeaconState preset fork) : Nat :=
  liveStake state + pendingDepositSum state + pendingLifts high state + slashShares state +
    consolidationRoom config budget high state

/-! ## The potential -/

/-- What new issuance may add to the charge at each step, and the steady issuance of an epoch. -/
structure ReserveAllowance where
  /-- The stake that one block may credit, in Gwei. -/
  block : Nat
  /-- The stake that one epoch transition may credit, besides its reserve rewards, in Gwei. -/
  epoch : Nat
  /-- The steady bound of the curve and the rounding at each epoch boundary, in Gwei. -/
  steady : Nat

/-- A bound on the rewards that one block pays its proposer, from preset limits.

From PQ a block has no sync aggregate.

Its attestations set flags for at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` validators.

Each of them has flags set at most twice, once for each of two epochs.

The proposer earns `54 / 448` of their base rewards.

Each base reward is the effective balance times the factor, over the square root of the curve.

The curve is at least the effective balances of those validators.

So the reward is at most `54 / 448` of the factor, times a square root of their largest sum. -/
def Preset.blockIssuance (preset : Preset) : Nat :=
  54 * preset.BASE_REWARD_FACTOR.toNat *
      (Nat.sqrt (2 * preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) + 1) / 448 + 1

/-- A bound on the base rewards of one epoch at a curve of at most the budget. -/
def Preset.epochBaseRewards (preset : Preset) (budget : Nat) : Nat :=
  preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt budget + 2)

/-- A credit, with the share of a slashing that it adds to the charge. -/
def Preset.withSlashShare (preset : Preset) (credit : Nat) : Nat :=
  credit + credit / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat + 1

/-- The allowance of a run with a budget, from preset limits.

The flag rewards of an epoch are at most the issuance bound of the curve.

A pending source counts its rewards in its own stake and in its lift, so each counts twice.

Each credit also adds its share of a slashing.

A consolidation booking adds at most the upward band of hysteresis to the lift of its source.

It also adds the rewards its source gained in the epoch, at most the base rewards of one epoch.

The whistleblower gains of a source are paid by its slashing share instead, counted twice. -/
def Preset.reserveAllowance (preset : Preset) (budget : Nat) : ReserveAllowance where
  block := preset.withSlashShare (2 * preset.blockIssuance) +
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
      (preset.upwardBand + preset.epochBaseRewards budget)
  epoch := preset.withSlashShare (2 * preset.epochIssuance budget)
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
def Preset.reservePotential (preset : Preset) (config : Config) (budget high : Nat)
    (state : BeaconState preset fork) : Nat :=
  if .pq ≤ fork then
    (high + 1 - (getCurrentEpoch state).toNat) *
        preset.reserveSteady (preset.reserveAllowance budget) +
      (reserveCharge config budget high state +
        blocksLeft high state * (preset.reserveAllowance budget).block +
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
theorem pendingLifts_le_stakeSum {high : Nat}
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup) :
    pendingLifts high state ≤ stakeSum state := by
  unfold pendingLifts
  split
  · rename_i electra
    have mapped : ((state.pendingConsolidations electra).data.toList.map fun pending =>
        pendingLiftAt high state pending.sourceIndex.toNat) =
        (((state.pendingConsolidations electra).data.toList.map
          (·.sourceIndex.toNat)).map (pendingLiftAt high state)) := by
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
        dsimp only
        split
        · exact Nat.min_le_left _ _
        · exact Nat.zero_le _
      · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- A sum of quotients is at most the quotient of the sum. -/
private theorem sum_div_le (q : Nat) :
    ∀ l : List Nat, (l.map (· / q)).sum ≤ l.sum / q
  | [] => by simp
  | x :: rest => by
    have ih := sum_div_le q rest
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (Nat.div_add_div_le_add_div (x := x) (y := rest.sum)
      (z := q))

/-- Twice a sum is the sum of the doubled terms. -/
private theorem sum_map_two {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map fun a => 2 * f a).sum = 2 * (l.map f).sum
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, sum_map_two f rest]
    omega

/-- The shares of the slashings to come are at most twice the stake over the quotient. -/
theorem slashShares_le_stakeSum :
    slashShares state ≤
      2 * (stakeSum state / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) := by
  unfold slashShares stakeSum
  rw [sum_zipWith_eq_range, Array.length_toList]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 (sum_div_le _ _))
  rw [List.map_map, ← sum_map_two]
  apply List.sum_le_sum
  intro i _
  unfold slashShareAt
  simp only [Array.getElem?_toList, Function.comp]
  split
  · rename_i v b hv hb
    rw [hv, hb]
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The bound on the reserve potential of a state at epoch `cur` for a run through `high`. -/
def Preset.reserveStart (preset : Preset) (config : Config) (budget high cur : Nat) : Nat :=
  (high + 1 - cur) * preset.reserveSteady (preset.reserveAllowance budget) +
    (3 * budget + 2 * (budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        (high - cur + 1) * consolidationChurnEnvelope config budget +
        ((high + 1) * preset.SLOTS_PER_EPOCH.toNat - cur * preset.SLOTS_PER_EPOCH.toNat + 1) *
          (preset.reserveAllowance budget).block +
        (high + 1 - cur) * (preset.reserveAllowance budget).epoch) *
      preset.reserveScaleNum / preset.reserveScaleDen

/-- The reserve potential of a state funded by a budget is at most the start bound at its epoch.

The pending consolidations must have distinct sources.

The churn left in the consolidation queue must fit in the budget. -/
theorem reservePotential_le_start {config : Config} {budget high : Nat}
    (funded : stakeSum state + pendingDepositSum state ≤ budget)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (carried : ∀ electra : .pectra ≤ fork,
      (state.consolidationBalanceToConsume electra).toNat ≤ budget) :
    preset.reservePotential config budget high state ≤
      preset.reserveStart config budget high (getCurrentEpoch state).toNat := by
  unfold Preset.reservePotential Preset.reserveStart
  split
  · have live := liveStake_le_stakeSum (state := state)
    have lifts := pendingLifts_le_stakeSum (high := high) distinct
    have shares := slashShares_le_stakeSum (state := state)
    have divided := Nat.div_le_div_right
      (c := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
      (show stakeSum state ≤ budget by omega)
    have room : consolidationRoom config budget high state ≤
        (high - (getCurrentEpoch state).toNat + 1) * consolidationChurnEnvelope config budget +
          budget := by
      unfold consolidationRoom
      split
      · rename_i electra
        have := queueRoom_le (state.earliestConsolidationEpoch electra).toNat
          (state.consolidationBalanceToConsume electra).toNat
          (consolidationChurnEnvelope config budget) ((getCurrentEpoch state).toNat + 1) high
        have := carried electra
        have width : (high + 1 - ((getCurrentEpoch state).toNat + 1)) *
              consolidationChurnEnvelope config budget +
            consolidationChurnEnvelope config budget ≤
            (high - (getCurrentEpoch state).toNat + 1) *
              consolidationChurnEnvelope config budget := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        omega
      · exact Nat.zero_le _
    have charge : reserveCharge config budget high state ≤ 3 * budget +
        2 * (budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        (high - (getCurrentEpoch state).toNat + 1) * consolidationChurnEnvelope config budget := by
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
