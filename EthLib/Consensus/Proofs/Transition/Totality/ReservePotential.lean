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

/-- Twice the share of a whistleblower and a proposer in the slashing of a validator, rounded up.

It is the larger of its balance and its effective balance over `WHISTLEBLOWER_REWARD_QUOTIENT`.

It is zero for a validator slashed or withdrawable, which can no longer be slashed.

A recipient that is a pending consolidation source gains in its stake and in its lift.

So the share counts twice, with the rounding of the recipient's own share.

A slashing pays at most it, and an update of the effective balance does not change it. -/
def slashShareAt (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    if !v.slashed && getCurrentEpoch state < v.withdrawableEpoch then
      2 * (max v.effectiveBalance.toNat b.toNat /
        preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) + 2
    else 0
  | _, _ => 0

/-- The shares of the slashings that can still happen. -/
def slashShares (state : BeaconState preset fork) : Nat :=
  ((List.range state.validators.data.size).map (slashShareAt state)).sum

/-- The lifts of the pending consolidations into the validator at a position. -/
def incomingLifts (high : Nat) (state : BeaconState preset fork) (position : Nat) : Nat :=
  if electra : .pectra ≤ fork then
    (((state.pendingConsolidations electra).data.toList.filter
        (·.targetIndex.toNat == position)).map fun pending =>
      pendingLiftAt high state pending.sourceIndex.toNat).sum
  else 0

/-- The rise that the lift of a pending consolidation can still take from those into its source.

A source books out with its exit set, so it is never a target again.

So no lift into it comes after its booking.

Each lift into it raises its own lift by at most the stake that lift moves, up to its cap. -/
def chainRiseAt (high : Nat) (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]? with
  | some v =>
    if v.exitEpoch.toNat ≤ high then
      min ((getMaxEffectiveBalance preset v).toNat - pendingLiftAt high state position)
        (incomingLifts high state position)
    else 0
  | none => 0

/-- From Electra, the rises that the pending lifts can still take from chained consolidations. -/
def chainRises (high : Nat) (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      chainRiseAt high state pending.sourceIndex.toNat).sum
  else 0

/-- The charge of a state for the window through `high`.

It is the stake that can still leave the curve and the shares of the slashings to come.

It adds the rises that chained consolidations can still give the pending lifts.

It adds the room of the consolidation queue. -/
def reserveCharge (config : Config) (budget high : Nat) (state : BeaconState preset fork) : Nat :=
  liveStake state + pendingDepositSum state + pendingLifts high state + chainRises high state +
    slashShares state +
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

/-- A bound on the rewards that the blocks of one epoch pay their proposers, at a budget.

From PQ a block has no sync aggregate.

Its proposer earns `54 / 448` of the base rewards of the flags it sets, for at most two epochs.

Each base reward is the effective balance times the factor, over the square root of the curve.

The validators that set flags in an epoch and are missing from the curve left by the exit queue.

So their effective balances are at most the curve and one exit churn.

That churn is at most the larger of its floor and the curve over its quotient.

Over the square root of the curve, the floor is at most itself over the root of an increment.

The rest is at most the square root of the budget over the quotient.

The bound holds for one block, and for all the blocks of an epoch, since each flag is set once. -/
def Preset.blockIssuance (preset : Preset) (config : Config) (budget : Nat) : Nat :=
  54 * preset.BASE_REWARD_FACTOR.toNat * 2 *
      (Nat.sqrt budget +
        max config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
            config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat /
          Nat.sqrt preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        Nat.sqrt budget / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat + 2) / 448 + 1


/-- A credit, with the share of a slashing that it adds to the charge. -/
def Preset.withSlashShare (preset : Preset) (credit : Nat) : Nat :=
  credit + credit / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat + 1

/-- The allowance of a run with a budget, from preset limits.

The flag rewards of an epoch are at most the issuance bound of the curve.

A pending source counts its rewards in its own stake and in its lift, so each counts twice.

Each credit also adds its share of a slashing.

A consolidation booking adds at most the upward band of hysteresis to the lift of its source.

It also adds the rewards its source gained in the epoch's blocks, at most those of all the blocks.

The whistleblower gains of a source are paid by its slashing share instead.

A booking whose source has consolidations pending into it adds the rise its lift can still take.

That rise is at most the largest effective balance.

`chained = false` drops that term, for runs with no such booking. -/
def Preset.reserveAllowance (preset : Preset) (config : Config) (budget : Nat)
    (chained : Bool) : ReserveAllowance where
  block := preset.withSlashShare (2 * preset.blockIssuance config budget) +
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
      (preset.upwardBand + preset.blockIssuance config budget +
        if chained then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat else 0)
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
    (chained : Bool) (state : BeaconState preset fork) : Nat :=
  if .pq ≤ fork then
    (high + 1 - (getCurrentEpoch state).toNat) *
        preset.reserveSteady (preset.reserveAllowance config budget chained) +
      (reserveCharge config budget high state +
        blocksLeft high state * (preset.reserveAllowance config budget chained).block +
        (high + 1 - (getCurrentEpoch state).toNat) *
          (preset.reserveAllowance config budget chained).epoch) *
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

/-- With distinct keys, an amount counted at the keys equal to one value counts once at most. -/
private theorem sum_ite_eq_le (t x : Nat) :
    ∀ keys : List Nat, keys.Nodup → (keys.map fun b => if t = b then x else 0).sum ≤ x
  | [], _ => Nat.zero_le _
  | b :: rest, distinct => by
    simp only [List.nodup_cons] at distinct
    have ih := sum_ite_eq_le t x rest distinct.2
    simp only [List.map_cons, List.sum_cons]
    by_cases at_ : t = b
    · subst at_
      have zero : (rest.map fun b => if t = b then x else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro y member
        obtain ⟨c, inside, rfl⟩ := List.mem_map.mp member
        rw [ite_eq_right (fun same : t = c => distinct.1 (same ▸ inside))]
      simp only [↓reduceIte]
      omega
    · rw [ite_eq_right at_]
      omega

/-- With distinct keys, the amounts of a list summed at each key by target are at most their sum.
-/
private theorem sum_incoming_le (f : PendingConsolidation → Nat) (keys : List Nat)
    (distinct : keys.Nodup) :
    ∀ pending : List PendingConsolidation,
      (keys.map fun b => ((pending.filter (·.targetIndex.toNat == b)).map f).sum).sum ≤
        (pending.map f).sum
  | [] => by simp
  | p :: rest => by
    have ih := sum_incoming_le f keys distinct rest
    have once := sum_ite_eq_le p.targetIndex.toNat (f p) keys distinct
    have split : (keys.map fun b => (((p :: rest).filter (·.targetIndex.toNat == b)).map f).sum) =
        (keys.map fun b => (if p.targetIndex.toNat = b then f p else 0) +
          ((rest.filter (·.targetIndex.toNat == b)).map f).sum) := by
      apply List.map_congr_left
      intro b _
      by_cases at_ : p.targetIndex.toNat = b <;> simp [at_]
    rw [split, List.sum_map_add]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- With distinct sources, the rises of chained consolidations are at most the pending lifts. -/
theorem chainRises_le_pendingLifts {high : Nat}
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup) :
    chainRises high state ≤ pendingLifts high state := by
  unfold chainRises pendingLifts
  split
  · rename_i electra
    refine Nat.le_trans ?_ (sum_incoming_le (fun p => pendingLiftAt high state p.sourceIndex.toNat)
      _ (distinct electra) _)
    rw [List.map_map]
    apply List.sum_le_sum
    intro p _
    simp only [Function.comp]
    unfold chainRiseAt incomingLifts
    simp only [electra, ↓reduceDIte]
    split
    · split
      · exact Nat.min_le_right _ _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- A sum of quotients is at most the quotient of the sum. -/
private theorem sum_div_le (q : Nat) :
    ∀ l : List Nat, (l.map (· / q)).sum ≤ l.sum / q
  | [] => by simp
  | x :: rest => by
    have ih := sum_div_le q rest
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (Nat.div_add_div_le_add_div (x := x) (y := rest.sum)
      (z := q))

/-- A sum of doubled terms plus two each is twice the sum plus twice the length. -/
private theorem sum_map_affine {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map fun a => 2 * f a + 2).sum = 2 * (l.map f).sum + 2 * l.length
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_affine f rest]
    omega

/-- The shares of the slashings to come are at most twice the stake over the quotient.

They add two for each validator. -/
theorem slashShares_le_stakeSum :
    slashShares state ≤
      2 * (stakeSum state / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        2 * state.validators.data.size := by
  unfold slashShares stakeSum
  rw [sum_zipWith_eq_range, Array.length_toList]
  have each := sum_div_le preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat
    ((List.range state.validators.data.size).map fun i =>
      match state.validators.data.toList[i]?, state.balances.data.toList[i]? with
      | some a, some b => max a.effectiveBalance.toNat b.toNat
      | _, _ => 0)
  rw [List.map_map] at each
  simp only [Function.comp_def] at each
  have affine := sum_map_affine (fun i =>
      (match state.validators.data.toList[i]?, state.balances.data.toList[i]? with
      | some a, some b => max a.effectiveBalance.toNat b.toNat
      | _, _ => 0) / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    (List.range state.validators.data.size)
  rw [List.length_range] at affine
  have doubled := Nat.mul_le_mul_left 2 each
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_eq affine) ?_)
  swap
  · refine Nat.add_le_add_right (Nat.le_trans doubled (Nat.le_of_eq ?_)) _
    congr 3
    apply List.map_congr_left
    intro i _
    cases state.validators.data.toList[i]? <;> cases state.balances.data.toList[i]? <;> rfl
  apply List.sum_le_sum
  intro i _
  unfold slashShareAt
  simp only [Array.getElem?_toList]
  split
  · rename_i v b hv hb
    rw [hv, hb]
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- A bound on the flag rewards of the validators that the upgrade to PQ exits outside the queue.

Blocks of the two epochs after the upgrade can set them.

Each block sets them for at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` validators.

Each has at most the largest effective balance, at a curve of at least one increment. -/
def Preset.upgradeExitRewards (preset : Preset) : Nat :=
  2 * preset.SLOTS_PER_EPOCH.toNat * 54 * preset.BASE_REWARD_FACTOR.toNat *
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
    (448 * Nat.sqrt preset.EFFECTIVE_BALANCE_INCREMENT.toNat) + 1

/-- The bound on the reserve potential of a state at epoch `cur` for a run through `high`. -/
def Preset.reserveStart (preset : Preset) (config : Config) (budget high : Nat) (chained : Bool)
    (cur : Nat) : Nat :=
  (high + 1 - cur) * preset.reserveSteady (preset.reserveAllowance config budget chained) +
    (4 * budget + 2 * (budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        2 * preset.VALIDATOR_REGISTRY_LIMIT.toNat + preset.upgradeExitRewards +
        (high - cur + 1) * consolidationChurnEnvelope config budget +
        ((high + 1) * preset.SLOTS_PER_EPOCH.toNat - cur * preset.SLOTS_PER_EPOCH.toNat + 1) *
          (preset.reserveAllowance config budget chained).block +
        (high + 1 - cur) * (preset.reserveAllowance config budget chained).epoch) *
      preset.reserveScaleNum / preset.reserveScaleDen

/-- The reserve potential of a state funded by a budget is at most the start bound at its epoch.

The pending consolidations must have distinct sources.

The churn left in the consolidation queue must fit in the budget. -/
theorem reservePotential_le_start {config : Config} {budget high : Nat} {chained : Bool}
    (within : state.RegistryWithinLimit)
    (funded : stakeSum state + pendingDepositSum state ≤ budget)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (carried : ∀ electra : .pectra ≤ fork,
      (state.consolidationBalanceToConsume electra).toNat ≤ budget) :
    preset.reservePotential config budget high chained state ≤
      preset.reserveStart config budget high chained (getCurrentEpoch state).toNat := by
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
    have sized : state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat := within
    have chain := chainRises_le_pendingLifts (high := high) distinct
    have charge : reserveCharge config budget high state ≤ 4 * budget +
        2 * (budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        2 * preset.VALIDATOR_REGISTRY_LIMIT.toNat +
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
    have scaled := Nat.mul_le_mul_right (preset.reserveAllowance config budget chained).block blocks
    refine Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)) _
    omega
  · exact Nat.zero_le _

end EthLib.Consensus
