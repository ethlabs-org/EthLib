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
def rawLifts (high : Nat) (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      pendingLiftAt high state pending.sourceIndex.toNat).sum
  else 0

/-- An amount of stake with the slash share it can bring, and its rounding.

A stake that moves to a live validator raises that validator's slash share with it. -/
def Preset.withShare (preset : Preset) (amount : Nat) : Nat :=
  amount + 2 * (amount / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) + 4

/-- From Electra, the lifts of the pending consolidations, each with its slash share. -/
def pendingLifts (high : Nat) (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      preset.withShare (pendingLiftAt high state pending.sourceIndex.toNat)).sum
  else 0

/-- Four times the share of a whistleblower and a proposer in the slashing of a validator.

It is the larger of its balance and its effective balance over `WHISTLEBLOWER_REWARD_QUOTIENT`.

It is zero for a validator slashed or withdrawable, which can no longer be slashed.

A recipient that is a pending consolidation source gains in its stake, its lift and its own share.

So the share counts four times, with rounding.

A slashing pays at most it, and an update of the effective balance does not change it. -/
def slashShareAt (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]?, state.balances.data[position]? with
  | some v, some b =>
    if !v.slashed && getCurrentEpoch state < v.withdrawableEpoch then
      4 * (max v.effectiveBalance.toNat b.toNat /
        preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) + 4
    else 0
  | _, _ => 0

/-- The shares of the slashings that can still happen. -/
def slashShares (state : BeaconState preset fork) : Nat :=
  ((List.range state.validators.data.size).map (slashShareAt state)).sum

/-- From Electra, whether a consolidation pending into the validator at a position remains. -/
def hasIncoming (state : BeaconState preset fork) (position : Nat) : Bool :=
  if electra : .pectra ≤ fork then
    (state.pendingConsolidations electra).data.toList.any (·.targetIndex.toNat == position)
  else false

/-- The rise that the lift of a pending consolidation can still take from those into its source.

While any consolidation into its source remains, it is the headroom of the lift under the cap.

It counts with its slash share.

It does not read how much is pending into the source, so a pass upstream does not move it.

A source books out with its exit set, so it is never a target again, and the headroom only falls.
-/
def chainRiseAt (high : Nat) (state : BeaconState preset fork) (position : Nat) : Nat :=
  match state.validators.data[position]? with
  | some v =>
    if v.exitEpoch.toNat ≤ high && hasIncoming state position then
      preset.withShare ((getMaxEffectiveBalance preset v).toNat - pendingLiftAt high state position)
    else 0
  | none => 0

/-- From Electra, the rises that the pending lifts can still take from chained consolidations. -/
def chainRises (high : Nat) (state : BeaconState preset fork) : Nat :=
  if electra : .pectra ≤ fork then
    ((state.pendingConsolidations electra).data.toList.map fun pending =>
      chainRiseAt high state pending.sourceIndex.toNat).sum
  else 0

/-- The pending deposits with the slash shares they bring when they land.

From Gloas their count has no bound, so the rounding of each share is paid when it lands. -/
def pendingDepositCharge (state : BeaconState preset fork) : Nat :=
  pendingDepositSum state +
    4 * (pendingDepositSum state / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)

/-- The charge of a state for the window through `high`.

It is the stake that can still leave the curve and the shares of the slashings to come.

It counts the pending deposits with the shares they bring when they land.

It adds the rises that chained consolidations can still give the pending lifts.

It adds the room of the consolidation queue. -/
def reserveCharge (config : Config) (budget high : Nat) (state : BeaconState preset fork) : Nat :=
  liveStake state + pendingDepositCharge state + pendingLifts high state + chainRises high state +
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

/-- A bound on the stake of the validators that leave the curve at one epoch boundary, in Gwei.

Each queue reads its churn at booking, from the total then, which is at most the budget.

So it is not bounded by the curve now.

From Electra, it is one exit churn, and from Gloas, also one consolidation churn.

Each churn is at most the larger of its floor and the budget over its quotients.

An exit assigned before Electra adds a cohort of validators at the activation balance.

Its churn reads the active count at booking, which is at most the size of the registry then.

So any bound `registry` on the size of the registry along the run serves. -/
def Preset.leaverBound (preset : Preset) (config : Config) (budget registry : Nat) : Nat :=
  max config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
      config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
    config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
    budget / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat +
    budget / config.CHURN_LIMIT_QUOTIENT.toNat +
    budget / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat +
    max 1 (max config.MIN_PER_EPOCH_CHURN_LIMIT.toNat
        (registry / config.CHURN_LIMIT_QUOTIENT.toNat)) * preset.MIN_ACTIVATION_BALANCE.toNat

/-- A bound on the rewards that the blocks of one epoch pay their proposers, at a budget.

From PQ a block has no sync aggregate.

Its proposer earns `54 / 448` of the base rewards of the flags it sets, for at most two epochs.

Each base reward is the effective balance times the factor, over the square root of the curve.

The flag setters have at most twice the curve, and the leavers of `Preset.leaverBound`.

The square root of the curve is at least that of one increment, and at most that of the budget.

The bound holds for one block, and for all the blocks of an epoch, since each flag is set once. -/
def Preset.blockIssuance (preset : Preset) (config : Config) (budget registry : Nat) : Nat :=
  54 * preset.BASE_REWARD_FACTOR.toNat *
      (2 * Nat.sqrt budget +
        preset.leaverBound config budget registry /
          Nat.sqrt preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 8) / 448 + 1

/-- The allowance of a run with a budget, from preset limits.

A credit `R` to a validator adds `R` to its stake, and at most `R + 2⌊R/Q⌋ + 2` to its lift.

It adds at most `4⌊R/Q⌋ + 4` to its share, so the flag rewards count `2R + 6⌊R/Q⌋ + 6`.

The rewards of an epoch round once for each validator, at most `registry`.

They round in the lift once for each pending consolidation.

Each deposit that lands in an epoch rounds the share of its validator once.

A consolidation booking adds at most the upward band of hysteresis to the lift of its source.

It also adds the rewards its source gained in the epoch's blocks, at most those of all the blocks.

The lift enters with its share and rounding.

A switch to compounding moves an excess from a balance to a pending deposit, and adds at most 4.

The whistleblower gains of a source are paid by the share of the slashed validator instead.

Each deposit request adds the rounding of its share.

A booking whose source has consolidations pending into it adds the rise its lift can still take.

That rise is at most the largest effective balance, with its share.

`chained = false` drops that term, for runs with no such booking. -/
def Preset.reserveAllowance (preset : Preset) (config : Config) (budget registry : Nat)
    (chained : Bool) : ReserveAllowance where
  block := 2 * preset.blockIssuance config budget registry +
      6 * (preset.blockIssuance config budget registry /
        preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) + 6 +
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat *
      (preset.upwardBand + preset.blockIssuance config budget registry +
        2 * (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
          preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) + 8 +
        if chained then preset.withShare preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat else 0) +
    4 * preset.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
  epoch := 2 * preset.epochIssuance budget +
      6 * (preset.epochIssuance budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) + 6 +
    4 * registry + 2 * preset.PENDING_CONSOLIDATIONS_LIMIT.toNat +
    4 * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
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
def Preset.reservePotential (preset : Preset) (config : Config) (budget registry high : Nat)
    (chained : Bool) (state : BeaconState preset fork) : Nat :=
  if .pq ≤ fork then
    (high + 1 - (getCurrentEpoch state).toNat) *
        preset.reserveSteady (preset.reserveAllowance config budget registry chained) +
      (reserveCharge config budget high state +
        blocksLeft high state * (preset.reserveAllowance config budget registry chained).block +
        (high + 1 - (getCurrentEpoch state).toNat) *
          (preset.reserveAllowance config budget registry chained).epoch) *
        preset.reserveScaleNum / preset.reserveScaleDen
  else 0

/-- A deposit amount with the slash shares it brings when it lands, without the rounding. -/
def Preset.depositCredit (preset : Preset) (amount : Nat) : Nat :=
  amount + 4 * (amount / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)

/-- Two deposit credits are at most the credit of their sum. -/
theorem Preset.depositCredit_add_le (preset : Preset) (a b : Nat) :
    preset.depositCredit a + preset.depositCredit b ≤ preset.depositCredit (a + b) := by
  unfold Preset.depositCredit
  have := Nat.div_add_div_le_add_div (x := a) (y := b)
    (z := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
  omega

/-- The unscaled sum of the potential: the charge, a credit, and the allowances left. -/
def Preset.reserveInner (preset : Preset) (config : Config) (budget registry high : Nat)
    (chained : Bool) (credit : Nat) (state : BeaconState preset fork) : Nat :=
  reserveCharge config budget high state + credit +
    blocksLeft high state * (preset.reserveAllowance config budget registry chained).block +
    (high + 1 - (getCurrentEpoch state).toNat) *
      (preset.reserveAllowance config budget registry chained).epoch

/-- From PQ, the reserve potential with a credit counted in its scaled sum.

A run counts there the deposits it may still make. -/
def Preset.reservePotentialWith (preset : Preset) (config : Config) (budget registry high : Nat)
    (chained : Bool) (credit : Nat) (state : BeaconState preset fork) : Nat :=
  if .pq ≤ fork then
    (high + 1 - (getCurrentEpoch state).toNat) *
        preset.reserveSteady (preset.reserveAllowance config budget registry chained) +
      preset.reserveInner config budget registry high chained credit state *
        preset.reserveScaleNum / preset.reserveScaleDen
  else 0

/-- With no credit, the potential is the reserve potential. -/
theorem Preset.reservePotentialWith_zero (preset : Preset) (config : Config)
    (budget registry high : Nat) (chained : Bool) (state : BeaconState preset fork) :
    preset.reservePotentialWith config budget registry high chained 0 state =
      preset.reservePotential config budget registry high chained state :=
  rfl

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

/-- With distinct sources, the raw pending lifts are at most the stake of all the validators. -/
theorem rawLifts_le_stakeSum {high : Nat}
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup) :
    rawLifts high state ≤ stakeSum state := by
  unfold rawLifts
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

/-- A sum of amounts with their shares is at most the sum, its share and four for each amount. -/
private theorem sum_withShare_le {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map fun a => preset.withShare (f a)).sum ≤
      (l.map f).sum + 2 * ((l.map f).sum / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        4 * l.length
  | [] => by simp
  | a :: rest => by
    have ih := sum_withShare_le f rest
    have split := Nat.div_add_div_le_add_div (x := f a) (y := (rest.map f).sum)
      (z := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Preset.withShare]
    unfold Preset.withShare at ih
    omega

/-- The pending lifts are at most the raw lifts with their share, and four for each entry. -/
theorem pendingLifts_le {high : Nat}
    (queued : ∀ electra : .pectra ≤ fork,
      (state.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) :
    pendingLifts high state ≤ rawLifts high state +
      2 * (rawLifts high state / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        4 * preset.PENDING_CONSOLIDATIONS_LIMIT.toNat := by
  unfold pendingLifts rawLifts
  split
  · rename_i electra
    have := sum_withShare_le (preset := preset)
      (fun pending : PendingConsolidation => pendingLiftAt high state pending.sourceIndex.toNat)
      (state.pendingConsolidations electra).data.toList
    have size := queued electra
    rw [Array.length_toList] at this
    omega
  · simp

/-- A sum whose terms are each at most a bound is at most the bound for each term. -/
private theorem sum_map_le_const {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: rest, each => by
    have ih := sum_map_le_const f c rest (fun b member => each b (by simp [member]))
    have here := each a (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The cap of a validator is at most the largest cap. -/
private theorem getMaxEffectiveBalance_le_largest (v : Validator) :
    (getMaxEffectiveBalance preset v).toNat ≤ preset.largestEffectiveBalance := by
  unfold getMaxEffectiveBalance Preset.largestEffectiveBalance
  split <;> omega

/-- The rises of chained consolidations are at most the largest cap with its share.

That bound counts once for each pending consolidation. -/
theorem chainRises_le {high : Nat}
    (queued : ∀ electra : .pectra ≤ fork,
      (state.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) :
    chainRises high state ≤
      preset.PENDING_CONSOLIDATIONS_LIMIT.toNat *
        preset.withShare preset.largestEffectiveBalance := by
  unfold chainRises
  split
  · rename_i electra
    have each : ∀ pending ∈ (state.pendingConsolidations electra).data.toList,
        chainRiseAt high state pending.sourceIndex.toNat ≤
          preset.withShare preset.largestEffectiveBalance := by
      intro pending _
      unfold chainRiseAt
      split
      · rename_i v _
        split
        · unfold Preset.withShare
          have cap := getMaxEffectiveBalance_le_largest (preset := preset) v
          have := Nat.div_le_div_right
            (c := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
            (show (getMaxEffectiveBalance preset v).toNat -
              pendingLiftAt high state pending.sourceIndex.toNat ≤
                preset.largestEffectiveBalance by omega)
          omega
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    have summed := sum_map_le_const _ _ _ each
    rw [Array.length_toList] at summed
    exact summed.trans (Nat.mul_le_mul_right _ (queued electra))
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

/-- A sum of quadrupled terms plus four each is four times the sum plus four times the length. -/
private theorem sum_map_affine {α : Type} (f : α → Nat) :
    ∀ l : List α, (l.map fun a => 4 * f a + 4).sum = 4 * (l.map f).sum + 4 * l.length
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_affine f rest]
    omega

/-- The shares of the slashings to come are at most four times the stake over the quotient.

They add four for each validator. -/
theorem slashShares_le_stakeSum :
    slashShares state ≤
      4 * (stakeSum state / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        4 * state.validators.data.size := by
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
  have doubled := Nat.mul_le_mul_left 4 each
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
def Preset.reserveStart (preset : Preset) (config : Config) (budget registry high : Nat)
    (chained : Bool) (cur : Nat) : Nat :=
  (high + 1 - cur) * preset.reserveSteady (preset.reserveAllowance config budget registry chained) +
    (5 * budget + 6 * (2 * budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        4 * preset.VALIDATOR_REGISTRY_LIMIT.toNat +
        preset.PENDING_CONSOLIDATIONS_LIMIT.toNat *
          (4 + preset.withShare preset.largestEffectiveBalance) +
        preset.upgradeExitRewards +
        (high - cur + 1) * consolidationChurnEnvelope config budget +
        ((high + 1) * preset.SLOTS_PER_EPOCH.toNat - cur * preset.SLOTS_PER_EPOCH.toNat + 1) *
          (preset.reserveAllowance config budget registry chained).block +
        (high + 1 - cur) * (preset.reserveAllowance config budget registry chained).epoch) *
      preset.reserveScaleNum / preset.reserveScaleDen

/-- The start bound falls as the epoch it is read at rises.

So the bound at the start of a run also bounds the jump of the upgrade to PQ, later on it. -/
theorem Preset.reserveStart_antitone (preset : Preset) {config : Config}
    {budget registry high : Nat} {chained : Bool} {cur later : Nat} (le : cur ≤ later) :
    preset.reserveStart config budget registry high chained later ≤
      preset.reserveStart config budget registry high chained cur := by
  unfold Preset.reserveStart
  have slots : (high + 1) * preset.SLOTS_PER_EPOCH.toNat -
        later * preset.SLOTS_PER_EPOCH.toNat + 1 ≤
      (high + 1) * preset.SLOTS_PER_EPOCH.toNat - cur * preset.SLOTS_PER_EPOCH.toNat + 1 := by
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat le
    omega
  gcongr

/-- The reserve potential of a state funded by twice a budget is at most the start bound.

The start bound is read at the state's epoch.

The pending consolidations must have distinct sources.

`registry` may be any number, since only the allowances read it.

The churn left in the consolidation queue must fit in the budget. -/
theorem reservePotential_le_start {config : Config} {budget registry high : Nat} {chained : Bool}
    (within : state.RegistryWithinLimit)
    (funded : stakeSum state + pendingDepositSum state ≤ 2 * budget)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (carried : ∀ electra : .pectra ≤ fork,
      (state.consolidationBalanceToConsume electra).toNat ≤ budget)
    (queued : ∀ electra : .pectra ≤ fork,
      (state.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) :
    preset.reservePotential config budget registry high chained state ≤
      preset.reserveStart config budget registry high chained (getCurrentEpoch state).toNat := by
  unfold Preset.reservePotential Preset.reserveStart
  split
  · have live := liveStake_le_stakeSum (state := state)
    have raw := rawLifts_le_stakeSum (high := high) distinct
    have lifts := pendingLifts_le (high := high) queued
    have rawDivided := Nat.div_le_div_right
      (c := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) raw
    have shares := slashShares_le_stakeSum (state := state)
    have divided := Nat.div_le_div_right
      (c := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
      (show stakeSum state ≤ 2 * budget by omega)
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
    have chain := chainRises_le (high := high) queued
    have splitDiv := Nat.div_add_div_le_add_div (x := stakeSum state) (y := pendingDepositSum state)
      (z := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    have fundedDiv := Nat.div_le_div_right
      (c := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) funded
    have charge : reserveCharge config budget high state ≤ 5 * budget +
        6 * (2 * budget / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) +
        4 * preset.VALIDATOR_REGISTRY_LIMIT.toNat +
        preset.PENDING_CONSOLIDATIONS_LIMIT.toNat *
          (4 + preset.withShare preset.largestEffectiveBalance) +
        (high - (getCurrentEpoch state).toNat + 1) * consolidationChurnEnvelope config budget := by
      unfold reserveCharge pendingDepositCharge
      rw [Nat.mul_add]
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
    have scaled :=
      Nat.mul_le_mul_right (preset.reserveAllowance config budget registry chained).block blocks
    refine Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)) _
    omega
  · exact Nat.zero_le _

end EthLib.Consensus
