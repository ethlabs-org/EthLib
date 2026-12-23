module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExitsTied
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing

/-!
# Proofs: a floor on the total active stake over a window

The base reward divides by the root of the total active stake, so rewards need a floor on it.

The floor counts the validators that are active, unslashed and not exiting at the first state `x`.

It takes off all that a window of `W` epochs can take from them.

No ceiling on the totals is assumed: exits are priced at the churns of the largest ring.

The caller picks a root `R` with `R * R` at most the floor that it gives.

Then each penalty reads an earlier total, and the endpoint's total is never assumed.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## What the floor reads, and the floor -/

/-- The positions of `x` that are active, unslashed and not exiting. -/
def steady (x : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    (x.state.validators.data[i]?).any fun v =>
      isActiveValidator v (getCurrentEpoch x.state) && !v.slashed && v.exitEpoch == FAR_FUTURE_EPOCH

/-- What a state shows that the floor on the total active stake reads. -/
structure FloorSeen where
  /-- The stake of the steady validators that their balance and their maximum back. -/
  backed : Nat
  /-- The larger of the balance and the effective balance, summed over the steady validators. -/
  reserve : Nat
  /-- The count of the steady validators. -/
  count : Nat
  /-- The queued partial withdrawals and the balances that both exit queues carry. -/
  backlog : Nat
  /-- The largest inactivity score of a steady validator. -/
  maxScore : Nat

/-- What `x` shows, as a function of `x`. -/
def floorSeen (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) : FloorSeen :=
  have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
  have altair : .altair ≤ x.fork := Nat.le_trans (by decide) pq
  { backed := ∑ i ∈ steady x, min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i))
    reserve := ∑ i ∈ steady x, max (actualBalanceAt x i) (effectiveAt x i)
    count := (steady x).card
    backlog := ((x.state.pendingPartialWithdrawals electra).data.toList.map (·.amount.toNat)).sum +
      (x.state.exitBalanceToConsume electra).toNat +
      (x.state.consolidationBalanceToConsume electra).toNat
    maxScore := (steady x).sup fun i =>
      (((x.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 }

/-- The denominator of the loss rate, at a root `R` of the total. -/
def lossScale (config : Config) (preset : Preset) (R : Nat) : Nat :=
  WEIGHT_DENOMINATOR.toNat * R * inactivityQuotient preset config *
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat

/-- What `W` epochs take from one unit of stake outside the orbit, over `lossScale`.

The three terms are the missed flags, the inactivity penalties and one slashing. -/
def lossRate (config : Config) (preset : Preset) (o : FloorSeen) (W R : Nat) : Nat :=
  let weight := (participationFlagWeight .pq ⟨0, by decide⟩).toNat +
    (participationFlagWeight .pq ⟨1, by decide⟩).toNat
  let Q := inactivityQuotient preset config
  let S := preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat
  let bias := config.INACTIVITY_SCORE_BIAS.toNat
  W * (weight * preset.BASE_REWARD_FACTOR.toNat) * Q * S +
    WEIGHT_DENOMINATOR.toNat * R * S * (W * o.maxScore + bias * (W * (W + 1) / 2)) +
    WEIGHT_DENOMINATOR.toNat * R * Q

/-- What exits, consolidations and partial withdrawals take from the total in `W` epochs.

It counts a departure by its exit epoch, at its booked price.

A consolidation's source counts from its exit, although its balance moves later.

The churns are those of the largest ring, so no ceiling on the totals is assumed. -/
def exitedWithin (config : Config) (preset : Preset) (o : FloorSeen) (W : Nat) : Nat :=
  o.backlog + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    W * (pinExitChurn config preset + pinConsolidationChurn config preset)

/-- **The steady stake that `W` epochs leave, if every earlier total is at least `R * R`.**

`U` bounds the orbit candidates per seat. -/
def stakeKept (config : Config) (preset : Preset) (o : FloorSeen) (W U R : Nat) : Nat :=
  o.backed - (o.reserve * lossRate config preset o W R / lossScale config preset R + 1 +
    StakeFall.windowTerm preset * o.count +
    W * ((U - 1) * flagPenaltyPrice preset
      (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) (R * R)) +
    exitedWithin config preset o W)

/-! ## Exits and partial withdrawals -/

/-- What the exit queue carries above a cap is at most what it carries. -/
private theorem queueCarryExcess_le {fork : Fork} (electra : .pectra ≤ fork)
    (exitCap consolidationCap : Nat) (s : BeaconState preset fork) :
    queueCarryExcess exitCap consolidationCap s ≤
      (s.exitBalanceToConsume electra).toNat + (s.consolidationBalanceToConsume electra).toNat := by
  unfold queueCarryExcess exitCarryExcess consolidationCarryExcess
  split <;> split <;> split <;> omega

/-- **The exits of a window at their booked price, and its partial withdrawals, fit one bound.**

`post` holds validators whose exit the run books and that have exited by the epoch of `y`.

A consolidation's source is one of them. -/
theorem Run.bookings_le_exitedWithin {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset) (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    {W : Nat} (window : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch x).toNat + W)
    (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch y).toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (P : Finset Nat) (small : ∀ i ∈ P, i < 2 ^ 64) :
    ∃ booked : ValidatorIndex → Nat, PinPostBooked config checks tail post booked ∧
      Models.stake booked post + ∑ i ∈ P, StakeFall.partials i events ≤
        exitedWithin config preset (floorSeen ⟨fork, x⟩ pq) W := by
  obtain ⟨booked, priced, bound⟩ := Run.bookingsPartials_le_jointFrom genesis caps raised order
    fits pq shared tail post charged replayed P small
  refine ⟨booked, priced, bound.trans ?_⟩
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have carry := queueCarryExcess_le (preset := preset) electra (pinExitChurn config preset)
    (pinConsolidationChurn config preset) x
  have queued := (((List.filter_sublist (p := fun entry : PendingPartialWithdrawal =>
    decide (entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch y).toNat))
    (l := (x.pendingPartialWithdrawals electra).data.toList)).map
      (·.amount.toNat)).sum_le_sum fun _ _ => Nat.zero_le _)
  -- The exits of the window start after the lookahead, so `W` epochs of each churn cover them.
  have exits := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show (getCurrentEpoch y).toNat + 1 -
      ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) ≤ W by omega)
  have consolidations := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch y).toNat -
      ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) ≤ W by omega)
  unfold exitedWithin floorSeen
  unfold pinCarryExcess
  rw [Nat.mul_add]
  dsimp only at queued ⊢
  omega

end EthLib.Consensus.DirectSafety
