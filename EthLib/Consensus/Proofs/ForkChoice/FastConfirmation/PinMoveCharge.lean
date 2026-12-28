module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve

/-!
# What effective balances can move between the finalized state and a call

A call's branch and a counted branch can each raise or lower effective balances after their split.

`pinMoveCharge` bounds the weighted moves of a call within depth 4.

It leaves two parts out: correlation penalties and slashings after the split.

`pinCorrelation` and the call's margin pay for those.

The charge reads the balances and queues of the finalized state `fin`.

From the call's state it reads the epoch, which decides what is due, its cores and slashed flags.

It adds what each core member can gain and lose by itself.

It adds the credits that can go to any validator, and the moves of validators that enter a core.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- The validators of `fin` that stay active through the window: unslashed and without an exit. -/
def pinSteady (fin : BeaconState preset fork) : Finset ℕ :=
  (Finset.range fin.validators.data.size).filter fun i =>
    isActiveAt fin (getCurrentEpoch fin) i &&
      (fin.validators.data[i]?).any fun v => !v.slashed && v.exitEpoch == FAR_FUTURE_EPOCH

/-- What votes of weight `weight` are worth in one epoch, for a validator with balance `balance`.

`floor` is a lower bound on the active stake, and `weight` counts in parts of 64. -/
def pinVotePrice (preset : Preset) (weight balance floor : ℕ) : ℕ :=
  weight * preset.BASE_REWARD_FACTOR.toNat * balance /
    (WEIGHT_DENOMINATOR.toNat * (max 1 floor).sqrt)

/-- A bound on the orbit factor of validator `i`, over the three sets that `fin` holds. -/
def pinScale (pq : .pq ≤ fork) (fin : BeaconState preset fork) (i : ℕ) : ℕ :=
  [getPreviousEpoch fin, getCurrentEpoch fin, getCurrentEpoch fin + 1].foldl (init := 1)
    fun top epoch => max top <|
      match getAttestingSet fin pq epoch with
      | .ok set => if set.orbit.data.contains (UInt64.ofNat i) then
          (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) / set.orbit.data.size else 1
      | .error _ => 1

/-- What validator `i` can gain for its own votes, and lose for missing them, over `ends` ends.

Votes earn at most `56 / 64` of the base reward, and missing them costs `41 / 64`. -/
def pinOwnGain (pq : .pq ≤ fork) (fin : BeaconState preset fork) (floor ends i : ℕ) : ℕ :=
  ends * (pinScale pq fin i * pinVotePrice preset 56 (PinTerms.capAt ⟨fork, fin⟩ i) floor)

/-- The inactivity score of validator `i` in `fin`. -/
def pinScore (pq : .pq ≤ fork) (fin : BeaconState preset fork) (i : ℕ) : ℕ :=
  (((fin.inactivityScores (Nat.le_trans (by decide) pq)).data[i]?).map (·.toNat)).getD 0

def pinOwnLoss (config : Config) (pq : .pq ≤ fork) (fin : BeaconState preset fork)
    (floor ends i : ℕ) : ℕ :=
  ends * (pinScale pq fin i * pinVotePrice preset 41 (PinTerms.capAt ⟨fork, fin⟩ i) floor +
    PinTerms.capAt ⟨fork, fin⟩ i * (pinScore pq fin i + ends * config.INACTIVITY_SCORE_BIAS.toNat) /
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat))

/-- The partial withdrawals of validator `i` in `fin`'s queue that are due by the call's epoch. -/
def pinDueByCall (state fin : BeaconState preset fork) (i : ℕ) : ℕ :=
  if electra : .pectra ≤ fork then
    (((fin.pendingPartialWithdrawals electra).data.toList.filter fun w =>
      w.validatorIndex.toNat = i && decide (w.withdrawableEpoch ≤ getCurrentEpoch state)).map
        (·.amount.toNat)).sum
  else 0

/-- A lower bound on the effective balance of validator `i` in the window.

It is not the smallest balance that the validator can reach.

It subtracts every queued withdrawal in full, but a payment leaves the activation balance.

So it can be `0` for a validator that keeps 32 ETH. -/
def pinLowBalance (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (floor i : ℕ) : ℕ :=
  min (balanceAt fin i) (actualBalanceAt ⟨fork, fin⟩ i) -
    (pinOwnLoss config pq fin floor 3 i + pinDueByCall state fin i +
      PinTerms.capAt ⟨fork, fin⟩ i /
        (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)

/-- Half of the steady stake, if the window leaves at least that half, and else `0`. -/
def pinFloor (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork) : ℕ :=
  let half := (∑ i ∈ pinSteady fin,
    min (balanceAt fin i) (actualBalanceAt ⟨fork, fin⟩ i)) / 2
  if half ≤ ∑ i ∈ pinSteady fin, pinLowBalance config pq state fin half i then half else 0

/-- What member `i` can gain and lose by itself over `ends` ends, due withdrawals included. -/
def pinMemberGain (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  pinOwnGain pq fin (pinFloor config pq state fin) ends i
def pinMemberLoss (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  pinOwnLoss config pq fin (pinFloor config pq state fin) ends i + pinDueByCall state fin i

/-- All rises of member `i` by itself over `ends` ends.

After a move the balance is within one increment of the effective balance.

So a rise needs the rest of the upward band, and on mainnet that is 0.25 ETH.

With smaller own gains the member rises at most once, from what it holds in `fin`. -/
def pinMemberRise (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  let gain := pinMemberGain config pq state fin ends i
  let balance := actualBalanceAt ⟨fork, fin⟩ i
  let effective := balanceAt fin i
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  if gain ≤ preset.upwardBand - inc then
    if effective + preset.upwardBand < balance + gain then
      min (balance + gain) (PinTerms.capAt ⟨fork, fin⟩ i) - effective else 0
  else gain + (min balance (PinTerms.capAt ⟨fork, fin⟩ i) - effective) + ends * inc

/-- All falls of member `i` by itself over `ends` ends.

After a move the effective balance is at most the balance.

So a fall needs the downward band, and on mainnet that is 0.25 ETH.

With smaller own losses the member falls at most once, from what it holds in `fin`.

A queued withdrawal can ask for more than the member holds.

So the falls are also at most the stored maximum at each end. -/
def pinMemberFall (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  let loss := pinMemberLoss config pq state fin ends i
  let balance := actualBalanceAt ⟨fork, fin⟩ i
  let effective := balanceAt fin i
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let low := balance - loss
  if loss ≤ preset.downwardBand then
    if effective ≤ low + preset.downwardBand then 0 else effective - (low - low % inc)
  else min (loss + (effective - balance) + ends * inc)
    (ends * PinTerms.capAt ⟨fork, fin⟩ i)

/-- The validators that are active at some epoch of the window, or in the epoch before it.

The first end of the window still pays for the votes of that earlier epoch. -/
def pinWindowActive (state fin : BeaconState preset fork) : Finset ℕ :=
  (Finset.range fin.validators.data.size).filter fun i =>
    pinUpcomingAt fin (getCurrentEpoch state + 1) i || isActiveAt fin (getPreviousEpoch fin) i

/-- A bound on the orbit factor of any validator in the window.

The first part covers the three sets in `fin`, and the second one a set written later. -/
def pinTopScale (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork) : ℕ :=
  max 1 (max ((Finset.range fin.validators.data.size).sup (pinScale pq fin))
    (((pinWindowActive state fin).card + config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat))

/-- The base reward of one increment at the floor. -/
def pinRate (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork) : ℕ :=
  preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
    max 1 (pinFloor config pq state fin).sqrt

/-- The effective balance of validator `i`, or its balance up to the maximum if that is larger.

A credit from before `fin` can still lift the effective balance at the next epoch end. -/
def pinReachedBalance (fin : BeaconState preset fork) (i : ℕ) : ℕ :=
  max (balanceAt fin i)
    (min (actualBalanceAt ⟨fork, fin⟩ i) (PinTerms.capAt ⟨fork, fin⟩ i))

/-- The `count` largest of these balances, added up. -/
def pinTopBalances (fin : BeaconState preset fork) (count : ℕ) : ℕ :=
  ((((List.range fin.validators.data.size).map (pinReachedBalance fin)).mergeSort
    (fun a b => decide (b ≤ a))).take count).sum

/-- Every queued consolidation that can land by the end of the call's epoch. -/
def pinLandings (state fin : BeaconState preset fork) : List PendingConsolidation :=
  if electra : .pectra ≤ fork then
    (fin.pendingConsolidations electra).data.toList.filter fun c =>
      (fin.validators.data[c.sourceIndex.toNat]?).any fun v =>
        !v.slashed && decide (v.withdrawableEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
  else []

/-- What the sources of these consolidations can move, each at `pinInflowMass`.

A source has left before `fin`, so only another landing can lift it, and that one is counted too. -/
def pinLandingMass (state fin : BeaconState preset fork) : ℕ :=
  ((pinLandings state fin).map fun c => pinInflowMass fin c.sourceIndex.toNat).sum

/-- Deposits and proposer rewards on one branch. -/
def pinPaid (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ :=
  -- Only core and orbit members vote, and the orbit factor scales the reward for an orbit vote.
  let stake := (config.CORE_SIZE.toNat + pinTopScale config pq state fin *
    config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  -- Each vote pays its proposer once per target epoch, and `ends + 1` targets count.
  pinDepositCarry fin + ends * config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat +
    (ends + 1) * (stake / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      pinRate config pq state fin) * 56 / 448

/-- Slashing rewards on one branch.

Each block slashes at most 16 proposers and 64 attesters on mainnet.

A slashed validator pays a share of its effective balance, which can rise in the window.

The rewards can lift balances too, so the quotient is one less.

A validator that is slashed can receive a landing, or it can be the source of one.

A source then costs its stored maximum. -/
def pinSlashingRise (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ :=
  let many := ends * preset.SLOTS_PER_EPOCH.toNat * (preset.MAX_PROPOSER_SLASHINGS.toNat +
    preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2)
  (pinTopBalances fin many +
      ∑ i ∈ Finset.range fin.validators.data.size,
        pinOwnGain pq fin (pinFloor config pq state fin) ends i +
      pinPaid config pq state fin ends + pinLandingMass state fin +
      ((pinLandings state fin).map fun c =>
        PinTerms.capAt ⟨fork, fin⟩ c.sourceIndex.toNat).sum) /
    ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1)

/-- Every credit that can go to any validator, with its rounding, on one branch.

At each end each deposit and each landing can cross a band, and so can each block's rewards. -/
def pinSharedRise (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ :=
  pinPaid config pq state fin ends + pinSlashingRise config pq state fin ends +
    ends * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat +
      (pinLandings state fin).length) * preset.upwardBand

/-- How far credits from before `fin` can still lift the validators outside `skip`.

It counts the validators active in the window, each past its upward band. -/
def outsideRise (state fin : BeaconState preset fork) (skip : Finset ValidatorIndex) : ℕ :=
  ∑ i ∈ (pinWindowActive state fin).filter (fun i => UInt64.ofNat i ∉ skip),
    (pinReachedBalance fin i - balanceAt fin i - preset.upwardBand)

/-- What the same validators can still lose to due withdrawals and to losses from before `fin`.

Each loss from before `fin` counts past the downward band.

A queued withdrawal can ask for more than the validator holds.

So each validator counts at most its stored maximum at each end. -/
def outsideFall (state fin : BeaconState preset fork) (skip : Finset ValidatorIndex) : ℕ :=
  ∑ i ∈ (pinWindowActive state fin).filter (fun i => UInt64.ofNat i ∉ skip),
    min (pinDueByCall state fin i +
        (balanceAt fin i - actualBalanceAt ⟨fork, fin⟩ i - preset.downwardBand))
      ((pinDepth state fin - 1) * PinTerms.capAt ⟨fork, fin⟩ i)

/-- What votes of stake `stake` earn and miss in `ends` epochs, at the largest orbit factor.

It takes the largest inactivity score of the validators active in the window or the epoch before.

A validator that exited earlier keeps its last score forever, and it does not count. -/
def pinVoteMoves (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends stake : ℕ) : ℕ × ℕ :=
  let bias := config.INACTIVITY_SCORE_BIAS.toNat
  let floor := pinFloor config pq state fin
  let score := (pinWindowActive state fin).sup (pinScore pq fin) + ends * bias
  (ends * (pinTopScale config pq state fin * pinVotePrice preset 56 stake floor),
    ends * (pinTopScale config pq state fin * pinVotePrice preset 41 stake floor +
      stake * score / (bias * (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)))

/-- What the core updates of a window can pay for entrants, with at most `churn` for each update.

The window has `ends` epoch ends, and the update of its last one comes too late to count. -/
def entryBudget (pq : .pq ≤ fork) (fin : BeaconState preset fork) (ends churn : ℕ) : ℕ :=
  (fin.coreEntryBalance pq).toNat + (ends - 1) * churn

/-- A bound on the number of validators that enter a core on one branch.

Each entrant is unslashed and active in the window, and it costs its effective balance.

`pinLowBalance` is a lower bound on that balance, and it can be `0` for some validators.

Take any amount `b`: the validators with a lower bound under `b` count one by one.

The others each cost at least `b`, so the budget pays for few of them.

The count takes the best `b`, so one validator with a small bound adds at most one. -/
def entrantCount (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends churn : ℕ) : ℕ :=
  let clean := (pinWindowActive state fin).filter fun i =>
    (fin.validators.data[i]?).any fun v => !v.slashed
  let low := pinLowBalance config pq state fin (pinFloor config pq state fin)
  (insert 0 (clean.image low)).inf' (Finset.insert_nonempty _ _) fun b =>
    if b = 0 then clean.card
    else (clean.filter (low · < b)).card + entryBudget pq fin ends churn / b

/-- **Take any positive amount `b`. Only validators with a lower bound under `b` count one by one.**

So the count is small if few unslashed validators active in the window have so small a bound. -/
theorem entrantCount_le (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends churn : ℕ) {b : ℕ} (positive : 0 < b) :
    entrantCount config pq state fin ends churn ≤
      (((pinWindowActive state fin).filter fun i =>
        (fin.validators.data[i]?).any fun v => !v.slashed).filter fun i =>
          pinLowBalance config pq state fin (pinFloor config pq state fin) i < b).card +
        entryBudget pq fin ends churn / b := by
  unfold entrantCount
  dsimp only
  set clean := (pinWindowActive state fin).filter fun i =>
    (fin.validators.data[i]?).any fun v => !v.slashed
  set low := pinLowBalance config pq state fin (pinFloor config pq state fin)
  by_cases some : (clean.filter (b ≤ low ·)).Nonempty
  · -- The smallest bound from `b` on is a candidate, and as many validators are under it.
    obtain ⟨i, member, least⟩ := Finset.exists_mem_eq_inf' some low
    obtain ⟨inClean, large⟩ := Finset.mem_filter.mp member
    refine (Finset.inf'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem low inClean))).trans ?_
    rw [ite_eq_right (by omega)]
    refine Nat.add_le_add (Finset.card_le_card fun j small => ?_)
      (Nat.div_le_div_left large positive)
    have inside := (Finset.mem_filter.mp small).1
    have under : low j < low i := (Finset.mem_filter.mp small).2
    refine Finset.mem_filter.mpr ⟨inside, Nat.lt_of_not_le fun reach => ?_⟩
    have := Finset.inf'_le low
      (show j ∈ clean.filter (b ≤ low ·) from Finset.mem_filter.mpr ⟨inside, reach⟩)
    omega
  · refine (Finset.inf'_le _ (Finset.mem_insert_self _ _)).trans ?_
    rw [ite_eq_left rfl]
    refine le_trans (Finset.card_le_card fun j inside => ?_) (Nat.le_add_right _ _)
    refine Finset.mem_filter.mpr ⟨inside, Nat.lt_of_not_le fun reach => ?_⟩
    exact some ⟨j, Finset.mem_filter.mpr ⟨inside, reach⟩⟩

/-- A bound on the stake of these entrants at any time in the window.

It is the budget, every credit and debt, and each entrant's own moves at the largest balance. -/
def entrantStake (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends churn : ℕ) (skip : Finset ValidatorIndex) : ℕ :=
  let one := pinVoteMoves config pq state fin ends preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  entryBudget pq fin ends churn + pinPaid config pq state fin ends +
    pinSlashingRise config pq state fin ends + pinLandingMass state fin +
    outsideRise state fin skip + outsideFall state fin skip +
    entrantCount config pq state fin ends churn *
      (one.1 + one.2 + preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.upwardBand +
        preset.downwardBand + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
          (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)

/-- All rises, and all falls, of the validators that enter a core on one branch.

The credits and debts that `fin` already holds for a validator of `skip` are left out.

At each end an entrant can cross a band, so each end costs it one increment. -/
def entrantMoves (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends churn : ℕ) (skip : Finset ValidatorIndex) : ℕ × ℕ :=
  if ends ≤ 1 then (0, 0) else
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let votes := pinVoteMoves config pq state fin ends
      (entrantStake config pq state fin ends churn skip)
    let count := entrantCount config pq state fin ends churn
    (votes.1 + count * (ends * inc + preset.upwardBand) + outsideRise state fin skip,
      votes.2 + count * (ends * inc + preset.downwardBand) + outsideFall state fin skip)

/-- The moves of the entrants of the pin.

Each update has the largest churn of the configuration.

The members of the cores of `fin` have their own terms, so they are left out here. -/
abbrev pinEntrantMoves (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ × ℕ :=
  entrantMoves config pq state fin ends (pinCoreChurn config preset) (heldCoreSets fin pq)

/-- The weights at depth `depth`: a member's fall, a shared rise and an entrant's fall.

A member's own rise weighs 3, because it is the same validator on both branches. -/
def pinMoveWeights (depth : ℕ) : ℕ × ℕ × ℕ :=
  if depth ≤ 2 then (2, 3, 2) else if depth = 3 then (7, 5, 7) else (9, 5, 10)

/-- A bound on all weighted moves without any estimate.

An end moves an effective balance by at most the stored maximum, and the window has three ends.

The weights of one validator's rises add up to 3, and those of its falls to 9.

It is too large for any call. -/
def pinMoveCeiling (fin : BeaconState preset fork) : ℕ :=
  36 * ∑ i ∈ Finset.range fin.validators.data.size, PinTerms.capAt ⟨fork, fin⟩ i

/-- What slashings that the call already shows can take from core members, on one branch.

Each costs its initial penalty at the largest balance, one increment and one downward band.

A slashing before the two branches split is on both of them, so the call shows it. -/
def pinShownSlashings (pq : .pq ≤ fork) (state fin : BeaconState preset fork) : ℕ :=
  ((heldCoreSets fin pq ∪ heldCoreSets state pq).filter fun v =>
      (state.validators.data[v.toNat]?).any (·.slashed)).card *
    (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand)

/-- All rises and falls of effective balance that both branches can have since `fin`.

It covers a call within depth 4, with each rise and fall at its weight over both branches.

It leaves out correlation penalties, `pinCorrelation`, and slashings after the split.

It reads the finalized state, and from the call's state its epoch, its cores and its slashed flags.

The epoch decides which queued withdrawals and consolidations count.

The reward rate needs a floor on the active stake.

The floor is half of the steady stake in `fin`.

That is the stake of the active validators there without a slashing or a booked exit.

The charge computes from `fin` what those validators can still lose in three epochs.

It counts missed votes, inactivity penalties, due withdrawals, a new slashing and rounding.

If less than half would remain, the floor is `0`.

That is no guard: the reward rate is then priced at a stake of 1 Gwei.

The charge is still a correct bound, but it is far above the stake of any core.

The call's epoch decides which queued withdrawals are due.

Once `fin` and that epoch are fixed, nothing that happens after `fin` changes this test.

Rounding and one slashing count for each validator, so their share depends on the balances.

On mainnet, with 34 million ETH over 605,603 validators, they are an estimated 3% of the stake.

The test fails if the lower bounds of the steady validators add up to less than the computed half.

High inactivity scores or large queued withdrawals can cause that.

So can tiny balances throughout the registry.

The estimates need a withdrawal delay of at least the depth, and mainnet has 256 epochs.

They also need a slashing reward below the whole balance, and mainnet pays 1 part in 4,096.

The downward band has to be at most one increment, and on mainnet it is a quarter of one.

Otherwise the charge is `pinMoveCeiling`. -/
def pinMoveCharge (config : Config) (state fin : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    if config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < pinDepth state fin ∨
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat < 2 ∨
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat < preset.downwardBand then
      pinMoveCeiling fin
    else
    let ends := pinDepth state fin - 1
    let core := heldCoreSets fin pq
    let (memberFall, sharedRise, entrantFall) := pinMoveWeights (pinDepth state fin)
    let entrants := pinEntrantMoves config pq state fin ends
    3 * (∑ v ∈ core, pinMemberRise config pq state fin ends v.toNat +
        pinLandingMass state fin) +
      sharedRise * (pinSharedRise config pq state fin ends + entrants.1) +
      memberFall * (∑ v ∈ core, pinMemberFall config pq state fin ends v.toNat +
        pinShownSlashings pq state fin) +
      entrantFall * entrants.2
  else 0

end EthLib.Consensus.Models.Network
