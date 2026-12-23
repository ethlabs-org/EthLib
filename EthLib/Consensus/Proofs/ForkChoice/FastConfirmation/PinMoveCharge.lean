module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve

/-!
# What effective balances can move between the finalized state and a call

A call's branch and a counted branch can each raise or lower effective balances after their split.

`pinMoveCharge` bounds those moves from the finalized state `fin` alone.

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

/-- What a steady validator still has at the end of the window, at least. -/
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

/-- Whether own gains and losses are too small to cross a band twice.

On mainnet they are together at most 0.25 ETH.

After a move the balance is within one increment of the effective balance.

So the next rise needs the rest of the upward band, and the next fall the downward band. -/
def pinQuiet (preset : Preset) (gain loss : ℕ) : Prop :=
  gain + loss ≤ min preset.downwardBand
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

instance (preset : Preset) (gain loss : ℕ) : Decidable (pinQuiet preset gain loss) :=
  Nat.decLe _ _

/-- What member `i` can gain and lose by itself over `ends` ends, due withdrawals included. -/
def pinMemberGain (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  pinOwnGain pq fin (pinFloor config pq state fin) ends i
def pinMemberLoss (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  pinOwnLoss config pq fin (pinFloor config pq state fin) ends i + pinDueByCall state fin i

def pinMemberRise (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  let gain := pinMemberGain config pq state fin ends i
  let loss := pinMemberLoss config pq state fin ends i
  let balance := actualBalanceAt ⟨fork, fin⟩ i
  let effective := balanceAt fin i
  if pinQuiet preset gain loss then
    if effective + preset.upwardBand < balance + gain then
      min (balance + gain) (PinTerms.capAt ⟨fork, fin⟩ i) - effective else 0
  else gain + (balance - effective) + ends * preset.upwardBand

def pinMemberFall (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends i : ℕ) : ℕ :=
  let gain := pinMemberGain config pq state fin ends i
  let loss := pinMemberLoss config pq state fin ends i
  let balance := actualBalanceAt ⟨fork, fin⟩ i
  let effective := balanceAt fin i
  let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let low := balance - loss
  if pinQuiet preset gain loss then
    (if effective ≤ low + preset.downwardBand then 0 else effective - (low - low % inc)) +
      -- Zero unless a preset's downward band is wider than an increment.
      (preset.downwardBand - inc)
  else loss + (effective - balance) + ends * (inc + preset.downwardBand)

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

/-- The stored maxima of the sources of some consolidations.

A source moves at most its effective balance, so at most its stored maximum. -/
def pinLandingCaps (fin : BeaconState preset fork) (landings : List PendingConsolidation) : ℕ :=
  (landings.map fun c => PinTerms.capAt ⟨fork, fin⟩ c.sourceIndex.toNat).sum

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

The source of a landing can be slashed before it, so the landings count twice.

With a quotient of 1 a reward is the whole balance, so each counts as the largest one. -/
def pinSlashingRise (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ :=
  let many := ends * preset.SLOTS_PER_EPOCH.toNat * (preset.MAX_PROPOSER_SLASHINGS.toNat +
    preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2)
  let quotient := (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  if quotient ≤ 1 then many * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat else
    (pinTopBalances fin many + many * preset.downwardBand +
        ∑ i ∈ pinWindowActive state fin,
          pinOwnGain pq fin (pinFloor config pq state fin) ends i +
        pinPaid config pq state fin ends + 2 * pinLandingCaps fin (pinLandings state fin)) /
      (quotient - 1)

/-- Every credit that can go to any validator, with its rounding, on one branch.

At each end each deposit and each landing can cross a band, and so can each block's rewards. -/
def pinSharedRise (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ :=
  pinPaid config pq state fin ends + pinSlashingRise config pq state fin ends +
    ends * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat +
      (pinLandings state fin).length) * preset.upwardBand

/-- Due withdrawals and shortfalls of the active validators outside the cores that `fin` holds. -/
def pinOutsideDebts (pq : .pq ≤ fork) (state fin : BeaconState preset fork) : ℕ :=
  ∑ i ∈ (pinWindowActive state fin).filter (fun i => UInt64.ofNat i ∉ heldCoreSets fin pq),
    (pinDueByCall state fin i + (pinOriginDeficit fin i - preset.downwardBand))

/-- A bound on the number of validators that enter a core on one branch.

An entrant takes a free seat, or it displaces a member and costs three times the smallest one.

A free seat can also bring in a small validator that is displaced later, so seats count twice.

Every entrant is also among the `CORE_SIZE` best validators that can be in the core.

So it costs at least the balance at that rank, after the slashings and exits of the window.

Each block also carries the requests of one payload, and each request can exit one validator. -/
def pinEntrantCount (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends budget : ℕ) : ℕ :=
  let kept := (coreSetAt fin pq (getCurrentEpoch fin + 1)).filter fun v =>
    isActiveAt fin (getCurrentEpoch state + 1) v.toNat
  let least := if some : kept.Nonempty then
      kept.inf' some fun v =>
        balanceAt fin v.toNat - pinMemberFall config pq state fin ends v.toNat
    else 0
  let leaving := ends * preset.SLOTS_PER_EPOCH.toNat * (preset.MAX_PROPOSER_SLASHINGS.toNat +
    preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2 +
    preset.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat +
    preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat)
  let ranked := (((List.range fin.validators.data.size).filter (· ∈ pinSteady fin)).map
    (pinLowBalance config pq state fin (pinFloor config pq state fin))).mergeSort
      fun a b => decide (b ≤ a)
  let lowest := ranked.getD (config.CORE_SIZE.toNat + leaving - 1) 0
  min (2 * (config.CORE_SIZE.toNat - kept.card) + budget / (3 * max 1 least))
    (budget / max 1 lowest)

/-- All rises, and all falls, of the validators that enter a core on one branch.

Their stake is the budget, and every credit and debt that can move it in the window. -/
def pinEntrantMoves (config : Config) (pq : .pq ≤ fork) (state fin : BeaconState preset fork)
    (ends : ℕ) : ℕ × ℕ :=
  if ends ≤ 1 then (0, 0) else
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let bias := config.INACTIVITY_SCORE_BIAS.toNat
    let budget := (fin.coreEntryBalance pq).toNat + (ends - 1) * pinCoreChurn config preset
    let count := pinEntrantCount config pq state fin ends budget
    let stake := budget + pinSharedRise config pq state fin ends +
      pinLandingCaps fin (pinLandings state fin) + pinOutsideDebts pq state fin
    let votes (weight : ℕ) := ends * (pinTopScale config pq state fin *
      pinVotePrice preset weight stake (pinFloor config pq state fin))
    let score := (pinWindowActive state fin).sup (pinScore pq fin) + ends * bias
    (votes 56 + count * (ends + 1) * preset.upwardBand,
      votes 41 + count * (ends + 1) * (inc + preset.downwardBand) +
        ends * (stake * score /
          (bias * (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) +
        pinOutsideDebts pq state fin)

/-- The weights at depth `depth`: a member's fall, a shared rise and an entrant's fall.

A member's own rise weighs 3, because it is the same validator on both branches. -/
def pinMoveWeights (depth : ℕ) : ℕ × ℕ × ℕ :=
  if depth ≤ 2 then (2, 3, 2) else if depth = 3 then (7, 5, 7) else (9, 5, 10)

/-- The landings that `pinConsolidationInflow` does not charge at this depth. -/
def pinLateLandings (state fin : BeaconState preset fork) : List PendingConsolidation :=
  (pinLandings state fin).filter fun c =>
    decide (pinDepth state fin ≤ 2) || !pinInflowDue state fin c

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

It reads the finalized state, and from the call's state its epoch and its slashed core members.

The reward rate needs a floor on the active stake.

The floor is half of the steady stake in `fin`.

That is the stake of the active validators there without a slashing or a booked exit.

The charge computes from `fin` what those validators can still lose in three epochs.

It counts missed votes, inactivity penalties, due withdrawals, a new slashing and rounding.

If less than half would remain, the floor is `0`, and the charge is too large for any call.

On mainnet these losses are an estimated 3% of the steady stake on 23 December 2026.

Nothing that happens after `fin` can change this test.

At depth 4 or less it fails only if `fin` already shows extreme inactivity scores.

It also fails if `fin` has queued withdrawals of half the stake, or tiny balances throughout. -/
def pinMoveCharge (config : Config) (state fin : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    let ends := pinDepth state fin - 1
    let core := heldCoreSets fin pq
    let (memberFall, sharedRise, entrantFall) := pinMoveWeights (pinDepth state fin)
    let entrants := pinEntrantMoves config pq state fin ends
    3 * (∑ v ∈ core, pinMemberRise config pq state fin ends v.toNat +
        pinLandingCaps fin (pinLateLandings state fin)) +
      sharedRise * (pinSharedRise config pq state fin ends + entrants.1) +
      memberFall * (∑ v ∈ core, pinMemberFall config pq state fin ends v.toNat +
        pinShownSlashings pq state fin) +
      entrantFall * entrants.2
  else 0

end EthLib.Consensus.Models.Network
