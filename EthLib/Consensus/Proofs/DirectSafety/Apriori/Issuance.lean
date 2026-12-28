module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Nat
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Participation
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Bound
public import EthLib.Consensus.Proofs.DirectSafety.BalanceSources
public import EthLib.Consensus.Proofs.DirectSafety.Cohorts
public import EthLib.Consensus.Proofs.DirectSafety.DepartureQueue
public import EthLib.Consensus.Proofs.DirectSafety.FundingBlock
public import EthLib.Consensus.Proofs.DirectSafety.FundingEpoch
public import EthLib.Consensus.Proofs.DirectSafety.FundingSlot
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
public import EthLib.Consensus.Proofs.DirectSafety.Provenance
public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.ActivationReserve
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.BlockRewards
public import EthLib.Consensus.Proofs.Transition.EpochParticipation
public import EthLib.Consensus.Proofs.Transition.InactivityLeak
public import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.RetiredValidator
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.Totality.Inactivity
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
public import EthLib.Consensus.Proofs.Transition.Totality.PqFlagBalance
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBeforeAltair
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.Ring

/-!
# A priori bounds on the balance changes of one epoch

The total base rewards of an epoch bound what it can issue, but they are not monotone in the total.

This module bounds them by an issuance envelope `BRF * (isqrt T + 2)`, monotone in the total.

The envelope does not depend on the fork, so it holds from Electra on.

It also bounds what the rewards pass of an epoch takes from the balances, inside a leak or not.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

/-- The total base rewards of an epoch are at most the issuance envelope of its total.

They are the whole increments of the total active balance, times the base reward per increment.

The bound needs no premise beyond the success of the reward per increment. -/
private theorem totalBaseRewards_le_envelope {total perIncrement : Gwei}
    (computed : getBaseRewardPerIncrement preset total = .ok perIncrement) :
    total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * perIncrement.toNat ≤
      preset.epochIssuanceBeforeAltair total.toNat := by
  -- From Altair, the base reward of one increment of effective balance is a factor times it.
  --
  -- That product is divided by the integer square root of the total active balance, rounding down.
  --
  -- The total base rewards of an epoch are that reward for each whole increment of the total.
  --
  -- They are not monotone in the total.
  --
  -- On mainnet, a total of 36,066,180 ETH gives 12,154,302,660 Gwei.
  --
  -- One more ETH gives 12,118,236,816 Gwei, since only the square root steps up.
  rw [toNat_getBaseRewardPerIncrement computed]
  unfold Preset.epochIssuanceBeforeAltair
  rcases Nat.eq_zero_or_pos total.toNat with zero | positive
  · simp [zero]
  exact div_mul_div_sqrt_le positive _

/-! ## The issuance of one epoch

From Electra, an epoch pays three kinds of credit that no deposit funds.

The rewards pass pays the flags of the previous epoch.

The blocks pay their proposers for newly set flags, and the sync committee for each slot.

They stay below twice the issuance envelope of the ceiling `T_plus`.
-/

/-- Four times a stake `a` is at most `5 * sqrt T * (sqrt a + 2)`, in integer roots.

The total must be positive and at least two thirds of the stake.

It is the integer form of `sqrt(3/2) < 5/4`. -/
private theorem four_le_five_sqrt {a T : Nat} (positive : 0 < T) (ratio : 2 * a ≤ 3 * T) :
    4 * a ≤ 5 * T.sqrt * (a.sqrt + 2) := by
  have below := Nat.lt_succ_sqrt T
  have belowStake := Nat.lt_succ_sqrt a
  have one : 0 < T.sqrt := Nat.sqrt_pos.mpr positive
  generalize T.sqrt = s at *
  generalize a.sqrt = S at *
  have total : T ≤ s * (s + 2) := by
    have square : s.succ * s.succ = s * (s + 2) + 1 := by rw [Nat.succ_eq_add_one]; ring
    omega
  have stake : a ≤ S * (S + 2) := by
    have square : S.succ * S.succ = S * (S + 2) + 1 := by rw [Nat.succ_eq_add_one]; ring
    omega
  by_cases wide : 6 * (s + 2) ≤ 5 * (S + 2)
  · calc 4 * a ≤ s * (6 * (s + 2)) := by
          rw [show s * (6 * (s + 2)) = 6 * (s * (s + 2)) by ring]
          omega
      _ ≤ s * (5 * (S + 2)) := Nat.mul_le_mul_left s wide
      _ = 5 * s * (S + 2) := by ring
  · have narrow : 4 * S ≤ 5 * s := by omega
    calc 4 * a ≤ 4 * S * (S + 2) := by rw [Nat.mul_assoc]; omega
      _ ≤ 5 * s * (S + 2) := Nat.mul_le_mul_right _ narrow

/-- The credits of one epoch are at most twice the issuance envelope of the ceiling `a`. -/
theorem issuance_certificate {I a T n perInc p q F G Y : Nat}
    -- The increment `I` is positive.
    (inc : 0 < I)
    -- The credits are read at a total `T` of `n` whole increments `I`.
    (aligned : n * I = T)
    -- The total is positive.
    (positive : 0 < T)
    -- The ceiling `a` is at most three halves of the total active balance.
    (ratio : 2 * a ≤ 3 * T)
    -- The total is at most the ceiling `a`.
    (bounded : T ≤ a)
    -- The base reward per increment `perInc`, times `sqrt T`, is at most `I * BASE_REWARD_FACTOR`.
    (rate : perInc * T.sqrt ≤ I * preset.BASE_REWARD_FACTOR.toNat)
    -- `p` bounds the increments that set a flag over two epochs, which weigh at most `a`.
    (part : p * I ≤ a)
    -- `q` bounds the increments that pay a proposer over two epochs, which weigh at most `2 * a`.
    (attesters : q * I ≤ 2 * a)
    -- `F` bounds the flag rewards, which the rewards pass pays for the flags of the previous epoch.
    (flags : F * (n * 64) ≤ 54 * perInc * p ^ 2)
    -- `G` bounds the proposer credits, which the blocks pay for newly set flags.
    (proposers : G * 448 ≤ 54 * perInc * q)
    -- `Y` bounds the sync credits, which the blocks pay to the sync committee for each slot.
    (sync : Y * 28 ≤ preset.epochIssuanceBeforeAltair T) :
    -- The three credits sum to at most twice the issuance envelope of the ceiling `a`.
    F + G + Y ≤ 2 * preset.epochIssuanceBeforeAltair a := by
  -- The bound is `3439 / 1792` of the envelope, where `3439 / 1792 < 2`.
  have key := four_le_five_sqrt positive ratio
  have rootPos : 0 < T.sqrt := Nat.sqrt_pos.mpr positive
  have roots : T.sqrt ≤ a.sqrt := Nat.sqrt_le_sqrt bounded
  unfold Preset.epochIssuanceBeforeAltair at sync ⊢
  generalize preset.BASE_REWARD_FACTOR.toNat = B at *
  generalize T.sqrt = s at *
  generalize a.sqrt = S at *
  -- The flag rewards: `F * 64 * T * s <= 54 * B * a^2`, then `F * 256 <= 405 * B * (S + 2)`.
  have flagsScaled : F * 64 * T * s * I ≤ 54 * B * a ^ 2 * I := by
    calc F * 64 * T * s * I = F * (n * 64) * (s * I ^ 2) := by rw [← aligned]; ring
      _ ≤ 54 * perInc * p ^ 2 * (s * I ^ 2) := Nat.mul_le_mul_right _ flags
      _ = 54 * (perInc * s) * (p * I) ^ 2 := by ring
      _ ≤ 54 * (I * B) * a ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ rate) (Nat.pow_le_pow_left part 2)
      _ = 54 * B * a ^ 2 * I := by ring
  have flagsRatio : F * 64 * s * T ≤ 81 * B * a * T := by
    calc F * 64 * s * T = F * 64 * T * s := by ring
      _ ≤ 54 * B * a ^ 2 := Nat.le_of_mul_le_mul_right flagsScaled inc
      _ = 27 * B * a * (2 * a) := by ring
      _ ≤ 27 * B * a * (3 * T) := Nat.mul_le_mul_left _ ratio
      _ = 81 * B * a * T := by ring
  have flagsRoot : F * 256 * s ≤ 405 * B * (S + 2) * s := by
    calc F * 256 * s = F * 64 * s * 4 := by ring
      _ ≤ 81 * B * a * 4 := Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right flagsRatio positive)
      _ = 81 * B * (4 * a) := by ring
      _ ≤ 81 * B * (5 * s * (S + 2)) := Nat.mul_le_mul_left _ key
      _ = 405 * B * (S + 2) * s := by ring
  have flagsBound := Nat.le_of_mul_le_mul_right flagsRoot rootPos
  -- The proposer credits: `G * 448 * s <= 108 * B * a`, then `G * 1792 <= 540 * B * (S + 2)`.
  have proposersScaled : G * 448 * s * I ≤ 108 * B * a * I := by
    calc G * 448 * s * I = G * 448 * (s * I) := by ring
      _ ≤ 54 * perInc * q * (s * I) := Nat.mul_le_mul_right _ proposers
      _ = 54 * (perInc * s) * (q * I) := by ring
      _ ≤ 54 * (I * B) * (2 * a) := Nat.mul_le_mul (Nat.mul_le_mul_left _ rate) attesters
      _ = 108 * B * a * I := by ring
  have proposersRoot : G * 1792 * s ≤ 540 * B * (S + 2) * s := by
    calc G * 1792 * s = G * 448 * s * 4 := by ring
      _ ≤ 108 * B * a * 4 := Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right proposersScaled inc)
      _ = 108 * B * (4 * a) := by ring
      _ ≤ 108 * B * (5 * s * (S + 2)) := Nat.mul_le_mul_left _ key
      _ = 540 * B * (S + 2) * s := by ring
  have proposersBound := Nat.le_of_mul_le_mul_right proposersRoot rootPos
  -- The sync credits read the total itself, which is at most the ceiling.
  have syncBound : Y * 28 ≤ B * (S + 2) :=
    sync.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right roots 2))
  have flagsAtom : 405 * B * (S + 2) = 405 * (B * (S + 2)) := by ring
  have proposersAtom : 540 * B * (S + 2) = 540 * (B * (S + 2)) := by ring
  rw [flagsAtom] at flagsBound
  rw [proposersAtom] at proposersBound
  generalize B * (S + 2) = X at *
  omega

/-- The sync credits of one block are at most the issuance envelope over `28` per slot.

The participant reward is the base rewards of the total, times `2 / 64`, per slot and member.

The proposer share is at most a seventh of it.

The reward divides by the slots of an epoch, so a reward that exists makes them positive.

The sync weight is 2 and the proposer weight 8, of 64.

The Altair beacon chain specification sets them, §Constants, Incentivization weights.

Before PQ only: PQ pays no sync reward and reads no slot count. -/
theorem syncCredit_le {fork : Fork} {s : BeaconState preset fork} (before : fork < .pq)
    {reward proposer total : Gwei} (rewardOk : syncParticipantReward s = .ok reward)
    (share : proposer.toNat * 7 ≤ reward.toNat) (totalOk : getTotalActiveBalance s = .ok total) :
    preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat) *
        (28 * preset.SLOTS_PER_EPOCH.toNat) ≤ preset.epochIssuanceBeforeAltair total.toNat ∧
      0 < preset.SLOTS_PER_EPOCH.toNat := by
  simp only [syncParticipantReward, show ¬Fork.pq ≤ fork from Nat.not_le_of_lt before,
    ↓reduceIte, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at rewardOk
  obtain ⟨read, readOk, perIncrement, perOk, rewardOk⟩ := rewardOk
  have same : read = total := Except.ok.inj (readOk.symm.trans totalOk)
  subst read
  obtain ⟨increments, incrementsOk, base, baseOk, weighted, weightedOk, perWeight, perWeightOk,
    perSlot, perSlotOk, rewardOk⟩ := rewardOk
  rw [divChecked_ok_iff] at incrementsOk perWeightOk perSlotOk rewardOk
  rw [mulChecked_ok_iff] at baseOk weightedOk
  have envelope := totalBaseRewards_le_envelope perOk
  have weightValue : SYNC_REWARD_WEIGHT.toNat = 2 := rfl
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
  rw [weightValue] at weightedOk
  rw [denominator] at perWeightOk
  -- Each step of the reward rounds down, so the members' rewards of a slot fit its share.
  have member : preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat ≤ perSlot.toNat := by
    rw [rewardOk.2, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have slot : perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ perWeight.toNat := by
    rw [perSlotOk.2]
    exact Nat.div_mul_le_self _ _
  have baseLe : base.toNat ≤ preset.epochIssuanceBeforeAltair total.toNat := by
    rw [baseOk.2, incrementsOk.2, Nat.mul_comm]
    exact envelope
  have proposerLe : preset.SYNC_COMMITTEE_SIZE.toNat * proposer.toNat * 7 ≤
      preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ share
  have members := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat member
  have chain : preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat * preset.SLOTS_PER_EPOCH.toNat *
      32 ≤ preset.epochIssuanceBeforeAltair total.toNat := by
    have := Nat.mul_le_mul_right 32 (members.trans slot)
    omega
  have scaled := Nat.mul_le_mul_right (4 * preset.SLOTS_PER_EPOCH.toNat) proposerLe
  refine ⟨?_, Nat.pos_of_ne_zero fun zero =>
    perSlotOk.1 (UInt64.toNat_inj.mp (by simpa using zero))⟩
  calc preset.SYNC_COMMITTEE_SIZE.toNat * (reward.toNat + proposer.toNat) *
        (28 * preset.SLOTS_PER_EPOCH.toNat) =
      preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat * preset.SLOTS_PER_EPOCH.toNat * 28 +
        preset.SYNC_COMMITTEE_SIZE.toNat * proposer.toNat * 7 *
          (4 * preset.SLOTS_PER_EPOCH.toNat) := by ring
    _ ≤ preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat * preset.SLOTS_PER_EPOCH.toNat * 28 +
        preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat * (4 * preset.SLOTS_PER_EPOCH.toNat) :=
        Nat.add_le_add_left scaled _
    _ = preset.SYNC_COMMITTEE_SIZE.toNat * reward.toNat * preset.SLOTS_PER_EPOCH.toNat * 32 := by
        ring
    _ ≤ preset.epochIssuanceBeforeAltair total.toNat := chain

/-! ## The penalties of one rewards pass

From Altair, the rewards pass charges an eligible validator three penalties at most.

The bound reads the replay of the pass, which records each penalty entry as its own event.
-/

variable {config : Config} {fork : Fork} {state scored after : BeaconState preset fork}
  {total : Gwei}

/-- One pass of deltas records the reward of each validator as its credit, and keeps the registry.

Its penalties are recorded with no credit. -/
private theorem replayDeltas_credits {fork : Fork} (source : BalanceSource)
    (deltas : RewardsAndPenalties) {pre post : BalanceReplay preset fork}
    (ok : replayDeltas source deltas pre = .ok post) :
    post.1.validators = pre.1.validators ∧
      (post.2.map (·.creditLimit)).sum = (pre.2.map (·.creditLimit)).sum +
        ((List.range pre.1.validators.data.size).map fun i =>
            (deltas.rewards.getD i 0).toNat).sum := by
  unfold replayDeltas at ok
  generalize List.range pre.1.validators.data.size = indices at ok ⊢
  induction indices generalizing pre with
  | nil => cases ok; simp
  | cons i rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, stepOk, restOk⟩ := ok
    obtain ⟨registry, sum⟩ := ih restOk
    simp only [recordBalance, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq, exists_eq_left'] at stepOk
    obtain ⟨index, -, _, ⟨raised, raisedOk, rfl⟩, lowered, loweredOk, rfl⟩ := stepOk
    refine ⟨registry.trans ((decreaseBalance_validators loweredOk).trans
      (increaseBalance_validators raisedOk)), ?_⟩
    rw [sum]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega

/-- The debit of one event at one position, when the event is a penalty or an inactivity penalty.

This is the non-slashing debit of that position, for the two sources of the rewards pass. -/
def penaltyDebit (j : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .penalties ∨ event.source = .inactivity then
    actualBalanceAt event.before j - actualBalanceAt event.after j
  else 0

/-- The effective balance of a key that passes `isEligibleValidator` for the previous epoch.

A key that fails it, or whose test cannot be decided, counts nothing.

From PQ this is an upper bound on the eligible stake, not the eligibility of the rewards pass.

An unslashed reserve validator that is active but has no attester record counts here.

`getEligibleValidatorIndices` leaves that validator out.

The bounds below need only that each key the pass finds eligible counts its effective balance. -/
def eligibleWeight (state : BeaconState preset fork) (j : Nat) : Nat :=
  match state.validators.data[j]? with
  | some validator =>
    match isEligibleValidator fork (getPreviousEpoch state) validator with
    | .ok true => validator.effectiveBalance.toNat
    | _ => 0
  | none => 0

/-- The debit of one position in a step is at most the debits of the whole step. -/
private theorem debit_le_balanceDebits {f : Fork} (s t : BeaconState preset f) (j : Nat) :
    actualBalanceAt ⟨f, s⟩ j - actualBalanceAt ⟨f, t⟩ j ≤ balanceDebits s t := by
  by_cases inside : j < s.balances.data.size
  · exact Finset.single_le_sum (f := fun i => actualBalanceAt ⟨f, s⟩ i - actualBalanceAt ⟨f, t⟩ i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr inside)
  · simp [actualBalanceAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- The credit of one event at one position, when the event is a reward. -/
def rewardCredit (j : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .rewards then
    actualBalanceAt event.after j - actualBalanceAt event.before j
  else 0

/-- One pass of deltas debits a position at most its penalty and credits it at most its reward. -/
theorem replayDeltas_flows {fork : Fork} (source : BalanceSource)
    (deltas : RewardsAndPenalties) {pre post : BalanceReplay preset fork}
    (ok : replayDeltas source deltas pre = .ok post) (j : Nat) :
    (post.2.map (penaltyDebit j)).sum ≤
      (pre.2.map (penaltyDebit j)).sum + (deltas.penalties.getD j 0).toNat ∧
    (post.2.map (rewardCredit j)).sum ≤
      (pre.2.map (rewardCredit j)).sum + (deltas.rewards.getD j 0).toNat := by
  unfold replayDeltas at ok
  have nodup := List.nodup_range (n := pre.1.validators.data.size)
  generalize List.range pre.1.validators.data.size = indices at ok nodup
  -- Each position of the list flows through `j` only when it is `j`, and the list holds `j` once.
  suffices bound : (post.2.map (penaltyDebit j)).sum ≤
      (pre.2.map (penaltyDebit j)).sum + indices.count j * (deltas.penalties.getD j 0).toNat ∧
      (post.2.map (rewardCredit j)).sum ≤
      (pre.2.map (rewardCredit j)).sum + indices.count j * (deltas.rewards.getD j 0).toNat by
    obtain ⟨debit, credit⟩ := bound
    have onceDebit := Nat.mul_le_mul_right (deltas.penalties.getD j 0).toNat
      (List.nodup_iff_count_le_one.mp nodup j)
    have onceCredit := Nat.mul_le_mul_right (deltas.rewards.getD j 0).toNat
      (List.nodup_iff_count_le_one.mp nodup j)
    exact ⟨by omega, by omega⟩
  clear nodup
  induction indices generalizing pre with
  | nil => cases ok; simp
  | cons i rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, stepOk, restOk⟩ := ok
    obtain ⟨laterDebit, laterCredit⟩ := ih restOk
    simp only [recordBalance, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq, exists_eq_left'] at stepOk
    obtain ⟨index, indexOk, _, ⟨raised, raisedOk, rfl⟩, lowered, loweredOk, rfl⟩ := stepOk
    have position : index.toNat = i :=
      (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp indexOk)).2
    -- The penalty event debits `j` its penalty when it names `j`, and nothing otherwise.
    have penalty : actualBalanceAt ⟨fork, raised⟩ j - actualBalanceAt ⟨fork, lowered⟩ j ≤
        if i = j then (deltas.penalties.getD j 0).toNat else 0 := by
      by_cases same : i = j
      · subst same
        simp only [↓reduceIte]
        exact (debit_le_balanceDebits raised lowered _).trans (debits_decrease loweredOk).2
      · obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
        have other : j ≠ index.toNat := by omega
        simp [actualBalanceAt, BeaconState.putBalance, Ne.symm other, same]
    -- The reward event credits `j` its reward when it names `j`, and nothing otherwise.
    have reward : actualBalanceAt ⟨fork, raised⟩ j - actualBalanceAt ⟨fork, pre.1⟩ j ≤
        if i = j then (deltas.rewards.getD j 0).toNat else 0 := by
      have moved := actualBalanceAt_increaseBalance raisedOk j
      rw [position] at moved
      by_cases same : i = j
      · subst same
        simp only [↓reduceIte] at moved ⊢
        omega
      · simp only [same, ↓reduceIte] at moved ⊢
        omega
    have lowerKeep : actualBalanceAt ⟨fork, lowered⟩ j ≤ actualBalanceAt ⟨fork, raised⟩ j := by
      rw [actualBalanceAt_decreaseBalance loweredOk j]
      exact Nat.sub_le _ _
    refine ⟨?_, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.count_cons, beq_iff_eq, penaltyDebit, reduceCtorEq, or_self,
        ↓reduceIte, Nat.add_zero] at laterDebit ⊢
      have gated : (if source = .penalties ∨ source = .inactivity then
          actualBalanceAt ⟨fork, raised⟩ j - actualBalanceAt ⟨fork, lowered⟩ j else 0) ≤
          actualBalanceAt ⟨fork, raised⟩ j - actualBalanceAt ⟨fork, lowered⟩ j := by
        split <;> omega
      split at penalty <;> rename_i same
      · simp only [same, ↓reduceIte]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [same, ↓reduceIte, Nat.add_zero]
        omega
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.count_cons, beq_iff_eq, rewardCredit, eq_self, ↓reduceIte,
        Nat.add_zero] at laterCredit ⊢
      have quiet : (if source = .rewards then
          actualBalanceAt ⟨fork, lowered⟩ j - actualBalanceAt ⟨fork, raised⟩ j else 0) = 0 := by
        split <;> omega
      split at reward <;> rename_i same
      · simp only [same, ↓reduceIte]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [same, ↓reduceIte, Nat.add_zero]
        omega

/-- One pass of deltas debits each position at most its penalty, in its penalty events.

Its reward events debit nothing, and a penalty at another position keeps this balance. -/
private theorem replayDeltas_debits {fork : Fork} (source : BalanceSource)
    (deltas : RewardsAndPenalties) {pre post : BalanceReplay preset fork}
    (ok : replayDeltas source deltas pre = .ok post) (j : Nat) :
    (post.2.map (penaltyDebit j)).sum ≤
      (pre.2.map (penaltyDebit j)).sum + (deltas.penalties.getD j 0).toNat :=
  (replayDeltas_flows source deltas ok j).1

/-- From Altair and after the first epoch, the replay of the rewards runs four passes of deltas. -/
theorem replayRewards_passes
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (before : fork < .pq)
    -- The current epoch of the state is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    {post : BalanceReplay preset fork}
    -- The replay of the rewards, from the state and no events, ends at `post`.
    (replayed : replayRewards (config := config) (state, []) = .ok post) :
    -- The deltas of the source, target and head flags read, and so do the inactivity deltas.
    ∃ source target head inactivity first second third,
      getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source ∧
      getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target ∧
      getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head ∧
      getInactivityPenaltyDeltas config state = .ok inactivity ∧
      -- The pass of the source flag runs first, from the state and no events.
      replayDeltas .penalties source (state, []) = .ok first ∧
      -- The pass of the target flag follows.
      replayDeltas .penalties target first = .ok second ∧
      -- The pass of the head flag follows.
      replayDeltas .penalties head second = .ok third ∧
      -- The inactivity pass ends the replay, its debits marked as inactivity.
      replayDeltas .inactivity inactivity third = .ok post := by
  unfold replayRewards at replayed
  split at replayed
  · rename_i genesis
    exact absurd genesis later
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [notPq, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, exists_eq_left'] at replayed
  obtain ⟨ordinary, ordinaryOk, inactivity, inactivityOk, middle, folded, last⟩ := replayed
  simp only [rewardPasses, later, altair, ↓reduceIte, ↓reduceDIte] at ordinaryOk
  have finRange : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [finRange] at ordinaryOk
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at ordinaryOk
  obtain ⟨source, sourceOk, _, ⟨target, targetOk, _, ⟨head, headOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ :=
    ordinaryOk
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨first, firstOk, folded⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨second, secondOk, folded⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨third, thirdOk, folded⟩ := folded
  obtain rfl : third = middle := Except.ok.inj folded
  exact ⟨source, target, head, inactivity, first, second, third, sourceOk, targetOk, headOk,
    inactivityOk, firstOk, secondOk, thirdOk, last⟩

/-- A rewards replay pays nothing at genesis, otherwise the sum of its three flag rewards. -/
theorem replayRewards_credit_sum
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (before : fork < .pq)
    {events : List (BalanceEvent preset)}
    -- The replay of the rewards, from the state and no events, ends at `after` with `events`.
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events)) :
    -- Either the current epoch is the genesis epoch and the events credit nothing.
    (getCurrentEpoch state = GENESIS_EPOCH ∧
        (events.map (·.creditLimit)).sum = 0) ∨
      -- Or the deltas of the source, target and head flags read.
      ∃ source target head : RewardsAndPenalties,
        getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source ∧
        getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target ∧
        getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head ∧
        -- The events then credit the sum of the rewards of the three flags over the registry.
        (events.map (·.creditLimit)).sum =
          ((List.range state.validators.data.size).map fun i =>
              (source.rewards.getD i 0).toNat).sum +
          ((List.range state.validators.data.size).map fun i =>
              (target.rewards.getD i 0).toNat).sum +
          ((List.range state.validators.data.size).map fun i =>
              (head.rewards.getD i 0).toNat).sum := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at replayed
    obtain ⟨-, rfl⟩ := replayed
    exact .inl ⟨genesis, rfl⟩
  obtain ⟨source, target, head, inactivity, first, second, third, sourceOk, targetOk, headOk,
    inactivityOk, firstOk, secondOk, thirdOk, last⟩ :=
    replayRewards_passes altair before genesis replayed
  obtain ⟨firstSize, firstSum⟩ := replayDeltas_credits _ _ firstOk
  obtain ⟨secondSize, secondSum⟩ := replayDeltas_credits _ _ secondOk
  obtain ⟨-, thirdSum⟩ := replayDeltas_credits _ _ thirdOk
  obtain ⟨-, lastSum⟩ := replayDeltas_credits _ _ last
  have noReward : ((List.range third.1.validators.data.size).map fun i =>
      (inactivity.rewards.getD i 0).toNat).sum = 0 := by
    simp [getInactivityPenaltyDeltas_rewards inactivityOk]
  refine .inr ⟨source, target, head, sourceOk, targetOk, headOk, ?_⟩
  rw [lastSum, noReward, thirdSum, secondSum, firstSum, secondSize, firstSize]
  simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]

/-- Before PQ a flag reward's denominator is the active balance. -/
theorem flagRewardBalance_of_lt {fork : Fork} (state : BeaconState preset fork)
    (before : fork < .pq) : flagRewardBalance state = getTotalActiveBalance state := by
  unfold flagRewardBalance
  simp only [show ¬Fork.pq ≤ fork from Nat.not_le_of_lt before, ↓reduceIte]

/-- Before PQ the flags keep their Altair weights. -/
theorem participationFlagWeight_of_lt {fork : Fork} (before : fork < .pq)
    (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    participationFlagWeight fork flag = PARTICIPATION_FLAG_WEIGHTS[flag] := by
  unfold participationFlagWeight
  simp only [show ¬Fork.pq ≤ fork from Nat.not_le_of_lt before, ↓reduceIte]

/-- The credits of the rewards pass, from Altair, are its three flag rewards, each bounded.

The source, target and head weights, 14, 26 and 14 of 64, sum to 54.

The Altair beacon chain specification sets them, §Constants, Incentivization weights. -/
theorem replayRewards_credits_le
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (before : fork < .pq)
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    {events : List (BalanceEvent preset)}
    -- The replay of the rewards, from the state and no events, ends at `after` with `events`.
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events))
    -- The total active balance of the state reads `total`.
    (active : getTotalActiveBalance state = .ok total)
    {perIncrement : Gwei}
    -- The base reward of one increment of effective balance reads `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    -- A bound on the balance that sets each flag.
    (P : Nat)
    -- For each flag, the unslashed keys that set it in the previous epoch hold at most `P`.
    (participating : ∀ flag participating (balance : Gwei),
      getUnslashedParticipatingIndices state altair flag (getPreviousEpoch state) =
        .ok participating →
      getTotalBalance state participating = .ok balance → balance.toNat ≤ P) :
    -- The credits, counted `64` times for each increment of the total, are at most the bound below.
    (events.map (·.creditLimit)).sum *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
      -- The bound is `54` base rewards per increment, times the square of the increments of `P`.
      54 * perIncrement.toNat * (P / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 := by
  rcases replayRewards_credit_sum altair before replayed with ⟨_, zero⟩ |
    ⟨source, target, head, sourceOk, targetOk, headOk, creditSum⟩
  · rw [zero, Nat.zero_mul]
    exact Nat.zero_le _
  -- Each flag pays at most `w * perIncrement * p ^ 2 / (n * 64)`, with `w` its weight.
  --
  -- There `p` counts the increments of `P`, and `n` the increments of the total.
  have flag {index : Fin PARTICIPATION_FLAG_WEIGHTS.length} {deltas : RewardsAndPenalties}
      (computed : getFlagIndexDeltas config state altair index = .ok deltas) :
      ((List.range state.validators.data.size).map fun i => (deltas.rewards.getD i 0).toNat).sum *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
        PARTICIPATION_FLAG_WEIGHTS[index].toNat * perIncrement.toNat *
          (P / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 := by
    obtain ⟨rewards, penalties⟩ := deltas
    -- Before PQ both the share and the base reward read the active balance.
    have flagTotal : flagRewardBalance state = .ok total := by
      rw [flagRewardBalance_of_lt state before]; exact active
    have baseTotal : getBaseRewardTotal config state = .ok total := by
      rw [getBaseRewardTotal_of_lt_pq before]; exact active
    obtain ⟨flagged, balance, total', -, flaggedOk, weighed, totalOk, -, -⟩ :=
      getFlagIndexDeltas_getD indexable computed
    obtain rfl : total' = total := Except.ok.inj (totalOk.symm.trans flagTotal)
    have bound := getFlagIndexDeltas_rewards_le indexable computed flaggedOk weighed flagTotal
      baseTotal per
    rw [participationFlagWeight_of_lt before] at bound
    have balanceLe := participating _ _ _ flaggedOk weighed
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.div_le_div_right balanceLe) 2))
  have one := flag sourceOk
  have two := flag targetOk
  have three := flag headOk
  -- The weights sum to `54`, so the three flags pay at most that bound with `w = 54`.
  have weights : PARTICIPATION_FLAG_WEIGHTS[(⟨0, by decide⟩ : Fin 3)].toNat +
      PARTICIPATION_FLAG_WEIGHTS[(⟨1, by decide⟩ : Fin 3)].toNat +
      PARTICIPATION_FLAG_WEIGHTS[(⟨2, by decide⟩ : Fin 3)].toNat = 54 := rfl
  rw [creditSum]
  rw [← weights]
  simp only [Nat.add_mul] at one two three ⊢
  omega

/-! ## From PQ: the rewards pass replays the orbit-scaled flag deltas

From PQ the pass scales each flag's deltas for the previous epoch's orbit (`scaleOrbitDeltas`).

Each orbit validator's entry becomes `d * C / K`, for `C = orbitCandidateCount` and `K = len(orbit)`.

The inactivity deltas are not scaled.

Before PQ nothing is scaled, and the forms below read as the forms above.
-/

/-- The deltas that the rewards pass applies for raw flag deltas.

From PQ they are the orbit scaling of the raw deltas; before PQ they are the raw deltas. -/
def OrbitScaled (state : BeaconState preset fork) (raw scaled : RewardsAndPenalties) : Prop :=
  if pq : .pq ≤ fork then scaleOrbitDeltas state pq raw = .ok scaled else scaled = raw

/-- Each entry that the pass applies is `orbitScaleAt` of the raw entry. -/
theorem OrbitScaled.getD {raw scaled : RewardsAndPenalties}
    (scaledOk : OrbitScaled state raw scaled) (j : Nat) :
    (scaled.rewards.getD j 0).toNat = orbitScaleAt state j (raw.rewards.getD j 0).toNat ∧
      (scaled.penalties.getD j 0).toNat = orbitScaleAt state j (raw.penalties.getD j 0).toNat := by
  unfold OrbitScaled at scaledOk
  split at scaledOk
  · exact scaleOrbitDeltas_getD scaledOk j
  · rename_i notPq
    subst scaledOk
    rw [orbitScaleAt_of_lt (Nat.lt_of_not_le notPq), orbitScaleAt_of_lt (Nat.lt_of_not_le notPq)]
    exact ⟨rfl, rfl⟩

/-- At every fork from Altair, after genesis, the replay of the rewards runs four passes of deltas.

They are the passes of the source, target and head flags, then the unscaled inactivity pass.

Each flag pass is `OrbitScaled` of its raw deltas. -/
theorem replayRewards_passes_orbit (altair : .altair ≤ fork)
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH) {post : BalanceReplay preset fork}
    (replayed : replayRewards (config := config) (state, []) = .ok post) :
    ∃ rawSource rawTarget rawHead source target head inactivity first second third,
      getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok rawSource ∧
      getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok rawTarget ∧
      getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok rawHead ∧
      OrbitScaled state rawSource source ∧ OrbitScaled state rawTarget target ∧
      OrbitScaled state rawHead head ∧
      getInactivityPenaltyDeltas config state = .ok inactivity ∧
      replayDeltas .penalties source (state, []) = .ok first ∧
      replayDeltas .penalties target first = .ok second ∧
      replayDeltas .penalties head second = .ok third ∧
      replayDeltas .inactivity inactivity third = .ok post := by
  unfold replayRewards at replayed
  split at replayed
  · rename_i genesis
    exact absurd genesis later
  obtain ⟨ordinary, ordinaryOk, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨inactivity, inactivityOk, replayed⟩ := bind_ok_iff.mp replayed
  simp only [rewardPasses, later, altair, ↓reduceIte, ↓reduceDIte] at ordinaryOk
  have finRange : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [finRange] at ordinaryOk
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at ordinaryOk
  obtain ⟨rawSource, sourceOk, _, ⟨rawTarget, targetOk, _, ⟨rawHead, headOk, _, rfl, rfl⟩, rfl⟩,
    rfl⟩ := ordinaryOk
  -- From PQ each flag's deltas are scaled; before PQ they are applied as they are.
  obtain ⟨source, target, head, sourceScaled, targetScaled, headScaled, middle, folded, last⟩ :
      ∃ source target head, OrbitScaled state rawSource source ∧
        OrbitScaled state rawTarget target ∧ OrbitScaled state rawHead head ∧
        ∃ middle, [source, target, head].foldlM
            (fun pre deltas => replayDeltas .penalties deltas pre) (state, []) = .ok middle ∧
          replayDeltas .inactivity inactivity middle = .ok post := by
    by_cases pq : Fork.pq ≤ fork
    · simp only [pq, ↓reduceDIte, List.mapM_cons, List.mapM_nil, bind_ok_iff, pure,
        Except.pure, Except.ok.injEq] at replayed
      obtain ⟨_, ⟨source, sOk, _, ⟨target, tOk, _, ⟨head, hOk, _, rfl, rfl⟩, rfl⟩, rfl⟩,
        rest⟩ := replayed
      exact ⟨source, target, head, by simp only [OrbitScaled, pq, ↓reduceDIte]; exact sOk,
        by simp only [OrbitScaled, pq, ↓reduceDIte]; exact tOk,
        by simp only [OrbitScaled, pq, ↓reduceDIte]; exact hOk, rest⟩
    · simp only [pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at replayed
      obtain ⟨_, rfl, rest⟩ := replayed
      exact ⟨rawSource, rawTarget, rawHead, by simp [OrbitScaled, pq],
        by simp [OrbitScaled, pq], by simp [OrbitScaled, pq], rest⟩
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨first, firstOk, folded⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨second, secondOk, folded⟩ := folded
  rw [List.foldlM_cons, bind_ok_iff] at folded
  obtain ⟨third, thirdOk, folded⟩ := folded
  obtain rfl : third = middle := Except.ok.inj folded
  exact ⟨rawSource, rawTarget, rawHead, source, target, head, inactivity, first, second, third,
    sourceOk, targetOk, headOk, sourceScaled, targetScaled, headScaled, inactivityOk, firstOk,
    secondOk, thirdOk, last⟩

/-- At every fork, a rewards replay pays nothing at genesis.

Otherwise it pays the sum of its three flag rewards.

Each is scaled for the orbit as the pass applies it.

Before PQ `orbitScaleAt` is the identity, so this is `replayRewards_credit_sum`. -/
theorem replayRewards_credit_sum_orbit (altair : .altair ≤ fork)
    {events : List (BalanceEvent preset)}
    -- The replay of the rewards, from the state and no events, ends at `after` with `events`.
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events)) :
    -- Either the epoch is the genesis epoch, and the events credit nothing.
    (getCurrentEpoch state = GENESIS_EPOCH ∧ (events.map (·.creditLimit)).sum = 0) ∨
      -- Or each of the three flags has its deltas.
      ∃ source target head : RewardsAndPenalties,
        -- The deltas of the source flag are `source`.
        getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source ∧
        -- The deltas of the target flag are `target`.
        getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target ∧
        -- The deltas of the head flag are `head`.
        getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head ∧
        -- The events credit the rewards of the three flags, each scaled for the orbit.
        (events.map (·.creditLimit)).sum =
          ((List.range state.validators.data.size).map fun i =>
            orbitScaleAt state i (source.rewards.getD i 0).toNat).sum +
          ((List.range state.validators.data.size).map fun i =>
            orbitScaleAt state i (target.rewards.getD i 0).toNat).sum +
          ((List.range state.validators.data.size).map fun i =>
            orbitScaleAt state i (head.rewards.getD i 0).toNat).sum := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at replayed
    obtain ⟨-, rfl⟩ := replayed
    exact .inl ⟨genesis, rfl⟩
  obtain ⟨rawSource, rawTarget, rawHead, source, target, head, inactivity, first, second, third,
    sourceOk, targetOk, headOk, sourceScaled, targetScaled, headScaled, inactivityOk, firstOk,
    secondOk, thirdOk, last⟩ := replayRewards_passes_orbit altair genesis replayed
  obtain ⟨firstSize, firstSum⟩ := replayDeltas_credits _ _ firstOk
  obtain ⟨secondSize, secondSum⟩ := replayDeltas_credits _ _ secondOk
  obtain ⟨-, thirdSum⟩ := replayDeltas_credits _ _ thirdOk
  obtain ⟨-, lastSum⟩ := replayDeltas_credits _ _ last
  have noReward : ((List.range third.1.validators.data.size).map fun i =>
      (inactivity.rewards.getD i 0).toNat).sum = 0 := by
    simp [getInactivityPenaltyDeltas_rewards inactivityOk]
  -- The applied rewards are the raw ones, scaled.
  have scaledSum : ∀ {raw scaled : RewardsAndPenalties}, OrbitScaled state raw scaled →
      ((List.range state.validators.data.size).map fun i => (scaled.rewards.getD i 0).toNat).sum =
        ((List.range state.validators.data.size).map fun i =>
          orbitScaleAt state i (raw.rewards.getD i 0).toNat).sum := fun scaledOk =>
    congrArg List.sum (List.map_congr_left fun i _ => (scaledOk.getD i).1)
  refine .inr ⟨rawSource, rawTarget, rawHead, sourceOk, targetOk, headOk, ?_⟩
  rw [lastSum, noReward, thirdSum, secondSum, firstSum, secondSize, firstSize,
    ← scaledSum sourceScaled, ← scaledSum targetScaled, ← scaledSum headScaled]
  simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]

/-- At every fork, a rewards pass has zero genesis debits.

Otherwise each position's debits are at most a sum.

The sum is its raw flag penalties, each scaled for the orbit, plus its inactivity penalty. -/
private theorem replayRewards_penalty_entries_orbit (altair : .altair ≤ fork)
    {rewarded : BalanceReplay preset fork}
    -- The replay of the rewards, from the state and no events, ends at `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) :
    -- Either the replay debits no position.
    (∀ j, (rewarded.2.map (penaltyDebit j)).sum = 0) ∨
      -- Or the reads of the rewards pass succeed.
      ∃ (total : Gwei) (source target head inactivity : RewardsAndPenalties),
        -- The base reward total of the state is `total`.
        getBaseRewardTotal config state = .ok total ∧
        -- The deltas of the source flag are `source`.
        getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source ∧
        -- The deltas of the target flag are `target`.
        getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target ∧
        -- The deltas of the head flag are `head`.
        getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head ∧
        -- The deltas of the inactivity penalties are `inactivity`.
        getInactivityPenaltyDeltas config state = .ok inactivity ∧
        -- A position pays at most its flag penalties, each scaled, plus its inactivity penalty.
        ∀ j, (rewarded.2.map (penaltyDebit j)).sum ≤
          orbitScaleAt state j (source.penalties.getD j 0).toNat +
          orbitScaleAt state j (target.penalties.getD j 0).toNat +
          orbitScaleAt state j (head.penalties.getD j 0).toNat +
          (inactivity.penalties.getD j 0).toNat := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at replayed
    subst replayed
    exact .inl (by intro j; rfl)
  obtain ⟨rawSource, rawTarget, rawHead, source, target, head, inactivity, first, second, third,
    sourceOk, targetOk, headOk, sourceScaled, targetScaled, headScaled, inactivityOk, firstOk,
    secondOk, thirdOk, last⟩ := replayRewards_passes_orbit altair genesis replayed
  -- The flag pass reads the total that the base reward reads.
  obtain ⟨total, totalOk⟩ : ∃ total, getBaseRewardTotal config state = .ok total := by
    have read := sourceOk
    simp only [getFlagIndexDeltas, bind_ok_iff] at read
    obtain ⟨_, _, _, _, total, totalOk, _⟩ := read
    exact ⟨total, liftAccessor_ok.mp totalOk⟩
  refine .inr ⟨total, rawSource, rawTarget, rawHead, inactivity, totalOk, sourceOk, targetOk,
    headOk, inactivityOk, ?_⟩
  intro j
  have one := replayDeltas_debits _ _ firstOk j
  have two := replayDeltas_debits _ _ secondOk j
  have three := replayDeltas_debits _ _ thirdOk j
  have four := replayDeltas_debits _ _ last j
  rw [(sourceScaled.getD j).2] at one
  rw [(targetScaled.getD j).2] at two
  rw [(headScaled.getD j).2] at three
  simp only [List.map_nil, List.sum_nil, Nat.zero_add] at one
  omega

/-- A sum of quotients over a finite set is at most the quotient of the sum. -/
theorem sum_div_le {ι : Type} (s : Finset ι) (f : ι → Nat) (d : Nat) :
    ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  simpa only [Finset.sum_map_toList] using sum_map_div_le f d s.toList

/-- A rewards pass has zero genesis debits, otherwise its debits are bounded by four entries. -/
private theorem replayRewards_penalty_entries
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (before : fork < .pq)
    {rewarded : BalanceReplay preset fork}
    -- The replay of the rewards, from the state and no events, ends at `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) :
    -- Either the penalty events of the pass debit no position, as at genesis.
    (∀ j, (rewarded.2.map (penaltyDebit j)).sum = 0) ∨
      -- Or the total active balance reads.
      ∃ (total : Gwei) (source target head inactivity : RewardsAndPenalties),
        getBaseRewardTotal config state = .ok total ∧
        -- The deltas of the source, target and head flags read.
        getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source ∧
        getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target ∧
        getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head ∧
        -- The inactivity deltas read.
        getInactivityPenaltyDeltas config state = .ok inactivity ∧
        -- Each position is debited at most its four penalty entries.
        ∀ j, (rewarded.2.map (penaltyDebit j)).sum ≤
          (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
          (head.penalties.getD j 0).toNat + (inactivity.penalties.getD j 0).toNat := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at replayed
    subst replayed
    exact .inl (by intro j; rfl)
  obtain ⟨source, target, head, inactivity, first, second, third, sourceOk, targetOk, headOk,
    inactivityOk, firstOk, secondOk, thirdOk, last⟩ :=
    replayRewards_passes altair before genesis replayed
  -- The flag pass reads the total that the base reward reads.
  obtain ⟨total, totalOk⟩ : ∃ total, getBaseRewardTotal config state = .ok total := by
    have read := sourceOk
    simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok] at read
    obtain ⟨_, _, _, _, total, totalOk, _⟩ := read
    exact ⟨total, totalOk⟩
  refine .inr ⟨total, source, target, head, inactivity, totalOk, sourceOk, targetOk, headOk,
    inactivityOk, ?_⟩
  intro j
  have one := replayDeltas_debits _ _ firstOk j
  have two := replayDeltas_debits _ _ secondOk j
  have three := replayDeltas_debits _ _ thirdOk j
  have four := replayDeltas_debits _ _ last j
  simp only [List.map_nil, List.sum_nil, Nat.zero_add] at one
  omega

/-- Nonzero penalty debits supply actual total and per-increment reads, at every fork.

From PQ the flag penalties are scaled for the orbit, and the scaling keeps a zero penalty zero. -/
theorem replayRewards_penalty_scalar_cases (altair : .altair ≤ fork)
    (indexable : state.RegistryIndexable) {post : BalanceReplay preset fork}
    (replayed : replayRewards (config := config) (state, []) = .ok post)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < state.validators.data.size) :
    (∃ total perIncrement, getBaseRewardTotal config state = .ok total ∧
      getBaseRewardPerIncrement preset total = .ok perIncrement) ∨
      (∑ j ∈ S, (post.2.map (penaltyDebit j)).sum) = 0 := by
  rcases replayRewards_penalty_entries_orbit altair replayed with quiet |
    ⟨total, source, target, head, inactivity, totalOk, sourceOk, targetOk, headOk,
      inactivityOk, entries⟩
  · exact .inr (Finset.sum_eq_zero fun j _ => quiet j)
  by_cases reads : ∃ perIncrement, getBaseRewardPerIncrement preset total = .ok perIncrement
  · obtain ⟨perIncrement, per⟩ := reads
    exact .inl ⟨total, perIncrement, totalOk, per⟩
  right
  apply Finset.sum_eq_zero
  intro j member
  rcases penaltyEntries_le altair indexable totalOk sourceOk targetOk headOk inactivityOk
    (inside j member) with zero | ⟨base, _, baseOk, _⟩
  · -- Every raw entry is zero, and the scaling keeps zero.
    have sourceZero : (source.penalties.getD j 0).toNat = 0 := by omega
    have targetZero : (target.penalties.getD j 0).toNat = 0 := by omega
    have headZero : (head.penalties.getD j 0).toNat = 0 := by omega
    have inactivityZero : (inactivity.penalties.getD j 0).toNat = 0 := by omega
    have bound := entries j
    rw [sourceZero, targetZero, headZero, inactivityZero, orbitScaleAt_zero] at bound
    exact Nat.eq_zero_of_le_zero bound
  · obtain ⟨_, perIncrement, -, per, -⟩ := getBaseReward_eq_mul_of_altair altair baseOk
    exact (reads ⟨perIncrement, per⟩).elim

/-- The penalty debits of one rewards pass, from Altair, over a set `S` of keys.

`T` is the base reward total: the active balance, plus from PQ the reserve balance. -/
theorem passPenalties_le
    -- The fork is Altair or later, and before PQ.
    (altair : .altair ≤ fork) (before : fork < .pq)
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : state.RegistryIndexable)
    {rewarded : BalanceReplay preset fork}
    -- The pass is replayed from `state`, after the update of the inactivity scores.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    -- The total active balance of the state reads `total`.
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    -- Each key of `S` is a position of the registry of `state`.
    (inside : ∀ j ∈ S, j < state.validators.data.size) {maxScore : Nat}
    -- Each score of `S` must be at most `maxScore`.
    (capped : ∀ j ∈ S, ∀ score : UInt64,
      (state.inactivityScores altair).data[j]? = some score → score.toNat ≤ maxScore) :
    -- The penalty debits of the pass at the keys of `S` are at most the sum of two bounds.
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      -- The flag bound is the source and target weights, times the base reward factor.
      (TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat) *
          -- That product is multiplied by the eligible effective stake of `S` at the pass input.
          preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
          -- It is divided by the weight denominator times the square root of `total`.
          (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) +
        -- The inactivity bound is that eligible stake times `maxScore`.
        (∑ j ∈ S, eligibleWeight state j) * maxScore /
          -- It is divided by the score bias times the inactivity penalty quotient of the fork.
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  -- Each block applies the sync penalties; here a missing head flag and the rewards add no debit.
  rcases replayRewards_penalty_entries altair before replayed with quiet |
    ⟨_, source, target, head, inactivity, _, sourceOk, targetOk, headOk,
      inactivityOk, entries⟩
  · simp only [quiet, Finset.sum_const_zero]
    exact Nat.zero_le _
  -- Short names for the constants of the bound.
  generalize hweights : TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat = weights
  generalize hdenominator : WEIGHT_DENOMINATOR.toNat = denominator
  generalize hquotient : config.INACTIVITY_SCORE_BIAS.toNat *
    (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat = quotient
  generalize hincrement : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increment
  generalize hfactor : preset.BASE_REWARD_FACTOR.toNat = factor
  generalize hroot : total.toNat.sqrt = root
  let weight := eligibleWeight state
  -- A key eligible at its position is active or slashed, so `isEligibleValidator` passes it.
  have heligible : ∀ j (inside : j < state.validators.data.size),
      eligibleAtPosition state state.validators.data[j] j = true →
        weight j = state.validators.data[j].effectiveBalance.toNat := fun j inside eligible => by
    have passes : isEligibleValidator fork (getPreviousEpoch state) state.validators.data[j] =
        .ok true := by
      rw [isEligibleValidator_getPreviousEpoch]
      rcases eligibleAtPosition_active_or_slashed (fun pq => absurd pq (Nat.not_le_of_lt before))
        (Array.getElem?_eq_getElem inside) eligible with
        active | ⟨slashed, late⟩
      · simp [isActiveValidatorAtFork, active]
      · simp [slashed, late]
    simp only [weight, eligibleWeight, Array.getElem?_eq_getElem inside, passes]
  -- Each key's debits are at most the bound of its own weight.
  have point : ∀ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      weight j / increment * (increment * factor / root) * weights / denominator +
        weight j * maxScore / quotient := by
    intro j member
    have position := inside j member
    -- A missing source or target flag costs the base reward times its weight, over the denominator.
    rcases penaltyEntries_le altair indexable active sourceOk targetOk headOk inactivityOk
      position with zero | ⟨base, eligible, baseOk, bound⟩
    · exact (entries j).trans ((Nat.le_of_eq zero).trans (Nat.zero_le _))
    · have baseLe := toNat_getBaseReward_le altair baseOk
        (by
          rw [toNat_toUInt64_of_indexable indexable position]
          exact Array.getElem?_eq_getElem position)
      -- A missing target flag also costs the effective balance times the new score over `quotient`.
      have scoreLe : ((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0 ≤
          maxScore := by
        rcases found : (state.inactivityScores altair).data[j]? with _ | score
        · exact Nat.zero_le _
        · exact capped j member score found
      rw [heligible j position eligible]
      -- Before PQ the source and target flags keep their Altair weights.
      have weightsAt : (participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat = weights := by
        rw [participationFlagWeight_of_lt before, participationFlagWeight_of_lt before]
        exact hweights
      rw [weightsAt, hdenominator, hquotient] at bound
      rw [hincrement, hfactor, hroot] at baseLe
      refine Nat.le_trans (entries j) (Nat.le_trans bound (Nat.add_le_add ?_ ?_))
      · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ baseLe)
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ scoreLe)
  -- The whole increments of the eligible stake bound those of each key.
  have increments : ∑ j ∈ S, weight j / increment ≤ (∑ j ∈ S, weight j) / increment :=
    sum_div_le _ _ _
  change _ ≤ weights * factor * (∑ j ∈ S, weight j) / (denominator * root) +
    (∑ j ∈ S, weight j) * maxScore / quotient
  generalize hsum : ∑ j ∈ S, weight j = eligible at increments ⊢
  -- Each key rounds down on its own, and the sum of quotients is at most the quotient of the sum.
  have rewardsPart : ∑ j ∈ S,
      weight j / increment * (increment * factor / root) * weights / denominator ≤
        weights * factor * eligible / (denominator * root) := by
    -- Both roundings only lower the product.
    calc ∑ j ∈ S, weight j / increment * (increment * factor / root) * weights / denominator
        ≤ (∑ j ∈ S, weight j / increment * (increment * factor / root) * weights) /
            denominator := sum_div_le _ _ _
      _ ≤ eligible / increment * (increment * factor / root) * weights / denominator := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          exact Nat.div_le_div_right
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ increments))
      _ ≤ eligible * factor / root * weights / denominator :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (div_mul_div_le_mul_div _ _ _ _))
      _ ≤ weights * (eligible * factor) / root / denominator := by
          rw [Nat.mul_comm _ weights]
          exact Nat.div_le_div_right (Nat.mul_div_le_mul_div_assoc _ _ _)
      _ = weights * factor * eligible / (denominator * root) := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm root, Nat.mul_assoc, Nat.mul_comm eligible]
  have scorePart : ∑ j ∈ S, weight j * maxScore / quotient ≤ eligible * maxScore / quotient := by
    refine Nat.le_trans (sum_div_le _ _ _) (Nat.le_of_eq ?_)
    rw [← Finset.sum_mul, hsum]
  calc ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum
      ≤ ∑ j ∈ S, (weight j / increment * (increment * factor / root) * weights / denominator +
          weight j * maxScore / quotient) := Finset.sum_le_sum point
    _ ≤ weights * factor * eligible / (denominator * root) + eligible * maxScore / quotient := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add rewardsPart scorePart


/-! ## From PQ: the bounds with the orbit factor -/

/-- From PQ, an unslashed orbit position named once is scaled once.

`orbitScaleAt` is `x * C / K` there. -/
theorem orbitScaleAt_of_mem {pq : .pq ≤ fork} {set : AttestingSet preset} {j : Nat}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (nodup : set.orbit.data.toList.Nodup) (member : j ∈ set.orbit.data.toList.map (·.toNat))
    -- The scaling skips a slashed member.
    (unslashed : ¬ (state.validators.data[j]?).any (·.slashed) = true) (x : Nat) :
    orbitScaleAt state j x = x * set.orbitCandidateCount.toNat / set.orbit.data.size := by
  have positions : (set.orbit.data.toList.map (·.toNat)).Nodup :=
    nodup.map_on fun a _ b _ same => UInt64.toNat_inj.mp same
  have once : set.orbit.data.toList.countP (·.toNat == j) = 1 := by
    have := List.count_eq_one_of_mem positions member
    rw [List.count, List.countP_map] at this
    exact this
  unfold orbitScaleAt
  rw [dite_eq_left_of_eq_true (eq_true pq), ite_eq_right unslashed, read]
  dsimp only
  rw [once]
  rfl

/-- The source and target penalties of a key are at most their weights in its base reward.

Its inactivity penalty is at most that of its score, and its head penalty is zero.

This is `penaltyEntries_le` with the flag part and the inactivity part bounded apart. -/
private theorem penaltyEntries_le_split (altair : .altair ≤ fork)
    -- Each registry position fits a 64-bit index, and the base reward total is `total`.
    (indexable : state.RegistryIndexable) (based : getBaseRewardTotal config state = .ok total)
    {source target head inactivity : RewardsAndPenalties}
    -- The deltas of the source flag are `source`.
    (sourceOk : getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source)
    -- The deltas of the target flag are `target`.
    (targetOk : getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target)
    -- The deltas of the head flag are `head`.
    (headOk : getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head)
    -- The deltas of the inactivity penalties are `inactivity`.
    (inactivityOk : getInactivityPenaltyDeltas config state = .ok inactivity)
    -- The position `j` is in the registry.
    {j : Nat} (inside : j < state.validators.data.size) :
    -- Either the position has no penalty.
    (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
        (head.penalties.getD j 0).toNat +
        (inactivity.penalties.getD j 0).toNat = 0 ∨
      -- Or it has a base reward that bounds its penalties.
      ∃ base,
        -- The position is eligible.
        eligibleAtPosition state state.validators.data[j] j = true ∧
        -- Its base reward is `base`.
        getBaseReward state total j.toUInt64 = .ok base ∧
        -- Its flag penalties are at most the share of `base` for the source and target weights.
        (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
            (head.penalties.getD j 0).toNat ≤
          base.toNat * ((participationFlagWeight fork ⟨0, by decide⟩).toNat +
              (participationFlagWeight fork ⟨1, by decide⟩).toNat) /
            WEIGHT_DENOMINATOR.toNat ∧
        -- Its inactivity penalty is at most its effective balance times its score, over a divisor.
        (inactivity.penalties.getD j 0).toNat ≤
          state.validators.data[j].effectiveBalance.toNat *
            (((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0) /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  obtain ⟨sourceRewards, sourcePenalties⟩ := source
  obtain ⟨targetRewards, targetPenalties⟩ := target
  obtain ⟨headRewards, headPenalties⟩ := head
  obtain ⟨inactivityRewards, inactivityPenalties⟩ := inactivity
  dsimp only
  obtain ⟨sourced, _, _, total', -, -, -, totalOk, sourceFacts⟩ :=
    getFlagIndexDeltas_getD (by exact indexable) sourceOk
  obtain ⟨targeted, _, _, total'', -, -, -, totalOk', targetFacts⟩ :=
    getFlagIndexDeltas_getD (by exact indexable) targetOk
  obtain ⟨headed, _, _, total''', -, -, -, totalOk'', headFacts⟩ :=
    getFlagIndexDeltas_getD (by exact indexable) headOk
  obtain rfl : total' = total := Except.ok.inj (totalOk.symm.trans based)
  obtain rfl : total'' = total' := Except.ok.inj (totalOk'.symm.trans based)
  obtain rfl : total''' = total'' := Except.ok.inj (totalOk''.symm.trans based)
  obtain ⟨matching, matchingOk, inactivityFacts⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair (by exact indexable) inactivityOk
  obtain ⟨eligible, eligibleOk, sourceNo, sourceYes⟩ := sourceFacts j inside
  obtain ⟨eligible₂, eligibleOk₂, targetNo, targetYes⟩ := targetFacts j inside
  obtain ⟨eligible₃, eligibleOk₃, headNo, headYes⟩ := headFacts j inside
  obtain ⟨eligible₄, eligibleOk₄, -, inactivityExempt, inactivityPaid⟩ :=
    inactivityFacts j inside
  obtain rfl : eligible = eligible₂ := eligibleOk.symm.trans eligibleOk₂
  obtain rfl : eligible = eligible₃ := eligibleOk.symm.trans eligibleOk₃
  obtain rfl : eligible = eligible₄ := eligibleOk.symm.trans eligibleOk₄
  cases eligible with
  | false =>
    left
    rw [(sourceNo rfl).2, (targetNo rfl).2, (headNo rfl).2, inactivityExempt (.inl rfl)]
    rfl
  | true =>
    right
    obtain ⟨base, baseOk, sourceIn, sourceOut⟩ := sourceYes rfl
    obtain ⟨base₂, baseOk₂, targetIn, targetOut⟩ := targetYes rfl
    obtain ⟨base₃, baseOk₃, headIn, headOut⟩ := headYes rfl
    obtain rfl : base = base₂ := Except.ok.inj (baseOk.symm.trans baseOk₂)
    obtain rfl : base = base₃ := Except.ok.inj (baseOk.symm.trans baseOk₃)
    have sourceLe : (sourcePenalties.getD j 0).toNat ≤
        base.toNat * (participationFlagWeight fork ⟨0, by decide⟩).toNat /
            WEIGHT_DENOMINATOR.toNat := by
      by_cases mem : j.toUInt64 ∈ sourced
      · obtain ⟨_, _, _, penalty⟩ := sourceIn mem
        rw [penalty]
        exact Nat.zero_le _
      · exact Nat.le_of_eq (by rw [(sourceOut mem).2]; rfl)
    have targetLe : (targetPenalties.getD j 0).toNat ≤
        base.toNat * (participationFlagWeight fork ⟨1, by decide⟩).toNat /
            WEIGHT_DENOMINATOR.toNat := by
      by_cases mem : j.toUInt64 ∈ targeted
      · obtain ⟨_, _, _, penalty⟩ := targetIn mem
        rw [penalty]
        exact Nat.zero_le _
      · exact Nat.le_of_eq (by rw [(targetOut mem).2]; rfl)
    have headZero : (headPenalties.getD j 0).toNat = 0 := by
      by_cases mem : j.toUInt64 ∈ headed
      · obtain ⟨_, _, _, penalty⟩ := headIn mem
        rw [penalty]
        rfl
      · rw [(headOut mem).2]
        rfl
    have inactivityLe : (inactivityPenalties.getD j 0).toNat ≤
        state.validators.data[j].effectiveBalance.toNat *
          (((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0) /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
      by_cases mem : j.toUInt64 ∈ matching
      · rw [inactivityExempt (.inr mem)]
        exact Nat.zero_le _
      · obtain ⟨score, found, penalty⟩ := inactivityPaid rfl mem
        rw [penalty, found]
        exact Nat.le_refl _
    have split := Nat.div_add_div_le_add_div
        (x := base.toNat * (participationFlagWeight fork ⟨0, by decide⟩).toNat)
      (y := base.toNat * (participationFlagWeight fork ⟨1, by decide⟩).toNat)
          (z := WEIGHT_DENOMINATOR.toNat)
    rw [← Nat.mul_add] at split
    exact ⟨base, by exact eligibleOk, by exact baseOk, by omega, inactivityLe⟩

/-- Over a set of keys, the flag part of each key's bound sums to the flag part of their sum.

Both roundings only lower the product. -/
private theorem flagPart_le (S : Finset Nat) (weight : Nat → Nat)
    (increment factor root weights denominator : Nat) :
    ∑ j ∈ S, weight j / increment * (increment * factor / root) * weights / denominator ≤
      weights * factor * (∑ j ∈ S, weight j) / (denominator * root) := by
  have increments : ∑ j ∈ S, weight j / increment ≤ (∑ j ∈ S, weight j) / increment :=
    sum_div_le _ _ _
  generalize ∑ j ∈ S, weight j = eligible at increments ⊢
  calc ∑ j ∈ S, weight j / increment * (increment * factor / root) * weights / denominator
      ≤ (∑ j ∈ S, weight j / increment * (increment * factor / root) * weights) /
          denominator := sum_div_le _ _ _
    _ ≤ eligible / increment * (increment * factor / root) * weights / denominator := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        exact Nat.div_le_div_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ increments))
    _ ≤ eligible * factor / root * weights / denominator :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (div_mul_div_le_mul_div _ _ _ _))
    _ ≤ weights * (eligible * factor) / root / denominator := by
        rw [Nat.mul_comm _ weights]
        exact Nat.div_le_div_right (Nat.mul_div_le_mul_div_assoc _ _ _)
    _ = weights * factor * eligible / (denominator * root) := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm root, Nat.mul_assoc, Nat.mul_comm eligible]

/-- One scaling `x * C / K` is the entry plus its uplift `x * (C - K) / K`, or less when `C < K`.
-/
theorem mul_div_le_add_uplift (x C K : Nat) : x * C / K ≤ x + x * (C - K) / K := by
  rcases Nat.eq_zero_or_pos K with rfl | positive
  · simp
  by_cases large : K ≤ C
  · -- `x * C = x * K + x * (C - K)`, and `x * K` divides by `K` exactly.
    have split : x * C = x * (C - K) + K * x := by
      rw [Nat.mul_comm K x, ← Nat.mul_add, Nat.sub_add_cancel large]
    rw [split, Nat.add_mul_div_left _ _ positive, Nat.add_comm]
  · have small : C - K = 0 := by omega
    rw [small, Nat.mul_zero, Nat.zero_div, Nat.add_zero]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left x (by omega : C ≤ K))).trans
      (Nat.le_of_eq (Nat.mul_div_cancel x positive))

/-- Take a list without repeats, and a sum over positions below `n`.

Let the sum charge at most `c` to each position of the list, and zero to any other.

Then it is at most the length of the list times `c`. -/
private theorem sum_range_ite_mem_le {O : List Nat} (positions : O.Nodup) (n : Nat)
    (a : Nat → Nat) {c : Nat} (each : ∀ j ∈ O, a j ≤ c) :
    ((List.range n).map fun j => if j ∈ O then a j else 0).sum ≤ O.length * c := by
  classical
  have asFinset : ((List.range n).map fun j => if j ∈ O then a j else 0).sum =
      ∑ j ∈ Finset.range n, if j ∈ O.toFinset then a j else 0 := by
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe]
    simp only [List.mem_toFinset]
  rw [asFinset, Finset.sum_ite_mem]
  calc ∑ j ∈ Finset.range n ∩ O.toFinset, a j
      ≤ ∑ _j ∈ Finset.range n ∩ O.toFinset, c :=
        Finset.sum_le_sum fun j member =>
          each j (List.mem_toFinset.mp (Finset.mem_inter.mp member).2)
    _ = (Finset.range n ∩ O.toFinset).card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ O.toFinset.card * c := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
    _ = O.length * c := by rw [List.toFinset_card_of_nodup positions]

/-- From PQ, the penalty debits of one rewards pass over a set `S` of keys, with the orbit factor.

`E` is the eligible effective stake of `S`, and `E_orbit` that of its keys in the previous orbit.

The pass scales the source and target penalties of an orbit key by `C / K`.

It does not scale its inactivity penalty, so the factor reads only the orbit's eligible stake:

```text
debits of S <= (W_source + W_target) * BASE_REWARD_FACTOR * E / (WEIGHT_DENOMINATOR * isqrt T)
               + E * maxScore / (INACTIVITY_SCORE_BIAS * INACTIVITY_PENALTY_QUOTIENT)
               + (C - K) * ((W_source + W_target) * BASE_REWARD_FACTOR * E_orbit
                      / (WEIGHT_DENOMINATOR * isqrt T)) / K
```

The first term already counts an orbit key's flag penalty `x` once.

The last term charges only its uplift `x * C / K - x`.

It is zero when `C ≤ K`.
-/
private theorem passPenalties_le_pq_of_altair (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset fork}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    (inside : ∀ j ∈ S, j < state.validators.data.size) {maxScore : Nat}
    (capped : ∀ j ∈ S, ∀ score : UInt64,
      (state.inactivityScores altair).data[j]? = some score → score.toNat ≤ maxScore) :
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      ((participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
          (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) +
        (∑ j ∈ S, eligibleWeight state j) * maxScore /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) +
        (set.orbitCandidateCount.toNat - set.orbit.data.size) *
          (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
              (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
            preset.BASE_REWARD_FACTOR.toNat *
            (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
              eligibleWeight state j else 0) /
            (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size := by
  rcases replayRewards_penalty_entries_orbit altair replayed with quiet |
    ⟨_, source, target, head, inactivity, _, sourceOk, targetOk, headOk,
      inactivityOk, entries⟩
  · simp only [quiet, Finset.sum_const_zero]
    exact Nat.zero_le _
  have nodup := (wellFormed.orbit pq read).1
  -- Short names for the constants of the bound.
  generalize hweights : (participationFlagWeight fork ⟨0, by decide⟩).toNat +
      (participationFlagWeight fork ⟨1, by decide⟩).toNat = weights
  generalize hdenominator : WEIGHT_DENOMINATOR.toNat = denominator
  generalize hquotient : config.INACTIVITY_SCORE_BIAS.toNat *
    (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat = quotient
  generalize hincrement : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increment
  generalize hfactor : preset.BASE_REWARD_FACTOR.toNat = factor
  generalize hroot : total.toNat.sqrt = root
  generalize hcount : set.orbitCandidateCount.toNat = C
  generalize hsize : set.orbit.data.size = K
  let O := set.orbit.data.toList.map (·.toNat)
  let weight := eligibleWeight state
  let orbitWeight : Nat → Nat := fun j => if j ∈ O then weight j else 0
  let F : Nat → Nat := fun j => weight j / increment * (increment * factor / root) * weights /
    denominator
  -- A key eligible at its position is active or slashed, so `isEligibleValidator` passes it.
  have heligible : ∀ j (inside : j < state.validators.data.size),
      eligibleAtPosition state state.validators.data[j] j = true →
        weight j = state.validators.data[j].effectiveBalance.toNat := fun j inside eligible => by
    have passes : isEligibleValidator fork (getPreviousEpoch state) state.validators.data[j] =
        .ok true := by
      rw [isEligibleValidator_getPreviousEpoch]
      rcases eligibleAtPosition_active_or_slashed wellFormed.active
        (Array.getElem?_eq_getElem inside) eligible with active | ⟨slashed, late⟩
      · simp [isActiveValidatorAtFork, active]
      · simp [slashed, late]
    simp only [weight, eligibleWeight, Array.getElem?_eq_getElem inside, passes]
  -- Each key's debits: its flag part, its inactivity part, and on the orbit its scaled flag part.
  have point : ∀ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      F j + weight j * maxScore / quotient + (if j ∈ O then F j * (C - K) / K else 0) := by
    intro j member
    have position := inside j member
    have bound := entries j
    rcases penaltyEntries_le_split altair indexable active sourceOk targetOk headOk inactivityOk
      position with zero | ⟨base, eligible, baseOk, flagLe, inactivityLe⟩
    · have s0 : (source.penalties.getD j 0).toNat = 0 := by omega
      have t0 : (target.penalties.getD j 0).toNat = 0 := by omega
      have h0 : (head.penalties.getD j 0).toNat = 0 := by omega
      have i0 : (inactivity.penalties.getD j 0).toNat = 0 := by omega
      rw [s0, t0, h0, i0, orbitScaleAt_zero] at bound
      exact bound.trans (Nat.zero_le _)
    have baseLe := toNat_getBaseReward_le altair baseOk
      (by
        rw [toNat_toUInt64_of_indexable indexable position]
        exact Array.getElem?_eq_getElem position)
    have scoreLe : ((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0 ≤
        maxScore := by
      rcases found : (state.inactivityScores altair).data[j]? with _ | score
      · exact Nat.zero_le _
      · exact capped j member score found
    rw [hweights, hdenominator] at flagLe
    rw [hquotient] at inactivityLe
    rw [hincrement, hfactor, hroot] at baseLe
    have weightIs := heligible j position eligible
    -- The flag part of the key is at most `F j`, and the inactivity part at most its score's.
    have flagF : (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
        (head.penalties.getD j 0).toNat ≤ F j := by
      refine flagLe.trans ?_
      simp only [F, weightIs]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ baseLe)
    have inactivityPart : (inactivity.penalties.getD j 0).toNat ≤
        weight j * maxScore / quotient := by
      rw [weightIs]
      exact inactivityLe.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ scoreLe))
    by_cases orbit : j ∈ O
    · -- On the orbit each flag entry of an unslashed key is scaled once: `x * C / K`.
      by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
      · -- A slashed member keeps its deltas.
        rw [orbitScaleAt_of_slashed slashed, orbitScaleAt_of_slashed slashed,
          orbitScaleAt_of_slashed slashed] at bound
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        omega
      rw [orbitScaleAt_of_mem read nodup orbit slashed,
        orbitScaleAt_of_mem read nodup orbit slashed,
        orbitScaleAt_of_mem read nodup orbit slashed, hcount, hsize] at bound
      -- Each scaled entry is the entry plus its uplift.
      have s1 := mul_div_le_add_uplift (source.penalties.getD j 0).toNat C K
      have t1 := mul_div_le_add_uplift (target.penalties.getD j 0).toNat C K
      have h1 := mul_div_le_add_uplift (head.penalties.getD j 0).toNat C K
      have one := Nat.div_add_div_le_add_div (x := (source.penalties.getD j 0).toNat * (C - K))
        (y := (target.penalties.getD j 0).toNat * (C - K)) (z := K)
      have two := Nat.div_add_div_le_add_div
        (x := (source.penalties.getD j 0).toNat * (C - K) +
          (target.penalties.getD j 0).toNat * (C - K))
        (y := (head.penalties.getD j 0).toNat * (C - K)) (z := K)
      have uplift : ((source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
          (head.penalties.getD j 0).toNat) * (C - K) / K ≤ F j * (C - K) / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ flagF)
      simp only [orbit, ↓reduceIte]
      rw [Nat.add_mul, Nat.add_mul] at uplift
      omega
    · -- Off the orbit nothing is scaled.
      have absent : ∀ index ∈ set.orbit.data, index.toNat ≠ j := fun index listed same =>
        orbit (List.mem_map.mpr ⟨index, Array.mem_toList_iff.mpr listed, same⟩)
      rw [orbitScaleAt_of_not_mem read absent, orbitScaleAt_of_not_mem read absent,
        orbitScaleAt_of_not_mem read absent] at bound
      simp only [orbit, ↓reduceIte, Nat.add_zero]
      omega
  -- The three parts sum separately.
  have flagSum := flagPart_le S weight increment factor root weights denominator
  have scorePart : ∑ j ∈ S, weight j * maxScore / quotient ≤
      (∑ j ∈ S, weight j) * maxScore / quotient := by
    refine Nat.le_trans (sum_div_le _ _ _) (Nat.le_of_eq ?_)
    rw [← Finset.sum_mul]
  have orbitPart : ∑ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) ≤
      (C - K) * (weights * factor * (∑ j ∈ S, orbitWeight j) / (denominator * root)) / K := by
    -- On the orbit `F j` is the flag part of `orbitWeight j`, and off it nothing is added.
    have pointwise : ∀ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) ≤
        (orbitWeight j / increment * (increment * factor / root) * weights / denominator) *
          (C - K) / K := by
      intro j _
      by_cases orbit : j ∈ O
      · simp [orbit, orbitWeight, F]
      · simp [orbit]
    refine (Finset.sum_le_sum pointwise).trans ((sum_div_le _ _ _).trans ?_)
    rw [← Finset.sum_mul, Nat.mul_comm (C - K)]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _
      (flagPart_le S orbitWeight increment factor root weights denominator))
  calc ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum
      ≤ ∑ j ∈ S, (F j + weight j * maxScore / quotient + (if j ∈ O then F j * (C - K) / K else 0)) :=
        Finset.sum_le_sum point
    _ = ∑ j ∈ S, F j + ∑ j ∈ S, weight j * maxScore / quotient +
          ∑ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add flagSum scorePart) orbitPart

/-- A flag reward at a participating share is at most the share at full participation.

`a * w * (p / I) / (q / I * D) ≤ a * w / D` when the participating stake `p` is at most `q`. -/
theorem flagReward_le_full (a w p q I D : Nat) (le : p ≤ q) :
    a * w * (p / I) / (q / I * D) ≤ a * w / D := by
  rcases Nat.eq_zero_or_pos (q / I) with zero | positive
  · simp [zero]
  calc a * w * (p / I) / (q / I * D)
      ≤ a * w * (q / I) / (q / I * D) :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right le))
    _ = a * w / D := by rw [Nat.mul_comm (q / I) D, Nat.mul_div_mul_right _ _ positive]

/-- From PQ, a flag's reward to an eligible position is at most its base reward times the weight.

An ineligible position earns nothing. -/
private theorem flagReward_le (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    -- Each registry position fits a 64-bit index, and the base reward total is `total`.
    (indexable : state.RegistryIndexable) (based : getBaseRewardTotal config state = .ok total)
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (ok : getFlagIndexDeltas config state altair flag = .ok { rewards, penalties })
    -- The position `j` is in the registry.
    {j : Nat} (inside : j < state.validators.data.size) :
    -- Either the position is not eligible.
    (eligibleAtPosition state state.validators.data[j] j = false ∧
        -- Its reward is then zero.
        (rewards.getD j 0).toNat = 0) ∨
      -- Or the position is eligible.
      ∃ base, eligibleAtPosition state state.validators.data[j] j = true ∧
        -- Its base reward is `base`.
        getBaseReward state total j.toUInt64 = .ok base ∧
        -- Its reward is at most the share of `base` for the weight of the flag.
        (rewards.getD j 0).toNat ≤
          base.toNat * (participationFlagWeight fork flag).toNat / WEIGHT_DENOMINATOR.toNat := by
  obtain ⟨participating, participatingBalance, flagTotal, baseTotal, participatingOk, balanceOk,
    flagTotalOk, baseTotalOk, facts⟩ := getFlagIndexDeltas_getD (by exact indexable) ok
  obtain rfl : baseTotal = total := Except.ok.inj (baseTotalOk.symm.trans based)
  obtain ⟨eligible, eligibleOk, no, yes⟩ := facts j inside
  cases eligible with
  | false => exact .inl ⟨eligibleOk, by rw [(no rfl).1]; rfl⟩
  | true =>
    obtain ⟨base, baseOk, member, other⟩ := yes rfl
    refine .inr ⟨base, eligibleOk, baseOk, ?_⟩
    by_cases participates : j.toUInt64 ∈ participating
    · obtain ⟨leak, -, reward, -⟩ := member participates
      rw [reward]
      split
      · exact Nat.zero_le _
      · have le := UInt64.le_iff_toNat_le.mp
          (participating_le_flagRewardBalance pq participatingOk balanceOk flagTotalOk)
        exact flagReward_le_full _ _ _ _ _ _ le
    · rw [(other participates).1]
      exact Nat.zero_le _

/-- At every fork, a rewards pass credits nothing at genesis.

Otherwise it credits each position at most its raw flag rewards, each scaled for the orbit. -/
private theorem replayRewards_reward_entries_orbit (altair : .altair ≤ fork)
    {rewarded : BalanceReplay preset fork}
    -- The replay of the rewards, from the state and no events, ends at `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) :
    -- Either the replay credits no position.
    (∀ j, (rewarded.2.map (rewardCredit j)).sum = 0) ∨
      -- Or the reads of the rewards pass succeed.
      ∃ (total : Gwei) (source target head : RewardsAndPenalties),
        -- The base reward total of the state is `total`.
        getBaseRewardTotal config state = .ok total ∧
        -- The deltas of the source flag are `source`.
        getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source ∧
        -- The deltas of the target flag are `target`.
        getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target ∧
        -- The deltas of the head flag are `head`.
        getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head ∧
        -- A position gains at most its flag rewards, each scaled for the orbit.
        ∀ j, (rewarded.2.map (rewardCredit j)).sum ≤
          orbitScaleAt state j (source.rewards.getD j 0).toNat +
          orbitScaleAt state j (target.rewards.getD j 0).toNat +
          orbitScaleAt state j (head.rewards.getD j 0).toNat := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at replayed
    subst replayed
    exact .inl (by intro j; rfl)
  obtain ⟨rawSource, rawTarget, rawHead, source, target, head, inactivity, first, second, third,
    sourceOk, targetOk, headOk, sourceScaled, targetScaled, headScaled, inactivityOk, firstOk,
    secondOk, thirdOk, last⟩ := replayRewards_passes_orbit altair genesis replayed
  obtain ⟨total, totalOk⟩ : ∃ total, getBaseRewardTotal config state = .ok total := by
    have read := sourceOk
    simp only [getFlagIndexDeltas, bind_ok_iff] at read
    obtain ⟨_, _, _, _, total, totalOk, _⟩ := read
    exact ⟨total, liftAccessor_ok.mp totalOk⟩
  refine .inr ⟨total, rawSource, rawTarget, rawHead, totalOk, sourceOk, targetOk, headOk, ?_⟩
  intro j
  have one := (replayDeltas_flows _ _ firstOk j).2
  have two := (replayDeltas_flows _ _ secondOk j).2
  have three := (replayDeltas_flows _ _ thirdOk j).2
  have four := (replayDeltas_flows _ _ last j).2
  rw [(sourceScaled.getD j).1] at one
  rw [(targetScaled.getD j).1] at two
  rw [(headScaled.getD j).1] at three
  obtain ⟨inactivityRewards, inactivityPenalties⟩ := inactivity
  rw [getInactivityPenaltyDeltas_rewards inactivityOk j] at four
  simp only [List.map_nil, List.sum_nil, Nat.zero_add] at one
  simp only [UInt64.toNat_zero, Nat.add_zero] at four
  omega

/-- From PQ, the reward credits of one rewards pass over a set `S` of keys, with the orbit's uplift.

`E` is the eligible stake of `S`, and `E_orbit` that of its keys in the previous orbit.

The pass scales the flag rewards of an orbit key by `C / K`:

```text
credits of S <= (W_source + W_target + W_head) * BASE_REWARD_FACTOR * E
                  / (WEIGHT_DENOMINATOR * isqrt T)
               + (C - K) * ((W_source + W_target + W_head) * BASE_REWARD_FACTOR * E_orbit
                      / (WEIGHT_DENOMINATOR * isqrt T)) / K
```
-/
theorem passRewards_le_pq (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset fork}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    (inside : ∀ j ∈ S, j < state.validators.data.size) :
    ∑ j ∈ S, (rewarded.2.map (rewardCredit j)).sum ≤
      ((participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat +
          (participationFlagWeight fork ⟨2, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
          (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) +
        (set.orbitCandidateCount.toNat - set.orbit.data.size) *
          (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
              (participationFlagWeight fork ⟨1, by decide⟩).toNat +
              (participationFlagWeight fork ⟨2, by decide⟩).toNat) *
            preset.BASE_REWARD_FACTOR.toNat *
            (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
              eligibleWeight state j else 0) /
            (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  rcases replayRewards_reward_entries_orbit altair replayed with quiet |
    ⟨_, source, target, head, -, sourceOk, targetOk, headOk, entries⟩
  · simp only [quiet, Finset.sum_const_zero]
    exact Nat.zero_le _
  have nodup := (wellFormed.orbit pq read).1
  generalize hweights : (participationFlagWeight fork ⟨0, by decide⟩).toNat +
      (participationFlagWeight fork ⟨1, by decide⟩).toNat +
      (participationFlagWeight fork ⟨2, by decide⟩).toNat = weights
  generalize hdenominator : WEIGHT_DENOMINATOR.toNat = denominator
  generalize hincrement : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increment
  generalize hfactor : preset.BASE_REWARD_FACTOR.toNat = factor
  generalize hroot : total.toNat.sqrt = root
  generalize hcount : set.orbitCandidateCount.toNat = C
  generalize hsize : set.orbit.data.size = K
  let O := set.orbit.data.toList.map (·.toNat)
  let weight := eligibleWeight state
  let orbitWeight : Nat → Nat := fun j => if j ∈ O then weight j else 0
  let F : Nat → Nat := fun j => weight j / increment * (increment * factor / root) * weights /
    denominator
  have heligible : ∀ j (inside : j < state.validators.data.size),
      eligibleAtPosition state state.validators.data[j] j = true →
        weight j = state.validators.data[j].effectiveBalance.toNat := fun j inside eligible => by
    have passes : isEligibleValidator fork (getPreviousEpoch state) state.validators.data[j] =
        .ok true := by
      rw [isEligibleValidator_getPreviousEpoch]
      rcases eligibleAtPosition_active_or_slashed wellFormed.active
        (Array.getElem?_eq_getElem inside) eligible with active | ⟨slashed, late⟩
      · simp [isActiveValidatorAtFork, active]
      · simp [slashed, late]
    simp only [weight, eligibleWeight, Array.getElem?_eq_getElem inside, passes]
  -- Each key's credits: its flag part, and on the orbit its scaled flag part.
  have point : ∀ j ∈ S, (rewarded.2.map (rewardCredit j)).sum ≤
      F j + (if j ∈ O then F j * (C - K) / K else 0) := by
    intro j member
    have position := inside j member
    have bound := entries j
    rcases flagReward_le altair pq indexable active sourceOk position with
      ⟨ineligible, s0⟩ | ⟨base, eligible, baseOk, sourceLe⟩
    · -- An ineligible key earns no flag reward.
      have t0 := flagReward_le altair pq indexable active targetOk position
      have h0 := flagReward_le altair pq indexable active headOk position
      rcases t0 with ⟨-, t0⟩ | ⟨_, yes, _⟩
      · rcases h0 with ⟨-, h0⟩ | ⟨_, yes, _⟩
        · rw [s0, t0, h0, orbitScaleAt_zero] at bound
          exact bound.trans (Nat.zero_le _)
        · rw [ineligible] at yes; cases yes
      · rw [ineligible] at yes; cases yes
    rcases flagReward_le altair pq indexable active targetOk position with
      ⟨no, -⟩ | ⟨base₂, -, baseOk₂, targetLe⟩
    · rw [eligible] at no; cases no
    rcases flagReward_le altair pq indexable active headOk position with
      ⟨no, -⟩ | ⟨base₃, -, baseOk₃, headLe⟩
    · rw [eligible] at no; cases no
    obtain rfl : base₂ = base := Except.ok.inj (baseOk₂.symm.trans baseOk)
    obtain rfl : base₃ = base₂ := Except.ok.inj (baseOk₃.symm.trans baseOk₂)
    have one := Nat.div_add_div_le_add_div
      (x := base₃.toNat * (participationFlagWeight fork ⟨0, by decide⟩).toNat)
      (y := base₃.toNat * (participationFlagWeight fork ⟨1, by decide⟩).toNat)
      (z := WEIGHT_DENOMINATOR.toNat)
    have two := Nat.div_add_div_le_add_div
      (x := base₃.toNat * (participationFlagWeight fork ⟨0, by decide⟩).toNat +
        base₃.toNat * (participationFlagWeight fork ⟨1, by decide⟩).toNat)
      (y := base₃.toNat * (participationFlagWeight fork ⟨2, by decide⟩).toNat)
      (z := WEIGHT_DENOMINATOR.toNat)
    rw [← Nat.mul_add, ← Nat.mul_add, hweights, hdenominator] at two
    rw [← Nat.mul_add, hdenominator] at one
    rw [hdenominator] at sourceLe targetLe headLe
    have flagLe : (source.rewards.getD j 0).toNat + (target.rewards.getD j 0).toNat +
        (head.rewards.getD j 0).toNat ≤ base₃.toNat * weights / denominator := by
      omega
    have baseLe := toNat_getBaseReward_le altair baseOk
      (by
        rw [toNat_toUInt64_of_indexable indexable position]
        exact Array.getElem?_eq_getElem position)
    rw [hincrement, hfactor, hroot] at baseLe
    have weightIs := heligible j position eligible
    have flagF : (source.rewards.getD j 0).toNat + (target.rewards.getD j 0).toNat +
        (head.rewards.getD j 0).toNat ≤ F j := by
      refine flagLe.trans ?_
      simp only [F, weightIs]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ baseLe)
    by_cases orbit : j ∈ O
    · by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
      · -- A slashed member keeps its deltas.
        rw [orbitScaleAt_of_slashed slashed, orbitScaleAt_of_slashed slashed,
          orbitScaleAt_of_slashed slashed] at bound
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        omega
      rw [orbitScaleAt_of_mem read nodup orbit slashed,
        orbitScaleAt_of_mem read nodup orbit slashed,
        orbitScaleAt_of_mem read nodup orbit slashed, hcount, hsize] at bound
      have s1 := mul_div_le_add_uplift (source.rewards.getD j 0).toNat C K
      have t1 := mul_div_le_add_uplift (target.rewards.getD j 0).toNat C K
      have h1 := mul_div_le_add_uplift (head.rewards.getD j 0).toNat C K
      have one := Nat.div_add_div_le_add_div (x := (source.rewards.getD j 0).toNat * (C - K))
        (y := (target.rewards.getD j 0).toNat * (C - K)) (z := K)
      have two := Nat.div_add_div_le_add_div
        (x := (source.rewards.getD j 0).toNat * (C - K) + (target.rewards.getD j 0).toNat * (C - K))
        (y := (head.rewards.getD j 0).toNat * (C - K)) (z := K)
      have uplift : ((source.rewards.getD j 0).toNat + (target.rewards.getD j 0).toNat +
          (head.rewards.getD j 0).toNat) * (C - K) / K ≤ F j * (C - K) / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ flagF)
      simp only [orbit, ↓reduceIte]
      rw [Nat.add_mul, Nat.add_mul] at uplift
      omega
    · have absent : ∀ index ∈ set.orbit.data, index.toNat ≠ j := fun index listed same =>
        orbit (List.mem_map.mpr ⟨index, Array.mem_toList_iff.mpr listed, same⟩)
      rw [orbitScaleAt_of_not_mem read absent, orbitScaleAt_of_not_mem read absent,
        orbitScaleAt_of_not_mem read absent] at bound
      simp only [orbit, ↓reduceIte, Nat.add_zero]
      omega
  have flagSum := flagPart_le S weight increment factor root weights denominator
  have orbitPart : ∑ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) ≤
      (C - K) * (weights * factor * (∑ j ∈ S, orbitWeight j) / (denominator * root)) / K := by
    have pointwise : ∀ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) ≤
        (orbitWeight j / increment * (increment * factor / root) * weights / denominator) *
          (C - K) / K := by
      intro j _
      by_cases orbit : j ∈ O
      · simp [orbit, orbitWeight, F]
      · simp [orbit]
    refine (Finset.sum_le_sum pointwise).trans ((sum_div_le _ _ _).trans ?_)
    rw [← Finset.sum_mul, Nat.mul_comm (C - K)]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _
      (flagPart_le S orbitWeight increment factor root weights denominator))
  calc ∑ j ∈ S, (rewarded.2.map (rewardCredit j)).sum
      ≤ ∑ j ∈ S, (F j + (if j ∈ O then F j * (C - K) / K else 0)) := Finset.sum_le_sum point
    _ = ∑ j ∈ S, F j + ∑ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) :=
        Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add flagSum orbitPart

/-- From PQ, the credits of the rewards pass, with the orbit's scaled rewards (count-form route).

Off the orbit the pass pays the raw rewards, bounded as before PQ.

The raw bound already counts each orbit reward once.

So the orbit adds only its uplift `x * C / K - x`, at most `x * (C - K) / K`.

Let each raw reward be at most `r`.

Over the `K` orbit keys of a flag, the uplifts then sum to at most `(C - K) * r`.

It is zero when `C ≤ K`.

```text
credits * (F / INC * 64) <= 56 * perInc * (P / INC)^2
                            + (F / INC * 64) * (C - K) * (r_0 + r_1 + r_2)
```
-/
private theorem replayRewards_credits_le_pq_of_altair (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {events : List (BalanceEvent preset)}
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events))
    (active : getTotalActiveBalance state = .ok total) {perIncrement : Gwei}
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    -- The share of a flag reward is over the previous core and orbit.
    {flagTotal : Gwei} (flagged : flagRewardBalance state = .ok flagTotal) (P : Nat)
    (participating : ∀ flag participating (balance : Gwei),
      getUnslashedParticipatingIndices state altair flag (getPreviousEpoch state) =
        .ok participating →
      getTotalBalance state participating = .ok balance → balance.toNat ≤ P)
    {r : Fin PARTICIPATION_FLAG_WEIGHTS.length → Nat}
    -- Each raw reward of a flag to a member of the previous orbit is at most `r` of that flag.
    (bounded : ∀ flag (d : RewardsAndPenalties),
      getFlagIndexDeltas config state altair flag = .ok d →
      ∀ i ∈ set.orbit.data, (d.rewards.getD i.toNat 0).toNat ≤ r flag) :
    (events.map (·.creditLimit)).sum *
        (flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
      56 * perIncrement.toNat * (P / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
        flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 *
          ((set.orbitCandidateCount.toNat - set.orbit.data.size) *
            (r ⟨0, by decide⟩ + r ⟨1, by decide⟩ + r ⟨2, by decide⟩)) := by
  set D := flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at replayed
    obtain ⟨-, rfl⟩ := replayed
    simp
  obtain ⟨rawSource, rawTarget, rawHead, source, target, head, inactivity, first, second, third,
    sourceOk, targetOk, headOk, sourceScaled, targetScaled, headScaled, inactivityOk, firstOk,
    secondOk, thirdOk, last⟩ := replayRewards_passes_orbit altair genesis replayed
  obtain ⟨nodup, inside⟩ := wellFormed.orbit pq read
  obtain ⟨firstSize, firstSum⟩ := replayDeltas_credits _ _ firstOk
  obtain ⟨secondSize, secondSum⟩ := replayDeltas_credits _ _ secondOk
  obtain ⟨-, thirdSum⟩ := replayDeltas_credits _ _ thirdOk
  obtain ⟨-, lastSum⟩ := replayDeltas_credits _ _ last
  have noReward : ((List.range third.1.validators.data.size).map fun i =>
      (inactivity.rewards.getD i 0).toNat).sum = 0 := by
    simp [getInactivityPenaltyDeltas_rewards inactivityOk]
  -- One flag: the scaled rewards are the raw ones plus the orbit's uplift, at most `(C - K) * r`.
  have flag {index : Fin PARTICIPATION_FLAG_WEIGHTS.length} {raw scaled : RewardsAndPenalties}
      (computed : getFlagIndexDeltas config state altair index = .ok raw)
      (scaledOk : OrbitScaled state raw scaled) :
      ((List.range state.validators.data.size).map fun i =>
          (scaled.rewards.getD i 0).toNat).sum * D ≤
        (participationFlagWeight fork index).toNat * perIncrement.toNat *
          (P / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
        D * ((set.orbitCandidateCount.toNat - set.orbit.data.size) * r index) := by
    obtain ⟨rewards, penalties⟩ := raw
    obtain ⟨participants, balance, total', baseTotal, flaggedOk, weighed, totalOk, baseOk, -⟩ :=
      getFlagIndexDeltas_getD indexable computed
    obtain rfl : total' = flagTotal := Except.ok.inj (totalOk.symm.trans flagged)
    -- The base reward reads all active stake, at least the active balance.
    --
    -- So its reward per increment is at most `perIncrement`.
    obtain ⟨perBase, perBaseOk, perBaseLe⟩ := getBaseRewardPerIncrement_le_of_le
      (le_getBaseRewardTotal wellFormed.active active baseOk) per
    have rawBound := (getFlagIndexDeltas_rewards_le indexable computed flaggedOk weighed flagged
      baseOk perBaseOk).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ perBaseLe))
    have balanceLe := participating _ _ _ flaggedOk weighed
    have rawBound' := rawBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.div_le_div_right balanceLe) 2))
    let O := set.orbit.data.toList.map (·.toNat)
    have positions : O.Nodup := nodup.map_on fun a _ b _ same => UInt64.toNat_inj.mp same
    let C := set.orbitCandidateCount.toNat
    let K := set.orbit.data.size
    -- Each applied reward is the raw one, plus on the orbit its uplift.
    have point : ∀ i ∈ List.range state.validators.data.size, (scaled.rewards.getD i 0).toNat ≤
        (rewards.getD i 0).toNat +
          if i ∈ O then (rewards.getD i 0).toNat * (C - K) / K else 0 := by
      intro i _
      rw [(scaledOk.getD i).1]
      by_cases orbit : i ∈ O
      · simp only [orbit, ↓reduceIte]
        by_cases slashed : (state.validators.data[i]?).any (·.slashed) = true
        · -- A slashed member keeps its reward.
          rw [orbitScaleAt_of_slashed slashed]
          exact Nat.le_add_right _ _
        rw [orbitScaleAt_of_mem read nodup orbit slashed]
        exact mul_div_le_add_uplift _ _ _
      · have absent : ∀ index ∈ set.orbit.data, index.toNat ≠ i := fun index listed same =>
          orbit (List.mem_map.mpr ⟨index, Array.mem_toList_iff.mpr listed, same⟩)
        rw [orbitScaleAt_of_not_mem read absent]
        simp [orbit]
    have split := sum_map_le_sum_map point
    rw [List.sum_map_add] at split
    -- The `K` orbit uplifts are each at most `r * (C - K) / K`.
    have uplifts := sum_range_ite_mem_le positions state.validators.data.size
      (fun i => (rewards.getD i 0).toNat * (C - K) / K) (c := r index * (C - K) / K)
      (fun i member => by
        obtain ⟨o, listed, rfl⟩ := List.mem_map.mp member
        exact Nat.div_le_div_right (Nat.mul_le_mul_right _
          (bounded index _ computed o (Array.mem_toList_iff.mp listed))))
    have lengthIs : O.length = K := by simp [O, K]
    rw [lengthIs] at uplifts
    have total' : K * (r index * (C - K) / K) ≤ (C - K) * r index := by
      rw [Nat.mul_comm (C - K)]
      exact Nat.mul_div_le _ _
    have := Nat.mul_le_mul_right D (split.trans (Nat.add_le_add_left (uplifts.trans total') _))
    rw [Nat.add_mul] at this
    exact this.trans (Nat.add_le_add rawBound' (Nat.le_of_eq (Nat.mul_comm _ _)))
  have one := flag sourceOk sourceScaled
  have two := flag targetOk targetScaled
  have three := flag headOk headScaled
  -- From PQ the flags weigh 15, 26 and 15 (2bd5af717).
  have weights : (participationFlagWeight fork ⟨0, by decide⟩).toNat +
      (participationFlagWeight fork ⟨1, by decide⟩).toNat +
      (participationFlagWeight fork ⟨2, by decide⟩).toNat = 56 := by
    simp only [participationFlagWeight, pq, ↓reduceIte]
    rfl
  rw [lastSum, noReward, thirdSum, secondSum, firstSum, secondSize, firstSize]
  simp only [List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]
  rw [← weights]
  simp only [Nat.add_mul, Nat.mul_add] at one two three ⊢
  omega


/-- **A rewards pass's penalty debits over `S`: flags, the orbit's uplift, and inactivity entries.**

It is `passPenalties_le_pq_of_altair` with each key's inactivity penalty left as its entry.

The entry is that of `getInactivityPenaltyDeltas`, in place of a bound on the scores. -/
private theorem passPenalties_le_pq_entries_of_altair (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    -- Each registry position fits a 64-bit index, and the attesting sets are well formed.
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset fork}
    -- The replay of the rewards, from the state and no events, ends at `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    -- The base reward total of the state is `total`.
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    -- Each position of `S` is in the registry.
    (inside : ∀ j ∈ S, j < state.validators.data.size) {deltas : RewardsAndPenalties}
    -- The deltas of the inactivity penalties are `deltas`.
    (inactive : getInactivityPenaltyDeltas config state = .ok deltas) :
    -- The penalties of the positions in `S` are at most a sum of three parts.
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      -- The first part is the flag penalties on the eligible weight of `S`.
      ((participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
          (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) +
        -- The second part is the inactivity penalties of `S`.
        ∑ j ∈ S, (deltas.penalties.getD j 0).toNat +
        -- The third part is the uplift of the flag penalties of the orbit members in `S`.
        (set.orbitCandidateCount.toNat - set.orbit.data.size) *
          (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
              (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
            preset.BASE_REWARD_FACTOR.toNat *
            (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
              eligibleWeight state j else 0) /
            (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size := by
  rcases replayRewards_penalty_entries_orbit altair replayed with quiet |
    ⟨_, source, target, head, inactivity, _, sourceOk, targetOk, headOk,
      inactivityOk, entries⟩
  · simp only [quiet, Finset.sum_const_zero]
    exact Nat.zero_le _
  have sameDeltas : inactivity = deltas := Except.ok.inj (inactivityOk.symm.trans inactive)
  subst sameDeltas
  have nodup := (wellFormed.orbit pq read).1
  -- Short names for the constants of the bound.
  generalize hweights : (participationFlagWeight fork ⟨0, by decide⟩).toNat +
      (participationFlagWeight fork ⟨1, by decide⟩).toNat = weights
  generalize hdenominator : WEIGHT_DENOMINATOR.toNat = denominator
  generalize hincrement : preset.EFFECTIVE_BALANCE_INCREMENT.toNat = increment
  generalize hfactor : preset.BASE_REWARD_FACTOR.toNat = factor
  generalize hroot : total.toNat.sqrt = root
  generalize hcount : set.orbitCandidateCount.toNat = C
  generalize hsize : set.orbit.data.size = K
  let O := set.orbit.data.toList.map (·.toNat)
  let weight := eligibleWeight state
  let orbitWeight : Nat → Nat := fun j => if j ∈ O then weight j else 0
  let F : Nat → Nat := fun j => weight j / increment * (increment * factor / root) * weights /
    denominator
  -- A key eligible at its position is active or slashed, so `isEligibleValidator` passes it.
  have heligible : ∀ j (inside : j < state.validators.data.size),
      eligibleAtPosition state state.validators.data[j] j = true →
        weight j = state.validators.data[j].effectiveBalance.toNat := fun j inside eligible => by
    have passes : isEligibleValidator fork (getPreviousEpoch state) state.validators.data[j] =
        .ok true := by
      rw [isEligibleValidator_getPreviousEpoch]
      rcases eligibleAtPosition_active_or_slashed wellFormed.active
        (Array.getElem?_eq_getElem inside) eligible with active | ⟨slashed, late⟩
      · simp [isActiveValidatorAtFork, active]
      · simp [slashed, late]
    simp only [weight, eligibleWeight, Array.getElem?_eq_getElem inside, passes]
  -- Each key's debits: its flag part, its inactivity part, and on the orbit its scaled flag part.
  have point : ∀ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      F j + (inactivity.penalties.getD j 0).toNat + (if j ∈ O then F j * (C - K) / K else 0) := by
    intro j member
    have position := inside j member
    have bound := entries j
    rcases penaltyEntries_le_split altair indexable active sourceOk targetOk headOk inactivityOk
      position with zero | ⟨base, eligible, baseOk, flagLe, inactivityLe⟩
    · have s0 : (source.penalties.getD j 0).toNat = 0 := by omega
      have t0 : (target.penalties.getD j 0).toNat = 0 := by omega
      have h0 : (head.penalties.getD j 0).toNat = 0 := by omega
      have i0 : (inactivity.penalties.getD j 0).toNat = 0 := by omega
      rw [s0, t0, h0, i0, orbitScaleAt_zero] at bound
      exact bound.trans (Nat.zero_le _)
    have baseLe := toNat_getBaseReward_le altair baseOk
      (by
        rw [toNat_toUInt64_of_indexable indexable position]
        exact Array.getElem?_eq_getElem position)
    rw [hweights, hdenominator] at flagLe
    rw [hincrement, hfactor, hroot] at baseLe
    have weightIs := heligible j position eligible
    -- The flag part of the key is at most `F j`, and the inactivity part at most its score's.
    have flagF : (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
        (head.penalties.getD j 0).toNat ≤ F j := by
      refine flagLe.trans ?_
      simp only [F, weightIs]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ baseLe)
    by_cases orbit : j ∈ O
    · -- On the orbit each flag entry of an unslashed key is scaled once: `x * C / K`.
      by_cases slashed : (state.validators.data[j]?).any (·.slashed) = true
      · -- A slashed member keeps its deltas.
        rw [orbitScaleAt_of_slashed slashed, orbitScaleAt_of_slashed slashed,
          orbitScaleAt_of_slashed slashed] at bound
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        omega
      rw [orbitScaleAt_of_mem read nodup orbit slashed,
        orbitScaleAt_of_mem read nodup orbit slashed,
        orbitScaleAt_of_mem read nodup orbit slashed, hcount, hsize] at bound
      -- Each scaled entry is the entry plus its uplift.
      have s1 := mul_div_le_add_uplift (source.penalties.getD j 0).toNat C K
      have t1 := mul_div_le_add_uplift (target.penalties.getD j 0).toNat C K
      have h1 := mul_div_le_add_uplift (head.penalties.getD j 0).toNat C K
      have one := Nat.div_add_div_le_add_div (x := (source.penalties.getD j 0).toNat * (C - K))
        (y := (target.penalties.getD j 0).toNat * (C - K)) (z := K)
      have two := Nat.div_add_div_le_add_div
        (x := (source.penalties.getD j 0).toNat * (C - K) +
          (target.penalties.getD j 0).toNat * (C - K))
        (y := (head.penalties.getD j 0).toNat * (C - K)) (z := K)
      have uplift : ((source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
          (head.penalties.getD j 0).toNat) * (C - K) / K ≤ F j * (C - K) / K :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ flagF)
      simp only [orbit, ↓reduceIte]
      rw [Nat.add_mul, Nat.add_mul] at uplift
      omega
    · -- Off the orbit nothing is scaled.
      have absent : ∀ index ∈ set.orbit.data, index.toNat ≠ j := fun index listed same =>
        orbit (List.mem_map.mpr ⟨index, Array.mem_toList_iff.mpr listed, same⟩)
      rw [orbitScaleAt_of_not_mem read absent, orbitScaleAt_of_not_mem read absent,
        orbitScaleAt_of_not_mem read absent] at bound
      simp only [orbit, ↓reduceIte, Nat.add_zero]
      omega
  -- The three parts sum separately.
  have flagSum := flagPart_le S weight increment factor root weights denominator
  have orbitPart : ∑ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) ≤
      (C - K) * (weights * factor * (∑ j ∈ S, orbitWeight j) / (denominator * root)) / K := by
    -- On the orbit `F j` is the flag part of `orbitWeight j`, and off it nothing is added.
    have pointwise : ∀ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) ≤
        (orbitWeight j / increment * (increment * factor / root) * weights / denominator) *
          (C - K) / K := by
      intro j _
      by_cases orbit : j ∈ O
      · simp [orbit, orbitWeight, F]
      · simp [orbit]
    refine (Finset.sum_le_sum pointwise).trans ((sum_div_le _ _ _).trans ?_)
    rw [← Finset.sum_mul, Nat.mul_comm (C - K)]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _
      (flagPart_le S orbitWeight increment factor root weights denominator))
  calc ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum
      ≤ ∑ j ∈ S, (F j + (inactivity.penalties.getD j 0).toNat +
          (if j ∈ O then F j * (C - K) / K else 0)) :=
        Finset.sum_le_sum point
    _ = ∑ j ∈ S, F j + ∑ j ∈ S, (inactivity.penalties.getD j 0).toNat +
          ∑ j ∈ S, (if j ∈ O then F j * (C - K) / K else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add flagSum (Nat.le_refl _)) orbitPart

/-- From PQ, `passPenalties_le_pq_entries_of_altair` with Altair read from PQ. -/
theorem passPenalties_le_pq_entries (pq : .pq ≤ fork)
    -- Each registry position fits a 64-bit index, and the attesting sets are well formed.
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset fork}
    -- The replay of the rewards, from the state and no events, ends at `rewarded`.
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    -- The base reward total of the state is `total`.
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    -- Each position of `S` is in the registry.
    (inside : ∀ j ∈ S, j < state.validators.data.size) {deltas : RewardsAndPenalties}
    -- The deltas of the inactivity penalties are `deltas`.
    (inactive : getInactivityPenaltyDeltas config state = .ok deltas) :
    -- The penalties of the positions in `S` are at most a sum of three parts.
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      -- The first part is the flag penalties on the eligible weight of `S`.
      ((participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
          (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) +
        -- The second part is the inactivity penalties of `S`.
        ∑ j ∈ S, (deltas.penalties.getD j 0).toNat +
        -- The third part is the uplift of the flag penalties of the orbit members in `S`.
        (set.orbitCandidateCount.toNat - set.orbit.data.size) *
          (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
              (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
            preset.BASE_REWARD_FACTOR.toNat *
            (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
              eligibleWeight state j else 0) /
            (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size :=
  passPenalties_le_pq_entries_of_altair (Nat.le_trans (by decide) pq) pq indexable wellFormed read
    replayed active S inside inactive

/-- From PQ, the penalty debits of one rewards pass over a set `S` of keys, with the orbit's uplift:

`passPenalties_le_pq_of_altair` with Altair read from PQ. -/
theorem passPenalties_le_pq (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset fork}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    (inside : ∀ j ∈ S, j < state.validators.data.size) {maxScore : Nat}
    (capped : ∀ j ∈ S, ∀ score : UInt64,
      (state.inactivityScores (Nat.le_trans (by decide) pq)).data[j]? = some score →
        score.toNat ≤ maxScore) :
    ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum ≤
      ((participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * (∑ j ∈ S, eligibleWeight state j) /
          (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) +
        (∑ j ∈ S, eligibleWeight state j) * maxScore /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) +
        (set.orbitCandidateCount.toNat - set.orbit.data.size) *
          (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
              (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
            preset.BASE_REWARD_FACTOR.toNat *
            (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
              eligibleWeight state j else 0) /
            (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size :=
  passPenalties_le_pq_of_altair (Nat.le_trans (by decide) pq) pq indexable wellFormed read
    replayed active S inside capped

/-- From PQ, the credits of the rewards pass with the orbit's uplift (the count-form route).

`r` bounds only the raw rewards of the previous orbit's members, the entries the pass scales.

```text
credits * (F / INC * 64) <= 56 * perInc * (P / INC)^2
                            + (F / INC * 64) * (C - K) * (r_0 + r_1 + r_2)
```
-/
theorem replayRewards_credits_le_pq (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {events : List (BalanceEvent preset)}
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events))
    (active : getTotalActiveBalance state = .ok total) {perIncrement : Gwei}
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    {flagTotal : Gwei} (flagged : flagRewardBalance state = .ok flagTotal) (P : Nat)
    (participating : ∀ flag participating (balance : Gwei),
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq) flag
          (getPreviousEpoch state) = .ok participating →
      getTotalBalance state participating = .ok balance → balance.toNat ≤ P)
    {r : Fin PARTICIPATION_FLAG_WEIGHTS.length → Nat}
    -- Each raw reward of a flag to a member of the previous orbit is at most `r` of that flag.
    (bounded : ∀ flag (d : RewardsAndPenalties),
      getFlagIndexDeltas config state (Nat.le_trans (by decide) pq) flag = .ok d →
      ∀ i ∈ set.orbit.data, (d.rewards.getD i.toNat 0).toNat ≤ r flag) :
    (events.map (·.creditLimit)).sum *
        (flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
      56 * perIncrement.toNat * (P / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
        flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 *
          ((set.orbitCandidateCount.toNat - set.orbit.data.size) *
            (r ⟨0, by decide⟩ + r ⟨1, by decide⟩ + r ⟨2, by decide⟩)) :=
  replayRewards_credits_le_pq_of_altair (Nat.le_trans (by decide) pq) pq indexable wellFormed
    read replayed active per flagged P participating bounded

/-- `replayRewards_credits_le_pq` with `r` bounding the raw rewards of the whole registry. -/
theorem replayRewards_credits_le_pq_of_registry (pq : .pq ≤ fork)
    -- Each registry position fits a 64-bit index, and the attesting sets are well formed.
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {events : List (BalanceEvent preset)}
    -- The replay of the rewards, from the state and no events, ends at `after` with `events`.
    (replayed : replayRewards (config := config) (state, []) = .ok (after, events))
    -- The total active balance of the state is `total`.
    (active : getTotalActiveBalance state = .ok total) {perIncrement : Gwei}
    -- The base reward per increment at that total is `perIncrement`.
    (per : getBaseRewardPerIncrement preset total = .ok perIncrement)
    -- The balance that divides a flag reward is `flagTotal`.
    {flagTotal : Gwei} (flagged : flagRewardBalance state = .ok flagTotal) (P : Nat)
    -- For each flag, the unslashed keys that set it in the previous epoch hold at most `P`.
    (participating : ∀ flag participating (balance : Gwei),
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq) flag
          (getPreviousEpoch state) = .ok participating →
      getTotalBalance state participating = .ok balance → balance.toNat ≤ P)
    {r : Fin PARTICIPATION_FLAG_WEIGHTS.length → Nat}
    -- Each raw reward of a flag is at most `r` of that flag.
    (bounded : ∀ flag (d : RewardsAndPenalties),
      getFlagIndexDeltas config state (Nat.le_trans (by decide) pq) flag = .ok d →
      ∀ j < state.validators.data.size, (d.rewards.getD j 0).toNat ≤ r flag) :
    -- The credits, counted `64` times for each increment of `flagTotal`, have a bound in two parts.
    (events.map (·.creditLimit)).sum *
        (flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64) ≤
      -- The first part is the rewards of the flags on the balance `P`.
      56 * perIncrement.toNat * (P / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
        -- The second part is the uplift of the orbit, with `r` for each flag.
        flagTotal.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * 64 *
          ((set.orbitCandidateCount.toNat - set.orbit.data.size) *
            (r ⟨0, by decide⟩ + r ⟨1, by decide⟩ + r ⟨2, by decide⟩)) :=
  -- Each member of the orbit is a position of the registry.
  replayRewards_credits_le_pq pq indexable wellFormed read replayed active per flagged P
    participating
    fun flag d computed i member =>
      bounded flag d computed i.toNat ((wellFormed.orbit pq read).2 i member)

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
