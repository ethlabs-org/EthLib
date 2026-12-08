module

public import EthLib.Consensus.Proofs.Transition.InactivityLeakTrace
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.Totality.EpochBeforeAltair

/-!
# Proofs: one epoch of a leak lowers no balance of a voter

In a leak the voters keep their stake, so their share can grow to two thirds of the active stake.

From Altair, one epoch of a leak lowers no balance of an unslashed voter.

That voter must be the source of no pending consolidation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The balance at a position does not fall from one state to another.

A position with no balance in the first state counts as not lowered. -/
def BalanceNotLowered (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ earlier, state.balances.data[index]? = some earlier →
    ∃ later, after.balances.data[index]? = some later ∧ earlier ≤ later

/-- A state lowers no balance under itself. -/
theorem BalanceNotLowered.refl (index : Nat) (state : BeaconState preset fork) :
    BalanceNotLowered index state state :=
  fun earlier found => ⟨earlier, found, UInt64.le_refl _⟩

/-- Two steps that lower no balance at a position lower none there. -/
theorem BalanceNotLowered.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : BalanceNotLowered index first second) (two : BalanceNotLowered index second third) :
    BalanceNotLowered index first third := by
  intro earlier found
  obtain ⟨middle, atMiddle, low⟩ := one earlier found
  obtain ⟨later, atThird, lower⟩ := two middle atMiddle
  exact ⟨later, atThird, UInt64.le_trans low lower⟩

/-- A step that keeps the balances lowers none. -/
theorem BalanceNotLowered.of_balances (same : after.balances = state.balances) (index : Nat) :
    BalanceNotLowered index state after := by
  intro earlier found
  exact ⟨earlier, by rw [same]; exact found, UInt64.le_refl _⟩

/-- An active, unslashed validator with a flag of a recent epoch participates with it there.

The epoch is the current one when asked, and the previous one otherwise.

This holds when the read of the participants succeeds.

The previous epoch must not be the current one. -/
theorem mem_getUnslashedParticipatingIndices_of_recent_flag {altair : .altair ≤ fork}
    {flagIndex : UInt64} {result : List ValidatorIndex} (current : Bool)
    (computed : getUnslashedParticipatingIndices state altair flagIndex
      (if current then getCurrentEpoch state else getPreviousEpoch state) = .ok result)
    (differ : getPreviousEpoch state ≠ getCurrentEpoch state) {index : ValidatorIndex}
    (active : index ∈ getActiveValidatorIndices state
      (if current then getCurrentEpoch state else getPreviousEpoch state))
    {validator : Validator} (found : getValidator state index = .ok validator)
    (unslashed : validator.slashed = false) {flags : ParticipationFlags}
    (flagged : (if current then state.currentEpochParticipation altair
      else state.previousEpochParticipation altair).data[index.toNat]? = some flags)
    (set : hasFlag flags flagIndex = true) :
    index ∈ result := by
  have recent : (if current then getCurrentEpoch state else getPreviousEpoch state) =
      getPreviousEpoch state ∨
      (if current then getCurrentEpoch state else getPreviousEpoch state) =
        getCurrentEpoch state := by
    cases current <;> simp
  have participation : (if (if current then getCurrentEpoch state else getPreviousEpoch state) =
      getCurrentEpoch state then (state.currentEpochParticipation altair).data
      else (state.previousEpochParticipation altair).data)[index.toNat]? = some flags := by
    cases current <;> simpa [differ] using flagged
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  rw [ite_eq_left recent] at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨activeIndices, checked, read, readOk, rfl⟩ := computed
  have member : index ∈ activeIndices := (getActiveValidatorIndicesChecked_ok checked).symm ▸ active
  obtain ⟨entry, listed, step⟩ := exists_mem_of_mapM_ok readOk member
  rw [participation] at step
  simp only [found, bind, Except.bind, Except.ok.injEq] at step
  subst step
  simp only [List.mem_map, List.mem_filter]
  exact ⟨_, ⟨listed, by simp [set, unslashed]⟩, rfl⟩

/-- A validator with a flag of the previous epoch participates with it there.

This holds when the read of the participants succeeds.

The previous epoch must not be the current one.

The validator attests by the test of the fork, unslashed, at a position below `2^64`. -/
theorem mem_getUnslashedParticipatingIndices_of_flag {altair : .altair ≤ fork}
    {flagIndex : UInt64} {result : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok result)
    (differ : getPreviousEpoch state ≠ getCurrentEpoch state) {index : Nat} (small : index < 2 ^ 64)
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    (attesting : isAttestingAtFork state index.toUInt64 validator (getPreviousEpoch state) = true)
    (unslashed : validator.slashed = false) {flags : ParticipationFlags}
    (flagged : (state.previousEpochParticipation altair).data[index]? = some flags)
    (set : hasFlag flags flagIndex = true) :
    index.toUInt64 ∈ result := by
  have fits : index.toUInt64.toNat = index := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  refine mem_getUnslashedParticipatingIndices_of_recent_flag false computed differ
    (mem_getActiveValidatorIndices_of_attesting (by rw [fits]; exact found) attesting)
    (getValidator_eq_ok_iff.mpr (by rw [fits]; exact found)) unslashed ?_ set
  rw [fits]
  exact flagged

/-- From Altair, a pending deposit keeps each validator and the consolidations.

It lowers no balance at a position that holds a validator. -/
theorem applyPendingDeposit_balanceNotLowered {deposit : PendingDeposit} (altair : .altair ≤ fork)
    (computed : applyPendingDeposit config checks state deposit = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ValidatorsKept state after ∧ BalanceNotLowered index state after ∧
      after.pendingConsolidations = state.pendingConsolidations := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨position, raised⟩ | ⟨-, added⟩
  · exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl index _, rfl⟩
  · refine ⟨ValidatorsKept.of_eq (increaseBalance_validators raised), fun earlier found => ?_, ?_⟩
    · obtain ⟨later, atLater, grown⟩ := balance_increaseBalance raised found
      refine ⟨later, atLater, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [grown]
      exact Nat.le_add_right _ _
    · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      rfl
  · obtain ⟨kept, balance, consolidations, -⟩ := addValidatorToRegistry_kept altair added inside
    exact ⟨kept, fun earlier found => ⟨earlier, by rw [balance]; exact found, UInt64.le_refl _⟩,
      consolidations⟩

private def PendingDepositVoterKept (index : Nat) (s t : BeaconState preset fork) : Prop :=
  index < s.validators.data.size → ValidatorsKept s t ∧ BalanceNotLowered index s t ∧
    t.pendingConsolidations = s.pendingConsolidations

private theorem PendingDepositVoterKept.refl (s : BeaconState preset fork) (index : Nat) :
    PendingDepositVoterKept index s s :=
  fun _ => ⟨ValidatorsKept.refl s, BalanceNotLowered.refl index s, rfl⟩

private theorem PendingDepositVoterKept.trans {s m t : BeaconState preset fork} {index : Nat}
    (one : PendingDepositVoterKept index s m) (two : PendingDepositVoterKept index m t) :
    PendingDepositVoterKept index s t := by
  intro inside
  obtain ⟨first, raised, same⟩ := one inside
  -- The position still holds a validator before the second step.
  obtain ⟨_, atMiddle, -⟩ := first index _ (Array.getElem?_eq_getElem inside)
  obtain ⟨second, raised', same'⟩ := two (Array.getElem?_eq_some_iff.mp atMiddle).1
  exact ⟨first.trans second, raised.trans raised', same'.trans same⟩

/-- A step keeps each validator and the consolidations, and lowers no balance at a position. -/
private def VoterFrame (index : Nat) (s t : BeaconState preset fork) : Prop :=
  ValidatorsKept s t ∧ BalanceNotLowered index s t ∧
    t.pendingConsolidations = s.pendingConsolidations

private theorem VoterFrame.of_eq {s t : BeaconState preset fork} (index : Nat)
    (validators : t.validators = s.validators) (balances : t.balances = s.balances)
    (consolidations : t.pendingConsolidations = s.pendingConsolidations) :
    VoterFrame index s t :=
  ⟨.of_eq validators, .of_balances balances index, consolidations⟩

private theorem VoterFrame.trans {s m t : BeaconState preset fork} {index : Nat}
    (one : VoterFrame index s m) (two : VoterFrame index m t) : VoterFrame index s t :=
  ⟨one.1.trans two.1, one.2.1.trans two.2.1, two.2.2.trans one.2.2⟩

/-- A write of a validator with the same key, effective balance, credentials and flag is a frame. -/
private theorem voterFrame_setValidator {s t : BeaconState preset fork} {at' : ValidatorIndex}
    {old validator : Validator} (found : getValidator s at' = .ok old)
    (set : s.setValidator at' validator = .ok t) (same : ValidatorSame old validator)
    (index : Nat) : VoterFrame index s t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  refine ⟨fun i earlier atI => ?_, .of_balances rfl index, rfl⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  by_cases here : at'.toNat = i
  · subst here
    rw [read, Option.some.injEq] at atI
    subst atI
    exact ⟨validator, by simp, same⟩
  · simp only [here, ↓reduceIte]
    exact ⟨earlier, atI, rfl, rfl, rfl, rfl⟩

/-- A balance increase is a frame. -/
private theorem voterFrame_increaseBalance {s t : BeaconState preset fork} {at' : ValidatorIndex}
    {amount : Gwei} (raised : increaseBalance s at' amount = .ok t) (index : Nat) :
    VoterFrame index s t := by
  refine ⟨.of_eq (increaseBalance_validators raised), fun earlier found => ?_, ?_⟩
  · obtain ⟨later, atLater, grown⟩ := balance_increaseBalance raised found
    refine ⟨later, atLater, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [grown]
    exact Nat.le_add_right _ _
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    rfl

/-- From PQ, a move to the attesting set books churn, adds a record, and may set an activation.
-/
private theorem voterFrame_moveToAttestingSet {pq : .pq ≤ fork} {at' : ValidatorIndex}
    {amount epoch : Gwei}
    (run : moveToAttestingSet config state pq at' amount = .ok (after, epoch))
    (index : Nat) : VoterFrame index state after := by
  unfold moveToAttestingSet at run
  obtain ⟨⟨booked, _⟩, churned, run⟩ := bind_ok_iff.mp run
  -- The churn writes only its own fields, and the record only the attester records.
  have first : VoterFrame index state booked := by
    obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
    exact VoterFrame.of_eq index rfl rfl rfl
  refine first.trans ?_
  dsimp only at run
  obtain ⟨old, found, run⟩ := bind_ok_iff.mp run
  split at run
  · obtain ⟨_, set, written⟩ := bind_ok_iff.mp run
    cases written
    exact (VoterFrame.of_eq index rfl rfl rfl).trans
      (voterFrame_setValidator found set ⟨rfl, rfl, rfl, rfl⟩ index)
  · cases run
    exact VoterFrame.of_eq index rfl rfl rfl

/-- From PQ, a replacement moves one validator in and dates the leaving record. -/
private theorem voterFrame_replaceAttestingValidator {pq : .pq ≤ fork}
    {replaced at' : ValidatorIndex} {amount : Gwei}
    (run : replaceAttestingValidator config state pq replaced at' amount = .ok after)
    (index : Nat) : VoterFrame index state after := by
  unfold replaceAttestingValidator at run
  obtain ⟨⟨moved, _⟩, movedOk, run⟩ := bind_ok_iff.mp run
  refine (voterFrame_moveToAttestingSet movedOk index).trans ?_
  dsimp only at run
  repeat' split at run
  all_goals first
    | cases run; done
    | (simp only [pure, Except.pure, Except.ok.injEq] at run
       subst run
       exact VoterFrame.of_eq index rfl rfl rfl)

/-- From PQ, the replacement of the smallest attesting validator writes as a replacement does. -/
private theorem voterFrame_replaceSmallestAttestingValidator {pq : .pq ≤ fork}
    {at' : ValidatorIndex} {amount : Gwei} {won : Bool}
    (run : replaceSmallestAttestingValidator config state pq at' amount =
      .ok (after, won)) (index : Nat) : VoterFrame index state after := by
  unfold replaceSmallestAttestingValidator at run
  obtain ⟨_, -, run⟩ := bind_ok_iff.mp run
  split at run
  · cases run; exact VoterFrame.of_eq index rfl rfl rfl
  obtain ⟨_, -, run⟩ := bind_ok_iff.mp run
  -- Each way out but the replacement returns the state unchanged.
  repeat' split at run
  all_goals first
    | (cases run; exact VoterFrame.of_eq index rfl rfl rfl)
    | (obtain ⟨_, replaced, written⟩ := bind_ok_iff.mp run
       cases written
       exact voterFrame_replaceAttestingValidator replaced index)

/-- From PQ, a pending deposit keeps each validator and the consolidations.

It lowers no balance at a position that holds a validator. -/
private theorem applyPendingDepositPq_voterKept {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) (index : Nat) :
    PendingDepositVoterKept index state after := by
  intro inside
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · -- A deposit to a known key credits its balance, and may then replace the smallest validator.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    unfold applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    refine (voterFrame_increaseBalance credit index).trans ?_
    simp only [pure, Except.pure] at rest
    split at rest
    · obtain ⟨_, -, ⟨_, _⟩, replace, rest⟩ := bind_ok_iff.mp rest |>.imp fun _ h =>
        h.imp_right bind_ok_iff.mp
      cases rest
      exact voterFrame_replaceSmallestAttestingValidator replace index
    · cases rest
      exact VoterFrame.of_eq index rfl rfl rfl
  · -- A deposit to a new key adds a validator after the others, then admits or exits it.
    obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
    cases creates
    · cases rest
      exact VoterFrame.of_eq index rfl rfl rfl
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨fresh, -, added, add, v, found, branch⟩ := rest
    obtain ⟨kept, balance, consolidations, -⟩ :=
      addValidatorToRegistry_kept (Nat.le_trans (by decide) pq) add inside
    have first : VoterFrame index state added :=
      ⟨kept, fun earlier read => ⟨earlier, by rw [balance]; exact read, UInt64.le_refl _⟩,
        consolidations⟩
    refine first.trans ?_
    have fastExit {t} (exit : (do
        let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch state)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator fresh
          { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t) :
        VoterFrame index added t := by
      simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at exit
      obtain ⟨_, -, set⟩ := exit
      exact voterFrame_setValidator found set ⟨rfl, rfl, rfl, rfl⟩ index
    split at branch
    · -- The registration of the new key writes neither the registry nor the balances.
      cases branch
      exact VoterFrame.of_eq index rfl rfl rfl
    · exact fastExit branch

/-- A pass over pending deposits keeps each validator and the consolidations.

It lowers no balance at a position that holds a validator. -/
theorem passPendingDeposits_balanceNotLowered {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} (altair : .altair ≤ fork) {index : Nat} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      index < state.validators.data.size →
      ValidatorsKept state pass.1.state ∧ BalanceNotLowered index state pass.1.state ∧
        pass.1.state.pendingConsolidations = state.pendingConsolidations := fun computed =>
  passPendingDeposits_of (PendingDepositVoterKept index) (fun s => .refl s index)
    (fun one two => .trans one two) (fun credited =>
      applyPendingDeposit_balanceNotLowered altair credited) computed

/-- From Electra, the pending deposits keep each validator and the consolidations.

They lower no balance at a position that holds a validator. -/
theorem processPendingDeposits_balanceNotLowered {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ValidatorsKept state after ∧ BalanceNotLowered index state after ∧
      after.pendingConsolidations = state.pendingConsolidations := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  exact (processPendingDeposits_of (PendingDepositVoterKept index) (fun s => .refl s index)
    (fun one two => .trans one two) (fun credited =>
      applyPendingDeposit_balanceNotLowered altair credited)
    (fun s _ _ _ => ⟨ValidatorsKept.refl s, BalanceNotLowered.refl index s, rfl⟩) computed) inside

/-- From Electra, the pending deposits with the rules of the fork keep each validator.

They also keep the consolidations.

They lower no balance at a position that holds a validator. -/
theorem processPendingDepositsAtFork_balanceNotLowered {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ValidatorsKept state after ∧ BalanceNotLowered index state after ∧
      after.pendingConsolidations = state.pendingConsolidations := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · -- From PQ each deposit follows the PQ admission rules.
    exact (processPendingDeposits_of (PendingDepositVoterKept index) (fun s => .refl s index)
      (fun one two => .trans one two)
      (fun credited => applyPendingDepositPq_voterKept credited index)
      (fun s _ _ _ => ⟨ValidatorsKept.refl s, BalanceNotLowered.refl index s, rfl⟩) computed) inside
  · exact processPendingDeposits_balanceNotLowered computed inside

/-- From PQ, raising a frozen effective balance writes no balance and no withdrawable epoch. -/
private theorem increaseFrozenEffectiveBalance_kept {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {at' : ValidatorIndex} {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance s pq at' amount = .ok t) :
    t.balances = s.balances ∧ ∀ (j : Nat) (w : Validator), t.validators.data[j]? = some w →
      ∃ v : Validator, s.validators.data[j]? = some v ∧
        w.withdrawableEpoch = v.withdrawableEpoch := by
  have same : ∀ (j : Nat) (w : Validator), s.validators.data[j]? = some w →
      ∃ v : Validator, s.validators.data[j]? = some v ∧ w.withdrawableEpoch = v.withdrawableEpoch :=
    fun _ w found => ⟨w, found, rfl⟩
  unfold increaseFrozenEffectiveBalance at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  dsimp only at computed
  split at computed
  · cases computed; exact ⟨rfl, same⟩
  split at computed
  · cases computed; exact ⟨rfl, same⟩
  obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  refine ⟨rfl, fun j w atJ => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at atJ
  split at atJ
  · rename_i here
    subst here
    exact ⟨v, read, by rw [← Option.some.inj atJ]⟩
  · exact ⟨w, atJ, rfl⟩

/-- A pass over pending consolidations lowers no balance of a validator that cannot yet leave.

Each consolidation from that validator finds it not yet withdrawable, so the pass stops there. -/
theorem passPendingConsolidations_balanceNotLowered_of_waiting {nextEpoch : Epoch} {index : Nat} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      (∀ c ∈ consolidations, c.sourceIndex.toNat = index → ∀ w,
        state.validators.data[index]? = some w → nextEpoch < w.withdrawableEpoch) →
      BalanceNotLowered index state result.1
  | [], _, _, computed, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact BalanceNotLowered.refl index _
  | consolidation :: rest, state, result, computed, apart => by
    have others : ∀ c ∈ rest, c.sourceIndex.toNat = index → ∀ w,
        state.validators.data[index]? = some w → nextEpoch < w.withdrawableEpoch :=
      fun c member => apart c (List.mem_cons_of_mem _ member)
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source sourceOk
    have sourceRead := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp sourceOk)
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      exact (passPendingConsolidations_balanceNotLowered_of_waiting recur others :)
    split at computed
    · cases computed
      exact BalanceNotLowered.refl index _
    rename_i notWithdrawable
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    have lowerOk := liftAccessor_ok.mp loweredOk
    have raiseOk := liftAccessor_ok.mp raisedOk
    -- The source is not the validator, which is not yet withdrawable.
    have other : consolidation.sourceIndex.toNat ≠ index := by
      intro same
      rw [same] at sourceRead
      exact notWithdrawable (apart consolidation List.mem_cons_self same source sourceRead)
    have step : BalanceNotLowered index state raised := by
      intro earlier found
      obtain ⟨kept, keptAt, keptEq⟩ := balance_decreaseBalance lowerOk found
      rw [ite_eq_right_iff.mpr (fun h => absurd h other)] at keptEq
      obtain ⟨grown, grownAt, grownEq⟩ := balance_increaseBalance raiseOk keptAt
      refine ⟨grown, grownAt, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [grownEq, keptEq]
      exact Nat.le_add_right _ _
    have validators : raised.validators = state.validators :=
      (increaseBalance_validators raiseOk).trans (decreaseBalance_validators lowerOk)
    -- From PQ the target may also gain effective balance, which writes no balance.
    have tail (frozen : BeaconState preset fork) (balances : frozen.balances = raised.balances)
        (withdrawable : ∀ w : Validator, frozen.validators.data[index]? = some w →
          ∃ v, raised.validators.data[index]? = some v ∧
            w.withdrawableEpoch = v.withdrawableEpoch)
        {r} (recur : passPendingConsolidations nextEpoch frozen rest = .ok r) :
        BalanceNotLowered index state r.1 :=
      (step.trans (.of_balances balances index)).trans
        (passPendingConsolidations_balanceNotLowered_of_waiting recur
          fun c member same w read => by
            obtain ⟨v, readRaised, epochEq⟩ := withdrawable w read
            rw [epochEq]
            exact others c member same v (by rw [← validators]; exact readRaised) :)
    split at computed
    · split at computed
      · cases computed
      rename_i frozen frozenOk
      split at computed
      · cases computed
      rename_i recur
      cases computed
      obtain ⟨balances, kept⟩ := increaseFrozenEffectiveBalance_kept (liftAccessor_ok.mp frozenOk)
      exact (tail frozen balances (kept index) recur :)
    · repeat' split at computed
      all_goals first
        | (cases computed; done)
        | (rename_i recur
           cases computed
           exact (tail raised rfl (fun w read => ⟨w, read, rfl⟩) recur :))

/-- A pass over pending consolidations lowers no balance of a validator that is no source. -/
theorem passPendingConsolidations_balanceNotLowered {nextEpoch : Epoch} {index : Nat} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      (∀ consolidation ∈ consolidations, consolidation.sourceIndex.toNat ≠ index) →
      BalanceNotLowered index state result.1 :=
  fun computed unsourced => passPendingConsolidations_balanceNotLowered_of_waiting computed
    fun c member same => absurd same (unsourced c member)

/-- From Electra, the pending consolidations lower no balance of a validator that is no source.

The consolidations are those of the queue before the step. -/
theorem processPendingConsolidations_balanceNotLowered {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : Nat}
    (unsourced : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat ≠ index) :
    BalanceNotLowered index state after := by
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass computed
  intro earlier found
  obtain ⟨later, atLater, low⟩ := passPendingConsolidations_balanceNotLowered passed
    (fun c member => unsourced c (by simpa using member)) earlier found
  exact ⟨later, by rw [balances]; exact atLater, low⟩

/-- At one position, every field but the effective balance stays.

The effective balance rises by at most what the balance gains.

It falls below neither its old value nor the largest effective balance, whichever is less. -/
private def RaiseFunded (index : Nat) (s t : BeaconState preset fork) : Prop :=
  ∀ old balance, s.validators.data[index]? = some old → s.balances.data[index]? = some balance →
    ∃ new balance', t.validators.data[index]? = some new ∧
      t.balances.data[index]? = some balance' ∧ withoutEffective new = withoutEffective old ∧
      min old.effectiveBalance.toNat (withdrawalMaxEffectiveBalance preset fork old).toNat ≤
        new.effectiveBalance.toNat ∧
      new.effectiveBalance.toNat + balance.toNat ≤ old.effectiveBalance.toNat + balance'.toNat

private theorem RaiseFunded.refl (index : Nat) (s : BeaconState preset fork) :
    RaiseFunded index s s :=
  fun old balance found held =>
    ⟨old, balance, found, held, rfl, Nat.min_le_left _ _, Nat.le_refl _⟩

private theorem RaiseFunded.trans {index : Nat} {s m t : BeaconState preset fork}
    (one : RaiseFunded index s m) (two : RaiseFunded index m t) : RaiseFunded index s t := by
  intro old balance found held
  obtain ⟨mid, midBalance, atMid, heldMid, sameMid, lowMid, fundMid⟩ := one old balance found held
  obtain ⟨new, newBalance, atNew, heldNew, sameNew, lowNew, fundNew⟩ :=
    two mid midBalance atMid heldMid
  -- The largest effective balance reads the credentials, which stay.
  have credentials : mid.withdrawalCredentials = old.withdrawalCredentials :=
    (congrArg Validator.withdrawalCredentials sameMid :)
  rw [withdrawalMaxEffectiveBalance_of_credentials (preset := preset) (fork := fork) credentials]
    at lowNew
  exact ⟨new, newBalance, atNew, heldNew, sameNew.trans sameMid, by omega, by omega⟩

/-- From PQ a frozen raise keeps the balances.

At each position it keeps every field but the effective balance.

The effective balance rises by at most the amount at the target.

It falls below neither its old value nor the largest effective balance, whichever is less. -/
private theorem increaseFrozenEffectiveBalance_raise {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {target : ValidatorIndex} {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance s pq target amount = .ok t) (j : Nat)
    {old : Validator} (found : s.validators.data[j]? = some old) :
    t.balances = s.balances ∧ ∃ new, t.validators.data[j]? = some new ∧
      withoutEffective new = withoutEffective old ∧
      min old.effectiveBalance.toNat (withdrawalMaxEffectiveBalance preset fork old).toNat ≤
        new.effectiveBalance.toNat ∧
      new.effectiveBalance.toNat ≤
        old.effectiveBalance.toNat + if target.toNat = j then amount.toNat else 0 := by
  have same : ∃ new, s.validators.data[j]? = some new ∧
      withoutEffective new = withoutEffective old ∧
      min old.effectiveBalance.toNat (withdrawalMaxEffectiveBalance preset fork old).toNat ≤
        new.effectiveBalance.toNat ∧
      new.effectiveBalance.toNat ≤
        old.effectiveBalance.toNat + if target.toNat = j then amount.toNat else 0 :=
    ⟨old, found, rfl, Nat.min_le_left _ _, Nat.le_add_right _ _⟩
  unfold increaseFrozenEffectiveBalance at computed
  obtain ⟨x, read, rest⟩ := bind_ok_iff.mp computed
  split at rest
  · cases rest; exact ⟨rfl, same⟩
  split at rest
  · cases rest; exact ⟨rfl, same⟩
  obtain ⟨sum, summed, set⟩ := bind_ok_iff.mp rest
  simp only [liftArith, mapError_ok_iff] at summed
  have sumNat := (Base.Uint64.addChecked_ok_iff.mp summed).2
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨rfl, ?_⟩
  by_cases here : target.toNat = j
  · subst j
    have readAt := getValidator_eq_ok_iff.mp read
    rw [found, Option.some.injEq] at readAt
    subst x
    have modLe := Nat.mod_le amount.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have subNat : (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat =
        sum.toNat - amount.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      rw [UInt64.toNat_sub_of_le, UInt64.toNat_mod]
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
      omega
    -- From PQ the largest effective balance is the one of the credentials.
    have largest : withdrawalMaxEffectiveBalance preset fork old =
        getMaxEffectiveBalance preset old := by
      unfold withdrawalMaxEffectiveBalance
      simp only [show Base.Fork.pectra ≤ fork from Nat.le_trans (by decide) pq, ↓reduceIte]
    let raised := min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (getMaxEffectiveBalance preset old)
    refine ⟨{ old with effectiveBalance := raised },
      by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, raised],
      rfl, ?_, ?_⟩
    · simp only [raised, UInt64.toNat_min, subNat, largest]
      omega
    · simp only [raised, UInt64.toNat_min, subNat, ite_true]
      omega
  · exact ⟨old, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      here, found], rfl, Nat.min_le_left _ _, Nat.le_add_right _ _⟩

/-- A move from a source other than the validator funds its raise.

From PQ the move includes the frozen raise of the target. -/
private theorem raiseFunded_move {index : Nat} {s lowered raised t : BeaconState preset fork}
    {source target : ValidatorIndex} {taken amount : Gwei} (other : source.toNat ≠ index)
    (lowerOk : decreaseBalance s source taken = .ok lowered)
    (raiseOk : increaseBalance lowered target amount = .ok raised)
    (raise : t = raised ∨
      ∃ pq : .pq ≤ fork, increaseFrozenEffectiveBalance raised pq target amount = .ok t) :
    RaiseFunded index s t := by
  intro old balance found held
  have validators : raised.validators = s.validators :=
    (increaseBalance_validators raiseOk).trans (decreaseBalance_validators lowerOk)
  obtain ⟨kept, keptAt, keptEq⟩ := balance_decreaseBalance lowerOk held
  simp only [other, ↓reduceIte] at keptEq
  obtain ⟨grown, grownAt, grownEq⟩ := balance_increaseBalance raiseOk keptAt
  have foundRaised : raised.validators.data[index]? = some old := by rw [validators]; exact found
  rcases raise with rfl | ⟨pq, frozenOk⟩
  · exact ⟨old, grown, foundRaised, grownAt, rfl, Nat.min_le_left _ _,
      by split at grownEq <;> omega⟩
  · obtain ⟨balances, new, atNew, sameNew, lowNew, highNew⟩ :=
      increaseFrozenEffectiveBalance_raise frozenOk index foundRaised
    refine ⟨new, grown, atNew, by rw [balances]; exact grownAt, sameNew, lowNew, ?_⟩
    by_cases here : target.toNat = index <;>
      simp only [here, ite_true, ite_false] at highNew grownEq <;> omega

/-- A pass over pending consolidations from other sources funds every raise of the validator. -/
private theorem passPendingConsolidations_raiseFunded {nextEpoch : Epoch} {index : Nat} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      (∀ c ∈ consolidations, c.sourceIndex.toNat ≠ index) →
      RaiseFunded index state result.1
  | [], _, _, computed, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .refl index _
  | consolidation :: rest, state, result, computed, unsourced => by
    have others : ∀ c ∈ rest, c.sourceIndex.toNat ≠ index :=
      fun c member => unsourced c (List.mem_cons_of_mem _ member)
    have other : consolidation.sourceIndex.toNat ≠ index :=
      unsourced consolidation List.mem_cons_self
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      exact (passPendingConsolidations_raiseFunded recur others :)
    split at computed
    · cases computed
      exact .refl index _
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    have lowerOk := liftAccessor_ok.mp loweredOk
    have raiseOk := liftAccessor_ok.mp raisedOk
    split at computed
    · split at computed
      · cases computed
      rename_i frozen frozenOk
      split at computed
      · cases computed
      rename_i recur
      cases computed
      exact ((raiseFunded_move other lowerOk raiseOk (.inr ⟨_, liftAccessor_ok.mp frozenOk⟩)).trans
        (passPendingConsolidations_raiseFunded recur others) :)
    · repeat' split at computed
      all_goals first
        | (cases computed; done)
        | (rename_i recur
           cases computed
           exact ((raiseFunded_move other lowerOk raiseOk (.inl rfl)).trans
             (passPendingConsolidations_raiseFunded recur others) :))

/-- From Electra, the pending consolidations from other sources fund every raise of the validator.
-/
private theorem processPendingConsolidations_raiseFunded {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : Nat}
    (unsourced : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat ≠ index) :
    RaiseFunded index state after := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i passed
  cases computed
  exact passPendingConsolidations_raiseFunded passed
    (fun c member => unsourced c (by simpa using member))

/-- One leak epoch of a voter, from Altair: its balance does not fall.

The voter is unslashed, votes when eligible, and is the source of no pending consolidation.

The epoch that advances finality is not covered. -/
theorem voterEpoch_processEpoch (altair : .altair ≤ fork)
    -- The epoch transition succeeds.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit.
    --
    -- The state before the epoch leaks.
    (within : state.RegistryWithinLimit) (leak : isInInactivityLeak state = .ok true)
    -- The epoch transition does not raise the finalized epoch.
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The validator is unslashed.
    (unslashed : validator.slashed = false)
    -- If it is eligible, its flags of the previous epoch have the timely source and target.
    (voted : eligibleAtPosition state validator index = true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- No pending consolidation has it as its source.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index) :
    ∃ balance settled before effective now,
      state.balances.data[index]? = some balance ∧
      -- After the epoch its balance is no lower.
      after.balances.data[index]? = some settled ∧ balance ≤ settled ∧
      -- From PQ a consolidation into it may change its effective balance before the update.
      --
      -- The rise is at most what the balance gains.
      --
      -- It falls below neither its old value nor its largest effective balance, whichever is less.
      min validator.effectiveBalance.toNat
          (withdrawalMaxEffectiveBalance preset fork validator).toNat ≤ before.toNat ∧
      before.toNat + balance.toNat ≤ validator.effectiveBalance.toNat + settled.toNat ∧
      (fork < .pq → before = validator.effectiveBalance) ∧
      -- Its new effective balance is the update of that one from the balance.
      --
      -- The cap is its largest effective balance, or from PQ that effective balance itself.
      (∃ cap, (cap = before ∨ cap = withdrawalMaxEffectiveBalance preset fork validator) ∧
        (fork < .pq → cap = withdrawalMaxEffectiveBalance preset fork validator) ∧
        updatedEffectiveBalance preset cap settled before = .ok effective) ∧
      after.validators.data[index]? = some now ∧ now.effectiveBalance = effective ∧
      -- It keeps its key and its withdrawal credentials.
      now.pubkey = validator.pubkey ∧
      now.withdrawalCredentials = validator.withdrawalCredentials := by
  have altairRun : processEpochAltair config checks state altair = .ok after := by
    rwa [← processEpoch_of_altair altair]
  rw [processEpochAltair_eq_run] at altairRun
  -- From Altair, an epoch lowers a balance in three ways.
  --
  -- - The rewards and penalties charge a validator that misses the timely source or target flag.
  -- - The slashings charge a slashed validator.
  -- - From Electra, a pending consolidation moves the balance of its source.
  obtain ⟨run⟩ := (EpochTrace.run_ok_iff.mp altairRun).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, reserved, reservedOk,
      registered, registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk,
      consolidated, consolidatedOk, paid, paidOk, settled, settledOk := between, updated, updatedOk,
      laterOk := trace, .. } => ?_
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    EpochStage.action_cases.mp justifiedOk
  have scoredEq := EpochStage.action_cases.mp scoredOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok rewarded :=
    EpochStage.action_cases.mp rewardedOk
  have registeredEq : processRegistryUpdates config reserved = .ok registered :=
    EpochStage.action_cases.mp registeredOk
  have slashedEq : processSlashings registered = .ok slashed :=
    EpochStage.action_cases.mp slashedOk
  have updatedEq : processEffectiveBalanceUpdates settled = .ok updated :=
    EpochStage.action_cases.mp updatedOk
  -- Justification keeps the balances, the registry, the consolidations and the flags.
  have justifiedSame : justified.balances = state.balances ∧
      justified.validators = state.validators ∧
      justified.pendingConsolidations = state.pendingConsolidations ∧
      justified.previousEpochParticipation = state.previousEpochParticipation := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩
  -- Finality does not advance, so the state after justification leaks.
  obtain ⟨justified', justifiedOk', advanced⟩ :=
    processEpoch_finalized_lt_or_isInInactivityLeak leak computed
  have sameJustified : justified' = justified :=
    Except.ok.inj (justifiedOk'.symm.trans justifiedEq)
  rw [sameJustified] at advanced
  have leaking : isInInactivityLeak justified = .ok true :=
    advanced.resolve_left fun lt => absurd stalled (UInt64.not_le.mpr lt)
  have previousEq : getPreviousEpoch justified = getPreviousEpoch state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [processJustificationAndFinalization_slot justifiedEq]
  have withinJustified : justified.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [justifiedSame.2.1]
    exact within
  have inside : index < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have insideJustified : index < justified.validators.data.size := by
    rw [justifiedSame.2.1]
    exact inside
  have foundJustified : justified.validators.data[index]? = some validator := by
    rw [justifiedSame.2.1]
    exact found
  have atJustified : justified.validators.data[index] = validator :=
    (Array.getElem?_eq_some_iff.mp foundJustified).2
  -- The scores and the rewards keep the registry and the consolidations.
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  have rewardedValidators : rewarded.validators = state.validators :=
    (congrArg BeaconState.validators rewardedFrame).trans
      ((congrArg BeaconState.validators scoredFrame).trans justifiedSame.2.1)
  have rewardedConsolidations : rewarded.pendingConsolidations = state.pendingConsolidations :=
    (congrArg BeaconState.pendingConsolidations rewardedFrame).trans
      ((congrArg BeaconState.pendingConsolidations scoredFrame).trans justifiedSame.2.2.1)
  -- The validator has a balance, since the rewards read one at each position.
  have later : getCurrentEpoch scored ≠ GENESIS_EPOCH := by
    have slot : scored.slot = justified.slot :=
      (congrArg BeaconState.slot scoredFrame).trans rfl
    unfold getCurrentEpoch
    rw [slot]
    exact getCurrentEpoch_ne_genesis_of_leak leaking
  obtain ⟨balance, atScored⟩ := balances_present_of_altair altair later rewardedEq index
    (by rw [congrArg BeaconState.validators scoredFrame]; exact insideJustified)
  have atBalance : state.balances.data[index]? = some balance := by
    rw [← justifiedSame.1, ← congrArg BeaconState.balances scoredFrame]
    exact atScored
  -- The rewards and penalties charge a validator that misses the timely source or target flag.
  --
  -- In a leak an unslashed validator with the timely source and target flags pays nothing.
  --
  -- So does one that is not eligible.
  obtain ⟨total, source, target, -, sourceOk, targetOk, facts⟩ :=
    processRewardsAndPenalties_of_leak altair withinJustified leaking scoredEq rewardedEq
  obtain ⟨isEligible, eligibleOk, notEligible, -⟩ := facts index insideJustified
  -- Justification writes only checkpoints, which eligibility does not read.
  have eligibleSame : eligibleAtPosition justified validator index =
      eligibleAtPosition state validator index := by
    rw [processJustificationAndFinalization_eq justifiedEq]
    rfl
  rw [atJustified, eligibleSame] at eligibleOk
  have rewardedBalance : rewarded.balances.data[index]? = justified.balances.data[index]? := by
    cases isEligible with
    | false => exact (notEligible rfl).1
    | true =>
      obtain ⟨flags, flagged, sourceSet, targetSet⟩ := voted eligibleOk
      have small : index < 2 ^ 64 := by
        have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
        unfold BeaconState.RegistryWithinLimit at within
        omega
      -- An eligible unslashed validator attests in the previous epoch.
      have attesting :
          isAttestingAtFork justified index.toUInt64 validator (getPreviousEpoch justified) =
            true := by
        have fits : index.toUInt64.toNat = index := by
          rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
        have eligibleEq := eligibleAtPosition_eq (state := justified) (index := index.toUInt64)
          (by rw [fits]; exact foundJustified)
        rw [fits, eligibleSame, eligibleOk, unslashed] at eligibleEq
        simpa using eligibleEq.symm
      have differ : getPreviousEpoch justified ≠ getCurrentEpoch justified := by
        have positive : (getCurrentEpoch justified).toNat ≠ 0 := fun zero =>
          getCurrentEpoch_ne_genesis_of_leak leaking
            (UInt64.toNat_inj.mp (by simpa [GENESIS_EPOCH] using zero))
        intro same
        have := getPreviousEpoch_toNat justified
        rw [same] at this
        omega
      have flaggedJustified :
          (justified.previousEpochParticipation altair).data[index]? = some flags := by
        rw [justifiedSame.2.2.2]
        exact flagged
      exact processRewardsAndPenalties_of_leak_voter altair withinJustified leaking scoredEq
        rewardedEq sourceOk targetOk insideJustified
        (mem_getUnslashedParticipatingIndices_of_flag sourceOk differ small foundJustified
          attesting unslashed flaggedJustified sourceSet)
        (mem_getUnslashedParticipatingIndices_of_flag targetOk differ small foundJustified
          attesting unslashed flaggedJustified targetSet)
  -- From PQ the rewards of the reserve only raise balances.
  have reservedSame : reserved.validators = rewarded.validators ∧
      reserved.pendingConsolidations = rewarded.pendingConsolidations ∧
      BalanceNotLowered index rewarded reserved := by
    have edge := EpochStage.action_cases.mp reservedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · refine processReserveRewards_rel (fun s t => t.validators = s.validators ∧
        t.pendingConsolidations = s.pendingConsolidations ∧ BalanceNotLowered index s t)
        (fun s => ⟨rfl, rfl, .refl index s⟩)
        (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, one.2.2.trans two.2.2⟩)
        (fun raised => ?_) edge
      obtain ⟨-, lowered, consolidations⟩ := voterFrame_increaseBalance raised index
      exact ⟨increaseBalance_validators raised, consolidations, lowered⟩
    · subst edge
      exact ⟨rfl, rfl, .refl index _⟩
  -- The registry updates keep the validator unslashed, and keep the balances.
  obtain ⟨registryKept, registryConsolidations⟩ := processRegistryUpdates_kept registeredEq
  have foundReserved : reserved.validators.data[index]? = some validator := by
    rw [reservedSame.1, rewardedValidators]
    exact found
  obtain ⟨atRegistered, foundRegistered, sameRegistered⟩ :=
    registryKept index validator foundReserved
  have insideRegistered : index < registered.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp foundRegistered).1
  -- The slashings charge only slashed validators.
  have slashedFrame := processSlashings_frame slashedEq
  have slashedBalance : slashed.balances.data[index]? = registered.balances.data[index]? := by
    have notDue : ∀ epoch, ¬ SlashingPenaltyDue preset epoch atRegistered := fun _ due => by
      have charged := due.1
      rw [sameRegistered.2.2.2, unslashed] at charged
      exact Bool.false_ne_true charged
    by_cases electra : .pectra ≤ fork
    · have withinRegistered : registered.RegistryWithinLimit := by
        unfold BeaconState.RegistryWithinLimit
        rw [(sameSizes_processRegistryUpdates registeredEq).1, reservedSame.1, rewardedValidators]
        exact within
      obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_electra electra withinRegistered.indexable slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each index).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
    · obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_lt_electra (Nat.lt_of_not_le electra) slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each index).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
  -- The eth1 vote reset keeps the registry, the balances and the consolidations.
  have resetSame : reset.validators = slashed.validators ∧ reset.balances = slashed.balances ∧
      reset.pendingConsolidations = slashed.pendingConsolidations := by
    have edge := EpochStage.action_cases.mp resetOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processEth1DataReset_frame edge
      exact ⟨by rw [frame], by rw [frame], by rw [frame]⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  -- The deposits only raise balances.
  have insideReset : index < reset.validators.data.size := by
    rw [resetSame.1, congrArg BeaconState.validators slashedFrame]
    exact insideRegistered
  have depositedStep : ValidatorsKept reset deposited ∧ BalanceNotLowered index reset deposited ∧
      deposited.pendingConsolidations = reset.pendingConsolidations := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDepositsAtFork_balanceNotLowered edge insideReset
    · subst edge
      exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl index _, rfl⟩
  -- From Electra, a pending consolidation moves the balance of its source.
  --
  -- The consolidations lower only their sources.
  --
  -- The consolidations into a validator only raise its balance.
  --
  -- From PQ the consolidations into it may raise its effective balance.
  --
  -- The raise is at most what they credit.
  have consolidatedStep : RaiseFunded index deposited consolidated ∧
      BalanceNotLowered index deposited consolidated ∧
      (fork < .pq → consolidated.validators = deposited.validators) := by
    have edge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      have apart : ∀ consolidation ∈ (deposited.pendingConsolidations electra).data,
          consolidation.sourceIndex.toNat ≠ index := by
        rw [depositedStep.2.2, resetSame.2.2,
          congrArg BeaconState.pendingConsolidations slashedFrame, registryConsolidations,
          reservedSame.2.1, rewardedConsolidations]
        exact unsourced electra
      exact ⟨processPendingConsolidations_raiseFunded edge apart,
        processPendingConsolidations_balanceNotLowered edge apart,
        (processPendingConsolidations_kept edge).1.1⟩
    · subst edge
      exact ⟨.refl index _, BalanceNotLowered.refl index _, fun _ => rfl⟩
  -- The builder payments keep the balances and the registry.
  --
  -- So do the stages after them and before the update.
  have settledSame : settled.validators = consolidated.validators ∧
      settled.balances = consolidated.balances := by
    have edge := EpochStage.action_cases.mp paidOk
    have later := sameBalancesRegistryScores_between between
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processBuilderPendingPayments_eq edge
      exact ⟨by rw [later.2.1, frame], by rw [later.1, frame]⟩
    · subst edge
      exact ⟨later.2.1, later.1⟩
  have toRewarded : BalanceNotLowered index state rewarded := fun earlier atEarlier =>
    ⟨earlier, by rw [rewardedBalance, justifiedSame.1]; exact atEarlier, UInt64.le_refl _⟩
  have toSlashed : BalanceNotLowered index registered slashed := fun earlier atEarlier =>
    ⟨earlier, by rw [slashedBalance]; exact atEarlier, UInt64.le_refl _⟩
  have toDeposited : BalanceNotLowered index state deposited :=
    toRewarded.trans <| reservedSame.2.2.trans <| (BalanceNotLowered.of_balances
      (processRegistryUpdates_balances registeredEq) index).trans <| toSlashed.trans <|
      (BalanceNotLowered.of_balances resetSame.2.1 index).trans depositedStep.2.1
  obtain ⟨depositedBalance, atDepositedBalance, lowDeposited⟩ := toDeposited balance atBalance
  -- The validator keeps its effective balance and its credentials until the consolidations.
  have keptDeposited : ValidatorsKept reserved deposited :=
    registryKept.trans <|
      (ValidatorsKept.of_eq (congrArg BeaconState.validators slashedFrame)).trans <|
      (ValidatorsKept.of_eq resetSame.1).trans depositedStep.1
  obtain ⟨entered, atEntered, sameEntered⟩ := keptDeposited index validator foundReserved
  obtain ⟨kept, settledBalance, atConsolidated, atConsolidatedBalance, sameKept, lowKept,
    funded⟩ := consolidatedStep.1 entered depositedBalance atEntered atDepositedBalance
  have atKept : settled.validators.data[index]? = some kept := by
    rw [settledSame.1]; exact atConsolidated
  have owned : settled.balances.data[index]? = some settledBalance := by
    rw [settledSame.2]; exact atConsolidatedBalance
  have low : balance ≤ settledBalance := by
    obtain ⟨later, atLater, lower⟩ := consolidatedStep.2.1 depositedBalance atDepositedBalance
    rw [atConsolidatedBalance, Option.some.injEq] at atLater
    exact UInt64.le_trans lowDeposited (atLater ▸ lower)
  -- The credentials, and so the largest effective balance, stay those of the start.
  have keptCredentials : kept.withdrawalCredentials = validator.withdrawalCredentials :=
    (congrArg Validator.withdrawalCredentials sameKept :).trans sameEntered.2.2.1
  have keptKey : kept.pubkey = validator.pubkey :=
    (congrArg Validator.pubkey sameKept :).trans sameEntered.1
  have capSame := withdrawalMaxEffectiveBalance_of_credentials (preset := preset) (fork := fork)
    keptCredentials
  have enteredCap := withdrawalMaxEffectiveBalance_of_credentials (preset := preset)
    (fork := fork) sameEntered.2.2.1
  rw [sameEntered.2.1, enteredCap] at lowKept
  rw [sameEntered.2.1] at funded
  -- The update caps the effective balance at the largest one, or from PQ at the frozen one.
  obtain ⟨cap, effective, capCases, capEarly, atUpdated, effectiveOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_cap updatedEq atKept owned
  rw [capSame] at capCases capEarly
  -- The steps after the effective balances keep the balances.
  have tail := sameBalancesRegistryScores_tail altair trace
  refine ⟨balance, settledBalance, kept.effectiveBalance, effective,
    { kept with effectiveBalance := effective }, atBalance, ?_, low, lowKept, ?_, ?_,
    ⟨cap, capCases, capEarly, effectiveOk⟩, ?_, rfl, keptKey, keptCredentials⟩
  · rw [tail.1, processEffectiveBalanceUpdates_balances updatedEq]
    exact owned
  · have := UInt64.le_iff_toNat_le.mp lowDeposited
    omega
  · -- Before PQ the consolidations keep the registry.
    intro early
    have same := consolidatedStep.2.2 early
    rw [same, atEntered, Option.some.injEq] at atConsolidated
    rw [← atConsolidated, sameEntered.2.1]
  · rw [tail.2.1]
    exact atUpdated

/-- The slot that ends an epoch of a leak, for one voter, from Altair.

The slot after the state is the first of an epoch, so this slot runs the epoch transition.

The conclusions of one leak epoch of a voter then hold across the slot. -/
theorem voterEpoch_advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after)
    (ends : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (within : state.RegistryWithinLimit) (leak : isInInactivityLeak state = .ok true)
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    (unslashed : validator.slashed = false)
    (voted : eligibleAtPosition state validator index = true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index) :
    ∃ balance settled before effective now,
      state.balances.data[index]? = some balance ∧
      after.balances.data[index]? = some settled ∧ balance ≤ settled ∧
      min validator.effectiveBalance.toNat
          (withdrawalMaxEffectiveBalance preset fork validator).toNat ≤ before.toNat ∧
      before.toNat + balance.toNat ≤ validator.effectiveBalance.toNat + settled.toNat ∧
      (fork < .pq → before = validator.effectiveBalance) ∧
      (∃ cap, (cap = before ∨ cap = withdrawalMaxEffectiveBalance preset fork validator) ∧
        (fork < .pq → cap = withdrawalMaxEffectiveBalance preset fork validator) ∧
        updatedEffectiveBalance preset cap settled before = .ok effective) ∧
      after.validators.data[index]? = some now ∧ now.effectiveBalance = effective ∧
      now.pubkey = validator.pubkey ∧
      now.withdrawalCredentials = validator.withdrawalCredentials := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have same : run.next = state.slot + 1 := by
    apply UInt64.toNat_inj.mp
    have bound := run.next.toNat_lt_size
    have sum := run.next_toNat
    rw [sum, UInt64.toNat_add, UInt64.toNat_one]
    simp only [UInt64.size] at bound
    omega
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [same, epochIfLast_of_boundary ends, cachedEq] at epochedOk
  exact voterEpoch_processEpoch altair epochedOk within leak stalled found unslashed voted unsourced

end EthLib.Consensus
