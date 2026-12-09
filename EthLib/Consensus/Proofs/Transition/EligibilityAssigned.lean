module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.PqSeatWrites
-- The block proof reads `marksKept_processBlock`, a private theorem of this module.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
-- The deposit stage reads `EpochFrameBaseLaws.applyPendingDepositPq`, a private theorem there.
import all EthLib.Consensus.Proofs.Transition.Invariants
import Batteries.Data.UInt

/-!
# Proofs: an activated validator keeps an eligibility epoch (Q)

From PQ the registry stage queues every funded validator with no eligibility epoch.

Q excludes an activated validator with no eligibility epoch; this module shows which steps keep
Q, under which premises.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A validator with an activation epoch also has an eligibility epoch. -/
def AssignedEligible (v : Validator) : Prop :=
  v.activationEpoch ≠ FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH

/-- Q: every validator of a state with an activation epoch has an eligibility epoch. -/
def ActivatedEligible (s : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → AssignedEligible v

/-- Q at each old index carries to the same index of the second state.

Validators that the second state appends are not constrained. -/
def EligibleKept {post : Base.Fork} (s : BeaconState preset fork)
    (t : BeaconState preset post) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → AssignedEligible v →
    ∃ w, t.validators.data[i]? = some w ∧ AssignedEligible w

namespace EligibleKept

theorem refl (s : BeaconState preset fork) : EligibleKept s s :=
  fun _ v read held => ⟨v, read, held⟩

theorem trans {middle last : Base.Fork} {s : BeaconState preset fork}
    {m : BeaconState preset middle} {t : BeaconState preset last}
    (one : EligibleKept s m) (two : EligibleKept m t) : EligibleKept s t := by
  intro i v read held
  obtain ⟨w, mid, kept⟩ := one i v read held
  exact two i w mid kept

theorem of_data {post : Base.Fork} {s : BeaconState preset fork} {t : BeaconState preset post}
    (same : t.validators.data = s.validators.data) : EligibleKept s t :=
  fun _ v read held => ⟨v, same ▸ read, held⟩

/-- A write of one position keeps Q there when the new validator meets Q whenever the old did. -/
theorem setValidatorAt {s t : BeaconState preset fork} {position : Nat} {old w : Validator}
    (found : s.validators.data[position]? = some old)
    (set : s.setValidatorAt position w = .ok t)
    (kept : AssignedEligible old → AssignedEligible w) : EligibleKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j v read held
  by_cases same : j = position
  · subst same
    rw [found] at read
    cases read
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      inside], kept held⟩
  · exact ⟨v, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Ne.symm same, read], held⟩

theorem setValidator {s t : BeaconState preset fork} {index : ValidatorIndex} {old w : Validator}
    (found : getValidator s index = .ok old)
    (set : s.setValidator index w = .ok t)
    (kept : AssignedEligible old → AssignedEligible w) : EligibleKept s t :=
  setValidatorAt (getValidator_eq_ok_iff.mp found) (by rwa [← setValidator_eq_setValidatorAt])
    kept

/-- A step that keeps Q at each old index, and keeps the size, keeps Q. -/
theorem activatedEligible {s t : BeaconState preset fork} (kept : EligibleKept s t)
    (size : t.validators.data.size ≤ s.validators.data.size) (held : ActivatedEligible s) :
    ActivatedEligible t := by
  intro i w read
  have inside : i < s.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp read).1 size
  obtain ⟨v, found⟩ : ∃ v, s.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨w', read', good⟩ := kept i v found (held i v found)
  rw [read] at read'
  cases read'
  exact good

end EligibleKept

/-- A write that keeps both epochs keeps Q. -/
theorem assignedEligible_of_marks {v w : Validator}
    (activation : w.activationEpoch = v.activationEpoch)
    (eligibility : w.activationEligibilityEpoch = v.activationEligibilityEpoch) :
    AssignedEligible v → AssignedEligible w := by
  unfold AssignedEligible
  rw [activation, eligibility]
  exact id

/-- An exit keeps Q, since it writes only the exit and withdrawable epochs. -/
theorem eligibleKept_initiateValidatorExit {s t : BeaconState preset fork} {index : ValidatorIndex}
    (step : initiateValidatorExit config s index = .ok t) : EligibleKept s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok step
  · exact .refl _
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have read : getValidator queued index = .ok v := by rw [queuedEq]; exact found
  have first : EligibleKept s queued := .of_data (by rw [queuedEq])
  exact first.trans (.setValidator read set (assignedEligible_of_marks rfl rfl))

/-! ## The end of the consolidation queue never moves back within an epoch

From PQ the deposit and refill bookings write it, and no other step of an epoch does. -/

/-- The end of the consolidation queue does not move back. -/
def EarliestLe (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra

theorem earliestLe_eq {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (same : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch) : EarliestLe electra s t :=
  by unfold EarliestLe; rw [same]; exact UInt64.le_refl _

private theorem earliestLe_setValidatorAt {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {index : Nat} {v : Validator} (ok : s.setValidatorAt index v = .ok t) :
    EarliestLe electra s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact earliestLe_eq rfl

private theorem earliestLe_setBalance {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} (ok : s.setBalance index balance = .ok t) :
    EarliestLe electra s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact earliestLe_eq rfl

private theorem earliestLe_exit {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    EarliestLe electra s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact earliestLe_eq rfl
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact earliestLe_eq rfl

theorem earliestLe_addValidator {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    EarliestLe electra s t := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact earliestLe_eq rfl
  · split at computed <;> cases computed
    exact earliestLe_eq rfl

/-- Every write that an epoch step makes keeps the end of the consolidation queue or moves it on.
-/
theorem earliestLeLaws (electra : .pectra ≤ fork) :
    EpochFrameLaws (fork := fork) (preset := preset) (EarliestLe electra) where
  refl _ := UInt64.le_refl _
  trans one two := UInt64.le_trans one two
  setValidatorAt set _ _ _ _ _ := earliestLe_setValidatorAt set
  increaseBalance ok := by
    obtain ⟨_, set⟩ := increaseBalance_ok ok
    exact earliestLe_setBalance set
  decreaseBalance ok := by
    obtain ⟨_, set⟩ := decreaseBalance_ok ok
    exact earliestLe_setBalance set
  initiateValidatorExit := earliestLe_exit
  bookConsolidation state _ _ _ _ epoch _ _ queued := by
    have spent := (churnQueue_spend queued).1
    change state.earliestConsolidationEpoch _ ≤ epoch
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at spent
    rw [UInt64.le_iff_toNat_le]
    omega
  addValidatorToRegistry added _ := earliestLe_addValidator added
  registerDepositIdentity _ _ _ _ _ _ _ := earliestLe_eq rfl
  eth1DataVotes _ _ := earliestLe_eq rfl
  inactivityScores _ _ := earliestLe_eq rfl
  slashings _ _ := earliestLe_eq rfl
  randaoMixes _ _ := earliestLe_eq rfl
  historicalRoots _ _ := earliestLe_eq rfl
  historicalSummaries _ _ := earliestLe_eq rfl
  participationRecords _ := earliestLe_eq rfl
  pendingDeposits _ _ _ := earliestLe_eq rfl
  pendingConsolidations _ _ := earliestLe_eq rfl
  syncCommittees _ _ _ := earliestLe_eq rfl
  proposerLookahead _ _ := earliestLe_eq rfl
  ptcWindow _ _ := earliestLe_eq rfl
  preregistrationExpiry _ _ := earliestLe_eq rfl
  recordsPush _ _ _ := earliestLe_eq rfl
  recordsPrune _ _ _ _ := earliestLe_eq rfl
  recordsSet _ _ _ _ := earliestLe_eq rfl

/-! ## The PQ registry stage keeps Q -/

/-- At PQ, a visit of the registry pass keeps Q, with no premise.

The queue write reaches only a validator with no eligibility epoch.

By Q that validator has no activation epoch either. -/
theorem eligibleKept_updateRegistryEntryElectra (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    {position : Nat} (step : updateRegistryEntryElectra config 0 s position = .ok t) :
    EligibleKept s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, step⟩ := step
  split at step
  · rename_i queue
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨_, _, set⟩ := step
    refine .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) set fun held assigned => ?_
    exact absurd queue.1 (held assigned)
  split at step
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp step
    exact eligibleKept_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact .refl _

/-- From PQ, a visit of the registry pass keeps the slot and every other position. -/
private theorem updateRegistryEntryElectra_other (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {visited position : Nat}
    (step : updateRegistryEntryElectra config 0 state visited = .ok after)
    (other : position ≠ visited) :
    after.slot = state.slot ∧
      after.validators.data[position]? = state.validators.data[position]? := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, _, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨_, _, set⟩ := step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other]
  split at step
  · obtain ⟨index, converted, exited⟩ := bind_ok_iff.mp step
    have indexNat : index.toNat = visited :=
      (ofNatChecked_ok_iff.mp (by simpa [liftAccessor_ok, liftArith, mapError_ok_iff]
        using converted)).2
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok (liftAccessor_ok.mp exited)
    · exact ⟨rfl, rfl⟩
    obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
    rw [setValidator_eq_setValidatorAt] at set
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, indexNat,
      Ne.symm other]
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact ⟨rfl, rfl⟩

/-- From PQ, a visit of the registry pass leaves its position funded and unqueued only when the
validator there was not eligible for the queue, or when the next epoch is `FAR_FUTURE_EPOCH`. -/
private theorem updateRegistryEntryElectra_at (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {visited : Nat} {v : Validator}
    (step : updateRegistryEntryElectra config 0 state visited = .ok after)
    (read : state.validators.data[visited]? = some v) :
    ∃ u, after.validators.data[visited]? = some u ∧ u.effectiveBalance = v.effectiveBalance ∧
      ((u.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
          isEligibleForActivationQueue preset fork v = false) ∨
        u.activationEligibilityEpoch.toNat = (getCurrentEpoch state).toNat + 1) := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨w, found, step⟩ := step
  obtain rfl : w = v := Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans read)
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨next, added, set⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨{ w with activationEligibilityEpoch := next }, ?_, rfl, .inr ?_⟩
    · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
    · exact (addChecked_ok_iff.mp added).2
  rename_i notQueued
  have unqueued : isEligibleForActivationQueue preset fork w = false := by
    simpa using notQueued
  split at step
  · obtain ⟨index, converted, exited⟩ := bind_ok_iff.mp step
    have indexNat : index.toNat = visited :=
      (ofNatChecked_ok_iff.mp (by simpa [liftAccessor_ok, liftArith, mapError_ok_iff]
        using converted)).2
    obtain ⟨x, xFound, ⟨_, rfl⟩ | ⟨_, _, exitEpoch, withdrawableEpoch, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok (liftAccessor_ok.mp exited)
    · exact ⟨w, read, rfl, .inl ⟨rfl, unqueued⟩⟩
    obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
    have xRead := getValidator_eq_ok_iff.mp xFound
    rw [indexNat, read] at xRead
    obtain rfl := Option.some.inj xRead
    rw [setValidator_eq_setValidatorAt] at set
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨{ w with exitEpoch, withdrawableEpoch }, ?_, rfl, .inl ⟨rfl, unqueued⟩⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, indexNat]
      at inside ⊢
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact ⟨w, read, rfl, .inl ⟨rfl, unqueued⟩⟩

/-- From PQ, after the registry pass no funded validator lacks an eligibility epoch, unless the
next epoch is `FAR_FUTURE_EPOCH`. -/
private theorem pass_queued (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (pass : (List.range s.validators.data.size).foldlM (updateRegistryEntryElectra config 0) s =
      .ok t) :
    ∀ (i : Nat) (u : Validator), t.validators.data[i]? = some u →
      u.activationEligibilityEpoch = FAR_FUTURE_EPOCH →
      preset.MIN_ACTIVATION_BALANCE ≤ u.effectiveBalance →
      (getCurrentEpoch s).toNat + 1 = FAR_FUTURE_EPOCH.toNat := by
  intro i u found far funded
  -- A visit of another position keeps the slot and this position.
  have keep : ∀ {xs : List Nat} {a b : BeaconState preset fork}, i ∉ xs →
      xs.foldlM (updateRegistryEntryElectra config 0) a = .ok b →
      b.slot = a.slot ∧ b.validators.data[i]? = a.validators.data[i]? := by
    intro xs a b notIn folded
    refine foldlM_ok_invariant_of_visits
      (fun c => c.slot = a.slot ∧ c.validators.data[i]? = a.validators.data[i]?) ?_
      ⟨rfl, rfl⟩ folded
    intro c x c' visit held step
    obtain ⟨_, _, order, _⟩ := visit
    have member : x ∈ xs := by simp [order]
    have other := updateRegistryEntryElectra_other pq step
      fun (same : i = x) => notIn (same ▸ member)
    exact ⟨other.1.trans held.1, other.2.trans held.2⟩
  by_cases inside : i < s.validators.data.size
  · obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_range.mpr inside)
    have distinct := List.nodup_range (n := s.validators.data.size)
    rw [split, List.nodup_append] at distinct
    have notPost : i ∉ post := (List.nodup_cons.mp distinct.2.1).1
    have notPre : i ∉ pre := fun member => distinct.2.2 i member i List.mem_cons_self rfl
    rw [split, List.foldlM_append, bind_ok_iff] at pass
    obtain ⟨before, preOk, rest⟩ := pass
    rw [List.foldlM_cons, bind_ok_iff] at rest
    obtain ⟨mid, visited, postOk⟩ := rest
    have first := keep notPre preOk
    obtain ⟨v, read⟩ : ∃ v, before.validators.data[i]? = some v := by
      rw [first.2]
      exact ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨w, written, sameBalance, change⟩ := updateRegistryEntryElectra_at pq visited read
    have last := keep notPost postOk
    rw [last.2, written] at found
    obtain rfl := Option.some.inj found
    have epoch : getCurrentEpoch before = getCurrentEpoch s := by
      simp only [getCurrentEpoch, first.1]
    rcases change with ⟨same, unqueued⟩ | next
    · have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
      simp [isEligibleForActivationQueue, electra, ← same, far, ← sameBalance, funded]
        at unqueued
    · rw [← epoch, ← next, far]
  · have outside := keep (fun member => inside (List.mem_range.mp member)) pass
    rw [outside.2, Array.getElem?_eq_none (Nat.le_of_not_lt inside)] at found
    cases found

/-- Each validator of a seat step is the one before it, or a seat candidate of `u` whose
activation epoch moved from `FAR_FUTURE_EPOCH` to a booking past the seed lookahead. -/
private def SeatWritten (pq : .pq ≤ fork) (u s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ { w with activationEpoch := v.activationEpoch } = v ∧
      (w.activationEpoch = v.activationEpoch ∨
        v.activationEpoch = FAR_FUTURE_EPOCH ∧
          (∃ index, index.toNat = i ∧ isSeatCandidate u pq index = true) ∧
          (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
            w.activationEpoch.toNat)

private theorem SeatWritten.refl (pq : .pq ≤ fork) (u s : BeaconState preset fork) :
    SeatWritten pq u s s :=
  ⟨rfl, fun _ v read => ⟨v, read, rfl, .inl rfl⟩⟩

private theorem SeatWritten.trans {pq : .pq ≤ fork} {u s m t : BeaconState preset fork}
    (one : SeatWritten pq u s m) (two : SeatWritten pq u m t) : SeatWritten pq u s t := by
  refine ⟨two.1.trans one.1, fun i v read => ?_⟩
  obtain ⟨w, mid, wv, change⟩ := one.2 i v read
  obtain ⟨x, last, xw, change'⟩ := two.2 i w mid
  have epochs : getCurrentEpoch m = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.1]
  refine ⟨x, last, ?_, ?_⟩
  · rw [← wv]
    cases x
    cases w
    simp_all
  rcases change with same | ⟨far, cand, booked⟩
  · rcases change' with same' | ⟨far', cand', booked'⟩
    · exact .inl (same'.trans same)
    · exact .inr ⟨same.symm.trans far', cand', epochs ▸ booked'⟩
  · rcases change' with same' | ⟨_, cand', booked'⟩
    · exact .inr ⟨far, cand, same' ▸ booked⟩
    · exact .inr ⟨far, cand', epochs ▸ booked'⟩

/-- A move to the attesting set changes at most the activation epoch of its own index, and only
from `FAR_FUTURE_EPOCH`, to a booking past the seed lookahead. -/
private theorem moveToAttestingSet_written {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch)) :
    t.slot = s.slot ∧ ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ { w with activationEpoch := v.activationEpoch } = v ∧
        (w.activationEpoch = v.activationEpoch ∨
          v.activationEpoch = FAR_FUTURE_EPOCH ∧ i = index.toNat ∧
            (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
              w.activationEpoch.toNat) := by
  obtain ⟨bound, slot, -, -⟩ := moveToAttestingSet_activation computed
  unfold moveToAttestingSet at computed
  obtain ⟨⟨churned, booked⟩, churnOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  refine ⟨slot, fun i x read => ?_⟩
  split at rest
  · rename_i far
    obtain ⟨_, set, done⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have at_ : s.validators.data[index.toNat]? = some v := getValidator_eq_ok_iff.mp found
    by_cases same : i = index.toNat
    · subst same
      rw [at_] at read
      cases read
      refine ⟨{ v with activationEpoch := run.epoch }, ?_, rfl,
        .inr ⟨by simpa using far, rfl, bound⟩⟩
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
    · refine ⟨x, ?_, rfl, .inl rfl⟩
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm same, ↓reduceIte]
      exact read
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨x, read, rfl, .inl rfl⟩

/-- A move of a seat candidate of `u` to the attesting set is a seat step of `u`. -/
private theorem seatWritten_moveToAttestingSet {pq : .pq ≤ fork} {u s t : BeaconState preset fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (candidate : isSeatCandidate u pq index = true)
    (computed : moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch)) :
    SeatWritten pq u s t := by
  obtain ⟨slot, each⟩ := moveToAttestingSet_written computed
  refine ⟨slot, fun i v read => ?_⟩
  obtain ⟨w, later, wv, change⟩ := each i v read
  refine ⟨w, later, wv, ?_⟩
  rcases change with same | ⟨far, rfl, booked⟩
  · exact .inl same
  · exact .inr ⟨far, ⟨index, rfl, candidate⟩, booked⟩

/-- A move to the attesting set keeps Q when its index has an activation epoch, or an
eligibility epoch. -/
private theorem eligibleKept_moveToAttestingSet {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (ready : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    (computed : moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch)) :
    EligibleKept s t := by
  intro i v read held
  obtain ⟨w, later, wv, change⟩ := (moveToAttestingSet_written computed).2 i v read
  have elig : w.activationEligibilityEpoch = v.activationEligibilityEpoch := by rw [← wv]
  refine ⟨w, later, fun assigned => ?_⟩
  rcases change with same | ⟨far, rfl, _⟩
  · exact elig ▸ held (same ▸ assigned)
  · exact elig ▸ ready v read far

/-- A top seat candidate of `u` is a seat candidate of `u`. -/
private theorem candidate_of_top {pq : .pq ≤ fork} {u : BeaconState preset fork}
    {index : ValidatorIndex} (member : index ∈ getTopSeatCandidates config u pq) :
    isSeatCandidate u pq index = true := by
  unfold getTopSeatCandidates at member
  have := List.mem_of_mem_take member
  rw [List.mem_mergeSort] at this
  exact (List.mem_filter.mp this).2

/-- From PQ, each write of the seat updates books a seat candidate whose activation epoch was
`FAR_FUTURE_EPOCH`, past the seed lookahead. -/
private theorem seatWritten_processSeatUpdates {pq : .pq ≤ fork} {u t : BeaconState preset fork}
    (computed : processSeatUpdates config u pq = .ok t) : SeatWritten pq u u t := by
  unfold processSeatUpdates at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact .refl _ _ _
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  have moves : SeatWritten pq u u seated := by
    refine foldlM_ok_invariant_of_visits (SeatWritten pq u u) ?_ (.refl _ _ _) seatedOk
    intro a index b visit held step
    obtain ⟨pre, post, order, _⟩ := visit
    have member : index ∈ getTopSeatCandidates config u pq := by
      have inTake : index ∈ _ := order ▸ (by simp : index ∈ pre ++ index :: post)
      exact (List.mem_filter.mp (List.mem_of_mem_take inTake)).1
    obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨⟨b', _⟩, moved, done⟩ := bind_ok_iff.mp step
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact held.trans (seatWritten_moveToAttestingSet (candidate_of_top member) moved)
  refine foldlM_ok_invariant_of_visits (SeatWritten pq u u) ?_ moves replacedOk
  intro a pair b visit held step
  obtain ⟨pre, post, order, _⟩ := visit
  obtain ⟨index, replaced⟩ := pair
  have member : index ∈ getTopSeatCandidates config u pq := by
    have inZip : (index, replaced) ∈ _ := order ▸ (by simp : (index, replaced) ∈ pre ++
      (index, replaced) :: post)
    exact (List.mem_filter.mp (List.mem_of_mem_drop (List.of_mem_zip inZip).1)).1
  obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
  unfold replaceAttestingValidator at step
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp step
  have first := seatWritten_moveToAttestingSet (candidate_of_top member) movedOk
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact held.trans (first.trans ⟨rfl, fun _ v read => ⟨v, read, rfl, .inl rfl⟩⟩)
    · cases rest
  · cases rest

/-- At PQ, the registry stage keeps Q, with no premise.

The pass queues every funded validator with no eligibility epoch.

A seat goes only to a funded candidate, so its eligibility epoch is set before its activation. -/
theorem eligibleKept_processRegistryUpdates (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : processRegistryUpdates config s = .ok t) : EligibleKept s t := by
  obtain ⟨pruned, updated, seated, prunedOk, pass, seatedOk, exited⟩ :=
    processRegistryUpdates_ok_of_pq pq computed
  -- The prune writes only the attester records.
  have pruneSame : pruned.validators = s.validators ∧ pruned.slot = s.slot := by
    unfold pruneAttesterRecords at prunedOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp prunedOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact ⟨rfl, rfl⟩
  have zero : EligibleKept s pruned := fun i v read held =>
    ⟨v, by rw [pruneSame.1]; exact read, held⟩
  have first : EligibleKept pruned updated :=
    foldlM_ok_invariant (EligibleKept pruned)
      (fun _ _ _ held step => held.trans (eligibleKept_updateRegistryEntryElectra pq step))
      (.refl _) pass
  have passSlot : updated.slot = pruned.slot :=
    foldlM_ok_invariant (fun b => b.slot = pruned.slot)
      (fun _ x _ held step =>
        (updateRegistryEntryElectra_other pq step (Nat.succ_ne_self x)).1.trans held) rfl pass
  have queued := pass_queued pq pass
  -- The seat updates give an activation epoch only to a funded candidate.
  have written := seatWritten_processSeatUpdates seatedOk
  have second : EligibleKept updated seated := by
    intro i v read held
    obtain ⟨w, later, wv, change⟩ := written.2 i v read
    refine ⟨w, later, fun assigned => ?_⟩
    have elig : w.activationEligibilityEpoch = v.activationEligibilityEpoch := by
      rw [← wv]
    rcases change with same | ⟨_, ⟨index, named, candidate⟩, booked⟩
    · exact elig ▸ held (same ▸ assigned)
    · intro farElig
      unfold isSeatCandidate at candidate
      rw [named, read] at candidate
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
      have edge := queued i v read (elig ▸ farElig) candidate.1.2
      have epochs : getCurrentEpoch updated = getCurrentEpoch pruned := by
        simp only [getCurrentEpoch, passSlot]
      rw [epochs, edge] at booked
      have top := w.activationEpoch.toNat_lt
      have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      exact assigned (UInt64.toNat_inj.mp (by rw [value] at booked ⊢; omega))
  -- The exits of unseated entrants change no activation or eligibility epoch.
  have third : EligibleKept seated t := by
    intro i v read held
    obtain ⟨w, later, act, change⟩ := (exitUnseatedEntrants_unactivated exited).2 i v read
    refine ⟨w, later, ?_⟩
    rcases change with rfl | ⟨_, wEq⟩
    · exact held
    · intro assigned
      rw [wEq] at assigned ⊢
      exact held assigned
  exact zero.trans (first.trans (second.trans third))

/-! ## A PQ deposit keeps Q

A top-up books only a refill candidate, which is active, so it writes no activation epoch.

A new validator is registered or exits at once, and neither writes an activation epoch. -/

/-- From PQ, a replacement keeps Q when its entering index has an activation epoch, or an
eligibility epoch. -/
private theorem eligibleKept_replaceAttestingValidator {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {effectiveBalance : Gwei}
    (ready : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    (computed : replaceAttestingValidator config s pq replaced index effectiveBalance = .ok t) :
    EligibleKept s t := by
  unfold replaceAttestingValidator at computed
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp computed
  have first := eligibleKept_moveToAttestingSet ready movedOk
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact first.trans (.of_data rfl)
    · cases rest
  · cases rest

/-- From PQ, a replacement of the smallest holder keeps Q under the same condition. -/
private theorem eligibleKept_replaceSmallestAttestingValidator {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {effectiveBalance : Gwei}
    {won : Bool}
    (ready : ∀ v, s.validators.data[index.toNat]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    (computed : replaceSmallestAttestingValidator config s pq index effectiveBalance =
      .ok (t, won)) : EligibleKept s t := by
  unfold replaceSmallestAttestingValidator at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  -- Each early return keeps the state; otherwise a replacement runs.
  have early : ∀ {u : BeaconState preset fork} {b : Bool},
      (pure (s, false) : Except AccessorError _) = .ok (u, b) → EligibleKept s u := by
    intro u b same
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at same
    rw [← same.1]
    exact .refl _
  split at computed
  · exact early computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  all_goals first
    | exact early computed
    | (split at computed
       all_goals first
         | exact early computed
         | (obtain ⟨_, replacedOk, done⟩ := bind_ok_iff.mp computed
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
            rw [← done.1]
            exact eligibleKept_replaceAttestingValidator ready replacedOk))

/-- From PQ, a top-up keeps Q at every old index, with no premise.

It books only a refill candidate, which is active, so it has an activation epoch. -/
theorem eligibleKept_applyTopUp {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {amount : Gwei}
    (ok : applyTopUp config s pq index amount = .ok t) : EligibleKept s t := by
  unfold applyTopUp at ok
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp ok
  have first : EligibleKept s credited :=
    .of_data (congrArg (·.data) (increaseBalance_validators credit))
  split at rest
  rotate_left
  · simp only [pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    exact first
  rename_i candidate
  obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨replaced, won⟩, replacedOk, done⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  refine first.trans (eligibleKept_replaceSmallestAttestingValidator (fun v read far => ?_)
    replacedOk)
  -- A refill candidate is active, so its activation epoch is below `FAR_FUTURE_EPOCH`.
  exfalso
  unfold isRefillCandidate at candidate
  rw [read] at candidate
  simp only [Bool.and_eq_true, isActiveValidator, decide_eq_true_eq] at candidate
  have act := candidate.2.1
  have exit := candidate.2.2
  rw [far] at act
  have := v.exitEpoch.toNat_lt
  have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.le_iff_toNat_le, value] at act
  rw [UInt64.lt_iff_toNat_lt] at exit
  omega

/-- An appended validator leaves Q at every old index. -/
private theorem EligibleKept.push {s t : BeaconState preset fork} {x : Validator}
    (pushed : t.validators.data = s.validators.data.push x) : EligibleKept s t := by
  intro i v read held
  refine ⟨v, ?_, held⟩
  rw [pushed, Array.getElem?_push]
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  simp [Nat.ne_of_lt inside, read]

/-- A PQ pending deposit keeps Q at every old index, with no premise. -/
theorem eligibleKept_applyPendingDepositPq {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks s pq d = .ok t) :
    EligibleKept s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact eligibleKept_applyTopUp top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest; exact .refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, found, branch⟩ := rest
  have first : EligibleKept s added := .push (addValidatorToRegistry_validators_eq_push add)
  -- The exit of the new validator writes only its exit and withdrawable epochs.
  have exitKept {u : BeaconState preset fork} (exit : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      EligibleKept s u := by
    simp only [bind_ok_iff, liftAccessor_ok] at exit
    obtain ⟨_, _, set⟩ := exit
    exact first.trans (.setValidator found set (assignedEligible_of_marks rfl rfl))
  split at branch
  · -- A registered entrant only gains a registration.
    simp only [pure, Except.pure, Except.ok.injEq] at branch
    subst branch
    exact first.trans (.of_data rfl)
  · exact exitKept branch

/-- The end of the consolidation queue moves on, and Q holds at every old index below FAR.

FAR is `FAR_FUTURE_EPOCH`, and the end of the queue after the step must be below it. -/
def BookedKept (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  EarliestLe electra s t ∧
    (t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH → EligibleKept s t)

namespace BookedKept

theorem refl {electra : .pectra ≤ fork} (s : BeaconState preset fork) : BookedKept electra s s :=
  ⟨UInt64.le_refl _, fun _ => .refl _⟩

theorem trans {electra : .pectra ≤ fork} {s m t : BeaconState preset fork}
    (one : BookedKept electra s m) (two : BookedKept electra m t) : BookedKept electra s t := by
  refine ⟨UInt64.le_trans one.1 two.1, fun below => ?_⟩
  have midBelow : m.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH := by
    intro far
    have le := two.1
    unfold EarliestLe at le
    rw [far] at le
    exact below (UInt64.le_antisymm (by
      have := (t.earliestConsolidationEpoch electra).toNat_lt
      rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) le)
  exact (one.2 midBelow).trans (two.2 below)

/-- A step that keeps the end of the queue and Q at every old index is in the relation. -/
theorem of_kept {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (earliest : EarliestLe electra s t) (kept : EligibleKept s t) : BookedKept electra s t :=
  ⟨earliest, fun _ => kept⟩

end BookedKept

/-- From PQ, the deposit stage is in the relation. -/
theorem bookedKept_processPendingDeposits_of_pq (pq : .pq ≤ fork)
    {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : BookedKept (Nat.le_trans (by decide) pq) s t := by
  simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (BookedKept _) BookedKept.refl (fun one two => one.trans two)
    (fun ok => ⟨(earliestLeLaws _).applyPendingDepositPq ok,
      fun _ => eligibleKept_applyPendingDepositPq ok⟩)
    (fun _ _ _ => .of_kept (UInt64.le_refl _) (.of_data rfl)) computed

/-- From PQ, the deposit stage is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

The premise is unused; `bookedKept_processPendingDeposits_of_pq` drops it. -/
theorem bookedKept_processPendingDeposits (pq : .pq ≤ fork)
    (_live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : BookedKept (Nat.le_trans (by decide) pq) s t :=
  bookedKept_processPendingDeposits_of_pq pq computed

/-! ## A PQ epoch and a PQ slot -/

/-- From PQ, each stage of an epoch other than the deposit stage keeps Q at old indices.

Only the registry stage writes epochs of a validator.

The effective balance stage writes only effective balances. -/
private theorem eligibleKept_stage (pq : .pq ≤ fork) {k : EpochStage}
    (deposits : k ≠ .pendingDeposits) {s t : BeaconState preset fork}
    (action : EpochStage.action config checks k s = .ok t) : EligibleKept s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have edge := EpochStage.action_cases.mp action
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact .of_data (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .of_data rfl
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .of_data rfl
  case reserveRewards =>
    apply processReserveRewards_rel EligibleKept EligibleKept.refl
      (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    exact .of_data (congrArg (·.data) (increaseBalance_validators inc))
  case registry => exact eligibleKept_processRegistryUpdates pq edge
  case slashings => rw [processSlashings_frame edge]; exact .of_data rfl
  case pendingDeposits => exact absurd rfl deposits
  case pendingConsolidations =>
    -- The pass writes only effective balances.
    intro i v read held
    have same := (processPendingConsolidations_kept edge).1.2.2 i
    rw [read, Option.map_some] at same
    obtain ⟨w, later, eq⟩ := Option.map_eq_some_iff.mp same
    refine ⟨w, later, ?_⟩
    have act := congrArg Validator.activationEpoch eq
    have elig := congrArg Validator.activationEligibilityEpoch eq
    exact assignedEligible_of_marks act elig held
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (EligibleKept s) _ (.refl _) edge
    intro current i next prior update
    unfold updateEffectiveBalance at update
    obtain ⟨v, found, update⟩ := bind_ok_iff.mp update
    obtain ⟨_, _, update⟩ := bind_ok_iff.mp update
    obtain ⟨effectiveBalance, _, set⟩ := bind_ok_iff.mp update
    replace set := liftAccessor_ok.mp set
    replace found := liftAccessor_ok.mp found
    exact prior.trans (.setValidatorAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) set (assignedEligible_of_marks rfl rfl))
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact .of_data rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact .of_data rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact .of_data rfl
  case proposerLookahead | ptcWindow =>
    first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge; exact .of_data rfl
  all_goals subst t; exact .of_data rfl

/-- From PQ, each stage of an epoch is in the relation.

Only the registry and deposit stages write epochs of a validator.

The effective balance stage writes only effective balances. -/
private theorem bookedKept_stage (pq : .pq ≤ fork) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have laws := (earliestLeLaws (preset := preset) (Nat.le_trans (by decide) pq)).toEpochStepLaws
  have edge := EpochStage.action_cases.mp action
  -- The deposit stage has its own lemma.
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact bookedKept_processPendingDeposits_of_pq pq edge
  -- The other stages keep the end of the queue or move it on, and keep Q.
  have earliest : EarliestLe (Nat.le_trans (by decide) pq) s t := by
    by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
    · exact laws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
    cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
    case justification =>
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
      · exact UInt64.le_refl _
      · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
        apply earliestLe_eq
        rw [← rest]
    case payments => exact earliestLe_eq (by rw [processBuilderPendingPayments_eq edge])
    case participation => exact earliestLe_eq (by rw [← edge]; rfl)
    all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary
  exact .of_kept earliest (eligibleKept_stage pq deposits action)

/-- From PQ, an epoch is in the relation.

The end of the queue never moves back within the epoch. -/
theorem bookedKept_processEpoch_of_pq (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  (processEpoch_trace computed).transport (BookedKept _) BookedKept.refl
    (fun one two => one.trans two) fun _ _ _ _ action => bookedKept_stage pq action

-- `live` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From PQ, an epoch is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

The premise is unused; `bookedKept_processEpoch_of_pq` drops it. -/
theorem bookedKept_processEpoch (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  bookedKept_processEpoch_of_pq pq computed

/-- From PQ, a slot is in the relation. -/
theorem bookedKept_advanceSlot_of_pq (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : BookedKept (Nat.le_trans (by decide) pq) s run.cached :=
    .of_kept (earliestLe_eq (by rw [cached])) (.of_data (by rw [cached]))
  have second : BookedKept (Nat.le_trans (by decide) pq) run.cached run.epoched := by
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact bookedKept_processEpoch_of_pq pq crossed
    · rw [same]
      exact .refl _
  exact first.trans (second.trans (.of_kept (earliestLe_eq rfl) (.of_data rfl)))

-- `live` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From PQ, a slot is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

The premise is unused; `bookedKept_advanceSlot_of_pq` drops it. -/
theorem bookedKept_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  bookedKept_advanceSlot_of_pq pq computed

/-! ## A block and the PQ upgrade keep Q, with no premise -/

/-- At every fork, a block keeps Q at every old index.

A block keeps the activation and eligibility epochs of each validator it had. -/
theorem eligibleKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) : EligibleKept s t := by
  intro i v read held
  obtain ⟨w, later, activation, eligibility⟩ := marksKept_processBlock computed i v read
  exact ⟨w, later, assignedEligible_of_marks activation eligibility held⟩

/-- The upgrade to PQ keeps Q at every index, with no premise on either fork epoch.

A registered validator with a finalized eligibility epoch gets an activation epoch, or keeps a
lower one. Registration can assign or lower an activation epoch; it does not erase it.

An active validator with execution credentials and no exit keeps its epochs. Any other
validator changes only its exit and withdrawable epochs. -/
theorem eligibleKept_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    -- A registered validator with a finalized eligibility epoch is activated at the upgrade.
    (finalized : pre.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (ok : upgradeToPq config pre = .ok post) : EligibleKept pre post := by
  have computed := upgradeToPq_validators ok
  obtain ⟨size, each⟩ := computeValidators_spec computed
  intro i v read held
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  have outside : i < post.validators.data.size := size ▸ inside
  have atPre : pre.validators.data[i] = v := by
    simpa [Array.getElem?_eq_getElem inside] using read
  refine ⟨_, Array.getElem?_eq_getElem outside, ?_⟩
  have assigned := upgradePqValidator_eq (each i inside outside)
  rw [atPre] at assigned
  rw [assigned]
  split
  · split
    · -- Its eligibility epoch is at most the finalized epoch, so below `FAR_FUTURE_EPOCH`.
      rename_i le
      intro _ far
      rw [far] at le
      have := pre.finalizedCheckpoint.epoch.toNat_lt
      have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [UInt64.le_iff_toNat_le, value] at le
      exact finalized (UInt64.toNat_inj.mp (by rw [value]; omega))
    · exact held
  split
  · exact held
  · exact assignedEligible_of_marks rfl rfl held

/-- The upgrade to PQ keeps Q. -/
theorem activatedEligible_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (finalized : pre.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (ok : upgradeToPq config pre = .ok post)
    (held : ActivatedEligible pre) : ActivatedEligible post := by
  intro i w read
  have size := (computeValidators_spec (upgradeToPq_validators ok)).1
  have inside : i < pre.validators.data.size :=
    size ▸ (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨w', read', good⟩ := eligibleKept_upgradeToPq finalized ok i _
    (Array.getElem?_eq_getElem inside) (held i _ (Array.getElem?_eq_getElem inside))
  rw [read] at read'
  cases read'
  exact good

/-! ## Where the premises are needed -/

/-- Before PQ, the Electra activation write keeps Q, given a finalized epoch below FAR.

It activates only a validator whose eligibility epoch is at most the finalized epoch.

From PQ that write never runs, so the PQ stages need no premise on the finalized epoch. -/
theorem eligibleKept_updateRegistryEntryElectra_of_finalized {activation : Epoch}
    {s t : BeaconState preset fork} {position : Nat}
    (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (step : updateRegistryEntryElectra config activation s position = .ok t) :
    EligibleKept s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, step⟩ := step
  split at step
  · rename_i queue
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨_, _, set⟩ := step
    refine .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) set fun held assigned => ?_
    exact absurd queue.1 (held assigned)
  split at step
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp step
    exact eligibleKept_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at step
  · rename_i eligible
    simp only [Bool.and_eq_true, decide_eq_true_eq, isEligibleForActivation, beq_iff_eq]
      at eligible
    refine .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) (liftAccessor_ok.mp step)
      fun _ _ far => finalized ?_
    have low := eligible.2.1
    change v.activationEligibilityEpoch = _ at far
    rw [far] at low
    exact UInt64.le_antisymm (by
      have := s.finalizedCheckpoint.epoch.toNat_lt
      rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) low
  · cases step
    exact .refl _

end EthLib.Consensus
