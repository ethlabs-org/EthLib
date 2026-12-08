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
-- The block proof reads `marksKept_processBlock`, a private theorem of this module.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
-- The deposit stage reads `EpochFrameBaseLaws.applyPendingDepositPq`, a private theorem there.
import all EthLib.Consensus.Proofs.Transition.Invariants
import Batteries.Data.UInt

/-!
# Proofs: an activated validator keeps an eligibility epoch (Q)

From PQ the registry stage queues every funded validator with no eligibility epoch.

If that validator is activated, the write removes it from the active set (`NearExitTransport`).

Q excludes such a validator; this module shows which steps keep Q, under which premises.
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
  bookConsolidation state _ _ _ _ epoch _ _ _ queued := by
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

/-- The PQ deposit writes keep the end of the consolidation queue or move it on. -/
theorem earliestLePqDepositLaws (electra : .pectra ≤ fork) :
    PqDepositLaws (fork := fork) (preset := preset) (EarliestLe electra) where
  bookConsolidation state pq _ _ _ _ _ guard first queued :=
    (earliestLeLaws electra).bookConsolidation state pq guard first queued
  registerDepositIdentity _ _ _ _ _ _ _ := earliestLe_eq rfl

/-! ## The PQ registry stage keeps Q, given a PQ fork epoch below `FAR_FUTURE_EPOCH` -/

/-- A booking keeps Q when the booked validator's new eligibility epoch is assigned.

A replaced validator receives the marker; another keeps its own eligibility epoch. -/
theorem eligibleKept_moveToActiveValidator {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (kept : ∀ v, getValidator s index = .ok v → PqDeposits.replaced v = false →
      v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH)
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) : EligibleKept s t := by
  obtain ⟨before, entered, found, final, _, marker, _⟩ :=
    PqDeposits.moveToActiveValidator_entry moved
  intro j v read held
  by_cases same : j = index.toNat
  · subst same
    rw [getValidator_eq_ok_iff.mp found] at read
    cases read
    clear held
    refine ⟨entered, getValidator_eq_ok_iff.mp final, fun _ => ?_⟩
    rw [marker]
    split
    · exact live
    · rename_i old
      exact kept before found (by simpa using old)
  · exact ⟨v, by rw [(PqDeposits.moveToActiveValidator_other same moved).1]; exact read, held⟩

/-- A refill candidate that was not replaced has the PQ fork epoch as its eligibility epoch. -/
theorem candidate_eligibility {forkEpoch : Epoch} {s : BeaconState preset fork}
    {v : Validator} (candidate : PqDeposits.refillCandidate forkEpoch s v = true)
    (kept : PqDeposits.replaced v = false) : v.activationEligibilityEpoch = forkEpoch := by
  simp only [PqDeposits.refillCandidate, kept, Bool.false_eq_true, ↓reduceIte, isRefillCandidate,
    bne_iff_ne, ne_eq] at candidate
  split at candidate
  · cases candidate
  · simp only [Bool.and_eq_true, beq_iff_eq] at candidate
    exact candidate.2

/-- The refill keeps Q, given a PQ fork epoch below `FAR_FUTURE_EPOCH`. -/
theorem eligibleKept_refill {churn : Gwei} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH)
    (filled : PqDeposits.refill config churn s electra = .ok t) : EligibleKept s t := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled
    exact .refl _
  apply foldlM_ok_invariant_of_visits (EligibleKept s) _ (.refl _) filled
  intro u entry next visit held step
  obtain ⟨w, i⟩ := entry
  obtain ⟨atI, candidate⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨index, converted, ⟨_, _⟩, moved, rfl⟩ := step
  have indexNat : index.toNat = i := (ofNatChecked_ok_iff.mp converted).2
  refine held.trans (eligibleKept_moveToActiveValidator live (fun v found kept => ?_) moved)
  have read := getValidator_eq_ok_iff.mp found
  rw [indexNat, atI] at read
  cases read
  rw [candidate_eligibility candidate kept]
  exact live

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

/-- At PQ, the registry stage keeps Q, given a PQ fork epoch below `FAR_FUTURE_EPOCH`. -/
theorem eligibleKept_processRegistryUpdates (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processRegistryUpdates config s = .ok t) : EligibleKept s t := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq computed
  have first : EligibleKept s updated :=
    foldlM_ok_invariant (EligibleKept s)
      (fun _ _ _ held step => held.trans (eligibleKept_updateRegistryEntryElectra pq step))
      (.refl _) pass
  exact first.trans (eligibleKept_refill live refill)

/-! ## A PQ deposit keeps Q, given a booking below `FAR_FUTURE_EPOCH`

A replacement gives the outgoing validator the booked epoch as its eligibility epoch.

That validator is activated, so Q needs the booked epoch to be below `FAR_FUTURE_EPOCH`.

The booking also becomes the end of the consolidation queue, which is where the premise reads it. -/

/-- A booking activates after the current epoch, and moves the end of the queue to its epoch. -/
private theorem moveToActiveValidator_booked {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) :
    getCurrentEpoch s < epoch ∧ t.earliestConsolidationEpoch electra = epoch ∧
      t.slot = s.slot := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, set, rfl, rfl⟩ := moved
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨?_, rfl, rfl⟩
  change getCurrentEpoch s < atEpoch
  rw [UInt64.lt_iff_toNat_lt]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  omega

/-- Scheduling moves the end of the consolidation queue to the booked epoch. -/
theorem schedule_booked {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch =
      .ok (t, epoch)) : t.earliestConsolidationEpoch electra = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  obtain ⟨_, earliest, _⟩ := moveToActiveValidator_booked moved
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact earliest
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at rest
    obtain ⟨_, _, _, _, _, set, rfl, rfl⟩ := rest
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact earliest

/-- Scheduling keeps Q at every old index, and moves the end of the queue to the booked epoch.

A reserve entrant must be a refill candidate, and the marker must be below `FAR_FUTURE_EPOCH`. -/
theorem eligibleKept_schedule {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {epoch : Epoch} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (entrant : path = .fromReserve → ∀ v, getValidator s index = .ok v →
      PqDeposits.refillCandidate forkEpoch s v = true)
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch =
      .ok (t, epoch)) :
    EligibleKept s t ∧ t.earliestConsolidationEpoch electra = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  obtain ⟨after, earliest, slot⟩ := moveToActiveValidator_booked moved
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    refine ⟨eligibleKept_moveToActiveValidator live (fun v found kept => ?_) moved, earliest⟩
    rw [candidate_eligibility (entrant rfl v found) kept]
    exact live
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at rest
    obtain ⟨v, found, next, added, _, set, rfl, rfl⟩ := rest
    obtain ⟨_, entered, _, final, assigned, _, _⟩ := PqDeposits.moveToActiveValidator_entry moved
    rw [final] at found
    cases found
    obtain ⟨_, rfl⟩ := setValidator_ok set
    refine ⟨fun j w read held => ?_, earliest⟩
    by_cases same : j = index.toNat
    · subst same
      refine ⟨{ v with activationEligibilityEpoch := next }, by
        simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set],
        fun activated => ?_⟩
      -- The next epoch is the eligibility epoch, and the activation is after the current one.
      change next ≠ FAR_FUTURE_EPOCH
      change v.activationEpoch ≠ FAR_FUTURE_EPOCH at activated
      rw [assigned] at activated
      intro far
      have nextNat := (addChecked_ok_iff.mp added).2
      rw [far] at nextNat
      have := UInt64.lt_iff_toNat_lt.mp after
      have bound := a.toNat_lt
      have ne : a.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq => activated (UInt64.toNat_inj.mp eq)
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [farNat] at nextNat ne
      simp at nextNat
      omega
    · refine ⟨w, ?_, held⟩
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, Ne.symm same, ↓reduceIte]
      rw [(PqDeposits.moveToActiveValidator_other same moved).1]
      exact read

/-- A replacement keeps Q at every old index when its booking lands below `FAR_FUTURE_EPOCH`.

The booking is the end of the consolidation queue after the replacement. -/
theorem eligibleKept_replaceSmallest {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (entrant : path = .fromReserve → ∀ v, getValidator s index = .ok v →
      PqDeposits.refillCandidate forkEpoch s v = true)
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won))
    (booked : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH) : EligibleKept s t := by
  cases won
  · unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .refl _
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .refl _
  obtain ⟨old, i, mid, activation, _, _, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨first, earliest⟩ := eligibleKept_schedule live entrant scheduled
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  -- The outgoing validator's new eligibility epoch is the booking, the end of the queue.
  have handover : activation ≠ FAR_FUTURE_EPOCH := by
    rw [← earliest]
    exact booked
  exact first.trans (.setValidatorAt (Array.getElem?_eq_getElem inside) set
    fun _ _ => handover)

/-- A top-up keeps Q at every old index, given a marker and a booking below `FAR_FUTURE_EPOCH`. -/
theorem eligibleKept_applyTopUp {churn : BeaconState preset fork → Except AccessorError Gwei}
    {forkEpoch : Epoch} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {amount : Gwei} (live : forkEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : PqDeposits.applyTopUp forkEpoch churn s electra index amount = .ok t)
    (booked : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH) : EligibleKept s t := by
  unfold PqDeposits.applyTopUp at ok
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp ok
  have first : EligibleKept s credited :=
    .of_data (congrArg (·.data) (increaseBalance_validators credit))
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i candidate
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, ⟨scheduled, won⟩, replaced, rfl⟩ := rest
    refine first.trans (eligibleKept_replaceSmallest live (fun _ w read => ?_) replaced booked)
    rw [found] at read
    cases read
    simpa using candidate
  · cases rest
    exact first

/-- An appended validator leaves Q at every old index. -/
private theorem EligibleKept.push {s t : BeaconState preset fork} {x : Validator}
    (pushed : t.validators.data = s.validators.data.push x) : EligibleKept s t := by
  intro i v read held
  refine ⟨v, ?_, held⟩
  rw [pushed, Array.getElem?_push]
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  simp [Nat.ne_of_lt inside, read]

/-- A PQ pending deposit keeps Q at every old index, given two epochs below `FAR_FUTURE_EPOCH`.

They are the PQ fork epoch and the booking, the end of the consolidation queue after it. -/
theorem eligibleKept_applyPendingDepositPq {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH)
    (run : applyPendingDepositPq config checks s pq d = .ok t)
    (booked : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    EligibleKept s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact eligibleKept_applyTopUp live top booked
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
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
    cases won
    · exact exitKept finish
    · cases finish
      have newPath : (PqDeposits.Admission.newValidator = .fromReserve) → False := nofun
      exact first.trans ((eligibleKept_replaceSmallest (path := .newValidator) live
        (fun path => (newPath path).elim) replaced booked).trans (.of_data rfl))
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

/-- From PQ, the deposit stage is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.
-/
theorem bookedKept_processPendingDeposits (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : BookedKept (Nat.le_trans (by decide) pq) s t := by
  simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (BookedKept _) BookedKept.refl (fun one two => one.trans two)
    (fun ok => ⟨(earliestLeLaws _).applyPendingDepositPq (earliestLePqDepositLaws _) ok,
      eligibleKept_applyPendingDepositPq live ok⟩)
    (fun _ _ _ => .of_kept (UInt64.le_refl _) (.of_data rfl)) computed

/-! ## A PQ epoch and a PQ slot -/

/-- From PQ, each stage of an epoch is in the relation, given a PQ fork epoch below FAR.

Only the registry and deposit stages write epochs of a validator.

The effective balance stage writes only effective balances. -/
private theorem bookedKept_stage (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have laws := (earliestLeLaws (preset := preset) (Nat.le_trans (by decide) pq)).toEpochStepLaws
  have edge := EpochStage.action_cases.mp action
  -- The deposit stage carries its own premise.
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact bookedKept_processPendingDeposits pq live edge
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
  refine .of_kept earliest ?_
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
  case registry => exact eligibleKept_processRegistryUpdates pq live edge
  case slashings => rw [processSlashings_frame edge]; exact .of_data rfl
  case pendingDeposits => exact absurd rfl deposits
  case pendingConsolidations =>
    exact .of_data (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (EligibleKept s) _ (.refl _) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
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

/-- From PQ, an epoch is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

The end of the queue never moves back within the epoch. -/
theorem bookedKept_processEpoch (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  (processEpoch_trace computed).transport (BookedKept _) BookedKept.refl
    (fun one two => one.trans two) fun _ _ _ _ action => bookedKept_stage pq live action

/-- From PQ, a slot is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`. -/
theorem bookedKept_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : BookedKept (Nat.le_trans (by decide) pq) s run.cached :=
    .of_kept (earliestLe_eq (by rw [cached])) (.of_data (by rw [cached]))
  have second : BookedKept (Nat.le_trans (by decide) pq) run.cached run.epoched := by
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact bookedKept_processEpoch pq live crossed
    · rw [same]
      exact .refl _
  exact first.trans (second.trans (.of_kept (earliestLe_eq rfl) (.of_data rfl)))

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

A signer keeps its epochs, and a registered or demoted validator loses its activation epoch.

Any other validator changes only its exit and withdrawable epochs. -/
theorem eligibleKept_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    EligibleKept pre post := by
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
  · exact held
  split
  · exact fun far => absurd rfl far
  split
  · exact fun far => absurd rfl far
  · exact assignedEligible_of_marks rfl rfl held

/-- The upgrade to PQ keeps Q. -/
theorem activatedEligible_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (held : ActivatedEligible pre) : ActivatedEligible post := by
  intro i w read
  have size := (computeValidators_spec (upgradeToPq_validators ok)).1
  have inside : i < pre.validators.data.size :=
    size ▸ (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨w', read', good⟩ := eligibleKept_upgradeToPq ok i _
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

/-- Control, on an arbitrary PQ state: a replacement whose booking is `FAR_FUTURE_EPOCH` breaks Q.

The outgoing validator is active, so it has an activation epoch.

The booking becomes its eligibility epoch.

The booking is the end of the consolidation queue after the replacement. -/
theorem replaceSmallest_breaks_of_far {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission}
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, true))
    (far : t.earliestConsolidationEpoch electra = FAR_FUTURE_EPOCH) :
    ∃ (i : Nat) (w : Validator), t.validators.data[i]? = some w ∧ ¬ AssignedEligible w := by
  obtain ⟨old, i, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨_, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  have booked := schedule_booked scheduled
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have handover : activation = FAR_FUTURE_EPOCH := by rw [← booked]; exact far
  simp only [PqDeposits.replaceable, PqDeposits.active, Bool.and_eq_true] at eligible
  have assigned := Internal.assigned_of_active eligible.1.1.2
  refine ⟨i, { old with activationEligibilityEpoch := activation }, by
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set], fun good => ?_⟩
  exact good assigned handover

/-- Control, on an arbitrary PQ state: a PQ fork epoch of FAR lets a refill booking break Q.

The booked validator is a replaced one, and the booking is below `FAR_FUTURE_EPOCH`.

The booking restores the fork epoch as the marker, and activates at the booked epoch. -/
theorem moveToActiveValidator_breaks_of_far {perEpoch amount : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch} {v : Validator} (found : getValidator s index = .ok v)
    (old : PqDeposits.replaced v = true)
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount FAR_FUTURE_EPOCH =
      .ok (t, epoch))
    (below : epoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, getValidator t index = .ok w ∧ ¬ AssignedEligible w := by
  obtain ⟨before, entered, read, final, assigned, marker, _⟩ :=
    PqDeposits.moveToActiveValidator_entry moved
  rw [found] at read
  cases read
  refine ⟨entered, final, fun good => good (by rw [assigned]; exact below) ?_⟩
  simp [marker, old]

end EthLib.Consensus
