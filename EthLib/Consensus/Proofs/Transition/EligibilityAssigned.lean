module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.Operations
-- The block proof reads `marksKept_processBlock`, a private theorem of this module.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import Batteries.Data.UInt

/-!
# Proofs: an activated validator keeps an eligibility epoch (Q)

From PQ the registry stage queues every funded validator with no eligibility epoch.

Q excludes an activated validator with no eligibility epoch.

This module shows which steps keep Q, under which premises.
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
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok t) :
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
  coreEntryBalance _ _ := earliestLe_eq rfl
  attestingSets _ _ := earliestLe_eq rfl

/-! ## The registry stage keeps Q, given a finalized epoch below FAR

From spec 0272625d3 the PQ registry stage is the Electra pass. -/

/-- At every fork, a visit of the Electra pass keeps Q, given a finalized epoch below FAR.

It activates only a validator whose eligibility epoch is at most the finalized epoch.

At a finalized epoch of FAR, `review/pq-ring-registry-q` activates one with no eligibility epoch.
-/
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
    have low := eligible.1
    change v.activationEligibilityEpoch = _ at far
    rw [far] at low
    exact UInt64.le_antisymm (by
      have := s.finalizedCheckpoint.epoch.toNat_lt
      rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) low
  · cases step
    exact .refl _

/-- From PQ, a visit of the registry pass keeps the slot and every other position. -/
private theorem updateRegistryEntryElectra_other (_pq : .pq ≤ fork) {activation : Epoch}
    {state after : BeaconState preset fork} {visited position : Nat}
    (step : updateRegistryEntryElectra config activation state visited = .ok after)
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
  · -- The activation write changes only the visited position.
    obtain ⟨_, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp step)
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other]
  · cases step
    exact ⟨rfl, rfl⟩

/-- From PQ, a visit of the registry pass leaves its position funded and unqueued only in two cases.

The validator there was not eligible for the queue, or the next epoch is `FAR_FUTURE_EPOCH`. -/
private theorem updateRegistryEntryElectra_at (_pq : .pq ≤ fork) {activation : Epoch}
    {state after : BeaconState preset fork} {visited : Nat} {v : Validator}
    (step : updateRegistryEntryElectra config activation state visited = .ok after)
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
  · -- The activation write keeps the balance and the eligibility epoch.
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok (liftAccessor_ok.mp step)
    refine ⟨{ w with activationEpoch := activation }, ?_, rfl, .inl ⟨rfl, unqueued⟩⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
  · cases step
    exact ⟨w, read, rfl, .inl ⟨rfl, unqueued⟩⟩

/-- From PQ, the registry stage keeps Q, given a finalized epoch below `FAR_FUTURE_EPOCH`.

It is the Electra pass, which writes no finalized checkpoint. -/
theorem eligibleKept_processRegistryUpdates (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processRegistryUpdates config s = .ok t) : EligibleKept s t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  simp only [processRegistryUpdates, electra, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  exact (foldlM_ok_invariant
    (fun a => EligibleKept s a ∧ a.finalizedCheckpoint = s.finalizedCheckpoint)
    (fun _ _ _ held step =>
      ⟨held.1.trans (eligibleKept_updateRegistryEntryElectra_of_finalized
        (by rw [held.2]; exact finalized) step),
        (frame_updateRegistryEntryElectra step).finalized.trans held.2⟩)
    ⟨.refl _, rfl⟩ computed).1

/-! ## A pending deposit keeps Q

A top-up writes only a balance, and a new validator joins at a new index. -/

/-- An appended validator leaves Q at every old index. -/
private theorem EligibleKept.push {s t : BeaconState preset fork} {x : Validator}
    (pushed : t.validators.data = s.validators.data.push x) : EligibleKept s t := by
  intro i v read held
  refine ⟨v, ?_, held⟩
  rw [pushed, Array.getElem?_push]
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  simp [Nat.ne_of_lt inside, read]

/-- From PQ, a new validator that exits at once keeps Q at every index of the added state.

The exit write changes only its exit and withdrawable epochs. -/
theorem EligibleKept.of_exitAtOnce {s a t : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {index : ValidatorIndex} {validator : Validator} {exit withdrawable : Epoch}
    (added : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok a)
    (position : index.toNat = s.validators.data.size)
    (read : getValidator a index = .ok validator)
    (written : a.setValidator index
      { validator with exitEpoch := exit, withdrawableEpoch := withdrawable } = .ok t) :
    EligibleKept a t := by
  have before := addValidatorToRegistry_validators_eq_push added
  have after := (exitAtOnce_spec added position read written).1
  intro i v found held
  rw [before, Array.getElem?_push] at found
  rw [after, Array.getElem?_push]
  split at found
  · cases found
    rename_i atEnd
    exact ⟨{ getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey vrfRoot with
      exitEpoch := exit, withdrawableEpoch := withdrawable }, by simp only [atEnd, ↓reduceIte],
      assignedEligible_of_marks rfl rfl held⟩
  · rename_i notEnd
    exact ⟨v, by simp only [notEnd, ↓reduceIte, found], held⟩

/-- A pending deposit keeps Q at every old index, with no premise. -/
theorem eligibleKept_applyPendingDeposit {s t : BeaconState preset fork} {d : PendingDeposit}
    (run : applyPendingDeposit config checks s d = .ok t) : EligibleKept s t :=
  applyPendingDeposit_of EligibleKept EligibleKept.refl (fun one two => one.trans two)
    (fun h => .of_data (congrArg (·.data) (increaseBalance_validators h)))
    (fun h => .push (addValidatorToRegistry_validators_eq_push h))
    (fun {_ _ _ _ _ _ _ _ _ _ _} _ added position read _ written =>
      .of_exitAtOnce added position read written)
    run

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
  simp only [processPendingDepositsAtFork] at computed
  exact processPendingDeposits_of (BookedKept _) BookedKept.refl (fun one two => one.trans two)
    (fun ok => ⟨(earliestLeLaws _).applyPendingDeposit ok,
      fun _ => eligibleKept_applyPendingDeposit ok⟩)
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

The registry stage needs a finalized epoch below `FAR_FUTURE_EPOCH`.

The effective balance stage writes only effective balances. -/
private theorem eligibleKept_stage (pq : .pq ≤ fork) {k : EpochStage}
    (deposits : k ≠ .pendingDeposits) {s t : BeaconState preset fork}
    (finalized : k = .registry → s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (action : EpochStage.action config checks k s = .ok t) : EligibleKept s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .izar := Nat.not_lt_of_ge izar
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have edge := EpochStage.action_cases.mp action
  cases k <;> simp only [EpochStage.Edge, pq, izar, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact .of_data (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .of_data rfl
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .of_data rfl
  case registry => exact eligibleKept_processRegistryUpdates pq (finalized rfl) edge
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
  case attestingSetUpdate =>
    exact .of_data (congrArg (·.data) (processAttestingSetUpdate_spec edge).1)
  case proposerLookahead | ptcWindow =>
    first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge; exact .of_data rfl
  all_goals subst t; exact .of_data rfl

/-- From PQ, each stage of an epoch is in the relation.

The registry stage needs a finalized epoch below `FAR_FUTURE_EPOCH`.

The effective balance stage writes only effective balances. -/
private theorem bookedKept_stage (pq : .pq ≤ fork) {k : EpochStage}
    {s t : BeaconState preset fork}
    (finalized : k = .registry → s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (action : EpochStage.action config checks k s = .ok t) :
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
  exact .of_kept earliest (eligibleKept_stage pq deposits finalized action)

/-- A stage other than justification keeps the finalized checkpoint. -/
private theorem finalized_stage {k : EpochStage} (other : k ≠ .justification)
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    t.finalizedCheckpoint = s.finalizedCheckpoint := by
  by_cases ordinary : k ≠ .payments ∧ k ≠ .participation ∧ k ≠ .pendingDeposits
  · exact (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge
      ⟨other, ordinary.1, ordinary.2.1, ordinary.2.2⟩ action).finalized
  have edge := EpochStage.action_cases.mp action
  cases k <;> simp only [EpochStage.Edge] at edge
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · rw [edge]
  case participation =>
    split at edge
    · subst edge
      rfl
    · simp only [processParticipationRecordUpdates, pure, Except.pure, Except.ok.injEq] at edge
      subst edge
      rfl
  case pendingDeposits =>
    split at edge
    · exact (frame_processPendingDeposits edge).finalized
    · rw [edge]
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

/-- A relation holds across an epoch when it holds across each stage.

That needs old checkpoints below `FAR_FUTURE_EPOCH`.

Each stage may assume, for the registry stage, a finalized epoch below FAR.

Justification finalizes only an old checkpoint.

No later stage writes the finalized checkpoint. -/
theorem processEpoch_of_stages_finalized
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (stage : ∀ (k : EpochStage) (a b : BeaconState preset fork),
      EpochStage.action config checks k a = .ok b →
      (k = .registry → a.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH) → R a b)
    {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) : R s t := by
  obtain ⟨before, next, pre, justified, post⟩ := processEpoch_cut .justification computed
  have none : EpochStage.stagesBefore .justification = [] := rfl
  have start : before = s :=
    pre.eq_of_forall_ok_self fun k member => by rw [none] at member; cases member
  subst start
  -- Justification finalizes the old finalized checkpoint or an old justified one.
  have nextFinal : next.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH := by
    have edge := EpochStage.action_cases.mp justified
    simp only [EpochStage.Edge] at edge
    rcases processJustificationAndFinalization_ok edge with rfl | ⟨_, _, _, weighed⟩
    · exact checkpoints.2.2
    · obtain ⟨-, -, final, -⟩ := weighJustificationAndFinalization_checkpoints weighed
      rcases final with same | same | same <;> rw [same]
      exacts [checkpoints.2.2, checkpoints.1, checkpoints.2.1]
  have first := stage _ _ _ justified (fun registry => absurd registry (by decide))
  have rest := post.transport
    (fun a b => a.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH →
      R a b ∧ b.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (fun _ far => ⟨refl _, far⟩)
    (by
      intro a b c one two far
      exact ⟨trans (one far).1 (two (one far).2).1, (two (one far).2).2⟩)
    (fun k member a b action far =>
      have other : k ≠ .justification := by
        rintro rfl
        exact absurd member (by decide)
      ⟨stage k a b action (fun _ => far), (finalized_stage other action) ▸ far⟩)
  exact trans first (rest nextFinal).1

/-- From PQ, an epoch is in the relation, given old checkpoints below `FAR_FUTURE_EPOCH`.

The end of the queue never moves back within the epoch.

On a run from a state that meets `Invariant`, the premise holds. -/
theorem bookedKept_processEpoch_of_pq (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  processEpoch_of_stages_finalized (BookedKept _) BookedKept.refl (fun one two => one.trans two)
    (fun _ _ _ action finalized => bookedKept_stage pq finalized action) checkpoints computed

-- `live` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From PQ, an epoch is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

The premise is unused; `bookedKept_processEpoch_of_pq` drops it. -/
theorem bookedKept_processEpoch (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  bookedKept_processEpoch_of_pq pq checkpoints computed

/-- A slot keeps the old checkpoints below `FAR_FUTURE_EPOCH`.

The slot has a successor, so its epoch and the one before are below FAR.

Justification moves the checkpoints only among the old ones and these two epochs. -/
theorem checkpoints_advanceSlot {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    t.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      t.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      t.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have cachedSame : run.cached.previousJustifiedCheckpoint = s.previousJustifiedCheckpoint ∧
      run.cached.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint ∧
      run.cached.finalizedCheckpoint = s.finalizedCheckpoint ∧ run.cached.slot = s.slot := by
    rw [cached]
    exact ⟨rfl, rfl, rfl, rfl⟩
  show run.epoched.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
    run.epoched.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
    run.epoched.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH
  obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame crossed
    rw [frame.toFrame.previousJustified, frame.toFrame.currentJustified,
      frame.toFrame.finalized]
    -- The epoch of the slot, and the one before it, are below FAR.
    have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have next := run.next_toNat
    have nextLt := run.next.toNat_lt
    have current : getCurrentEpoch run.cached ≠ FAR_FUTURE_EPOCH := by
      intro far
      have := congrArg UInt64.toNat far
      rw [getCurrentEpoch_toNat, value, cachedSame.2.2.2] at this
      have := Nat.div_le_self s.slot.toNat preset.SLOTS_PER_EPOCH.toNat
      omega
    have previous : getPreviousEpoch run.cached ≠ FAR_FUTURE_EPOCH := by
      intro far
      have := congrArg UInt64.toNat far
      rw [getPreviousEpoch_toNat, value] at this
      have := (getCurrentEpoch run.cached).toNat_lt
      exact current (UInt64.toNat_inj.mp (by rw [value]; omega))
    rcases processJustificationAndFinalization_ok justifiedOk with rfl | ⟨_, _, _, weighed⟩
    · rw [cachedSame.1, cachedSame.2.1, cachedSame.2.2.1]
      exact checkpoints
    obtain ⟨prev, cur, final, -⟩ := weighJustificationAndFinalization_checkpoints weighed
    rw [cachedSame.2.1] at prev
    refine ⟨by rw [prev]; exact checkpoints.2.1, ?_, ?_⟩
    · rcases cur with same | same | same
      · rw [same, cachedSame.2.1]; exact checkpoints.2.1
      · rw [same]; exact previous
      · rw [same]; exact current
    · rcases final with same | same | same <;> rw [same]
      · rw [cachedSame.2.2.1]; exact checkpoints.2.2
      · rw [cachedSame.1]; exact checkpoints.1
      · rw [cachedSame.2.1]; exact checkpoints.2.1
  · rw [same, cachedSame.1, cachedSame.2.1, cachedSame.2.2.1]
    exact checkpoints

/-- From PQ, a slot is in the relation, given old checkpoints below `FAR_FUTURE_EPOCH`. -/
theorem bookedKept_advanceSlot_of_pq (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : BookedKept (Nat.le_trans (by decide) pq) s run.cached :=
    .of_kept (earliestLe_eq (by rw [cached])) (.of_data (by rw [cached]))
  have second : BookedKept (Nat.le_trans (by decide) pq) run.cached run.epoched := by
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact bookedKept_processEpoch_of_pq pq (by rw [cached]; exact checkpoints) crossed
    · rw [same]
      exact .refl _
  exact first.trans (second.trans (.of_kept (earliestLe_eq rfl) (.of_data rfl)))

-- `live` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From PQ, a slot is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

The premise is unused; `bookedKept_advanceSlot_of_pq` drops it. -/
theorem bookedKept_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    BookedKept (Nat.le_trans (by decide) pq) s t :=
  bookedKept_advanceSlot_of_pq pq checkpoints computed

/-! ## A block and the PQ upgrade keep Q, with no premise -/

/-- At every fork, a block keeps Q at every old index.

A block keeps the activation and eligibility epochs of each validator it had. -/
theorem eligibleKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) : EligibleKept s t := by
  intro i v read held
  obtain ⟨w, later, activation, eligibility⟩ := marksKept_processBlock computed i v read
  exact ⟨w, later, assignedEligible_of_marks activation eligibility held⟩

-- `finalized` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- The upgrade to Izar keeps Q at every index, with no premise on either fork epoch.

The registration filter keeps both epochs at every index.

A registered validator keeps its epochs.

Any other validator changes only its exit and withdrawable epochs.

The premise on the finalized epoch is unused since spec 0272625d3, whose upgrade activates no one.
-/
theorem eligibleKept_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar}
    (finalized : pre.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (ok : upgradeToIzar config pre = .ok post) : EligibleKept pre post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged ok
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToIzar_validators ok merge)
  -- The filter keeps each activation and eligibility epoch.
  intro i v read held
  obtain ⟨x, found, keep⟩ := (removeUnfinalizedPqRegistrations_positions merge).2.2 i v read
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have held := assignedEligible_of_marks keep.2.2.1 keep.2.2.2.1 held
  have outside : i < post.validators.data.size := size ▸ inside
  refine ⟨_, Array.getElem?_eq_getElem outside, ?_⟩
  obtain ⟨w, computed, eq⟩ := each i inside outside
  rw [eq]
  -- The keys are fields that Q does not read.
  show AssignedEligible w
  rw [upgradePqValidator_eq computed]
  split
  · exact held
  · exact assignedEligible_of_marks rfl rfl held

/-- The upgrade to Izar keeps Q. -/
theorem activatedEligible_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar}
    (finalized : pre.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (ok : upgradeToIzar config pre = .ok post)
    (held : ActivatedEligible pre) : ActivatedEligible post := by
  intro i w read
  have size := upgradeToIzar_validators_size ok
  have inside : i < pre.validators.data.size :=
    size ▸ (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨w', read', good⟩ := eligibleKept_upgradeToPq finalized ok i _
    (Array.getElem?_eq_getElem inside) (held i _ (Array.getElem?_eq_getElem inside))
  rw [read] at read'
  cases read'
  exact good

end EthLib.Consensus
