module

public import EthLib.Consensus.Proofs.Transition.EligibilityAssigned
public import EthLib.Consensus.Transition.Genesis
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.Withdrawals
-- The epoch proof reads `bookedKept_stage`, `moveToActiveValidator_booked` and
-- `EligibleKept.push`, private theorems of this module.
import all EthLib.Consensus.Proofs.Transition.EligibilityAssigned
-- The deposit stage reads `EpochFrameBaseLaws.applyPendingDepositPq`, a private theorem there.
import all EthLib.Consensus.Proofs.Transition.Invariants
import Batteries.Data.UInt

/-!
# Proofs: an appended validator meets Q

`EligibleKept` carries Q at old indices only, and says nothing of appended ones or genesis.

This module checks Q at each appended index, composes it into Q for a PQ slot and a PQ block,
and gives Q at genesis. At PQ only a pending deposit appends, and needs no premise there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- Q at each index that the second state has beyond the size of the first. -/
def AppendedEligible {post : Base.Fork} (s : BeaconState preset fork)
    (t : BeaconState preset post) : Prop :=
  ∀ (i : Nat) (w : Validator), s.validators.data.size ≤ i →
    t.validators.data[i]? = some w → AssignedEligible w

namespace AppendedEligible

/-- A step that appends nothing meets Q at every appended index. -/
theorem of_size {post : Base.Fork} {s : BeaconState preset fork} {t : BeaconState preset post}
    (size : t.validators.data.size ≤ s.validators.data.size) : AppendedEligible s t := by
  intro i w late read
  have := (Array.getElem?_eq_some_iff.mp read).1
  omega

/-- Appended indices compose, given Q kept at the old indices of the second step. -/
theorem trans {middle last : Base.Fork} {s : BeaconState preset fork}
    {m : BeaconState preset middle} {t : BeaconState preset last}
    (one : AppendedEligible s m) (kept : EligibleKept m t) (two : AppendedEligible m t) :
    AppendedEligible s t := by
  intro i w late read
  by_cases inside : i < m.validators.data.size
  · obtain ⟨u, mid⟩ : ∃ u, m.validators.data[i]? = some u :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨w', read', good⟩ := kept i u mid (one i u late mid)
    rw [read] at read'
    cases read'
    exact good
  · exact two i w (Nat.le_of_not_lt inside) read

end AppendedEligible

/-- Q at old indices and Q at appended indices give Q. -/
theorem ActivatedEligible.of_kept {post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (held : ActivatedEligible s) (kept : EligibleKept s t)
    (appended : AppendedEligible s t) : ActivatedEligible t := by
  intro i w read
  by_cases inside : i < s.validators.data.size
  · obtain ⟨v, found⟩ : ∃ v, s.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨w', read', good⟩ := kept i v found (held i v found)
    rw [read] at read'
    cases read'
    exact good
  · exact appended i w (Nat.le_of_not_lt inside) read

/-! ## A new validator from a deposit -/

/-- A validator built from a deposit has no activation epoch, so it meets Q. -/
theorem assignedEligible_getValidatorFromDeposit {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} :
    AssignedEligible (getValidatorFromDeposit preset fork pubkey credentials amount) :=
  fun activated => absurd rfl activated

/-- Adding a validator from a deposit keeps Q at old indices and meets it at the new one. -/
theorem appendedEligible_addValidatorToRegistry {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    EligibleKept s t ∧ AppendedEligible s t := by
  have pushed := addValidatorToRegistry_validators_eq_push added
  refine ⟨.push pushed, fun i w late read => ?_⟩
  rw [pushed, Array.getElem?_push] at read
  split at read
  · cases read
    exact assignedEligible_getValidatorFromDeposit
  · have := (Array.getElem?_eq_some_iff.mp read).1
    omega

/-- Adding a validator from a deposit keeps Q. -/
theorem activatedEligible_addValidatorToRegistry {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry s pubkey credentials amount = .ok t)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (appendedEligible_addValidatorToRegistry added).1
    (appendedEligible_addValidatorToRegistry added).2

/-- A write of other fields keeps Q. -/
private theorem activatedEligible_of_data {post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (same : t.validators.data = s.validators.data)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (.of_data same) (.of_size (Nat.le_of_eq (congrArg Array.size same)))

/-- Before Electra, and in Electra and Heze outside PQ, a pending deposit keeps Q.

It changes nothing, credits a balance, or appends a validator with no activation epoch. -/
theorem activatedEligible_applyPendingDeposit {s t : BeaconState preset fork}
    {d : PendingDeposit} (computed : applyPendingDeposit config checks s d = .ok t)
    (held : ActivatedEligible s) : ActivatedEligible t := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact held
  · exact activatedEligible_of_data (congrArg (·.data) (increaseBalance_validators raised)) held
  · exact activatedEligible_addValidatorToRegistry added held

/-- Before Heze, a deposit of a block keeps Q at every fork. -/
theorem activatedEligible_processDeposit {before : fork < .hegota} {s t : BeaconState preset fork}
    {deposit : Deposit} (computed : processDeposit config checks before s deposit = .ok t)
    (held : ActivatedEligible s) : ActivatedEligible t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  have indexed : ActivatedEligible { s with eth1DepositIndex := fun _ => next } :=
    activatedEligible_of_data rfl held
  rcases applyDeposit_cases applied with rfl | ⟨_, middle, _, first, _, rfl⟩ | ⟨_, pending⟩
  · exact indexed
  · refine activatedEligible_of_data (s := middle) rfl ?_
    rcases first with rfl | ⟨_, added⟩
    · exact indexed
    · exact activatedEligible_addValidatorToRegistry added indexed
  · exact activatedEligible_applyPendingDeposit pending indexed

/-! ## The new-validator boundary at `cur + 1`

A PQ deposit that wins admission sets the eligibility epoch of the new validator to `cur + 1`.

Its activation epoch is the booked epoch, which is after `cur`.

So `cur + 1 = FAR_FUTURE_EPOCH` forces the activation epoch to `FAR_FUTURE_EPOCH`, and Q holds. -/

/-- At the boundary, an eligibility epoch `cur + 1` of `FAR_FUTURE_EPOCH` leaves no room for an
activation epoch after `cur` other than `FAR_FUTURE_EPOCH`. -/
theorem activation_far_of_next_far {cur next activation : Epoch} (later : cur < activation)
    (added : addChecked cur 1 = .ok next) (far : next = FAR_FUTURE_EPOCH) :
    activation = FAR_FUTURE_EPOCH := by
  have nextNat := (addChecked_ok_iff.mp added).2
  rw [far] at nextNat
  have lt := UInt64.lt_iff_toNat_lt.mp later
  have bound := activation.toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [farNat] at nextNat
  simp at nextNat
  apply UInt64.toNat_inj.mp
  rw [farNat]
  omega

/-- A validator activated after `cur`, with eligibility epoch `cur + 1`, meets Q. -/
theorem assignedEligible_of_next {w : Validator} {cur : Epoch}
    (later : cur < w.activationEpoch)
    (added : addChecked cur 1 = .ok w.activationEligibilityEpoch) :
    AssignedEligible w :=
  fun activated far => activated (activation_far_of_next_far later added far)

/-- The boundary occurs: `cur + 1` is `FAR_FUTURE_EPOCH` when `cur` is one below it. -/
theorem addChecked_one_below_far :
    addChecked (FAR_FUTURE_EPOCH - 1) 1 = .ok FAR_FUTURE_EPOCH :=
  addChecked_ok_iff.mpr ⟨by decide, by decide⟩

/-- The new-validator path of scheduling keeps the size, and writes at the index a validator
activated at the booked epoch, after `cur`, with eligibility epoch `cur + 1`. -/
theorem schedule_newValidator_entry {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount .newValidator forkEpoch =
      .ok (t, epoch)) :
    t.validators.data.size = s.validators.data.size ∧
      ∃ w, t.validators.data[index.toNat]? = some w ∧ w.activationEpoch = epoch ∧
        getCurrentEpoch s < epoch ∧
        addChecked (getCurrentEpoch s) 1 = .ok w.activationEligibilityEpoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  obtain ⟨after, _, _⟩ := moveToActiveValidator_booked moved
  have movedSize := (PqDeposits.moveToActiveValidator_frame moved).1
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at rest
  obtain ⟨v, found, next, added, _, set, rfl, rfl⟩ := rest
  obtain ⟨_, entered, _, final, assigned, _, _⟩ := PqDeposits.moveToActiveValidator_entry moved
  rw [final] at found
  cases found
  have size := (sameSizes_setValidator set).1
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨size.trans movedSize, { v with activationEligibilityEpoch := next }, by
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set], assigned, after,
    added⟩

/-! ## A PQ pending deposit appends a validator that meets Q, with no premise -/

/-- A validator that a push appends is the only one beyond the old size. -/
private theorem appended_of_push {s t : BeaconState preset fork} {x w : Validator} {i : Nat}
    (pushed : t.validators.data = s.validators.data.push x) (late : s.validators.data.size ≤ i)
    (read : t.validators.data[i]? = some w) : i = s.validators.data.size ∧ w = x := by
  rw [pushed, Array.getElem?_push] at read
  split at read
  · cases read
    exact ⟨‹_›, rfl⟩
  · have := (Array.getElem?_eq_some_iff.mp read).1
    omega

/-- A won admission of a new validator meets Q at the appended index.

The outgoing write cannot reach the new validator, since it has no activation epoch. -/
private theorem appendedEligible_replaceSmallest_new {perEpoch forkEpoch amount : Gwei}
    {s added t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {x : Validator} (pushed : added.validators.data = s.validators.data.push x)
    (fresh : x.activationEpoch = FAR_FUTURE_EPOCH)
    (position : index.toNat = s.validators.data.size)
    (replaced : PqDeposits.replaceSmallest perEpoch added electra index amount .newValidator
      forkEpoch = .ok (t, true)) : AppendedEligible s t := by
  obtain ⟨old, j, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨midSize, w, atIndex, activated, later, marker⟩ := schedule_newValidator_entry scheduled
  obtain ⟨target, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  have current : getCurrentEpoch added < FAR_FUTURE_EPOCH :=
    UInt64.lt_of_lt_of_le later (UInt64.le_iff_toNat_le.mpr (by
      have := activation.toNat_lt
      change _ ≤ 2 ^ 64 - 1
      omega) : activation ≤ FAR_FUTURE_EPOCH)
  have addedSize : added.validators.data.size = s.validators.data.size + 1 := by
    rw [pushed, Array.size_push]
  -- The new validator is not a target, so the outgoing index is another one.
  have distinct : j ≠ index.toNat := by
    rintro rfl
    rw [pushed, position, Array.getElem?_push_size] at target
    cases target
    rw [PqDeposits.entrant_not_replaceable (forkEpoch := forkEpoch) current (.inl fresh)]
      at eligible
    cases eligible
  have size := (sameSizes_setValidatorAt set).1
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  intro i u late read
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  have here : i = index.toNat := by omega
  subst here
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, distinct, ↓reduceIte, atIndex, Option.some.injEq] at read
  subst read
  exact assignedEligible_of_next (by rw [activated]; exact later) marker

/-- At PQ, a pending deposit meets Q at every appended index, with no premise.

It appends at most the new validator, and that validator either wins admission, with
eligibility epoch `cur + 1` and an activation after `cur`, or keeps no activation epoch. -/
theorem appendedEligible_applyPendingDepositPq {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks s pq d = .ok t) :
    AppendedEligible s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact .of_size (Nat.le_of_eq (PqDeposits.applyTopUp_frame top).1)
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest
    exact .of_size (Nat.le_refl _)
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
  have pushed := addValidatorToRegistry_validators_eq_push add
  have position := (getIndexForNewValidator_ok_iff.mp indexOk).2
  have atIndex := getValidator_eq_ok_iff.mp found
  rw [pushed, position, Array.getElem?_push_size] at atIndex
  cases atIndex
  -- The exit of the new validator writes only its exit and withdrawable epochs.
  have exitMet {u : BeaconState preset fork} (exit : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
          exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      AppendedEligible s u := by
    simp only [bind_ok_iff, liftAccessor_ok] at exit
    obtain ⟨_, _, set⟩ := exit
    exact (appendedEligible_addValidatorToRegistry add).2.trans
      (.setValidator found set (assignedEligible_of_marks rfl rfl))
      (.of_size (Nat.le_of_eq (sameSizes_setValidator set).1))
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
    cases won
    · exact exitMet finish
    · cases finish
      have met : AppendedEligible s scheduled :=
        appendedEligible_replaceSmallest_new pushed rfl position replaced
      exact met
  · exact exitMet branch

/-! ## A PQ epoch and a PQ slot keep Q, under the premises of `BookedKept`

The premises are a PQ fork epoch below FAR and, after the step, an end of the consolidation
queue below FAR. They stay on the step; nothing here adds them per booking. -/

/-- The end of the queue moves on, and Q holds at every old and appended index, when the end of
the queue after the step is below `FAR_FUTURE_EPOCH`. -/
def BookedEligible (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  EarliestLe electra s t ∧
    (t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH →
      EligibleKept s t ∧ AppendedEligible s t)

/-- An epoch below FAR stays below FAR when it moves back. -/
private theorem ne_far_of_le {a b : Epoch} (le : a ≤ b) (below : b ≠ FAR_FUTURE_EPOCH) :
    a ≠ FAR_FUTURE_EPOCH := by
  intro far
  rw [far] at le
  exact below (UInt64.le_antisymm (by
    have := b.toNat_lt
    rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) le)

namespace BookedEligible

theorem refl {electra : .pectra ≤ fork} (s : BeaconState preset fork) :
    BookedEligible electra s s :=
  ⟨UInt64.le_refl _, fun _ => ⟨.refl _, .of_size (Nat.le_refl _)⟩⟩

theorem trans {electra : .pectra ≤ fork} {s m t : BeaconState preset fork}
    (one : BookedEligible electra s m) (two : BookedEligible electra m t) :
    BookedEligible electra s t := by
  refine ⟨UInt64.le_trans one.1 two.1, fun below => ?_⟩
  obtain ⟨keptOne, appendedOne⟩ := one.2 (ne_far_of_le two.1 below)
  obtain ⟨keptTwo, appendedTwo⟩ := two.2 below
  exact ⟨keptOne.trans keptTwo, appendedOne.trans keptTwo appendedTwo⟩

/-- A step in `BookedKept` that appends nothing is in the relation. -/
theorem of_booked {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (booked : BookedKept electra s t)
    (size : t.validators.data.size ≤ s.validators.data.size) : BookedEligible electra s t :=
  ⟨booked.1, fun below => ⟨booked.2 below, .of_size size⟩⟩

/-- The relation gives Q after the step from Q before it. -/
theorem activatedEligible {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (booked : BookedEligible electra s t)
    (below : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (booked.2 below).1 (booked.2 below).2

end BookedEligible

/-- From PQ, the deposit stage is in the relation, given a PQ fork epoch below FAR. -/
theorem bookedEligible_processPendingDeposits (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : BookedEligible (Nat.le_trans (by decide) pq) s t := by
  simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (BookedEligible _) BookedEligible.refl
    (fun one two => one.trans two)
    (fun ok => ⟨(earliestLeLaws _).applyPendingDepositPq ok, fun below =>
      ⟨eligibleKept_applyPendingDepositPq live ok below,
        appendedEligible_applyPendingDepositPq ok⟩⟩)
    (fun _ _ _ => .of_booked (.of_kept (UInt64.le_refl _) (.of_data rfl)) (Nat.le_refl _))
    computed

/-- Every write of an epoch step other than a new validator keeps the size of the registry. -/
private theorem sizeLeLaws :
    EpochStepLaws (preset := preset) (fork := fork)
      fun s t => t.validators.data.size ≤ s.validators.data.size where
  refl _ := Nat.le_refl _
  trans one two := Nat.le_trans two one
  setValidatorAt set _ _ _ _ _ := Nat.le_of_eq (sameSizes_setValidatorAt set).1
  increaseBalance ok := Nat.le_of_eq (congrArg (·.data.size) (increaseBalance_validators ok))
  decreaseBalance ok := Nat.le_of_eq (congrArg (·.data.size) (decreaseBalance_validators ok))
  initiateValidatorExit ok := Nat.le_of_eq (sameSizes_initiateValidatorExit ok).1
  bookConsolidation _ _ _ _ _ _ _ _ _ := Nat.le_refl _
  -- From PQ, the attester record writes touch only the attester records.
  recordsPush _ _ _ := Nat.le_refl _
  recordsPrune _ _ _ _ := Nat.le_refl _
  recordsSet _ _ _ _ := Nat.le_refl _
  eth1DataVotes _ _ := Nat.le_refl _
  inactivityScores _ _ := Nat.le_refl _
  slashings _ _ := Nat.le_refl _
  historicalRoots _ _ := Nat.le_refl _
  historicalSummaries _ _ := Nat.le_refl _
  participationRecords _ := Nat.le_refl _
  pendingConsolidations _ _ := Nat.le_refl _
  syncCommittees _ _ _ := Nat.le_refl _
  ptcWindow _ _ := Nat.le_refl _
  randaoMixes _ _ := Nat.le_refl _
  proposerLookahead _ _ := Nat.le_refl _
  preregistrationExpiry _ _ := Nat.le_refl _

/-- From PQ, each stage of an epoch is in the relation, given a PQ fork epoch below FAR.

Only the deposit stage appends validators. -/
private theorem bookedEligible_stage (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    BookedEligible (Nat.le_trans (by decide) pq) s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact bookedEligible_processPendingDeposits pq live edge
  refine .of_booked (bookedKept_stage pq live action) ?_
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
  · exact sizeLeLaws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
  cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
  case justification =>
    exact Nat.le_of_eq
      (congrArg (·.data.size) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact Nat.le_refl _
  case participation => subst t; exact Nat.le_refl _
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

/-- From PQ, an epoch is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`. -/
theorem bookedEligible_processEpoch (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    BookedEligible (Nat.le_trans (by decide) pq) s t :=
  (processEpoch_trace computed).transport (BookedEligible _) BookedEligible.refl
    (fun one two => one.trans two) fun _ _ _ _ action => bookedEligible_stage pq live action

/-- From PQ, a slot is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`. -/
theorem bookedEligible_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t) :
    BookedEligible (Nat.le_trans (by decide) pq) s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : BookedEligible (Nat.le_trans (by decide) pq) s run.cached :=
    .of_booked (.of_kept (by unfold EarliestLe; rw [cached]; exact UInt64.le_refl _)
      (.of_data (by rw [cached])))
      (Nat.le_of_eq (congrArg Array.size
        (show run.cached.validators.data = s.validators.data by rw [cached])))
  have second : BookedEligible (Nat.le_trans (by decide) pq) run.cached run.epoched := by
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact bookedEligible_processEpoch pq live crossed
    · rw [same]
      exact .refl _
  exact first.trans (second.trans
    (.of_booked (.of_kept (UInt64.le_refl _) (.of_data rfl)) (Nat.le_refl _)))

/-- From PQ, a slot keeps Q, given a PQ fork epoch and, after the slot, an end of the
consolidation queue below `FAR_FUTURE_EPOCH`.

Q holds at the old indices and at each validator that the slot appends. -/
theorem activatedEligible_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t)
    (booked : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ActivatedEligible s → ActivatedEligible t :=
  (bookedEligible_advanceSlot pq live computed).activatedEligible booked

/-! ## A PQ block appends no validator, and keeps Q with no premise -/

/-- From PQ, a block keeps the size of the registry.

Heze removes deposits from blocks, and PQ runs no exit, credential change or payload
attestation in the block body. -/
theorem processBlock_validators_size (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    t.validators.data.size = s.validators.data.size := by
  obtain ⟨input, last, started, operated, _, synced⟩ := processBlock_operationsInput computed
  have tail : t = last := by
    have late : ¬ (Fork.altair ≤ fork ∧ fork < .pq) := fun during =>
      absurd during.2 (Nat.not_lt_of_ge pq)
    simp only [late, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
    exact synced.symm
  subst tail
  have same {α : Type} {f : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ a x b, f a x = .ok b → b.validators.data.size = a.validators.data.size)
      {items : List α} {a b : BeaconState preset fork} (ok : items.foldlM f a = .ok b) :
      b.validators.data.size = a.validators.data.size :=
    foldlM_ok_rel (fun a b => b.validators.data.size = a.validators.data.size) (fun _ => rfl)
      (fun {a b c} (one : b.validators.data.size = a.validators.data.size)
        (two : c.validators.data.size = b.validators.data.size) => two.trans one) each ok
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of (fun a b => b.validators.data.size = a.validators.data.size)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun {_ _ before} _ => absurd before (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)))
      (fun ok => (sameSizes_initiateValidatorExit (processVoluntaryExit_initiates ok)).1)
      (fun ok => by
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact (sameSizes_setValidator run.nextOk).1)
      (fun {_ _ _ electra} _ =>
        absurd electra.2 (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)))
      operated
  rw [rest, same (fun _ _ _ ok => congrArg (·.data.size) (processAttestation_registry ok).1)
      attestedOk,
    same (fun _ _ _ ok => (sameSizes_processAttesterSlashing ok).1) slashingsOk,
    same (fun _ _ _ ok => (sameSizes_processProposerSlashing ok).1) proposersOk,
    started.validators_size_eq]

/-- From PQ, a block appends no validator, so it meets Q at every appended index. -/
theorem appendedEligible_processBlock (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) : AppendedEligible s t :=
  .of_size (Nat.le_of_eq (processBlock_validators_size pq computed))

/-- From PQ, a block keeps Q, with no premise. -/
theorem activatedEligible_processBlock (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    ActivatedEligible s → ActivatedEligible t :=
  fun held => held.of_kept (eligibleKept_processBlock computed)
    (appendedEligible_processBlock pq computed)

/-! ## The interfaces: the upgrade to PQ and genesis -/

/-- The upgrade to PQ appends no validator, so it meets Q at every appended index.

`activatedEligible_upgradeToPq` then carries Q from the last Heze state to the first PQ state. -/
theorem appendedEligible_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    AppendedEligible pre post :=
  .of_size (Nat.le_of_eq (computeValidators_spec (upgradeToPq_validators ok)).1)

/-- Genesis gives Q at every index, with no premise.

The deposits append validators with no activation epoch, or credit balances.

A validator activated at genesis gets the genesis epoch as its eligibility epoch too. -/
theorem activatedEligible_initializeBeaconStateFromEth1 {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : fork = .phase0}
    {s : BeaconState preset fork}
    (computed : initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits
      phase0 = .ok s) : ActivatedEligible s := by
  obtain ⟨genesisTime, bodyRoot, deposited, activated, _, depositedOk, activatedOk, rfl⟩ :=
    initializeBeaconStateFromEth1_ok computed
  have empty : ActivatedEligible (emptyGenesisState (preset := preset) config
      (lt_altair_of_phase0 phase0) genesisTime eth1BlockHash deposits.size.toUInt64
      bodyRoot) := by
    intro _ _ read
    simp [emptyGenesisState] at read
  have afterDeposits : ActivatedEligible deposited := by
    refine foldlM_ok_invariant ActivatedEligible (fun _ _ _ held step => ?_) empty depositedOk
    simp only [genesisDeposit, bind_ok_iff] at step
    obtain ⟨_, _, deposited⟩ := step
    exact activatedEligible_processDeposit deposited (activatedEligible_of_data rfl held)
  have afterActivation : ActivatedEligible activated := by
    refine foldlM_ok_invariant ActivatedEligible (fun _ _ _ held step => ?_) afterDeposits
      activatedOk
    simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨validator, found, _, _, set⟩ := step
    refine EligibleKept.activatedEligible
      (.setValidatorAt (getValidatorAt_eq_ok_iff.mp found) set fun kept => ?_)
      (Nat.le_of_eq (sameSizes_setValidatorAt set).1) held
    split
    · exact fun _ => show GENESIS_EPOCH ≠ FAR_FUTURE_EPOCH by decide
    · exact assignedEligible_of_marks rfl rfl kept
  exact activatedEligible_of_data rfl afterActivation

/-! ## Controls -/

/-- Control, on arbitrary states: Q at old indices does not give Q at an appended index.

From a state with no validators, every step keeps Q at old indices, since there are none.

A state that holds an activated validator with no eligibility epoch still breaks Q. -/
theorem eligibleKept_misses_appended {post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} {w : Validator} (empty : s.validators.data.size = 0)
    (read : t.validators.data[0]? = some w)
    (activated : w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unassigned : w.activationEligibilityEpoch = FAR_FUTURE_EPOCH) :
    EligibleKept s t ∧ ¬ ActivatedEligible t := by
  refine ⟨fun i v found _ => ?_, fun held => held 0 w read activated unassigned⟩
  have := (Array.getElem?_eq_some_iff.mp found).1
  omega

/-- Control at an anchor one booking below FAR: the slot premise holds, so Q carries.

The end of the queue after the slot is `FAR_FUTURE_EPOCH - 1`, the last epoch below FAR. -/
theorem activatedEligible_advanceSlot_one_below (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t)
    (booked : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) =
      FAR_FUTURE_EPOCH - 1) (held : ActivatedEligible s) : ActivatedEligible t :=
  activatedEligible_advanceSlot pq live computed (by rw [booked]; decide) held

end EthLib.Consensus
