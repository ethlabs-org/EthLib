module

public import EthLib.Consensus.Proofs.Transition.EligibilityAssigned
public import EthLib.Consensus.Transition.Genesis
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
-- The epoch proof reads `eligibleKept_stage` and `EligibleKept.push`, private theorems there.
import all EthLib.Consensus.Proofs.Transition.EligibilityAssigned
import Batteries.Data.UInt

/-!
# Proofs: an appended validator meets Q

`EligibleKept` carries Q at old indices only, and says nothing of appended ones or genesis.

This module checks Q at each appended index and gives Q at genesis.

It composes Q for a PQ epoch, slot and block.

At PQ only a pending deposit appends, and needs no premise there.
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
    {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot} :
    AssignedEligible
      (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey vrfRoot) :=
  fun activated => absurd rfl activated

/-- Adding a validator from a deposit keeps Q at old indices and meets it at the new one. -/
theorem appendedEligible_addValidatorToRegistry {s t : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok t) :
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
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok t)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (appendedEligible_addValidatorToRegistry added).1
    (appendedEligible_addValidatorToRegistry added).2

/-- A write of other fields keeps Q. -/
private theorem activatedEligible_of_data {post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (same : t.validators.data = s.validators.data)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (.of_data same) (.of_size (Nat.le_of_eq (congrArg Array.size same)))

/-- A pending deposit meets Q at every appended index, with no premise.

It appends at most the new validator.

Neither a registration nor a top-up writes an activation epoch. -/
theorem appendedEligible_applyPendingDeposit {s t : BeaconState preset fork} {d : PendingDeposit}
    (run : applyPendingDeposit config checks s d = .ok t) : AppendedEligible s t :=
  (applyPendingDeposit_of (fun s t => EligibleKept s t ∧ AppendedEligible s t)
    (fun _ => ⟨.refl _, .of_size (Nat.le_refl _)⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.1 two.2⟩)
    (fun h => have same := congrArg (·.data) (increaseBalance_validators h)
      ⟨.of_data same, .of_size (Nat.le_of_eq (congrArg Array.size same))⟩)
    (fun h => appendedEligible_addValidatorToRegistry h)
    -- The exit write appends nothing to the added state.
    (fun {_ _ _ _ _ _ _ _ _ _ _} _ added position read _ written =>
      ⟨.of_exitAtOnce added position read written, .of_size (by
        rw [(exitAtOnce_spec added position read written).1,
          addValidatorToRegistry_validators_eq_push added]
        exact Nat.le_of_eq (by simp))⟩)
      run).2

/-- Before Electra, and in Electra and Heze outside PQ, a pending deposit keeps Q.

It changes nothing, credits a balance, or appends a validator with no activation epoch. -/
theorem activatedEligible_applyPendingDeposit {s t : BeaconState preset fork}
    {d : PendingDeposit} (computed : applyPendingDeposit config checks s d = .ok t)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (eligibleKept_applyPendingDeposit computed)
    (appendedEligible_applyPendingDeposit computed)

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

A validator activated after `cur`, with eligibility epoch `cur + 1`, meets Q.

`cur + 1 = FAR_FUTURE_EPOCH` forces its activation epoch to `FAR_FUTURE_EPOCH`. -/

/-- At the boundary, take an eligibility epoch `cur + 1` of `FAR_FUTURE_EPOCH`.

It leaves no room for an activation epoch after `cur` other than `FAR_FUTURE_EPOCH`. -/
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

/-! ## A PQ pending deposit appends a validator that meets Q, with no premise -/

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
  coreEntryBalance _ _ := Nat.le_refl _
  attestingSets _ _ := Nat.le_refl _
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

/-! ## A PQ epoch and a PQ slot keep Q, given old checkpoints below FAR

Every stage keeps Q at old indices, and only the deposit stage appends.

The registry stage needs a finalized epoch below FAR (`eligibleKept_processRegistryUpdates`).

The forms with the FAR premises, such as `BookedEligible`, stay as corollaries. -/

/-- Q kept at old indices and met at appended ones composes. -/
private theorem eligibleAppended_trans {middle last : Base.Fork} {s : BeaconState preset fork}
    {m : BeaconState preset middle} {t : BeaconState preset last}
    (one : EligibleKept s m ∧ AppendedEligible s m)
    (two : EligibleKept m t ∧ AppendedEligible m t) :
    EligibleKept s t ∧ AppendedEligible s t :=
  ⟨one.1.trans two.1, one.2.trans two.1 two.2⟩

/-- A step that keeps Q at old indices and appends nothing keeps Q at old and appended ones. -/
private theorem eligibleAppended_of_kept {s t : BeaconState preset fork} (kept : EligibleKept s t)
    (size : t.validators.data.size ≤ s.validators.data.size) :
    EligibleKept s t ∧ AppendedEligible s t :=
  ⟨kept, .of_size size⟩

/-- From PQ, the deposit stage keeps Q at old indices and meets it at appended ones. -/
theorem eligibleAppended_processPendingDeposits (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : EligibleKept s t ∧ AppendedEligible s t := by
  simp only [processPendingDepositsAtFork] at computed
  exact processPendingDeposits_of (fun s t => EligibleKept s t ∧ AppendedEligible s t)
    (fun _ => eligibleAppended_of_kept (.refl _) (Nat.le_refl _)) eligibleAppended_trans
    (fun ok => ⟨eligibleKept_applyPendingDeposit ok, appendedEligible_applyPendingDeposit ok⟩)
    (fun _ _ _ => eligibleAppended_of_kept (.of_data rfl) (Nat.le_refl _)) computed

/-- From PQ, each stage of an epoch keeps Q at old indices and meets it at appended ones.

Only the deposit stage appends validators. -/
private theorem eligibleAppended_stage (pq : .pq ≤ fork) {k : EpochStage}
    {s t : BeaconState preset fork}
    (finalized : k = .registry → s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (action : EpochStage.action config checks k s = .ok t) :
    EligibleKept s t ∧ AppendedEligible s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact eligibleAppended_processPendingDeposits pq edge
  refine eligibleAppended_of_kept (eligibleKept_stage pq deposits finalized action) ?_
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
  · exact sizeLeLaws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
  cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
  case justification =>
    exact Nat.le_of_eq
      (congrArg (·.data.size) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact Nat.le_refl _
  case participation => subst t; exact Nat.le_refl _
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

/-- From PQ, an epoch keeps Q at old indices and meets it at appended ones.

That needs old checkpoints below `FAR_FUTURE_EPOCH`. -/
theorem eligibleAppended_processEpoch (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    EligibleKept s t ∧ AppendedEligible s t :=
  processEpoch_of_stages_finalized (fun s t => EligibleKept s t ∧ AppendedEligible s t)
    (fun _ => eligibleAppended_of_kept (.refl _) (Nat.le_refl _)) eligibleAppended_trans
    (fun _ _ _ action finalized => eligibleAppended_stage pq finalized action) checkpoints
    computed

/-- From PQ, an epoch keeps Q, given old checkpoints below `FAR_FUTURE_EPOCH`. -/
theorem activatedEligible_processEpoch_pq (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := fun held =>
  held.of_kept (eligibleAppended_processEpoch pq checkpoints computed).1
    (eligibleAppended_processEpoch pq checkpoints computed).2

/-- From PQ, a slot keeps Q at old indices and meets it at appended ones.

That needs old checkpoints below `FAR_FUTURE_EPOCH`. -/
theorem eligibleAppended_advanceSlot (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    EligibleKept s t ∧ AppendedEligible s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : EligibleKept s run.cached ∧ AppendedEligible s run.cached :=
    eligibleAppended_of_kept (.of_data (by rw [cached]))
      (Nat.le_of_eq (congrArg Array.size
        (show run.cached.validators.data = s.validators.data by rw [cached])))
  have second : EligibleKept run.cached run.epoched ∧ AppendedEligible run.cached run.epoched := by
    obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact eligibleAppended_processEpoch pq (by rw [cached]; exact checkpoints) crossed
    · rw [same]
      exact eligibleAppended_of_kept (.refl _) (Nat.le_refl _)
  exact eligibleAppended_trans first (eligibleAppended_trans second
    (eligibleAppended_of_kept (.of_data rfl) (Nat.le_refl _)))

/-- From PQ, a slot keeps Q, given old checkpoints below `FAR_FUTURE_EPOCH`.

Q holds at the old indices and at each validator that the slot appends. -/
theorem activatedEligible_advanceSlot_pq (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := fun held =>
  held.of_kept (eligibleAppended_advanceSlot pq checkpoints computed).1
    (eligibleAppended_advanceSlot pq checkpoints computed).2

/-- At PQ, the registry stage keeps Q, given a finalized epoch below `FAR_FUTURE_EPOCH`.

It keeps Q at old indices and the size of the registry. -/
theorem activatedEligible_processRegistryUpdates_pq (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} (finalized : s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processRegistryUpdates config s = .ok t) :
    ActivatedEligible s → ActivatedEligible t := fun held =>
  held.of_kept (eligibleKept_processRegistryUpdates pq finalized computed)
    (.of_size (Nat.le_of_eq (sameSizes_processRegistryUpdates computed).1))

/-! ### Forms with the FAR premises, kept for compatibility -/

/-- The end of the queue moves on, and Q holds at old and appended indices if it ends below FAR.

Kept for compatibility; from PQ the second part holds given old checkpoints below FAR. -/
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

/-- The relation gives Q after the step from Q before it.

Kept for compatibility; from PQ, `activatedEligible_advanceSlot_pq` needs only the checkpoints.
-/
theorem activatedEligible {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (booked : BookedEligible electra s t)
    (below : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH)
    (held : ActivatedEligible s) : ActivatedEligible t :=
  held.of_kept (booked.2 below).1 (booked.2 below).2

end BookedEligible

/-- From PQ, the deposit stage is in the relation, given a PQ fork epoch below FAR.

Kept for compatibility: `eligibleAppended_processPendingDeposits` needs no premise. -/
theorem bookedEligible_processPendingDeposits (pq : .pq ≤ fork)
    (_live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : BookedEligible (Nat.le_trans (by decide) pq) s t :=
  ⟨(bookedKept_processPendingDeposits pq _live computed).1,
    fun _ => eligibleAppended_processPendingDeposits pq computed⟩

/-- From PQ, an epoch is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

Kept for compatibility: `eligibleAppended_processEpoch` needs only the checkpoints. -/
theorem bookedEligible_processEpoch (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    BookedEligible (Nat.le_trans (by decide) pq) s t :=
  ⟨(bookedKept_processEpoch pq live checkpoints computed).1,
    fun _ => eligibleAppended_processEpoch pq checkpoints computed⟩

/-- From PQ, a slot is in the relation, given a PQ fork epoch below `FAR_FUTURE_EPOCH`.

Kept for compatibility: `eligibleAppended_advanceSlot` needs only the checkpoints. -/
theorem bookedEligible_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t) :
    BookedEligible (Nat.le_trans (by decide) pq) s t :=
  ⟨(bookedKept_advanceSlot pq live checkpoints computed).1,
    fun _ => eligibleAppended_advanceSlot pq checkpoints computed⟩

-- `live` and `booked` stay so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From PQ, a slot keeps Q, given three premises.

One is a PQ fork epoch below `FAR_FUTURE_EPOCH`.

Another is old checkpoints below `FAR_FUTURE_EPOCH`.

The third is, after the slot, an end of the consolidation queue below `FAR_FUTURE_EPOCH`.

Kept for compatibility: `activatedEligible_advanceSlot_pq` needs only the checkpoints. -/
theorem activatedEligible_advanceSlot (pq : .pq ≤ fork)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {s t : BeaconState preset fork}
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t)
    (booked : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ActivatedEligible s → ActivatedEligible t :=
  activatedEligible_advanceSlot_pq pq checkpoints computed

/-! ## A PQ block appends no validator, and keeps Q with no premise -/

/-- From Izar, a block keeps the size of the registry.

Heze removes deposits from blocks.

PQ runs no exit, credential change or payload attestation in the block body. -/
theorem processBlock_validators_size_of_izar (pq : .izar ≤ fork)
    {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    t.validators.data.size = s.validators.data.size := by
  obtain ⟨input, last, started, operated, _, synced⟩ := processBlock_operationsInput computed
  have tail : t = last := by
    have late : ¬ (Fork.altair ≤ fork ∧ fork < .izar) := fun during =>
      absurd during.2 (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))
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

/-- From PQ, a block keeps the size of the registry. -/
theorem processBlock_validators_size (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t) :
    t.validators.data.size = s.validators.data.size :=
  processBlock_validators_size_of_izar (Nat.le_trans (by decide) pq) computed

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

/-! ## The interfaces: the upgrade to Izar and genesis -/

/-- The upgrade to Izar appends no validator, so it meets Q at every appended index.

`activatedEligible_upgradeToPq` then carries Q from the last Heze state to the first PQ state. -/
theorem appendedEligible_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    AppendedEligible pre post :=
  .of_size (Nat.le_of_eq (upgradeToIzar_validators_size ok))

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
    (checkpoints : s.previousJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.currentJustifiedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH ∧
      s.finalizedCheckpoint.epoch ≠ FAR_FUTURE_EPOCH)
    (computed : advanceSlot config checks s = .ok t)
    (booked : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) =
      FAR_FUTURE_EPOCH - 1) (held : ActivatedEligible s) : ActivatedEligible t :=
  activatedEligible_advanceSlot pq live checkpoints computed (by rw [booked]; decide) held

end EthLib.Consensus
