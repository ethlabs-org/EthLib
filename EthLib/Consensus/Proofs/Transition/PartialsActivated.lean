module

public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.ValidatorStep
-- Reuse the queue frames of the block operations.
import all EthLib.Consensus.Proofs.Transition.EffectiveFall
-- Reuse the registry lifecycle of a partial withdrawal and of an exit request.
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle
-- Reuse the departure-queue frames of the Electra upgrade's two folds.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames

/-!
# Each queued partial withdrawal names an activated validator

A withdrawal request is accepted only from an active validator, so the entry it queues names one.

Later steps keep the queue's entries or drop them, and keep each assigned activation: task 496.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace PartialLedger

/-! ## The invariant -/

/-- Each queued partial withdrawal names a validator activated by the state's epoch. -/
def PartialsActivated {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s

/-- **A step whose queue only drops entries keeps `PartialsActivated`.**

The registry keeps each assigned activation, or lowers it to a bound below it.

The epoch does not go back. -/
theorem PartialsActivated.of_subset {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {bound : Epoch} (held : PartialsActivated s)
    (queue : ∀ et : .pectra ≤ h, ∃ es : .pectra ≤ f,
      ∀ entry ∈ (t.pendingPartialWithdrawals et).data.toList,
        entry ∈ (s.pendingPartialWithdrawals es).data.toList)
    (life : RegistryLifecycleTo bound s t) (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    PartialsActivated t := by
  intro et entry member
  obtain ⟨es, sub⟩ := queue et
  obtain ⟨v, found, assigned, early⟩ := held es entry (sub entry member)
  obtain ⟨later, laterFound, step⟩ := life.validators _ v found
  refine ⟨later, laterFound, ?_⟩
  rcases step.activationEpoch assigned with same | ⟨below, lowered⟩
  · rw [same]
    exact ⟨assigned, UInt64.le_trans early epoch⟩
  · rw [lowered]
    have far := UInt64.lt_iff_toNat_lt.mp below
    have top : v.activationEpoch.toNat ≤ FAR_FUTURE_EPOCH.toNat := by
      have := v.activationEpoch.toNat_lt
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    refine ⟨fun eq => ?_, UInt64.le_trans (UInt64.le_of_lt below) (UInt64.le_trans early epoch)⟩
    rw [eq] at far
    omega

/-- A validator allowed to request a withdrawal is activated by the state's epoch.

It is active now, and its exit is the far future, so its activation is not. -/
theorem canRequest_activated {fork : Fork} {s : BeaconState preset fork} {v : Validator}
    (allowed : canRequest config s v = .ok true) :
    v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch s := by
  unfold canRequest at allowed
  simp only [bind, Except.bind, pure, Except.pure] at allowed
  split at allowed
  · cases allowed
  · rename_i guard
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false,
      Decidable.not_not] at guard
    obtain ⟨active, open_⟩ := guard
    simp only [isActiveValidatorAtFork, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at active
    have below := UInt64.lt_iff_toNat_lt.mp (open_ ▸ active.2)
    refine ⟨fun far => ?_, active.1⟩
    have := UInt64.le_iff_toNat_le.mp active.1
    rw [far] at this
    omega

/-! ## The stages of a block -/

/-- A stage of a block: it keeps the slot and the registry's lifecycle, and the invariant. -/
private def Keeps {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ RegistryLifecycle s t ∧ (PartialsActivated s → PartialsActivated t)

private theorem Keeps.refl {fork : Fork} (s : BeaconState preset fork) : Keeps s s :=
  ⟨rfl, .refl s, id⟩

private theorem Keeps.trans {fork : Fork} {s t u : BeaconState preset fork}
    (one : Keeps s t) (two : Keeps t u) : Keeps s u :=
  ⟨two.1.trans one.1, one.2.1.trans two.2.1, two.2.2 ∘ one.2.2⟩

private theorem Keeps.foldlM {fork : Fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s a t, step s a = .ok t → Keeps s t)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM step s = .ok t) : Keeps s t :=
  foldlM_ok_rel Keeps Keeps.refl Keeps.trans keeps ok

/-- A stage that only drops queue entries, and keeps the slot and the lifecycle. -/
private theorem Keeps.of_sub {fork : Fork} {s t : BeaconState preset fork}
    (slot : t.slot = s.slot) (life : RegistryLifecycle s t)
    (queue : ∀ e : .pectra ≤ fork, ∀ entry ∈ (t.pendingPartialWithdrawals e).data.toList,
      entry ∈ (s.pendingPartialWithdrawals e).data.toList) : Keeps s t := by
  refine ⟨slot, life, fun held => held.of_subset (fun e => ⟨e, queue e⟩) (life.lifecycleTo 0) ?_⟩
  simp only [getCurrentEpoch, slot]
  exact UInt64.le_refl _

/-- A stage that keeps the queue, the slot and the lifecycle. -/
private theorem Keeps.of_same {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) (life : RegistryLifecycle s t) (slot : t.slot = s.slot) :
    Keeps s t :=
  .of_sub slot life fun e entry member => by rwa [same e] at member

/-- A stage that changes no field of the invariant, nor the slot. -/
private theorem Keeps.of_fields {fork : Fork} {s t : BeaconState preset fork}
    (validators : t.validators = s.validators) (same : PartialsSame s t)
    (slot : t.slot = s.slot) : Keeps s t :=
  .of_same same (.of_data (by rw [validators])) slot

/-! ## The one stage that appends: a partial withdrawal request -/

/-- A queued partial withdrawal request keeps the queue, or appends an entry for its validator. -/
private theorem requestPartialWithdrawal_queue {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    ∀ e : .pectra ≤ fork, ∀ entry ∈ (t.pendingPartialWithdrawals e).data.toList,
      entry ∈ (s.pendingPartialWithdrawals e).data.toList ∨ entry.validatorIndex = index := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨balance, _, kept, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨queued, epoch⟩, called, withdrawable, delayed, pending, appended, rfl⟩ := ok
    have queue : queued.pendingPartialWithdrawals electra =
        s.pendingPartialWithdrawals electra := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    intro e entry member
    simp only [appendWithinLimit_data appended, Array.toList_push, queue, List.mem_append,
      List.mem_singleton] at member
    rcases member with old | rfl
    · exact .inl old
    · exact .inr rfl
  · cases ok
    exact fun _ entry member => .inl member

/-- **A withdrawal request keeps the invariant.**

An entry it appends names the validator the request names, which `canRequest` finds active. -/
private theorem keeps_processWithdrawalRequest {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : Keeps s t := by
  have slot := (frame_processWithdrawalRequest ok).slot
  have life := registryLifecycle_processWithdrawalRequest_atFork ok
  refine ⟨slot, life, fun held => ?_⟩
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ |
    ⟨index, v, owed, accepted, withdrawn⟩
  · exact held
  · exact ((Keeps.of_same (partialsSame_initiateValidatorExit exited) life slot).2.2) held
  intro e entry member
  -- An old entry's validator, or the requester, is activated at `s`, and the lifecycle keeps it.
  have activated : ∃ w, s.validators.data[entry.validatorIndex.toNat]? = some w ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ w.activationEpoch ≤ getCurrentEpoch s := by
    rcases requestPartialWithdrawal_queue withdrawn e entry member with old | named
    · exact held e entry old
    · rw [named]
      exact ⟨v, accepted.found, canRequest_activated accepted.allowed⟩
  obtain ⟨w, found, assigned, early⟩ := activated
  obtain ⟨later, laterFound, kept⟩ := life.validators _ w found
  refine ⟨later, laterFound, ?_⟩
  rw [kept.activationEpoch assigned, epoch]
  exact ⟨assigned, early⟩

/-- From Electra to Fulu, a block's execution requests keep the invariant. -/
private theorem keeps_processExecutionRequests {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : Keeps s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := ok
  have first := Keeps.foldlM (fun _ _ _ called =>
    .of_same (.of_frame fun e => depositRequest_departureQueues e called)
      (registryLifecycle_processDepositRequest called)
      (frame_processDepositRequest called).slot) deposits
  have second := Keeps.foldlM (fun _ _ _ called => keeps_processWithdrawalRequest called)
    withdrawals
  have third := Keeps.foldlM (fun _ _ _ called =>
    .of_same (consolidationRequest_partialsSame called)
      (registryLifecycle_processConsolidationRequest called)
      (frame_processConsolidationRequest called).slot) consolidations
  exact first.trans (second.trans third)

/-- Every block operation keeps the invariant. -/
private theorem keepsLaws {fork : Fork} :
    BlockOperationLaws config checks (@Keeps preset fork) where
  refl := Keeps.refl
  trans := Keeps.trans
  proposerSlashing := fun ok => .of_same (proposerSlashing_partialsSame ok)
    (registryLifecycle_processProposerSlashing ok) (frame_processProposerSlashing ok).slot
  attesterSlashing := fun ok => .of_same (attesterSlashing_partialsSame ok)
    (registryLifecycle_processAttesterSlashing ok) (frame_processAttesterSlashing ok).slot
  attestation := fun ok => .of_same (.of_frame fun e => attestation_departureQueues e ok)
    (registryLifecycle_processAttestation ok) (frame_processAttestation ok).slot
  deposit := fun ok => .of_same (.of_frame fun e => deposit_departureQueues e ok)
    (registryLifecycle_processDeposit ok) (frame_processDeposit ok).slot
  initiateValidatorExit := fun ok => .of_same (partialsSame_initiateValidatorExit ok)
    (registryLifecycle_initiateValidatorExit ok) (frame_initiateValidatorExit ok).slot
  setValidatorAt := by
    intro _ _ _ _ _ _ found set _ written
    subst written
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact .of_same (fun _ => rfl) (.setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩) rfl
  executionRequests := keeps_processExecutionRequests

/-- From Gloas, the requests of a full parent keep the invariant. -/
private theorem keeps_parentRequests {fork : Fork}
    {s settled deposited withdrawn consolidated builderDeposited exited : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    (settledOk : settleParentPayment s gloas = .ok settled)
    (depositsOk : requests.deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn)
    (consolidationsOk : requests.consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok consolidated)
    (buildersOk : (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) consolidated = .ok builderDeposited)
    (exitsOk : (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited) :
    Keeps s exited := by
  have settledEq := settleParentPayment_eq settledOk
  have first : Keeps s settled :=
    .of_fields (by rw [settledEq]) (fun _ => by rw [settledEq]) (by rw [settledEq])
  have deposits := Keeps.foldlM (fun _ _ _ called =>
    .of_same (.of_frame fun e => depositRequest_departureQueues e called)
      (registryLifecycle_processDepositRequest called)
      (frame_processDepositRequest called).slot) depositsOk
  have withdrawals := Keeps.foldlM (fun _ _ _ called => keeps_processWithdrawalRequest called)
    withdrawalsOk
  have consolidations := Keeps.foldlM (fun _ _ _ called =>
    .of_same (consolidationRequest_partialsSame called)
      (registryLifecycle_processConsolidationRequest called)
      (frame_processConsolidationRequest called).slot) consolidationsOk
  have builders := Keeps.foldlM (fun _ _ _ called => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders called
    exact .of_fields rfl (fun _ => rfl) rfl) buildersOk
  have exits := Keeps.foldlM (fun _ _ _ called => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders called
    exact .of_fields rfl (fun _ => rfl) rfl) exitsOk
  exact first.trans (deposits.trans (withdrawals.trans (consolidations.trans
    (builders.trans exits))))

/-- **From Gloas, the parent's payload keeps the invariant.**

Its withdrawal requests are the only ones that can append an entry.

From Izar its voluntary exits and its sweep thresholds keep the queue. -/
private theorem keeps_parentPayload {fork : Fork} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : Keeps s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, -, settled, deposited, withdrawn, consolidated, builderDeposited, exited, _, _, bits,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩ |
    ⟨-, pq, applied⟩
  · exact .refl _
  · exact (keeps_parentRequests settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
      exitsOk).trans (.of_fields rfl (fun _ => rfl) rfl)
  · obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited,
      voluntarilyExited, requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, voluntaryOk, thresholdsOk, -, rfl⟩ :=
      applyParentExecutionPayload_ok_of_pq pq applied
    have exits := Keeps.foldlM (fun _ _ _ called => by
      rcases processVoluntaryExitRequest_cases called with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact .of_same (partialsSame_initiateValidatorExit exited)
          (registryLifecycle_initiateValidatorExit exited)
          (frame_initiateValidatorExit exited).slot) voluntaryOk
    -- A sweep threshold request keeps the epochs of the validator that it writes.
    have thresholds := Keeps.foldlM (fun _ _ _ called => by
      rcases processSetSweepThresholdRequest_frame called with rfl | ⟨position, -, rfl⟩
      · exact .refl _
      · exact .of_same (fun _ => rfl)
          (RegistryLifecycle.putValidator position.isLt ⟨fun _ => rfl, fun _ => rfl⟩) rfl)
      thresholdsOk
    exact (keeps_parentRequests settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
      exitsOk).trans (exits.trans (thresholds.trans (.of_fields rfl (fun _ => rfl) rfl)))

/-- The withdrawals pass drops a prefix of the queue and keeps the registry. -/
private theorem keeps_processBlockExecution {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) : Keeps s t := by
  refine .of_sub (frame_processBlockExecution ok).slot
    (.of_data (congrArg (·.data) (processBlockExecution_validators ok))) fun e entry member => ?_
  rcases blockExecution_departureQueues e ok with ⟨-, expected, -, frame⟩ | ⟨-, -, frame⟩
  · have queue := congrArg (·.2.2.2.2.toList) frame
    simp only [departureQueues] at queue
    rw [queue, updatePendingPartialWithdrawals_toList] at member
    exact List.mem_of_mem_drop member
  · have queue := congrArg (·.2.2.2.2.toList) frame
    simp only [departureQueues] at queue
    rwa [queue] at member

/-- **A block keeps the invariant, at every fork.** -/
private theorem keeps_processBlock {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) : Keeps s t :=
  keepsLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := Keeps.refl
        trans := Keeps.trans
        parentPayload := keeps_parentPayload
        header := fun ok => by
          obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
          exact .of_fields rfl (fun _ => rfl) rfl
        execution := keeps_processBlockExecution
        randao := fun ok => by
          obtain ⟨_, rfl⟩ := processRandao_eq ok
          exact .of_fields rfl (fun _ => rfl) rfl
        eth1 := fun ok => by
          obtain ⟨-, -, rest⟩ := processEth1Data_eq ok
          exact .of_fields (by rw [← rest]) (fun _ => by rw [← rest]) (by rw [← rest]) }
      started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact .of_fields rfl (fun _ => rfl) rfl) ok

/-- **A block keeps each queued partial withdrawal's validator activated, at every fork.** -/
theorem processBlock_partialsActivated {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) (held : PartialsActivated s) :
    PartialsActivated t :=
  (keeps_processBlock ok).2.2 held

/-! ## Slots and upgrades -/

/-- Each queue entry of `t` is an entry of the queue of `s`, which may be of an earlier fork. -/
private def Carried {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  ∀ et : .pectra ≤ h, ∀ entry ∈ (t.pendingPartialWithdrawals et).data.toList,
    ∃ es : .pectra ≤ f, entry ∈ (s.pendingPartialWithdrawals es).data.toList

private theorem Carried.trans {f g h : Fork} {s : BeaconState preset f}
    {m : BeaconState preset g} {t : BeaconState preset h} (one : Carried s m)
    (two : Carried m t) : Carried s t := fun et entry member => by
  obtain ⟨em, inM⟩ := two et entry member
  exact one em entry inM

/-- A state whose queue entries come from an activated queue, with the registry kept or lowered. -/
private theorem PartialsActivated.of_carried {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {bound : Epoch} (held : PartialsActivated s)
    (queue : Carried s t) (life : RegistryLifecycleTo bound s t)
    (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) : PartialsActivated t := by
  intro et entry member
  obtain ⟨es, old⟩ := queue et entry member
  obtain ⟨v, found, assigned, early⟩ := held es entry old
  obtain ⟨later, laterFound, step⟩ := life.validators _ v found
  refine ⟨later, laterFound, ?_⟩
  rcases step.activationEpoch assigned with same | ⟨below, lowered⟩
  · rw [same]
    exact ⟨assigned, UInt64.le_trans early epoch⟩
  · rw [lowered]
    have far := UInt64.lt_iff_toNat_lt.mp below
    have top : v.activationEpoch.toNat ≤ FAR_FUTURE_EPOCH.toNat := by
      have := v.activationEpoch.toNat_lt
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    refine ⟨fun eq => ?_, UInt64.le_trans (UInt64.le_of_lt below) (UInt64.le_trans early epoch)⟩
    rw [eq] at far
    omega

/-- The upgrade to Electra starts an empty queue: its two folds keep it. -/
private theorem upgradeToElectra_partials {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (ok : upgradeToElectra config pre = .ok post) :
    (post.pendingPartialWithdrawals (by decide)).data = #[] := by
  simp only [upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := ok
  have one := foldlM_ok_invariant
    (fun u => (departureQueues (by decide) u).2.2.2.2 = #[])
    (fun a i b kept step => by
      rw [DirectSafety.preActivation_departureQueues (by decide) step]
      exact kept)
    (by simp [departureQueues, carryFields, carryList, show ¬ Fork.pectra ≤ .dencun by decide])
    queued
  have two := foldlM_ok_invariant
    (fun u => (departureQueues (by decide) u).2.2.2.2 = #[])
    (fun a i b kept step => by
      rw [DirectSafety.compoundingExcess_departureQueues (by decide) step]
      exact kept)
    one compounded
  simpa [departureQueues] using two

/-- The merged upgrade to Izar carries the queue of the Heze state. -/
private theorem upgradeToIzarMerged_partials {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    (post.pendingPartialWithdrawals (by decide)).data =
      (pre.pendingPartialWithdrawals (by decide)).data := by
  obtain ⟨_, _, midOk, -, rfl⟩ := upgradeToIzarMerged_redraw ok
  clear ok
  unfold upgradeToIzarMergedLookahead at midOk
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp midOk
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rfl

/-- The upgrade to Izar only removes entries from the queue of partial withdrawals. -/
private theorem upgradeToIzar1880_partials {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    {entry : PendingPartialWithdrawal}
    (member : entry ∈ (post.pendingPartialWithdrawals (by decide)).data.toList) :
    entry ∈ (pre.pendingPartialWithdrawals (by decide)).data.toList := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, ⟨_, _, _⟩, -, _, -, _, -, _, -, partials, filtered, _, -, updated, updatedOk,
    sets, setsOk, _, -, _, -, rfl⟩ := ok
  have queue : (sets.pendingPartialWithdrawals (by decide)).data = partials := by
    rw [upgradeAttestingSets_frame setsOk, processEffectiveBalanceUpdates_frame updatedOk]
  change entry ∈ (sets.pendingPartialWithdrawals (by decide)).data.toList at member
  rw [queue] at member
  rw [← Array.toArray_toList (xs := (pre.pendingPartialWithdrawals (by decide)).data),
    List.filterM_toArray] at filtered
  obtain ⟨_, kept, rfl⟩ := map_ok_iff.mp filtered
  exact mem_of_filterM_ok kept member

/-- **Each upgrade carries the queue, or starts an empty one at Electra.**

So no upgrade appends to the queue. -/
private theorem carried_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : Carried pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, -, rfl⟩ := ok
    exact fun et => ((by decide : ¬ Fork.pectra ≤ .altair) et).elim
  · subst ok
    exact fun et => ((by decide : ¬ Fork.pectra ≤ .bellatrix) et).elim
  · subst ok
    exact fun et => ((by decide : ¬ Fork.pectra ≤ .shapella) et).elim
  · subst ok
    exact fun et => ((by decide : ¬ Fork.pectra ≤ .dencun) et).elim
  · obtain ⟨_, upgraded, rfl⟩ := ok
    intro et entry member
    have empty := upgradeToElectra_partials upgraded
    simp [empty] at member
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨lookahead, -, final⟩ := bind_ok_iff.mp upgraded
    cases final
    intro et entry member
    exact ⟨(by decide : Fork.pectra ≤ .pectra), by simpa [carryFields, carryList] using member⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨⟨builders, deposits, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    intro et entry member
    refine ⟨(by decide : Fork.pectra ≤ .fusaka), ?_⟩
    have carried := (upgradeFields_lists (config := config) state root).2.2.2.1
    simpa [carried] using member
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro et entry member
    refine ⟨(by decide : Fork.pectra ≤ .glamsterdam), ?_⟩
    have carried := (upgradeHezeFields_lists (config := config) state).2.2.2.2.2.2.1
    simpa [carried] using member
  · obtain ⟨_, upgraded, rfl⟩ := ok
    intro et entry member
    exact ⟨(by decide : Fork.pectra ≤ .hegota), upgradeToIzar1880_partials upgraded member⟩

/-- **A slot keeps the invariant, across any upgrade due at it.** -/
private theorem advanceSlotAcross_partialsActivated {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (held : PartialsActivated x.state) :
    PartialsActivated y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have slot : Carried x.state advanced := by
    intro et entry member
    by_cases altair : .altair ≤ x.fork
    · exact ⟨et, by rwa [partialsSame_advanceSlot altair slotOk et] at member⟩
    · exact absurd (Nat.le_trans (by decide) et) altair
  have rest := processUpgrades_induction
    (property := fun post => Carried x.state post.state)
    (fun before stepOk => before.trans (carried_upgradeNext stepOk)) slot upgrades
  exact held.of_carried rest (RegistryLifecycleTo.chainStep (.slot ok))
    (currentEpoch_le_of_chainSteps (.single (.slot ok)))


end PartialLedger

/-! ## Runs -/

/-- **Each step of a run keeps the invariant.** -/
theorem Step.partialsActivated {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (held : PartialLedger.PartialsActivated x.state) : PartialLedger.PartialsActivated y.state := by
  cases step with
  | slot ok => exact PartialLedger.advanceSlotAcross_partialsActivated ok held
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact PartialLedger.processBlock_partialsActivated blockRun.processedOk held

/-- **A run keeps the invariant.** -/
theorem Run.partialsActivated_of {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (held : PartialLedger.PartialsActivated x.state) : PartialLedger.PartialsActivated y.state := by
  induction run with
  | nil => exact held
  | snoc pre step ih => exact step.partialsActivated ih

/-- **Every state reached from genesis holds the invariant.**

Each queued partial withdrawal names a validator with an assigned activation by the state's epoch.

Genesis is a Phase 0 state, which has no queue. -/
theorem Run.partialsActivated {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) :
    PartialLedger.PartialsActivated x.state :=
  run.partialsActivated_of fun electra => by
    rw [genesis.phase0] at electra
    exact absurd electra (by decide)

/-- **Every state reached from genesis has its queued partials assigned, at every fork.**

It extends `Internal.CapStep.run`'s assignment, which holds only before Gloas. -/
theorem Run.partialsAssigned {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) :
    Internal.AssignedPartials x.state := fun electra entry member => by
  obtain ⟨v, found, assigned, -⟩ := run.partialsActivated genesis electra entry member
  exact ⟨v, found, assigned⟩

end EthLib.Consensus
