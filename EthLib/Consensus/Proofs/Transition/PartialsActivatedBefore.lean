module

public import EthLib.Consensus.Proofs.Transition.PartialsActivated
public import EthLib.Base.Proofs.FilterM
-- Reuse the block walkers, the queue frames and the upgrade carries of task 496, part 1.
import all EthLib.Consensus.Proofs.Transition.PartialsActivated
import all EthLib.Consensus.Proofs.Transition.EffectiveFall
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Each queued partial withdrawal names a validator activated before the entry can be paid

A withdrawal request is accepted only from a validator active at the request's epoch.

The entry it queues becomes withdrawable after an exit epoch, which is later than that epoch.

Later steps keep the queue's entries or drop them, and keep or lower each assigned activation.

So the named validator's activation stays below the entry's withdrawable epoch: task 496, leaf 1.

Part 1 (`PartialsActivated`) bounds the activation by the state's epoch. This bound is strict.
-/

@[expose] public section

namespace EthLib.Base

variable {ε α : Type}

/-- **A filter over an array in `Except` that succeeds keeps only elements of the array.**

It is `mem_of_filterM_ok` for lists, read through the array's list. -/
theorem Array.mem_of_filterM_ok {test : α → Except ε Bool} {array out : Array α}
    (computed : array.filterM test = .ok out) {value : α} (member : value ∈ out) :
    value ∈ array := by
  -- Core reads an array's filter as the filter of its list (`Array.toList_filterM`).
  have listed : array.toList.filterM test = .ok out.toList := by
    rw [← Array.toList_filterM, computed]
    rfl
  exact Array.mem_toList_iff.mp
    (EthLib.Base.mem_of_filterM_ok listed (Array.mem_toList_iff.mpr member))

end EthLib.Base

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace PartialLedger

/-! ## The invariant -/

/-- Each queued partial withdrawal names a validator activated before the entry is withdrawable. -/
def PartialsActivatedBefore {fork : Fork} (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ entry ∈ (s.pendingPartialWithdrawals electra).data.toList,
    ∃ v, s.validators.data[entry.validatorIndex.toNat]? = some v ∧
      v.activationEpoch < entry.withdrawableEpoch

/-- An activation below some epoch is not the far future one, so it is assigned. -/
private theorem activation_ne_far {v : Validator} {epoch : Epoch}
    (before : v.activationEpoch < epoch) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
  have top := epoch.toNat_lt
  have low := UInt64.lt_iff_toNat_lt.mp before
  rw [far] at low
  change (2 ^ 64 - 1 : Nat) < _ at low
  omega

/-- **A state whose queue entries all come from an earlier queue keeps the invariant.**

The registry keeps each assigned activation, or lowers it to a bound below it.

The entries themselves are unchanged, so no epoch is read. -/
theorem PartialsActivatedBefore.of_subset {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {bound : Epoch} (held : PartialsActivatedBefore s)
    (queue : ∀ et : .pectra ≤ h, ∃ es : .pectra ≤ f,
      ∀ entry ∈ (t.pendingPartialWithdrawals et).data.toList,
        entry ∈ (s.pendingPartialWithdrawals es).data.toList)
    (life : RegistryLifecycleTo bound s t) : PartialsActivatedBefore t := by
  intro et entry member
  obtain ⟨es, sub⟩ := queue et
  obtain ⟨v, found, before⟩ := held es entry (sub entry member)
  obtain ⟨later, laterFound, step⟩ := life.validators _ v found
  exact ⟨later, laterFound,
    UInt64.lt_of_le_of_lt (step.activation_le (activation_ne_far before)) before⟩

/-- **A queue that a successful filter keeps from an earlier queue keeps the invariant.**

The filter may read anything; it only drops entries (`Array.mem_of_filterM_ok`).

The registry keeps each assigned activation, or lowers it to a bound below it. -/
theorem PartialsActivatedBefore.of_filterM {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {bound : Epoch} {ε : Type}
    {test : PendingPartialWithdrawal → Except ε Bool} (held : PartialsActivatedBefore s)
    (filtered : ∀ et : .pectra ≤ h, ∃ es : .pectra ≤ f,
      (s.pendingPartialWithdrawals es).data.filterM test =
        .ok (t.pendingPartialWithdrawals et).data)
    (life : RegistryLifecycleTo bound s t) : PartialsActivatedBefore t :=
  held.of_subset (fun et => by
    obtain ⟨es, ok⟩ := filtered et
    exact ⟨es, fun entry member => Array.mem_toList_iff.mpr
      (Base.Array.mem_of_filterM_ok ok (Array.mem_toList_iff.mp member))⟩) life

/-! ## The stages of a block -/

/-- A stage of a block: it keeps the slot and the registry's lifecycle, and the invariant. -/
private def KeepsBefore {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ RegistryLifecycle s t ∧
    (PartialsActivatedBefore s → PartialsActivatedBefore t)

private theorem KeepsBefore.refl {fork : Fork} (s : BeaconState preset fork) : KeepsBefore s s :=
  ⟨rfl, .refl s, id⟩

private theorem KeepsBefore.trans {fork : Fork} {s t u : BeaconState preset fork}
    (one : KeepsBefore s t) (two : KeepsBefore t u) : KeepsBefore s u :=
  ⟨two.1.trans one.1, one.2.1.trans two.2.1, two.2.2 ∘ one.2.2⟩

private theorem KeepsBefore.foldlM {fork : Fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ s a t, step s a = .ok t → KeepsBefore s t)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM step s = .ok t) : KeepsBefore s t :=
  foldlM_ok_rel KeepsBefore KeepsBefore.refl KeepsBefore.trans keeps ok

/-- A stage that only drops queue entries, and keeps the slot and the lifecycle. -/
private theorem KeepsBefore.of_sub {fork : Fork} {s t : BeaconState preset fork}
    (slot : t.slot = s.slot) (life : RegistryLifecycle s t)
    (queue : ∀ e : .pectra ≤ fork, ∀ entry ∈ (t.pendingPartialWithdrawals e).data.toList,
      entry ∈ (s.pendingPartialWithdrawals e).data.toList) : KeepsBefore s t :=
  ⟨slot, life, fun held => held.of_subset (fun e => ⟨e, queue e⟩) (life.lifecycleTo 0)⟩

/-- A stage that keeps the queue, the slot and the lifecycle. -/
private theorem KeepsBefore.of_same {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) (life : RegistryLifecycle s t) (slot : t.slot = s.slot) :
    KeepsBefore s t :=
  .of_sub slot life fun e entry member => by rwa [same e] at member

/-- A stage that changes no field of the invariant, nor the slot. -/
private theorem KeepsBefore.of_fields {fork : Fork} {s t : BeaconState preset fork}
    (validators : t.validators = s.validators) (same : PartialsSame s t)
    (slot : t.slot = s.slot) : KeepsBefore s t :=
  .of_same same (.of_data (by rw [validators])) slot

/-! ## The one stage that appends: a partial withdrawal request -/

/-- **A queued partial withdrawal request keeps the queue, or appends an entry for its validator.**

The appended entry becomes withdrawable after the request's epoch: its exit epoch is later. -/
private theorem requestPartialWithdrawal_queue_after {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    ∀ e : .pectra ≤ fork, ∀ entry ∈ (t.pendingPartialWithdrawals e).data.toList,
      entry ∈ (s.pendingPartialWithdrawals e).data.toList ∨
        (entry.validatorIndex = index ∧ getCurrentEpoch s < entry.withdrawableEpoch) := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨balance, _, kept, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨queued, epoch⟩, called, withdrawable, delayed, pending, appended, rfl⟩ := ok
    have queue : queued.pendingPartialWithdrawals electra =
        s.pendingPartialWithdrawals electra := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    -- The exit epoch is past the current epoch, and the delay only adds to it.
    have first := (computeExitEpochAndUpdateChurn_first called).1
    have sum := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp delayed)).2
    dsimp only at sum
    have later : getCurrentEpoch s < withdrawable := by
      rw [UInt64.lt_iff_toNat_lt, sum]
      omega
    intro e entry member
    simp only [appendWithinLimit_data appended, Array.toList_push, queue, List.mem_append,
      List.mem_singleton] at member
    rcases member with old | rfl
    · exact .inl old
    · exact .inr ⟨rfl, later⟩
  · cases ok
    exact fun _ entry member => .inl member

/-- **A withdrawal request keeps the invariant.**

An entry it appends names the validator the request names, which `canRequest` finds active.

Its activation is at most the request's epoch, which is below the entry's withdrawable epoch. -/
private theorem keepsBefore_processWithdrawalRequest {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : KeepsBefore s t := by
  have slot := (frame_processWithdrawalRequest ok).slot
  have life := registryLifecycle_processWithdrawalRequest_atFork ok
  refine ⟨slot, life, fun held => ?_⟩
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ |
    ⟨index, v, owed, accepted, withdrawn⟩
  · exact held
  · exact ((KeepsBefore.of_same (partialsSame_initiateValidatorExit exited) life slot).2.2) held
  intro e entry member
  -- An old entry's validator, or the requester, is activated before the entry is withdrawable.
  have before : ∃ w, s.validators.data[entry.validatorIndex.toNat]? = some w ∧
      w.activationEpoch < entry.withdrawableEpoch := by
    rcases requestPartialWithdrawal_queue_after withdrawn e entry member with old | ⟨named, later⟩
    · exact held e entry old
    · rw [named]
      exact ⟨v, accepted.found,
        UInt64.lt_of_le_of_lt (canRequest_activated accepted.allowed).2 later⟩
  obtain ⟨w, found, early⟩ := before
  obtain ⟨later, laterFound, kept⟩ := life.validators _ w found
  exact ⟨later, laterFound, by rw [kept.activationEpoch (activation_ne_far early)]; exact early⟩

/-- From Electra to Fulu, a block's execution requests keep the invariant. -/
private theorem keepsBefore_processExecutionRequests {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : KeepsBefore s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := ok
  have first := KeepsBefore.foldlM (fun _ _ _ called =>
    .of_same (.of_frame fun e => depositRequest_departureQueues e called)
      (registryLifecycle_processDepositRequest called)
      (frame_processDepositRequest called).slot) deposits
  have second := KeepsBefore.foldlM
    (fun _ _ _ called => keepsBefore_processWithdrawalRequest called) withdrawals
  have third := KeepsBefore.foldlM (fun _ _ _ called =>
    .of_same (consolidationRequest_partialsSame called)
      (registryLifecycle_processConsolidationRequest called)
      (frame_processConsolidationRequest called).slot) consolidations
  exact first.trans (second.trans third)

/-- Every block operation keeps the invariant. -/
private theorem keepsBeforeLaws {fork : Fork} :
    BlockOperationLaws config checks (@KeepsBefore preset fork) where
  refl := KeepsBefore.refl
  trans := KeepsBefore.trans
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
  executionRequests := keepsBefore_processExecutionRequests

/-- From Gloas, the requests of a full parent keep the invariant. -/
private theorem keepsBefore_parentRequests {fork : Fork}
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
    KeepsBefore s exited := by
  have settledEq := settleParentPayment_eq settledOk
  have first : KeepsBefore s settled :=
    .of_fields (by rw [settledEq]) (fun _ => by rw [settledEq]) (by rw [settledEq])
  have deposits := KeepsBefore.foldlM (fun _ _ _ called =>
    .of_same (.of_frame fun e => depositRequest_departureQueues e called)
      (registryLifecycle_processDepositRequest called)
      (frame_processDepositRequest called).slot) depositsOk
  have withdrawals := KeepsBefore.foldlM
    (fun _ _ _ called => keepsBefore_processWithdrawalRequest called) withdrawalsOk
  have consolidations := KeepsBefore.foldlM (fun _ _ _ called =>
    .of_same (consolidationRequest_partialsSame called)
      (registryLifecycle_processConsolidationRequest called)
      (frame_processConsolidationRequest called).slot) consolidationsOk
  have builders := KeepsBefore.foldlM (fun _ _ _ called => by
    obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders called
    exact .of_fields rfl (fun _ => rfl) rfl) buildersOk
  have exits := KeepsBefore.foldlM (fun _ _ _ called => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders called
    exact .of_fields rfl (fun _ => rfl) rfl) exitsOk
  exact first.trans (deposits.trans (withdrawals.trans (consolidations.trans
    (builders.trans exits))))

/-- **From Gloas, the parent's payload keeps the invariant.**

Its withdrawal requests are the only ones that can append an entry.

From PQ its preregistrations and exit requests keep the queue. -/
private theorem keepsBefore_parentPayload {fork : Fork} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    KeepsBefore s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, -, settled, deposited, withdrawn, consolidated, builderDeposited, exited, _, _, bits,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩ |
    ⟨-, pq, applied⟩
  · exact .refl _
  · exact (keepsBefore_parentRequests settledOk depositsOk withdrawalsOk consolidationsOk
      buildersOk exitsOk).trans (.of_fields rfl (fun _ => rfl) rfl)
  · obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, preregistered,
      builderPreregistered, requested, bits, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, preregisteredOk, builderPreregisteredOk,
      requestedOk, -, rfl⟩ := applyParentExecutionPayload_ok_of_pq pq applied
    have validators := KeepsBefore.foldlM (fun _ _ _ called => by
      obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq called
      exact .of_fields rfl (fun _ => rfl) rfl) preregisteredOk
    have builders := KeepsBefore.foldlM (fun _ _ _ called => by
      obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq called
      exact .of_fields rfl (fun _ => rfl) rfl) builderPreregisteredOk
    have exits := KeepsBefore.foldlM (fun _ _ _ called => by
      rcases processVoluntaryExitRequest_cases called with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact .of_same (partialsSame_initiateValidatorExit exited)
          (registryLifecycle_initiateValidatorExit exited)
          (frame_initiateValidatorExit exited).slot) requestedOk
    exact (keepsBefore_parentRequests settledOk depositsOk withdrawalsOk consolidationsOk
      buildersOk exitsOk).trans (validators.trans (builders.trans (exits.trans
        (.of_fields rfl (fun _ => rfl) rfl))))

/-- The withdrawals pass drops a prefix of the queue and keeps the registry. -/
private theorem keepsBefore_processBlockExecution {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    KeepsBefore s t := by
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
theorem processBlock_partialsActivatedBefore {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) (held : PartialsActivatedBefore s) :
    PartialsActivatedBefore t :=
  (keepsBeforeLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := KeepsBefore.refl
        trans := KeepsBefore.trans
        parentPayload := keepsBefore_parentPayload
        header := fun ok => by
          obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
          exact .of_fields rfl (fun _ => rfl) rfl
        execution := keepsBefore_processBlockExecution
        randao := fun ok => by
          obtain ⟨_, rfl⟩ := processRandao_eq ok
          exact .of_fields rfl (fun _ => rfl) rfl
        eth1 := fun ok => by
          obtain ⟨-, -, rest⟩ := processEth1Data_eq ok
          exact .of_fields (by rw [← rest]) (fun _ => by rw [← rest]) (by rw [← rest]) }
      started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact .of_fields rfl (fun _ => rfl) rfl) ok).2.2 held

/-! ## Slots and upgrades -/

/-- **The merged PQ upgrade keeps the invariant: its queue is the Heze state's.**

The upgrade keeps or lowers each assigned activation (`RegistryLifecycleTo`). -/
theorem upgradeToPqMerged_partialsActivatedBefore {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} {bound : Epoch} (ok : upgradeToPqMerged config pre = .ok post)
    (life : RegistryLifecycleTo bound pre post) (held : PartialsActivatedBefore pre) :
    PartialsActivatedBefore post := by
  refine held.of_subset (fun _ => ⟨by decide, fun entry member => ?_⟩) life
  have carried := upgradeToPqMerged_partials ok
  rw [← Array.toList_inj] at carried
  rwa [carried] at member

/-- **A slot keeps the invariant, across any upgrade due at it.**

Each upgrade carries the queue, or starts an empty one at Electra (`carried_upgradeNext`). -/
theorem advanceSlotAcross_partialsActivatedBefore {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (held : PartialsActivatedBefore x.state) :
    PartialsActivatedBefore y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have slot : Carried x.state advanced := by
    intro et entry member
    by_cases altair : .altair ≤ x.fork
    · exact ⟨et, by rwa [partialsSame_advanceSlot altair slotOk et] at member⟩
    · exact absurd (Nat.le_trans (by decide) et) altair
  have rest := processUpgrades_induction
    (property := fun post => Carried x.state post.state)
    (fun before stepOk => before.trans (carried_upgradeNext stepOk)) slot upgrades
  -- Each entry of the end's queue is an entry of the start's, which the invariant covers.
  have life := RegistryLifecycleTo.chainStep (.slot ok)
  intro et entry member
  obtain ⟨es, old⟩ := rest et entry member
  obtain ⟨v, found, before⟩ := held es entry old
  obtain ⟨later, laterFound, step⟩ := life.validators _ v found
  exact ⟨later, laterFound,
    UInt64.lt_of_le_of_lt (step.activation_le (activation_ne_far before)) before⟩

end PartialLedger

/-! ## Runs -/

/-- **Each step of a run keeps the invariant.** -/
theorem Step.partialsActivatedBefore {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (held : PartialLedger.PartialsActivatedBefore x.state) :
    PartialLedger.PartialsActivatedBefore y.state := by
  cases step with
  | slot ok => exact PartialLedger.advanceSlotAcross_partialsActivatedBefore ok held
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact PartialLedger.processBlock_partialsActivatedBefore blockRun.processedOk held

/-- **A run keeps the invariant.** -/
theorem Run.partialsActivatedBefore_of {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (held : PartialLedger.PartialsActivatedBefore x.state) :
    PartialLedger.PartialsActivatedBefore y.state := by
  induction run with
  | nil => exact held
  | snoc pre step ih => exact step.partialsActivatedBefore ih

/-- **Every state reached from genesis holds the invariant.**

Each queued partial withdrawal names a validator activated before the entry's withdrawable epoch.

Genesis is a Phase 0 state, which has no queue. -/
theorem Run.partialsActivatedBefore {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) :
    PartialLedger.PartialsActivatedBefore x.state :=
  run.partialsActivatedBefore_of fun electra => by
    rw [genesis.phase0] at electra
    exact absurd electra (by decide)

end EthLib.Consensus
