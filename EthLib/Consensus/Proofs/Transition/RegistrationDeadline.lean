module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.Transition.IzarBranchKeys
public import EthLib.Consensus.Proofs.Transition.LateRegistrants
public import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.UpgradeExitsPq

/-!
# Proofs: no validator registers late after the deadline

A late registration is ignored once the old validator is withdrawable.

So at some epoch the last one has passed, and only the queued deposits still add validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The deadline -/

/-- Every unslashed validator with a derived key has exited and is withdrawable by `deadline`.

A late registration skips a slashed validator, so its dates do not matter. -/
def DerivedKeysWithdrawableBy (deadline : Epoch) (state : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v → DerivedKey v.pubkey →
    v.slashed = true ∨ (v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch ≤ deadline)

/-- The deadline of a state is that of any state with the same validators. -/
theorem DerivedKeysWithdrawableBy.of_validators {deadline : Epoch}
    {state after : BeaconState preset fork} (ends : DerivedKeysWithdrawableBy deadline state)
    (same : after.validators = state.validators) : DerivedKeysWithdrawableBy deadline after :=
  fun i v found => ends i v (same ▸ found)

/-- A late registration happens before the deadline. -/
theorem LateRegistration.before_deadline {pq : .pq ≤ fork} {deadline : Epoch}
    {request : ValidatorPQRegistrationRequest} {state after : BeaconState preset fork}
    (run : LateRegistration state pq request after)
    (ends : DerivedKeysWithdrawableBy deadline state) : getCurrentEpoch state < deadline := by
  rcases ends run.position.val _ (Array.getElem?_eq_getElem run.position.isLt)
    ⟨_, pubkey_of_findLastValidatorByPubkey run.found⟩ with slashed | ⟨-, past⟩
  · exact absurd (slashed.symm.trans run.notSlashed) (by decide)
  · exact UInt64.lt_of_lt_of_le run.inTime past

/-- **From the deadline on, a validator PQ registration request that succeeds changes nothing.**

An error, such as a validator position above `2^64`, is still possible on a malformed state. -/
theorem processValidatorPqRegistrationRequestIzar_eq_of_deadline {pq : .pq ≤ fork}
    {deadline : Epoch} {request : ValidatorPQRegistrationRequest}
    {state after : BeaconState preset fork}
    -- Every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline state)
    -- The current epoch has reached the deadline.
    (past : deadline ≤ getCurrentEpoch state)
    -- The request takes `state` to `after`.
    (computed : processValidatorPqRegistrationRequestIzar state pq request = .ok after) :
    -- The state stays.
    after = state := by
  rcases processValidatorPqRegistrationRequestIzar_cases computed with same | ⟨⟨run⟩⟩
  · exact same
  · exact absurd (run.before_deadline ends) (UInt64.not_lt.mpr past)

/-! ## The upgrade sets a deadline -/

/-- **After the upgrade to Izar, every epoch that meets three bounds is a deadline.**

The last late registration can come earlier, or there can be none. -/
theorem upgradeToIzar1880_derivedKeysWithdrawable {pre : BeaconState preset .hegota}
    -- The upgrade from Heze takes `pre` to `post`.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    -- Before the upgrade no validator exits after it is withdrawable.
    (ordered : ExitsOrdered pre)
    -- No registration that the upgrade applies names a Keccak-256 digest.
    (possessed : AppliedKeysPossessed pre (by decide))
    {deadline : Epoch}
    -- The deadline is at least the delay of unregistered validators after the upgrade epoch.
    (unregistered : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ deadline.toNat)
    -- It is at least the delay of a refunded deposit after that epoch.
    (leftover : (getCurrentEpoch pre).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ deadline.toNat)
    -- It is at least the withdrawable epoch of each unslashed validator that had started to exit.
    --
    -- Registered validators count too.
    (exiting : ∀ v ∈ pre.validators.data, v.slashed = false → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.withdrawableEpoch ≤ deadline) :
    -- After the upgrade every unslashed validator with a derived key is withdrawable by then.
    DerivedKeysWithdrawableBy deadline post := by
  have exited := upgradeToIzar1880_derivedKeysExited ok ordered possessed
  have fits := (upgradeToIzar1880_validators ok).1
  have delayed : getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY ≤
      deadline := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    exact unregistered
  intro i w after derived
  by_cases slashed : w.slashed = true
  · exact .inl slashed
  have unslashed : w.slashed = false := by simpa using slashed
  refine (exited i w after derived).imp_right fun gone => ⟨gone.1, ?_⟩
  by_cases old : i < pre.validators.data.size
  swap
  · -- The validator refunds a leftover deposit.
    obtain ⟨withdrawable, _, d, -, sum, rfl⟩ :=
      upgradeToIzar1880_new ok (Nat.le_of_not_lt old) after
    rw [UInt64.le_iff_toNat_le]
    exact (addChecked_ok_iff.mp sum).2 ▸ leftover
  have before := Array.getElem?_eq_getElem old
  have member := Array.mem_of_getElem? before
  have kept := ((upgradeToIzar1880_validators ok).2.2 i _ w before after).1
  by_cases retired : pre.validators.data[i].slashed = true ∨
      pre.validators.data[i].withdrawableEpoch < getCurrentEpoch pre
  · obtain ⟨sameExit, same⟩ := upgradeToIzar1880_dates_of_retired ok before after retired
    rw [same]
    exact exiting _ member (kept ▸ unslashed) (sameExit ▸ gone.1)
  rw [not_or, Bool.not_eq_true, UInt64.not_lt] at retired
  cases legacy : IzarUpgrade.legacy pre.validators.data[i] w
  · -- A registered validator holds no derived key.
    obtain ⟨slot, start, r, listed, applied, key⟩ :=
      upgradeToIzar1880_registered ok before after legacy
    obtain ⟨bls, same⟩ := derived
    exact absurd (requestPubkey_injective (key.symm.trans same))
      (possessed slot start r listed applied _)
  by_cases far : pre.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
  · rw [(upgradeToIzar1880_dates_of_unexited ok before after legacy retired.1 retired.2 far).2]
    exact delayed
  · rw [(upgradeToIzar1880_dates_of_queued ok before after legacy retired.1 retired.2 far).2]
    rcases Std.max_eq_or (a := pre.validators.data[i].withdrawableEpoch)
        (b := getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) with
      same | same
    · rw [same]
      exact exiting _ member retired.1 far
    · rw [same]
      exact delayed

/-! ## A run keeps the deadline -/

/-- Steps that keep the registry and add no derived key keep the deadline. -/
private theorem DerivedKeysWithdrawableBy.carry {deadline : Epoch}
    {state after : BeaconState preset fork} (ends : DerivedKeysWithdrawableBy deadline state)
    (keys : validatorKeys state <+: validatorKeys after) (kept : RegistryKept state after)
    (added : ∀ (i : Nat) (v : Validator), state.validators.data.size ≤ i →
      after.validators.data[i]? = some v → ¬DerivedKey v.pubkey) :
    DerivedKeysWithdrawableBy deadline after := by
  intro i w found derived
  by_cases old : i < state.validators.data.size
  swap
  · exact absurd derived (added i w (Nat.le_of_not_lt old) found)
  have before := Array.getElem?_eq_getElem old
  obtain ⟨_, read, same⟩ := validators_getElem?_of_validatorKeys_prefix keys before
  obtain rfl := Option.some.inj (found.symm.trans read)
  rcases ends i _ before (same ▸ derived) with slashed | ⟨assigned, past⟩
  · obtain ⟨_, read', marked⟩ := kept.slashed i _ before slashed
    obtain rfl := Option.some.inj (found.symm.trans read')
    exact .inl marked
  · obtain ⟨_, read', life⟩ := kept.life.validators i _ before
    obtain rfl := Option.some.inj (found.symm.trans read')
    refine (kept.withdrawable i _ _ before found assigned).2.imp_right fun equal => ⟨?_, ?_⟩
    · rw [life.exitEpoch assigned]
      exact assigned
    · rw [equal]
      exact past

/-- A step at Izar keeps the deadline when no queued deposit names a derived key. -/
private theorem DerivedKeysWithdrawableBy.step {deadline : Epoch}
    {x y : ForkedBeaconState preset} (step : Step config checks x y) (pq : .pq ≤ x.fork)
    (queued : QueuedKeysPossessed x.state) (ends : DerivedKeysWithdrawableBy deadline x.state) :
    DerivedKeysWithdrawableBy deadline y.state := by
  have kept := (Run.nil.snoc step).registryKept_of_sides (.inr (Nat.le_trans (by decide) pq))
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    exact ends.carry (keys_advanceSlot advancedOk).1 kept
      (advanceSlot_added pq queued advancedOk).2
  | block engine signed due computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    exact ends.carry (frame_processBlock blockOk).pubkeysPrefix kept fun i v outside found =>
      absurd (Array.getElem?_eq_some_iff.mp found).1
        (by rw [processBlock_validators_size pq blockOk]; exact Nat.not_lt_of_le outside)

/-- **A run from Izar keeps the deadline**, if nobody registers a derived key. -/
theorem Run.derivedKeysWithdrawableBy {deadline : Epoch} {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `x` is at Izar or later.
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    -- No registration of the run and none queued at `x` names a Keccak-256 digest.
    (possessed : run.RegistrationsPossessed) (queued : QueuedKeysPossessed x.state)
    -- The epoch `deadline` is the deadline at `x`.
    (ends : DerivedKeysWithdrawableBy deadline x.state) :
    -- It is the deadline at `y`.
    DerivedKeysWithdrawableBy deadline y.state := by
  induction run with
  | nil => exact ends
  | @snoc middle last pre step ih =>
    have queuedM : QueuedKeysPossessed middle.state := by
      cases pre with
      | nil => exact queued
      | snoc _ _ => exact possessed.1.2.2
    exact (ih possessed.1).step step
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) queuedM

/-! ## After the deadline -/

/-- From the deadline on, the registrations of a payload leave the validators and the queue. -/
private theorem processParentPqRegistrations_of_deadline (pq : .pq ≤ fork) {deadline : Epoch}
    {requests : ExecutionRequests preset fork} {state after : BeaconState preset fork}
    (ends : DerivedKeysWithdrawableBy deadline state)
    (past : deadline ≤ getCurrentEpoch state)
    (computed : processParentPqRegistrations state requests = .ok after) : after = state := by
  unfold processParentPqRegistrations at computed
  rw [dite_eq_right fun heze => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt heze.2),
    dite_eq_left pq, ← Array.foldlM_toList] at computed
  exact foldlM_ok_invariant (· = state) (fun _ _ _ same ok => by
    subst same
    exact processValidatorPqRegistrationRequestIzar_eq_of_deadline ends past ok) rfl computed

/-- From the deadline on, the payload of the parent keeps the size of the registry and the queue. -/
private theorem loadKept_processParentExecutionPayload_of_deadline
    -- The fork is Izar or later.
    (pq : .pq ≤ fork) {deadline : Epoch}
    -- So it is Gloas or later too.
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    {state after : BeaconState preset fork}
    -- Every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline state)
    -- The current epoch has reached the deadline.
    (past : deadline ≤ getCurrentEpoch state)
    -- The payload takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The size of the registry and the queue stay, and `after` is past the same deadline.
    LoadKept state after ∧ DerivedKeysWithdrawableBy deadline after ∧
      deadline ≤ getCurrentEpoch after := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have frame := frame_processParentExecutionPayload computed
  obtain ⟨lives, life⟩ := BlockLedger.livesLifecycle_processParentExecutionPayload computed
  have size := (effectiveKept_parentPayload computed).2
  have endsAfter : DerivedKeysWithdrawableBy deadline after :=
    ends.carry frame.toFrame.pubkeysPrefix
      ⟨life, .of_frame frame.toFrame, lives.withdrawableKept⟩ fun i v outside found =>
        absurd (Array.getElem?_eq_some_iff.mp found).1
          (by rw [size]; exact Nat.not_lt_of_le outside)
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [frame.slot]
  refine ⟨?_, endsAfter, epoch ▸ past⟩
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, _, consolidated, builderDeposited, exited, registered, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, registeredOk, -, rfl⟩
  · exact .refl _
  -- Every request before the registrations keeps the queue.
  have before : QueueKept state exited := by
    refine .trans (middle := settled) ?_ <| .trans (middle := deposited) ?_ <|
      .trans (foldlM_ok_rel QueueKept .refl (fun one two => one.trans two) (fun _ _ _ ok =>
        ⟨recordKept_processWithdrawalRequest ok, loadKept_processWithdrawalRequest ok,
          (frame_processWithdrawalRequest ok).slot⟩) withdrawalsOk) <|
      .trans (foldlM_ok_rel QueueKept .refl (fun one two => one.trans two) (fun _ _ _ ok =>
        queueKept_processConsolidationRequest izar ok) consolidationsOk) <|
      .trans (state := consolidated) (middle := builderDeposited) ?_ <|
      foldlM_ok_rel QueueKept .refl (fun one two => one.trans two) (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
        exact .of_validators) exitsOk
    · rw [settleParentPayment_eq settledOk]
      exact .of_validators
    · simp only [ExecutionRequests.appliedDeposits, pq, ↓reduceIte, List.foldlM_nil, pure,
        Except.pure, Except.ok.injEq] at depositsOk
      exact depositsOk ▸ .refl _
    · exact foldlM_ok_rel QueueKept .refl (fun one two => one.trans two) (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        exact .of_validators) buildersOk
  -- The registrations keep the validators, so the deadline holds before them too.
  have same : registered.validators = exited.validators :=
    processParentPqRegistrations_of (fun s t => t.validators = s.validators) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ _ _ => rfl) (fun run => run.validators_eq) registeredOk
  have endsExited : DerivedKeysWithdrawableBy deadline exited :=
    endsAfter.of_validators same.symm
  have pastExited : deadline ≤ getCurrentEpoch exited := by
    unfold getCurrentEpoch at past ⊢
    rw [before.slot]
    exact past
  obtain rfl := processParentPqRegistrations_of_deadline pq endsExited pastExited registeredOk
  exact before.load

/-- **From the deadline on, a block adds no validator and queues no deposit.** -/
theorem loadKept_processBlock_of_deadline (pq : .pq ≤ fork) {deadline : Epoch}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {state after : BeaconState preset fork}
    -- Every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline state)
    -- The current epoch has reached the deadline.
    (past : deadline ≤ getCurrentEpoch state)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The size of the registry and the queue of pending deposits stay.
    LoadKept state after := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have tail : after = last := by
    have late : ¬ (Fork.altair ≤ fork ∧ fork < .izar) := fun during =>
      absurd during.2 (Nat.not_lt_of_ge izar)
    simp only [late, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
    exact synced.symm
  subst tail
  -- A step holds from a state past the deadline, and ends at one.
  let R := fun s t : BeaconState preset fork => DerivedKeysWithdrawableBy deadline s →
    deadline ≤ getCurrentEpoch s → LoadKept s t ∧ DerivedKeysWithdrawableBy deadline t ∧
      deadline ≤ getCurrentEpoch t
  have refl : ∀ s, R s s := fun s ends past => ⟨.refl s, ends, past⟩
  have keep {s t : BeaconState preset fork} (load : LoadKept s t)
      (same : t.validators = s.validators) (slot : t.slot = s.slot) : R s t :=
    fun ends past => ⟨load, ends.of_validators same, by
      unfold getCurrentEpoch at past ⊢
      rw [slot]
      exact past⟩
  have head : LoadKept state input := (started.step_of R refl
    (fun one two ends past =>
      have first := one ends past
      have second := two first.2.1 first.2.2
      ⟨first.1.trans second.1, second.2⟩)
    (fun _ paid ends past => loadKept_processParentExecutionPayload_of_deadline pq ends past paid)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact keep ⟨rfl, rfl⟩ rfl rfl)
    (fun _ executed => keep (loadKept_processBlockExecution executed)
      (processBlockExecution_validators executed) (frame_processBlockExecution executed).slot)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact keep ⟨rfl, rfl⟩ rfl rfl)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest]
      exact keep ⟨rfl, rfl⟩ rfl rfl) ends past).1
  rcases processOperations_cut_of LoadKept LoadKept.refl (fun one two => one.trans two)
      loadKept_processProposerSlashing loadKept_processAttesterSlashing loadKept_processAttestation
      loadKeptLaws.processVoluntaryExit loadKeptLaws.processBlsToExecutionChange operated with
    ⟨_, operations⟩ | ⟨early, -⟩
  · exact head.trans operations
  · exact absurd (Nat.le_trans (by decide) izar) early

/-- What a run past the deadline has at its last state. -/
private structure PastDeadline (deadline : Epoch) (x : ForkedBeaconState preset)
    (pq : .pq ≤ x.fork) (y : ForkedBeaconState preset) : Prop where
  late : .pq ≤ y.fork
  ends : DerivedKeysWithdrawableBy deadline y.state
  past : deadline ≤ getCurrentEpoch y.state
  queued : QueuedKeysPossessed y.state
  order : registrationOrder (fun _ => true) late y.state =
    registrationOrder (fun _ => true) pq x.state

private theorem Run.pastDeadline {deadline : Epoch} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    (past : deadline ≤ getCurrentEpoch x.state) (queued : QueuedKeysPossessed x.state) :
    PastDeadline deadline x pq y := by
  induction run with
  | nil => exact ⟨pq, ends, past, queued, rfl⟩
  | @snoc middle last pre step ih =>
    have endsLast := ih.ends.step step ih.late ih.queued
    have pastLast := UInt64.le_trans ih.past step.chainStep.currentEpoch_le
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) ih.late upgraded
      refine ⟨ih.late, endsLast, pastLast, (advanceSlot_added ih.late ih.queued advancedOk).1, ?_⟩
      refine Eq.trans ?_ ih.order
      exact advanceSlot_of_pq ih.late (fun s t => registrationOrder (fun _ => true) ih.late t =
          registrationOrder (fun _ => true) ih.late s)
        (fun one two => two.trans one) (fun kept => kept.registrationOrder_eq)
        (fun _ ok => processPendingDepositsIzar_order ok fun _ _ => rfl) (fun _ _ => rfl) advancedOk
    | @block _ before _ engine signed due computed =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      have blockOk := blockRun.processedOk
      have load := loadKept_processBlock_of_deadline ih.late ih.ends ih.past blockOk
      have keys : validatorKeys blockRun.result = validatorKeys before :=
        ((frame_processBlock blockOk).pubkeysPrefix.eq_of_length
          (by simpa [validatorKeys] using load.1.symm)).symm
      refine ⟨ih.late, endsLast, pastLast, fun late d member => ih.queued late d (by
        rw [← load.2]; exact member), Eq.trans ?_ ih.order⟩
      unfold registrationOrder
      rw [keys]
      dsimp only
      rw [show blockRun.result.pendingDeposits = before.pendingDeposits from load.2]

/-- **From the deadline on, no new validator registers.**

The registry and then the queue name the same keys, in the same order, at every later state. -/
theorem Run.registrationOrder_eq_of_deadline {deadline : Epoch} {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `x` is at Izar or later.
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state) :
    -- The keys of the registry, then those of the queue, are the same at `y` and at `x`.
    registrationOrder (fun _ => true)
        (Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)) y.state =
      registrationOrder (fun _ => true) pq x.state :=
  (run.pastDeadline pq ends past queued).order

/-- **Two branches past the deadline register validators in one order, whatever they finalize.**

`validatorKeys_prefix_or_prefix_of_izarBranches` covers branches before the deadline.

It asks that one of them has finalized nothing new. -/
theorem validatorKeys_prefix_or_prefix_of_deadline {deadline : Epoch}
    {x left right : ForkedBeaconState preset}
    -- Runs go from `x` to `left` and to `right`, and `x` is at Izar or later.
    (toLeft : Run config checks x left) (toRight : Run config checks x right) (pq : .pq ≤ x.fork)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state) :
    -- The keys of the left registry are a prefix of those of the right one.
    validatorKeys left.state <+: validatorKeys right.state ∨
      -- Or the keys of the right registry are a prefix of those of the left one.
      validatorKeys right.state <+: validatorKeys left.state :=
  have onLeft := toLeft.pastDeadline pq ends past queued
  have onRight := toRight.pastDeadline pq ends past queued
  List.prefix_or_prefix_of_prefix
    (onLeft.order ▸ validatorKeys_prefix_registrationOrder (pq := onLeft.late))
    (onRight.order ▸ validatorKeys_prefix_registrationOrder (pq := onRight.late))

/-- **After the deadline the registry grows by at most the validators still queued.** -/
theorem Run.validators_size_le_of_deadline {deadline : Epoch} {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `x` is at Izar or later.
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state) :
    -- The registry of `y` has at most the validators and the queued deposits of `x`.
    y.state.validators.data.size ≤ x.state.validators.data.size +
      (x.state.pendingDeposits (Nat.le_trans (by decide) pq)).data.size := by
  have reached := run.pastDeadline pq ends past queued
  have le := (reached.order ▸ validatorKeys_prefix_registrationOrder (pq := reached.late) :
    validatorKeys y.state <+: _).length_le
  have all (l : List PendingDeposit) : l.takeWhile (fun _ => true) = l := by
    induction l <;> simp_all
  simpa [registrationOrder, validatorKeys, all] using le

/-- After the deadline the blocks of a run queue no ether. -/
theorem Run.queuedDeposits_eq_zero_of_deadline {deadline : Epoch}
    {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `x` is at Izar or later.
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state) :
    -- The blocks add nothing to the queue.
    run.queuedDeposits = 0 := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have whole : (pre.snoc step).queuedDeposits = pre.queuedDeposits + step.queuedDeposits := rfl
    rw [whole, ih, Nat.zero_add]
    have reached := pre.pastDeadline pq ends past queued
    cases step with
    | slot _ => rfl
    | @block _ before _ engine signed due computed =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      have load := loadKept_processBlock_of_deadline reached.late reached.ends reached.past
        blockRun.processedOk
      have same : pendingDepositSum blockRun.result = pendingDepositSum before := by
        unfold pendingDepositSum
        rw [load.2]
      simp only [Step.queuedDeposits]
      exact Nat.sub_eq_zero_of_le (Nat.le_of_eq same)

open DirectSafety in
/-- **After the deadline, the deposits of new positions are at most what was still queued.**

Before it, `Run.newDepositCredits_le` also counts what the blocks of the tail queue. -/
theorem Run.newDepositCredits_le_of_deadline {deadline : Epoch}
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `y`, and `x` is at Izar or later.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    -- The current epoch of `y` is at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state)
    -- The set `P` holds any positions.
    (P : Finset Nat) :
    -- The new deposits of `P` and the queue at `y` are at most the queue at `x`.
    newDepositCredits x P events + pendingDepositSum y.state ≤ pendingDepositSum x.state := by
  have bound := Run.newDepositCredits_le genesis history tail pq within replayed P
  rwa [tail.queuedDeposits_eq_zero_of_deadline pq ends past queued, Nat.add_zero] at bound

end EthLib.Consensus
