import PqRing.UpgradeDirect
import EthLib.Consensus.Proofs.Frames
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.RegistrationsRetained
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# RegistrationsKept on the direct upgrade: Heze keeps every registration

From Heze a validator keeps its PQ registration through an exit and as a consolidation source.

That is heze/beacon-chain.md:520–521 at consensus-specs 1880af939.

The only writer of the list overwrites or appends a registration by its index.

So an index that a registration names stays named along a run from Heze that ends before PQ.

Such a run stays before Izar, since no upgrade ends at the `.izar` tag.

That is `Run.registeredAt_kept`.

This replaces H1 and H2 of `PqRing.RegistrationsKeptHeze`: no Heze run loses a registration.

It assumes neither that a registered validator has no exit nor that keys are distinct.

H3 (`registration_crossing`) then reads a registration across the direct upgrade.

Its arms are the key kept, an index outside the registry, and the validator's own derived key.

The last has three causes: a late write, a consolidation, or a registered own derived key.
-/

namespace EthLib.Consensus.Ring.Direct

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A PQ registration names the index. Before Heze and from Izar no index is registered. -/
def RegisteredAt (s : BeaconState preset fork) (i : ValidatorIndex) : Prop :=
  ∃ during : .hegota ≤ fork ∧ fork < .izar,
    (s.validatorPqRegistrations during).data.any (·.validatorIndex == i) = true

/-! ## Steps that keep the list -/

/-- A step that keeps the list of registrations keeps each index named. -/
private theorem registeredAt_of_same
    (same : after.validatorPqRegistrations = state.validatorPqRegistrations)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  obtain ⟨during, any⟩ := registered
  exact ⟨during, by rw [same]; exact any⟩

/-- A write of the registry keeps each index named. -/
private theorem registeredAt_of_writes (step : WritesRegistry state after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i :=
  registeredAt_of_same step.validatorPqRegistrations registered

private theorem registeredAt_setValidatorAt {position : Nat} {w : Validator}
    (write : state.setValidatorAt position w = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i :=
  registeredAt_of_writes (writesRegistry_setValidatorAt write) registered

private theorem registeredAt_initiateValidatorExit {index : ValidatorIndex}
    (computed : EthLib.Consensus.initiateValidatorExit config state index = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i :=
  registeredAt_of_same (initiateValidatorExit_validatorPqRegistrations computed) registered

private theorem registeredAt_slashValidator {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i :=
  registeredAt_of_writes (writesRegistry_slashValidator ok) registered

private theorem registeredAt_blsChange {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have write := run.nextOk
  rw [setValidator_eq_setValidatorAt] at write
  exact registeredAt_setValidatorAt write registered

/-! ## Blocks -/

private theorem registeredAt_operations {body : BeaconBlockBody preset fork}
    (heze : .hegota ≤ fork ∧ fork < .izar) {parent : Slot}
    (ok : processOperations config checks state body parent = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  let R := fun s t : BeaconState preset fork => RegisteredAt s i → RegisteredAt t i
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step => registeredAt_initiateValidatorExit (processVoluntaryExit_initiates step))
    (fun step => registeredAt_blsChange step)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (RegisteredAt · i) (fun _ _ _ h x =>
    registeredAt_slashValidator (slashValidator_of_processProposerSlashing x) h) registered prop
  have hs := foldlM_ok_invariant (RegisteredAt · i) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => RegisteredAt pair.1 i)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact registeredAt_slashValidator slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (RegisteredAt · i) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem registeredAt_withdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact registered
  · exact registeredAt_initiateValidatorExit exit registered
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact registered
  · cases rest
    exact registered

private theorem registeredAt_consolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, _, queue⟩
  · exact registered
  · exact registeredAt_of_writes (writesRegistry_switchToCompoundingValidator switch) registered
  · exact registeredAt_of_same (queueConsolidation_validatorPqRegistrations queue) registered

/-- Replacing an entry by one of the same index keeps each index named. -/
private theorem any_set_of_same {a : Array ValidatorPQRegistration} {j : Nat} (inside : j < a.size)
    {r : ValidatorPQRegistration} (same : (a[j].validatorIndex == r.validatorIndex) = true)
    {i : ValidatorIndex} (any : a.any (·.validatorIndex == i) = true) :
    (a.set j r inside).any (·.validatorIndex == i) = true := by
  obtain ⟨k, within, named⟩ := Array.any_eq_true.mp any
  refine Array.any_eq_true.mpr ⟨k, by simpa using within, ?_⟩
  rw [Array.getElem_set]
  split
  · rename_i equal
    subst equal
    have one := eq_of_beq same
    have two := eq_of_beq named
    simp [← one, two]
  · exact named

/-- Writing a registration replaces the one of its index, or appends it: each index stays named. -/
private theorem registeredAt_writeValidatorPqRegistration {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration : ValidatorPQRegistration} {i : ValidatorIndex}
    (registered : RegisteredAt state i) :
    RegisteredAt (writeValidatorPqRegistration state heze registration) i := by
  obtain ⟨during, any⟩ := registered
  refine ⟨during, ?_⟩
  unfold writeValidatorPqRegistration
  dsimp only
  split
  next found located =>
    exact any_set_of_same found.isLt (Array.findFinIdx?_eq_some_iff.mp located).1 any
  next =>
    rw [Array.any_push, any]
    rfl

private theorem registeredAt_registrationRequest {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  rcases processValidatorPqRegistrationRequest_cases computed with rfl | ⟨_, rfl, -⟩
  · exact registered
  · exact registeredAt_writeValidatorPqRegistration registered

private theorem registeredAt_parentRegistrations {heze : .hegota ≤ fork ∧ fork < .izar}
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  unfold processParentPqRegistrations at computed
  rw [dite_eq_left heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : RegisteredAt mid i := foldlM_ok_invariant (RegisteredAt · i)
    (fun _ _ _ old ok => registeredAt_registrationRequest ok old) registered validators
  exact foldlM_ok_invariant (RegisteredAt · i) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

private theorem registeredAt_parent {gloas : .glamsterdam ≤ fork}
    (heze : .hegota ≤ fork ∧ fork < .izar) {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, -, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩ | ⟨-, pq, -⟩
  · exact registered
  -- The PQ parent path is outside: the list exists only before Izar.
  rotate_left
  · exact absurd heze.2 (Nat.not_lt_of_ge pq)
  have zero : RegisteredAt settled i := by
    rw [settleParentPayment_eq pay]
    exact registered
  have one := foldlM_ok_invariant (RegisteredAt · i) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok heze.2 ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (RegisteredAt · i)
    (fun _ _ _ h ok => registeredAt_withdrawalRequest ok h) one withdrawals
  have three := foldlM_ok_invariant (RegisteredAt · i)
    (fun _ _ _ h ok => registeredAt_consolidationRequest ok h) two consolidations
  have four := foldlM_ok_invariant (RegisteredAt · i) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (RegisteredAt · i) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  exact registeredAt_parentRegistrations (heze := heze) registrations five

/-- A Heze block keeps each index named. -/
theorem processBlock_registeredAt {engine : ExecutionEngine preset fork}
    (heze : .hegota ≤ fork ∧ fork < .izar) {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  let R := fun s t : BeaconState preset fork => RegisteredAt s i → RegisteredAt t i
  obtain ⟨_, _, started, operated, _, synced⟩ := processBlock_operationsInput ok
  have input := started.step_of R (fun _ => id) (fun a b => b ∘ a)
    (fun _ paid => registeredAt_parent heze paid)
    (fun headed => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed; exact id)
    (fun _ exec => processBlockExecution_of_writes R id (fun a b => b ∘ a)
      (fun withdrew => processWithdrawals_of R id (fun _ applied =>
        applyExpectedWithdrawals_of_setters R (fun _ => id) (fun a b => b ∘ a)
          (fun w => by rw [applyWithdrawal_eq w]; exact id) (fun _ _ => id) (fun _ _ => id)
          (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) applied) withdrew)
      (fun _ _ => id) exec)
    (fun revealed => by obtain ⟨_, rfl⟩ := processRandao_eq revealed; exact id)
    (fun early _ => (Nat.not_lt_of_ge heze.1 early).elim)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [dite_eq_left ⟨altair, heze.2⟩] at synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  exact registeredAt_operations heze operated (input registered)

/-! ## Epochs and slots -/

/-- Registry updates write validators, and ejection starts an exit: each keeps the list. -/
private theorem registeredAt_registryUpdates (heze : .hegota ≤ fork ∧ fork < .izar)
    (ok : EthLib.Consensus.processRegistryUpdates config state = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (RegisteredAt · i) ?_ registered ok
  intro epoch _ current j next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact registeredAt_setValidatorAt write prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact registeredAt_initiateValidatorExit exit prior
  split at step
  · exact registeredAt_setValidatorAt (liftAccessor_ok.mp step) prior
  · cases step
    exact prior

private theorem registeredAt_pendingDeposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks state d = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i :=
  registeredAt_of_writes (writesRegistry_applyPendingDeposit ok) registered

private theorem registeredAt_pendingConsolidations {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork => RegisteredAt s i → RegisteredAt t i
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id) (fun _ _ => trivial) passed).2 registered

private theorem registeredAt_epoch (heze : .hegota ≤ fork ∧ fork < .izar)
    (ok : processEpoch config checks state = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  have before : fork < .izar := heze.2
  let R := fun s t : BeaconState preset fork => RegisteredAt s i → RegisteredAt t i
  apply (processEpoch_trace ok).transport R (fun _ => id) (fun a b => b ∘ a) _ registered
  intro stage _ s t action h
  have edge := EpochStage.action_cases.mp action
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) heze.1
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze.1
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) heze.1
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge heze.1
  cases stage <;> simp only [EpochStage.Edge, altair, capella, electra, fulu, gloas,
    late, ↓reduceDIte] at edge
  case justification => rw [processJustificationAndFinalization_eq edge]; exact h
  case inactivity => rw [processInactivityUpdates_frame edge]; exact h
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact h
  case registry => exact registeredAt_registryUpdates heze edge h
  case slashings => rw [processSlashings_frame edge]; exact h
  case eth1Reset => exact edge ▸ h
  -- The attesting set update runs only from PQ.
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide : Fork.izar < .pq)))
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _
      (Nat.lt_trans before (by decide : Fork.izar < .pq))] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => registeredAt_pendingDeposit step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact registeredAt_pendingConsolidations edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (RegisteredAt · i) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, _, _, _, _, write⟩ := step
    exact registeredAt_setValidatorAt write prior
  case slashingsReset => obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact h
  case randaoReset => obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact h
  case history =>
    obtain ⟨_, updated⟩ := processHistoricalSummariesUpdate_eq edge
    split at updated
    · obtain ⟨_, _, _, _, _, same⟩ := updated
      rw [← same] at h
      exact h
    · exact updated ▸ h
  case participation => subst t; exact h
  case syncCommittees =>
    unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact h
  case proposerLookahead =>
    simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact h
  case ptcWindow =>
    simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact h

/-- A Heze slot keeps each index named. -/
theorem advanceSlot_registeredAt (heze : .hegota ≤ fork ∧ fork < .izar)
    (ok : advanceSlot config checks state = .ok after)
    {i : ValidatorIndex} (registered : RegisteredAt state i) : RegisteredAt after i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : RegisteredAt run.cached i := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact registered
  change RegisteredAt run.epoched i
  rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact registeredAt_epoch heze epoch cached
  · exact same ▸ cached

/-! ## Runs -/

/-- From Heze an upgrade reaches Izar's `.pq` state, so no upgrade of a run stays before Izar. -/
private theorem upgradeNext_registeredAt {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (heze : .hegota ≤ pre.fork) (early : post.val.fork < .izar) {i : ValidatorIndex}
    (_registered : RegisteredAt pre.state i) : RegisteredAt post.val.state i := by
  have later : pre.fork.ctorIdx < post.val.fork.ctorIdx := post.property
  have low : Fork.hegota.ctorIdx ≤ pre.fork.ctorIdx := heze
  have high : post.val.fork.ctorIdx < Fork.izar.ctorIdx := early
  have next : Fork.izar.ctorIdx = Fork.hegota.ctorIdx + 1 := by decide
  exfalso
  omega

/-- A run from Heze that stays before Izar keeps every registration's index named. -/
private theorem registeredAt_kept_of_lt_izar {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .izar)
    {i : ValidatorIndex} (registered : RegisteredAt x.state i) : RegisteredAt y.state i := by
  induction run with
  | nil => exact registered
  | @snoc m n pre step ih =>
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le before
    have prior := ih middle
    have mHeze : .hegota ≤ m.fork := Nat.le_trans heze (fork_le_of_chainSteps pre.chainSteps)
    cases step with
    | slot ok =>
      obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
      have advancedKept := advanceSlot_registeredAt ⟨mHeze, middle⟩ slot prior
      -- Before Izar no upgrade from Heze is due.
      exact (processUpgrades_induction (forked := ⟨m.fork, advanced⟩)
        (property := fun z => .hegota ≤ z.fork ∧ (z.fork < .izar → RegisteredAt z.state i))
        (fun {_ post} ⟨low, kept⟩ _ => ⟨Nat.le_trans low (Nat.le_of_lt post.property),
          fun early => upgradeNext_registeredAt low early
            (kept (Nat.lt_trans post.property early))⟩)
        ⟨mHeze, fun _ => advancedKept⟩ upgrades).2 before
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact processBlock_registeredAt ⟨mHeze, middle⟩ blockRun.processedOk prior

/-- A run that starts outside Izar ends outside it.

Blocks keep the tag, and no upgrade ends at Izar. -/
private theorem fork_ne_izar_of_start {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (start : x.fork ≠ .izar) : y.fork ≠ .izar := by
  induction run with
  | nil => exact start
  | snoc _ step before =>
    cases step with
    | block => exact before
    | slot ok =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (property := fun s => s.fork ≠ .izar)
        (forked := ⟨_, advanced⟩) (fun _ stepOk => upgradeNext_fork_ne_izar stepOk) before
        upgraded

/-- **A run from Heze that ends before PQ keeps every registration's index named.**

It needs no fact about the run's start.

A registration names an index only before Izar, so the run starts before Izar.

No upgrade ends at the `.izar` tag (`upgradeNext_fork_ne_izar`), so the run also ends before Izar.

Heze never removes a registration, whatever the exit of its validator. -/
theorem _root_.EthLib.Consensus.Run.registeredAt_kept {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (heze : .hegota ≤ x.fork) (before : y.fork < .pq)
    {i : ValidatorIndex} (registered : RegisteredAt x.state i) : RegisteredAt y.state i := by
  obtain ⟨⟨-, early⟩, -⟩ := id registered
  have start : x.fork ≠ .izar := fun same => by
    rw [same] at early
    exact absurd early (by decide)
  have ended : y.fork < .izar := by
    have outside := fork_ne_izar_of_start run start
    revert before outside
    generalize y.fork = f
    cases f <;> decide
  exact registeredAt_kept_of_lt_izar run heze ended registered

/-! ## H3: a registration across the direct upgrade -/

/-- A registration of `i` at the Heze state was written after the finalized slot.

The finalized slot `s` is read as the upgrade reads it, so the upgrade does not apply it. -/
def lateWrite (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  ∃ s, computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s ∧
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = i ∧ s < r.slot

/-- A registration of `i` at the Heze state is a consolidation into another validator.

The upgrade keys only self-registrations, so it does not key `i` by it. -/
def consolidationRegistered (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = i ∧
    r.targetIndex ≠ r.validatorIndex

/-- The last registration that the upgrade applies to `i` holds `i`'s own derived key.

Only the validator's own BLS key counts, as `is_legacy_validator` compares (izar/fork.md:137). -/
def ownDerivedKey (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Prop :=
  ∃ s v r, computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s ∧
    pre.validators.data[i.toNat]? = some v ∧
    lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList none
      i.toNat = some r ∧
    pqKey r.pqData = LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes

/-- A registered index that holds its own derived key after the upgrade has one of three causes.

Its registration was written late, or is a consolidation, or applies its own derived key.

It needs no fact about the registrations: several may name `i`. -/
theorem causes_of_legacyAfter {pre : BeaconState preset .hegota} {t : BeaconState preset .pq}
    (upgraded : upgradeToIzar1880 config pre = .ok t) {i : ValidatorIndex}
    (registered : RegisteredAt pre i) (legacy : legacyAfter pre t i) :
    lateWrite pre i ∨ consolidationRegistered pre i ∨ ownDerivedKey pre i := by
  obtain ⟨v, w, before, after, derived⟩ := legacy
  obtain ⟨converted, convertedOk, -, keys⟩ := upgradeToIzar1880_records upgraded
  obtain ⟨s, slot, each⟩ := upgradeValidatorsToIzar_getElem? convertedOk
  have record := each i.toNat
  rw [before, Option.map_some] at record
  obtain ⟨xmss, -⟩ := keys i.toNat _ _ record after
  cases applied : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
      none i.toNat with
  | some r =>
    -- The applied key is the one after the upgrade, which is the derived one.
    rw [applied] at xmss
    have same : w.xmssPubkey = LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes :=
      eq_of_beq derived
    exact .inr (.inr ⟨s, v, r, slot, before, applied, xmss.symm.trans same⟩)
  | none =>
    -- Some registration names `i`, and the upgrade applies none for `i`.
    obtain ⟨during, any⟩ := registered
    obtain ⟨r, member, named⟩ := Array.any_eq_true'.mp any
    have index : r.validatorIndex = i := eq_of_beq named
    have skipped : isAppliedRegistration s r = false := by
      cases hit : isAppliedRegistration s r with
      | false => rfl
      | true =>
        exact absurd (congrArg UInt64.toNat index)
          (lastAppliedRegistration_eq_none_iff.mp applied r (Array.mem_toList_iff.mpr member) hit)
    simp only [isAppliedRegistration, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at skipped
    rcases skipped with late | consolidation
    · exact .inl ⟨s, slot, r, member, index, UInt64.not_le.mp late⟩
    · exact .inr (.inl ⟨r, member, index, Ne.symm consolidation⟩)

/-- **H3 on the direct upgrade.** A registration at the Heze state it reads ends one of 3 ways.

Its index keeps the key that `directKeyOf` gives, when it is not legacy after the upgrade.

Or its index is outside the registry.

Or its index holds its own derived key after the upgrade, for one of the three causes.

The upgrade keys registered validators whatever their activity (izar/fork.md:77–79).

So there is no arm for an inactive index, and none for a registration lost before the upgrade.

`Run.registration_crossing` carries a registration from any state of a Heze run. -/
theorem registration_crossing {pre : BeaconState preset .hegota} {t z : BeaconState preset .pq}
    {L₀ L : ValidatorIndex → Prop} (upgraded : upgradeToIzar1880 config pre = .ok t)
    (segment : KChain t z L₀ L) {i : ValidatorIndex} (registered : RegisteredAt pre i) :
    (¬ legacyAfter pre t i ∧ keyOf z i = directKeyOf pre i) ∨
      pre.validators.data.size ≤ i.toNat ∨
      (legacyAfter pre t i ∧
        (lateWrite pre i ∨ consolidationRegistered pre i ∨ ownDerivedKey pre i)) := by
  by_cases inside : i.toNat < pre.validators.data.size
  swap
  · exact .inr (.inl (Nat.le_of_not_lt inside))
  by_cases legacy : legacyAfter pre t i
  · exact .inr (.inr ⟨legacy, causes_of_legacyAfter upgraded registered legacy⟩)
  · -- The segment keeps every key of the registry of `t`, which is that of `pre`.
    have size := (upgradeToIzar1880_validators upgraded).2.1
    have insideT : i.toNat < t.validators.data.size := size ▸ inside
    exact .inl ⟨legacy, by rw [segment.keeps.kept i insideT, upgradeToIzar1880_keyOf upgraded]⟩

/-- **H3 from any state of a Heze run.** A registration at `x` stays one at `pre`.

That is `Run.registeredAt_kept`, and H3 holds at `pre`. -/
theorem _root_.EthLib.Consensus.Run.registration_crossing {x : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} {t z : BeaconState preset .pq}
    {L₀ L : ValidatorIndex → Prop} (run : Run config checks x ⟨.hegota, pre⟩)
    (heze : .hegota ≤ x.fork) (upgraded : upgradeToIzar1880 config pre = .ok t)
    (segment : KChain t z L₀ L) {i : ValidatorIndex} (registered : RegisteredAt x.state i) :
    (¬ legacyAfter pre t i ∧ keyOf z i = directKeyOf pre i) ∨
      pre.validators.data.size ≤ i.toNat ∨
      (legacyAfter pre t i ∧
        (lateWrite pre i ∨ consolidationRegistered pre i ∨ ownDerivedKey pre i)) :=
  Direct.registration_crossing upgraded segment
    (run.registeredAt_kept heze (show Fork.hegota < Fork.pq by decide) registered)

#print axioms Run.registeredAt_kept
#print axioms causes_of_legacyAfter
#print axioms registration_crossing
#print axioms Run.registration_crossing

end EthLib.Consensus.Ring.Direct
