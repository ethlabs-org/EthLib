module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Totality.RunBounds
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: a bound on the builder registrations of Heze

The list of builder registrations has no limit in its type.

A block adds at most the requests of one payload, and a slot adds none.

Each block raises the slot of the latest block header, so that slot bounds what the blocks added.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {n : Nat}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .izar}

/-- At Heze, the builder registrations number at most `n`. -/
def BuilderRegistrationsWithin (n : Nat) (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  (state.builderPqRegistrations heze).data.size ≤ n

/-- An exit keeps the builder registrations. -/
private theorem initiateValidatorExit_registrationsWithin {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact held
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact held

/-- Queueing a consolidation keeps the builder registrations. -/
private theorem queueConsolidation_registrationsWithin {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have write := run.writtenOk
  rw [setValidator_eq_setValidatorAt] at write
  obtain ⟨_, written⟩ := setValidatorAt_ok write
  change BuilderRegistrationsWithin n run.written heze
  rw [written]
  exact held

/-- A setter of one validator keeps the builder registrations. -/
private theorem within_setValidatorAt {i : Nat} {w : Validator}
    (write : state.setValidatorAt i w = .ok after) (held :
    BuilderRegistrationsWithin n state heze) :
    BuilderRegistrationsWithin n after heze := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok write
  exact held

/-- Slashing keeps the builder registrations.

It starts an exit, then writes the validator and balances. -/
private theorem slashValidator_registrationsWithin {index : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_registrationsWithin run.exitedOk held
  have write := run.markedOk
  rw [setValidator_eq_setValidatorAt] at write
  have marked := within_setValidatorAt write exited
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  rw [run.result_writes, last]
  change BuilderRegistrationsWithin n run.raised heze
  rw [raised]
  change BuilderRegistrationsWithin n run.lowered heze
  rw [lowered]
  exact marked

private theorem within_operations {checks : SignatureChecks} {body : BeaconBlockBody preset fork}
    {parent : Slot} (ok : processOperations config checks state body parent = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  let R := fun s t : BeaconState preset fork =>
    BuilderRegistrationsWithin n s heze → BuilderRegistrationsWithin n t heze
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨p, s, a, prop, slash, attest, rest⟩ := processOperations_folds_of R (fun _ => id)
    (fun h k => k ∘ h) (fun {_ _} {early} => (Nat.not_lt_of_ge heze.1 early).elim)
    (fun step => initiateValidatorExit_registrationsWithin (processVoluntaryExit_initiates step))
    (fun step => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok step
      have write := run.nextOk
      rw [setValidator_eq_setValidatorAt] at write
      exact within_setValidatorAt write)
    (fun {_ _ _} {early} => (Nat.not_lt_of_ge gloas early.2).elim) ok
  have hp := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze) (fun _ _ _ h x =>
    slashValidator_registrationsWithin (slashValidator_of_processProposerSlashing x) h) held prop
  have hs := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze) (fun _ _ _ h x => by
    have folded := foldlM_slashIfSlashable_of_processAttesterSlashing x
    exact foldlM_ok_invariant (fun pair => BuilderRegistrationsWithin n pair.1 heze)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ h step => by
        obtain ⟨_, ⟨_, slashed, _⟩ | ⟨_, rfl, _⟩⟩ := slashIfSlashable_cases step
        · exact slashValidator_registrationsWithin slashed h
        · exact h) h folded) hp slash
  apply rest
  apply foldlM_ok_invariant (BuilderRegistrationsWithin n · heze) _ hs attest
  intro s att t h step
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [processAttestation, dite_eq_left altair] at step
  obtain ⟨updated, _, _, raised, inc, written⟩ := processAttestationAltair_writes step
  obtain ⟨_, set⟩ := increaseBalance_ok inc
  obtain ⟨_, raisedEq⟩ := setBalance_ok set
  rw [written, raisedEq]
  unfold setEpochParticipation
  split <;> exact h

private theorem within_withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exit⟩ | ⟨_, _, _, _, partialOk⟩
  · exact held
  · exact initiateValidatorExit_registrationsWithin exit held
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact held
  · cases rest
    exact held

private theorem within_consolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, _, queue⟩
  · exact held
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switch
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    change BuilderRegistrationsWithin n run.queued heze
    rw [written]
    change BuilderRegistrationsWithin n run.switched heze
    have write := run.switchedOk
    rw [setValidator_eq_setValidatorAt] at write
    exact within_setValidatorAt write held
  · exact queueConsolidation_registrationsWithin queue held

/-- The registration requests of a payload add at most as many builder registrations as they ask.
-/
private theorem within_parentPqRegistrations {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (held : BuilderRegistrationsWithin n state heze) :
    BuilderRegistrationsWithin (n + (requests.builderPqRegistrations heze.1).data.size) after
      heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : BuilderRegistrationsWithin n mid heze :=
    foldlM_ok_invariant (BuilderRegistrationsWithin n · heze)
    (fun _ _ _ old ok => by
      obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq ok
      exact old) held validators
  rw [← Array.length_toList]
  -- Each request writes one entry in place or joins one at the end.
  have each : ∀ (items : List BuilderPQRegistrationRequest) (m : Nat)
      {s t : BeaconState preset fork}, BuilderRegistrationsWithin m s heze →
      items.foldlM (processBuilderPqRegistrationRequest · heze ·) s = .ok t →
      BuilderRegistrationsWithin (m + items.length) t heze := by
    intro items
    induction items with
    | nil =>
      intro m s t old folded
      cases folded
      exact old
    | cons item rest ih =>
      intro m s t old folded
      rw [List.foldlM_cons] at folded
      obtain ⟨next, step, folded⟩ := bind_ok_iff.mp folded
      have one : BuilderRegistrationsWithin (m + 1) next heze := by
        rcases processBuilderPqRegistrationRequest_written step with rfl |
          ⟨_, rfl, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩
        · exact Nat.le_succ_of_le old
        · simpa [BuilderRegistrationsWithin] using Nat.le_succ_of_le old
        · simpa [BuilderRegistrationsWithin] using old
      have := ih (m + 1) one folded
      rwa [Nat.add_assoc, Nat.add_comm 1, ← List.length_cons] at this
  exact each _ n first builders

private theorem within_parent {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after)
    (held : BuilderRegistrationsWithin n state heze) :
    BuilderRegistrationsWithin
      (n + preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) after heze := by
  have before : fork < .izar := heze.2
  rcases processParentExecutionPayload_ok ok with ⟨_, _, rfl⟩ |
    ⟨_, settled, _, _, _, _, _, _, _, _, pay, deposits, withdrawals, consolidations,
      builders, exits, registrations, _, rfl⟩
  · exact held.trans (Nat.le_add_right _ _)
  have zero : BuilderRegistrationsWithin n settled heze := by
    rw [settleParentPayment_eq pay]
    exact held
  have one := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze) (fun _ _ _ h ok => by
    obtain ⟨_, _, _, _, _, rfl⟩ := processDepositRequest_ok before ok
    exact h) zero deposits
  have two := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze)
    (fun _ _ _ h ok => within_withdrawalRequest ok h) one withdrawals
  have three := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze)
    (fun _ _ _ h ok => within_consolidationRequest ok h) two consolidations
  have four := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact h) three builders
  have five := foldlM_ok_invariant (BuilderRegistrationsWithin n · heze) (fun _ _ _ h ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    exact h) four exits
  have added := within_parentPqRegistrations registrations five
  exact added.trans (Nat.add_le_add_left
    ((body.parentExecutionRequests gloas).builderPqRegistrations heze.1).bound n)

/-- A Heze block adds at most the builder registration requests of one payload. -/
private theorem processBlock_registrationsWithin {engine : ExecutionEngine preset fork}
    {checks : SignatureChecks} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after)
    (held : BuilderRegistrationsWithin n state heze) :
    BuilderRegistrationsWithin
      (n + preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) after heze := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  obtain ⟨parented, headed, withdrawn, bidded, revealed, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, revealedOk, -, votedOk, operatedOk, synced⟩ :=
    processBlock_gloas_ok gloas ok
  have parent := within_parent parentOk held
  -- Every later step keeps the registrations.
  generalize n + preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat = m at parent ⊢
  have header : BuilderRegistrationsWithin m headed heze := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact parent
  let R := fun s t : BeaconState preset fork =>
    BuilderRegistrationsWithin m s heze → BuilderRegistrationsWithin m t heze
  have withdrawals : BuilderRegistrationsWithin m withdrawn heze :=
    processWithdrawals_of R id (fun _ applied =>
      applyExpectedWithdrawals_of_setters R (fun _ => id) (fun a b => b ∘ a)
        (fun w => by rw [applyWithdrawal_eq w]; exact id) (fun _ _ => id) (fun _ _ => id)
        (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) applied) withdrawnOk header
  have bid : BuilderRegistrationsWithin m bidded heze := by
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq biddedOk
    exact withdrawals
  have randao : BuilderRegistrationsWithin m revealed heze := by
    obtain ⟨_, rfl⟩ := processRandao_eq revealedOk
    exact bid
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  rw [dite_eq_left ⟨altair, heze.2⟩] at synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  have voted' : BuilderRegistrationsWithin m voted heze := by
    rw [votedOk heze.1]
    exact randao
  have operations := within_operations operatedOk voted'
  exact operations

/-- Registry updates keep the builder registrations, also on an ejection. -/
private theorem processRegistryUpdates_registrationsWithin
    (ok : processRegistryUpdates config state = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (BuilderRegistrationsWithin n · heze) ?_ held ok
  intro epoch _ current i next prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact within_setValidatorAt write prior
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact initiateValidatorExit_registrationsWithin exit prior
  split at step
  · exact within_setValidatorAt (liftAccessor_ok.mp step) prior
  · cases step
    exact prior

/-- A pending deposit keeps the builder registrations. -/
private theorem within_pendingDeposit {checks : SignatureChecks} {d : PendingDeposit}
    (ok : applyPendingDeposit config checks state d = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt heze.2)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  exact held

private theorem within_pendingConsolidations {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  let R := fun s t : BeaconState preset fork =>
    BuilderRegistrationsWithin n s heze → BuilderRegistrationsWithin n t heze
  exact (passPendingConsolidations_of R (fun _ => id) (fun a b => b ∘ a) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact id)
    (fun _ _ => trivial) passed).2 held

private theorem within_epoch {checks : SignatureChecks}
    (ok : processEpoch config checks state = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  have before : fork < .izar := heze.2
  let R := fun s t : BeaconState preset fork =>
    BuilderRegistrationsWithin n s heze → BuilderRegistrationsWithin n t heze
  apply (processEpoch_trace ok).transport R (fun _ => id) (fun a b => b ∘ a) _ held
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
  case registry => exact processRegistryUpdates_registrationsWithin edge h
  case slashings => rw [processSlashings_frame edge]; exact h
  case eth1Reset => exact edge ▸ h
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide : Fork.izar < .pq)))
    · exact edge ▸ h
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _
      (Nat.lt_trans before (by decide : Fork.izar < .pq))] at edge
    exact processPendingDeposits_of R (fun _ => id) (fun a b => b ∘ a)
      (fun step => within_pendingDeposit step) (fun _ _ _ => id) edge h
  case pendingConsolidations => exact within_pendingConsolidations edge h
  case payments => rw [processBuilderPendingPayments_eq edge]; exact h
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (BuilderRegistrationsWithin n · heze) ?_ h edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, _, _, _, _, write⟩ := step
    exact within_setValidatorAt write prior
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

/-- A slot keeps the builder registrations. -/
private theorem advanceSlot_registrationsWithin {checks : SignatureChecks}
    (ok : advanceSlot config checks state = .ok after)
    (held : BuilderRegistrationsWithin n state heze) : BuilderRegistrationsWithin n after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : BuilderRegistrationsWithin n run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact held
  change BuilderRegistrationsWithin n run.epoched heze
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
  · exact within_epoch epoch cached
  · exact same ▸ cached

/-- From Gloas, a slot keeps the slot of the latest block header and stays from Gloas. -/
theorem advanceSlotAcross_headerSlot {checks : SignatureChecks}
    {forked next : ForkedBeaconState preset} (gloas : .glamsterdam ≤ forked.fork)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    .glamsterdam ≤ next.fork ∧
      next.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  -- The slot writes only the state root of the header, and the epoch keeps the header.
  have advancedSlot : advanced.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
    simp only [advanceSlot, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at advancedOk
    obtain ⟨_, -, cached, cachedOk, ended, endedOk, rfl⟩ := advancedOk
    have cachedSlot : cached.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
      obtain ⟨_, _, written⟩ := processSlot_latestBlockHeader cachedOk
      rw [written]
      split <;> rfl
    unfold processEpochIfLastSlot at endedOk
    split at endedOk
    · rw [(processEpoch_lists endedOk).2.2 (Nat.le_trans (by decide) gloas), cachedSlot]
    · simp only [pure, Except.pure, Except.ok.injEq] at endedOk
      rw [← endedOk, cachedSlot]
  -- From Gloas the upgrades are to Heze and to Izar, and both carry the header.
  refine processUpgrades_induction (property := fun upgrading =>
      .glamsterdam ≤ upgrading.fork ∧
        upgrading.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot)
    (forked := ⟨forked.fork, advanced⟩) (fun {pre post} holds stepOk => ?_)
    ⟨gloas, advancedSlot⟩ upgraded
  obtain ⟨preGloas, preSlot⟩ := holds
  refine ⟨Nat.le_trans preGloas (Nat.le_of_lt post.property), ?_⟩
  obtain ⟨fork, state⟩ := pre
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
    obtain ⟨_, upgradedOk, rfl⟩ := stepOk
    obtain rfl := upgradeToHeze_ok_iff.mp upgradedOk
    exact preSlot
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
    obtain ⟨_, upgradedOk, rfl⟩ := stepOk
    exact (congrArg (·.slot) (IzarUpgradeCarried.of_ok upgradedOk).header).trans preSlot
  all_goals first
    | (exfalso; revert preGloas; dsimp only; decide)
    | (simp only [upgradeNext] at stepOk; cases stepOk)

/-- At Heze, the builder registrations are within `first` and those of a payload for each slot.

The slots count up to that of the latest block header. -/
def BuilderRegistrationsBounded (first : Nat) (forked : ForkedBeaconState preset) : Prop :=
  ∀ heze : .hegota ≤ forked.fork ∧ forked.fork < .izar,
    BuilderRegistrationsWithin (first + forked.state.latestBlockHeader.slot.toNat *
      preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) forked.state heze

/-- An upgrade into Heze starts with no builder registration, and Izar has none. -/
private theorem upgradeNext_registrationsWithin {checks : SignatureChecks}
    {x : ForkedBeaconState preset} {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (heze : .hegota ≤ y.val.fork ∧ y.val.fork < .izar) :
    BuilderRegistrationsWithin n y.val.state heze := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | (obtain rfl := upgradeToHeze_ok_iff.mp upgraded
       simp [BuilderRegistrationsWithin, upgradeHezeFields])
    | exact absurd heze.1 (by dsimp; decide)
    | exact absurd heze.2 (by dsimp; decide)

/-- **A step of a chain keeps the bound on the builder registrations.** -/
theorem ChainStep.builderRegistrationsBounded {checks : SignatureChecks} {first : Nat}
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (held : BuilderRegistrationsBounded first x) : BuilderRegistrationsBounded first y := by
  intro heze
  cases step with
  | @slot _ _ ok =>
    obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
    -- Before Heze nothing is held, so any bound serves until an upgrade empties the list.
    have kept : ∀ m, (∀ late : .hegota ≤ x.fork ∧ x.fork < .izar,
        BuilderRegistrationsWithin m x.state late) →
          BuilderRegistrationsWithin m y.state heze := fun m old =>
      processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
        ∀ late : .hegota ≤ z.fork ∧ z.fork < .izar, BuilderRegistrationsWithin m z.state late)
        (fun _ stepOk late => upgradeNext_registrationsWithin stepOk late)
        (fun late => advanceSlot_registrationsWithin slot (old late)) upgrades heze
    refine kept _ fun late => ?_
    rw [(advanceSlotAcross_headerSlot (Nat.le_trans (by decide) late.1) ok).2]
    exact held late
  | block _ _ _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have rise := (processBlock_lists (Nat.le_trans (by decide) heze.1) blockRun.processedOk).2
    have added := processBlock_registrationsWithin blockRun.processedOk (held heze)
    have scaled := Nat.mul_le_mul_right
      preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat rise
    rw [Nat.succ_mul] at scaled
    unfold BuilderRegistrationsWithin at added ⊢
    dsimp only at added scaled ⊢
    change _ ≤ first + blockRun.processed.latestBlockHeader.slot.toNat * _
    exact added.trans (by omega)

/-- The bound keeps the builder registrations below `2^256`, from at most `2^64` of them. -/
theorem BuilderRegistrationsBounded.lt {first : Nat} {forked : ForkedBeaconState preset}
    (bounded : BuilderRegistrationsBounded first forked) (le : first ≤ 2 ^ 64)
    (heze : .hegota ≤ forked.fork ∧ forked.fork < .izar) :
    (forked.state.builderPqRegistrations heze).data.size < 2 ^ 256 := by
  have product := Nat.mul_le_mul (UInt64.toNat_lt forked.state.latestBlockHeader.slot).le
    (UInt64.toNat_lt preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD).le
  have := bounded heze
  unfold BuilderRegistrationsWithin at this
  omega

end EthLib.Consensus
